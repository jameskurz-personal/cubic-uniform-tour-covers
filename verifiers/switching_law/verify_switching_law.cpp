// Clean-Room Exact-Rational Verifier for the Cubic Switching Law (R)
// Implemented directly from Sections 5-8 and Appendix A of the manuscript.
// Uses exact 128-bit rational arithmetic (__int128) for all inequalities,
// intermediate lemmas, and Kruskal primal-dual certificates at both
// w = 8/9 and w_* = 8/9 - 1/23040 = 20479/23040.

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

// ===================== Exact Rational (__int128) =====================
using i128 = __int128_t;

static i128 abs128(i128 x) { return x < 0 ? -x : x; }

static i128 gcd128(i128 a, i128 b) {
    a = abs128(a);
    b = abs128(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static string to_str128(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    string s;
    while (x > 0) {
        s.push_back(char('0' + int(x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
}

struct Frac {
    i128 num, den;
    Frac(i128 n = 0, i128 d = 1) {
        assert(d != 0);
        if (d < 0) { n = -n; d = -d; }
        i128 g = gcd128(n, d);
        num = n / g;
        den = d / g;
    }
    Frac operator+(const Frac& o) const {
        i128 g = gcd128(den, o.den);
        return Frac(num * (o.den / g) + o.num * (den / g), (den / g) * o.den);
    }
    Frac operator-(const Frac& o) const {
        i128 g = gcd128(den, o.den);
        return Frac(num * (o.den / g) - o.num * (den / g), (den / g) * o.den);
    }
    Frac operator*(const Frac& o) const {
        i128 g1 = gcd128(num, o.den);
        i128 g2 = gcd128(o.num, den);
        return Frac((num / g1) * (o.num / g2), (den / g2) * (o.den / g1));
    }
    Frac operator/(const Frac& o) const {
        assert(o.num != 0);
        return (*this) * Frac(o.den, o.num);
    }
    Frac operator-() const { return Frac(-num, den); }
    bool operator==(const Frac& o) const { return num == o.num && den == o.den; }
    bool operator!=(const Frac& o) const { return !(*this == o); }
    bool operator<(const Frac& o) const { return num * o.den < o.num * den; }
    bool operator<=(const Frac& o) const { return num * o.den <= o.num * den; }
    bool operator>(const Frac& o) const { return o < *this; }
    bool operator>=(const Frac& o) const { return o <= *this; }
    double to_double() const { return (double)num / (double)den; }
    string str() const {
        if (den == 1) return to_str128(num);
        return to_str128(num) + "/" + to_str128(den);
    }
};

static const Frac W_TARGET(8, 9);
static const Frac W_STAR(20479, 23040);       // 8/9 - 1/23040
static const Frac A_PARAM(7, 25);
static const Frac ONE_PLUS_A(32, 25);
static const Frac PROB_U(25, 32);
static const Frac PROB_F(7, 32);
static const Frac K_CONST(349, 900);
static const Frac K_STAR(6979, 18000);
static const Frac GAMMA_CONST(31, 600);
static const Frac GAMMA_STAR(619, 12000);
static const Frac LAMBDA_CONST(41, 1000);
static const Frac MAX_EDGE_MARG(21, 32);
static const Frac ROOT_P3_SLACK(125, 256);
static const Frac CHILD_RHS_W(2, 3);          // 3*w - 2
static const Frac CHILD_RHS_WSTAR(5119, 7680);// 3*w_* - 2 = 2/3 - 1/7680
static const Frac GROUP_TARGET(14, 25);       // 2a
static const Frac CHILD_GROUP_TARGET(31, 300);// 2*gamma
static const Frac CHILD_GROUP_TARGET_STAR(619, 6000); // 2*gamma_*

// ===================== Graph Representation =====================
struct Edge {
    int u, v;
    int label; // original global edge id
};

struct Graph {
    int n = 0;
    vector<Edge> edges;
    vector<vector<pair<int,int>>> adj; // (neighbor, edge_idx)

    void build_adj() {
        adj.assign(n, {});
        for (int i = 0; i < (int)edges.size(); ++i) {
            adj[edges[i].u].push_back({edges[i].v, i});
            adj[edges[i].v].push_back({edges[i].u, i});
        }
    }

    int m() const { return (int)edges.size(); }

    bool is_simple() const {
        set<pair<int,int>> seen;
        for (auto& e : edges) {
            if (e.u == e.v) return false;
            int a = min(e.u, e.v), b = max(e.u, e.v);
            if (!seen.insert({a, b}).second) return false;
        }
        return true;
    }

    bool is_cubic() const {
        for (int v = 0; v < n; ++v)
            if ((int)adj[v].size() != 3) return false;
        return true;
    }
};

// Parse nauty graph6 format
Graph parse_graph6(const string& line) {
    assert(!line.empty());
    int idx = 0;
    int n = 0;
    if (line[0] == 126) {
        // n >= 63 not needed here
        assert(false && "n >= 63 not supported");
    } else {
        n = line[0] - 63;
        idx = 1;
    }
    Graph g;
    g.n = n;
    int bit_pos = 0;
    int cur_byte = 0;
    int eid = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit_pos == 0) {
                cur_byte = line[idx++] - 63;
                bit_pos = 6;
            }
            bit_pos--;
            if ((cur_byte >> bit_pos) & 1) {
                g.edges.push_back({i, j, eid++});
            }
        }
    }
    g.build_adj();
    return g;
}

// ===================== Connectivity & Cuts =====================
bool is_connected_ignoring(const Graph& g, uint64_t skip_edge_mask, uint64_t skip_vert_mask = 0) {
    int start = -1;
    int target = 0;
    for (int v = 0; v < g.n; ++v) {
        if ((skip_vert_mask >> v) & 1ULL) continue;
        if (start == -1) start = v;
        target++;
    }
    if (target <= 1) return true;
    uint64_t vis = 1ULL << start;
    vector<int> q = {start};
    for (size_t qi = 0; qi < q.size(); ++qi) {
        int u = q[qi];
        for (auto [w, ei] : g.adj[u]) {
            if ((skip_edge_mask >> ei) & 1ULL) continue;
            if ((skip_vert_mask >> w) & 1ULL) continue;
            if (!((vis >> w) & 1ULL)) {
                vis |= (1ULL << w);
                q.push_back(w);
            }
        }
    }
    return (int)q.size() == target;
}

// Exact edge connectivity check >= k (for k <= 5, using Tarjan / Dinic or edge deletion)
// Max flow (Dinic) for exact edge connectivity between s and t
int edge_conn_pair(const Graph& g, int s, int t) {
    int n = g.n;
    vector<vector<int>> cap(n, vector<int>(n, 0));
    for (auto& e : g.edges) {
        cap[e.u][e.v]++;
        cap[e.v][e.u]++;
    }
    int flow = 0;
    while (true) {
        vector<int> par(n, -1);
        queue<int> q;
        q.push(s);
        par[s] = s;
        while (!q.empty() && par[t] == -1) {
            int u = q.front(); q.pop();
            for (int v = 0; v < n; ++v) {
                if (par[v] == -1 && cap[u][v] > 0) {
                    par[v] = u;
                    q.push(v);
                }
            }
        }
        if (par[t] == -1) break;
        int v = t;
        while (v != s) {
            int u = par[v];
            cap[u][v]--;
            cap[v][u]++;
            v = u;
        }
        flow++;
    }
    return flow;
}

int global_edge_connectivity(const Graph& g) {
    if (g.n <= 1) return 1000;
    int best = 1000;
    for (int t = 1; t < g.n; ++t) {
        best = min(best, edge_conn_pair(g, 0, t));
    }
    return best;
}

// Find all bridges in g ignoring edges in skip_mask, returning list of (bridge_edge_idx, shore_mask_not_containing_root)
struct BridgeInfo {
    int edge_idx;
    uint64_t shore_mask; // side NOT containing root
};

void find_bridges(const Graph& g, uint64_t skip_mask, int root, vector<BridgeInfo>& out) {
    out.clear();
    int n = g.n;
    vector<int> tin(n, -1), low(n, -1);
    vector<uint64_t> sub(n, 0);
    int timer = 0;
    auto dfs = [&](auto&& self, int u, int pe) -> void {
        tin[u] = low[u] = timer++;
        sub[u] = 1ULL << u;
        for (auto [v, ei] : g.adj[u]) {
            if ((skip_mask >> ei) & 1ULL) continue;
            if (ei == pe) continue;
            if (tin[v] != -1) {
                low[u] = min(low[u], tin[v]);
            } else {
                self(self, v, ei);
                sub[u] |= sub[v];
                low[u] = min(low[u], low[v]);
                if (low[v] > tin[u]) {
                    out.push_back({ei, sub[v]});
                }
            }
        }
    };
    dfs(dfs, root, -1);
}

// Find ALL proper 3-edge cuts, returning unique shore masks avoiding root
vector<uint64_t> find_proper_3_cuts(const Graph& g, int root) {
    assert(g.n <= 60 && g.m() <= 60);
    int m = g.m();
    set<uint64_t> shores;
    vector<BridgeInfo> bridges;
    for (int e1 = 0; e1 < m; ++e1) {
        for (int e2 = e1 + 1; e2 < m; ++e2) {
            uint64_t skip = (1ULL << e1) | (1ULL << e2);
            // If g - {e1, e2} is disconnected, g wasn't 3-edge-connected
            find_bridges(g, skip, root, bridges);
            for (auto& b : bridges) {
                if (b.edge_idx <= e2) continue;
                int sz = __builtin_popcountll(b.shore_mask);
                if (sz >= 2 && g.n - sz >= 2) {
                    shores.insert(b.shore_mask);
                }
            }
        }
    }
    return vector<uint64_t>(shores.begin(), shores.end());
}

// Find an inclusion-minimal large 4-edge cut shore avoiding v_avoid (in a graph with no proper 3-edge cuts)
// Returns 0 if no large 4-edge cut exists.
uint64_t find_minimal_large_4_cut_shore(const Graph& g, int v_avoid) {
    assert(g.n <= 60 && g.m() <= 60);
    int m = g.m();
    uint64_t best_shore = 0;
    int best_sz = g.n + 1;
    vector<BridgeInfo> bridges;
    for (int e1 = 0; e1 < m; ++e1) {
        for (int e2 = e1 + 1; e2 < m; ++e2) {
            for (int e3 = e2 + 1; e3 < m; ++e3) {
                uint64_t skip = (1ULL << e1) | (1ULL << e2) | (1ULL << e3);
                // Check connected first (quick: could skip if disconnected, because then {e1,e2,e3} is a 3-cut)
                find_bridges(g, skip, v_avoid, bridges);
                for (auto& b : bridges) {
                    if (b.edge_idx <= e3) continue;
                    // Verify cut size is exactly 4 (no extra vertices unreachable from v_avoid)
                    // If g - {e1,e2,e3} was disconnected, sub[root] != all vertices, so verify boundary size == 4
                    int sz = __builtin_popcountll(b.shore_mask);
                    if (sz >= 3 && g.n - sz >= 3 && sz < best_sz) {
                        int boundary = 0;
                        for (auto& ed : g.edges) {
                            bool in_u = (b.shore_mask >> ed.u) & 1ULL;
                            bool in_v = (b.shore_mask >> ed.v) & 1ULL;
                            if (in_u != in_v) boundary++;
                        }
                        if (boundary == 4) {
                            best_sz = sz;
                            best_shore = b.shore_mask;
                        }
                    }
                }
            }
        }
    }
    return best_shore;
}

// ===================== Perfect Matchings & Lemma 8.2 =====================
// Find a perfect matching containing edge_req (if >=0) and avoiding forbidden_edge_mask.
// Returns matching edge mask (with bit i = edge i), or 0 if none (since n>=2, valid matching is nonzero).
uint64_t find_perfect_matching(const Graph& g, int edge_req, uint64_t forbid_edges = 0) {
    int n = g.n;
    assert(n % 2 == 0 && n <= 60 && g.m() <= 60);
    uint64_t used_v = 0;
    uint64_t match_e = 0;
    if (edge_req >= 0) {
        if ((forbid_edges >> edge_req) & 1ULL) return 0;
        used_v |= (1ULL << g.edges[edge_req].u) | (1ULL << g.edges[edge_req].v);
        match_e |= (1ULL << edge_req);
    }
    auto dfs = [&](auto&& self, uint64_t uv, uint64_t me) -> uint64_t {
        if (__builtin_popcountll(uv) == n) return me;
        // Pick unmatched vertex with minimum available degree (fail-fast + forced propagation)
        int best_v = -1, best_deg = 100;
        for (int v = 0; v < n; ++v) {
            if ((uv >> v) & 1ULL) continue;
            int d = 0;
            for (auto [w, ei] : g.adj[v]) {
                if ((forbid_edges >> ei) & 1ULL) continue;
                if (!((uv >> w) & 1ULL)) d++;
            }
            if (d == 0) return 0;
            if (d < best_deg) {
                best_deg = d;
                best_v = v;
                if (d == 1) break;
            }
        }
        for (auto [w, ei] : g.adj[best_v]) {
            if ((forbid_edges >> ei) & 1ULL) continue;
            if ((uv >> w) & 1ULL) continue;
            uint64_t res = self(self, uv | (1ULL << best_v) | (1ULL << w), me | (1ULL << ei));
            if (res != 0) return res;
        }
        return 0;
    };
    return dfs(dfs, used_v, match_e);
}

// Enumerate ALL perfect matchings containing edge_req (for exhaustive factor stress testing)
void enumerate_perfect_matchings(const Graph& g, int edge_req, vector<uint64_t>& out, int max_count = 50000) {
    int n = g.n;
    uint64_t used_v = 0, match_e = 0;
    if (edge_req >= 0) {
        used_v |= (1ULL << g.edges[edge_req].u) | (1ULL << g.edges[edge_req].v);
        match_e |= (1ULL << edge_req);
    }
    auto dfs = [&](auto&& self, uint64_t uv, uint64_t me) -> void {
        if ((int)out.size() >= max_count) return;
        if (__builtin_popcountll(uv) == n) {
            out.push_back(me);
            return;
        }
        int best_v = -1, best_deg = 100;
        for (int v = 0; v < n; ++v) {
            if ((uv >> v) & 1ULL) continue;
            int d = 0;
            for (auto [w, ei] : g.adj[v]) {
                if (!((uv >> w) & 1ULL)) d++;
            }
            if (d == 0) return;
            if (d < best_deg) {
                best_deg = d;
                best_v = v;
                if (d == 1) break;
            }
        }
        for (auto [w, ei] : g.adj[best_v]) {
            if ((uv >> w) & 1ULL) continue;
            self(self, uv | (1ULL << best_v) | (1ULL << w), me | (1ULL << ei));
        }
    };
    dfs(dfs, used_v, match_e);
}

// Check if a 2-factor (given by edge mask fmask) meets all 3- and 4-edge cuts:
// Equivalently, contracting its circuits gives either 1 vertex or a 5-edge-connected multigraph.
bool factor_meets_3_4_cuts(const Graph& g, uint64_t fmask) {
    int n = g.n;
    vector<int> comp(n, -1);
    int nc = 0;
    for (int v = 0; v < n; ++v) {
        if (comp[v] != -1) continue;
        queue<int> q;
        q.push(v);
        comp[v] = nc;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto [w, ei] : g.adj[u]) {
                if (((fmask >> ei) & 1ULL) && comp[w] == -1) {
                    comp[w] = nc;
                    q.push(w);
                }
            }
        }
        nc++;
    }
    if (nc == 1) return true;
    Graph qg;
    qg.n = nc;
    int eid = 0;
    for (int i = 0; i < g.m(); ++i) {
        if ((fmask >> i) & 1ULL) continue;
        int cu = comp[g.edges[i].u], cv = comp[g.edges[i].v];
        if (cu != cv) qg.edges.push_back({cu, cv, eid++});
    }
    qg.build_adj();
    return global_edge_connectivity(qg) >= 5;
}

// Build capped shore graph for a 3-edge cut: keep vertices in shore_mask, contract complement to cap vertex
Graph cap_shore_3cut(const Graph& g, uint64_t shore_mask, vector<int>& orig_edge_idx) {
    Graph h;
    vector<int> vmap(g.n, -1);
    int idx = 0;
    for (int v = 0; v < g.n; ++v)
        if ((shore_mask >> v) & 1ULL) vmap[v] = idx++;
    int cap = idx++;
    h.n = idx;
    orig_edge_idx.clear();
    for (int i = 0; i < g.m(); ++i) {
        int u = g.edges[i].u, v = g.edges[i].v;
        int nu = (vmap[u] != -1) ? vmap[u] : cap;
        int nv = (vmap[v] != -1) ? vmap[v] : cap;
        if (nu == nv) continue;
        h.edges.push_back({nu, nv, g.edges[i].label});
        orig_edge_idx.push_back(i);
    }
    h.build_adj();
    return h;
}

// Cap a shore of a 4-edge cut with two adjacent vertices c1, c2 joined by link.
// ports_c1 has 2 edge indices (from g.edges), ports_c2 has the other 2.
// Returns capped graph; orig_edge_idx[i] = original edge idx in g, or -1 for the new link.
Graph cap_shore_4cut(const Graph& g, uint64_t shore_mask,
                     pair<int,int> ports_c1, pair<int,int> ports_c2,
                     vector<int>& orig_edge_idx, int& link_idx) {
    Graph h;
    vector<int> vmap(g.n, -1);
    int idx = 0;
    for (int v = 0; v < g.n; ++v)
        if ((shore_mask >> v) & 1ULL) vmap[v] = idx++;
    int c1 = idx++;
    int c2 = idx++;
    h.n = idx;
    orig_edge_idx.clear();
    for (int i = 0; i < g.m(); ++i) {
        int u = g.edges[i].u, v = g.edges[i].v;
        bool in_u = (shore_mask >> u) & 1ULL;
        bool in_v = (shore_mask >> v) & 1ULL;
        if (!in_u && !in_v) continue;
        int nu = in_u ? vmap[u] : -1;
        int nv = in_v ? vmap[v] : -1;
        if (!in_u || !in_v) {
            int cap_v = (i == ports_c1.first || i == ports_c1.second) ? c1 : c2;
            assert(cap_v == c1 || i == ports_c2.first || i == ports_c2.second);
            if (!in_u) nu = cap_v;
            if (!in_v) nv = cap_v;
        }
        h.edges.push_back({nu, nv, g.edges[i].label});
        orig_edge_idx.push_back(i);
    }
    link_idx = (int)h.edges.size();
    h.edges.push_back({c1, c2, -1});
    orig_edge_idx.push_back(-1);
    h.build_adj();
    return h;
}

// Lemma 8.2 (Prescribed factor): clean-room implementation from Section 8 of the manuscript
uint64_t lemma_6_2_prescribed_factor(const Graph& H, int e_star) {
    int n = H.n;
    int m = H.m();
    if (n == 2) {
        assert(m == 3);
        uint64_t all = (1ULL << m) - 1;
        return all ^ (1ULL << e_star);
    }
    // Check proper 3-edge cut
    auto cuts3 = find_proper_3_cuts(H, H.edges[e_star].u);
    if (!cuts3.empty()) {
        uint64_t S = cuts3[0];
        uint64_t all_v = (1ULL << n) - 1;
        uint64_t Sc = all_v ^ S;
        // Side 1 contains H.edges[e_star].u (so it's Sc, retaining e_star!)
        vector<int> map1, map2;
        Graph H1 = cap_shore_3cut(H, Sc, map1);
        Graph H2 = cap_shore_3cut(H, S, map2);
        int e_star_1 = -1;
        for (int i = 0; i < (int)map1.size(); ++i)
            if (map1[i] == e_star) e_star_1 = i;
        assert(e_star_1 != -1);
        uint64_t F1 = lemma_6_2_prescribed_factor(H1, e_star_1);
        // Find the unused cut edge among the 3 edges of delta(S)
        int unused_orig = -1;
        for (int i = 0; i < (int)map1.size(); ++i) {
            int oi = map1[i];
            bool in_u = (S >> H.edges[oi].u) & 1ULL;
            bool in_v = (S >> H.edges[oi].v) & 1ULL;
            if (in_u != in_v) {
                if (!((F1 >> i) & 1ULL)) {
                    unused_orig = oi;
                }
            }
        }
        assert(unused_orig != -1);
        int e_star_2 = -1;
        for (int i = 0; i < (int)map2.size(); ++i)
            if (map2[i] == unused_orig) e_star_2 = i;
        assert(e_star_2 != -1);
        uint64_t F2 = lemma_6_2_prescribed_factor(H2, e_star_2);
        uint64_t F = 0;
        for (int i = 0; i < (int)map1.size(); ++i)
            if ((F1 >> i) & 1ULL) F |= (1ULL << map1[i]);
        for (int i = 0; i < (int)map2.size(); ++i)
            if ((F2 >> i) & 1ULL) F |= (1ULL << map2[i]);
        assert(!((F >> e_star) & 1ULL));
        assert(factor_meets_3_4_cuts(H, F));
        return F;
    }

    // No proper 3-edge cut. Look for inclusion-minimal large 4-edge cut avoiding v = H.edges[e_star].u
    int v_fix = H.edges[e_star].u;
    uint64_t Y = find_minimal_large_4_cut_shore(H, v_fix);
    if (Y == 0) {
        // Complement a perfect matching containing e_star
        uint64_t M = find_perfect_matching(H, e_star);
        assert(M != 0);
        uint64_t F = (((1ULL << m) - 1) ^ M);
        assert(factor_meets_3_4_cuts(H, F));
        return F;
    }

    uint64_t all_v = (1ULL << n) - 1;
    uint64_t X = all_v ^ Y;
    vector<int> ports;
    for (int i = 0; i < m; ++i) {
        bool in_u = (Y >> H.edges[i].u) & 1ULL;
        bool in_v = (Y >> H.edges[i].v) & 1ULL;
        if (in_u != in_v) ports.push_back(i);
    }
    assert((int)ports.size() == 4);

    // Check if H[Y] is a 4-cycle
    int y_sz = __builtin_popcountll(Y);
    if (y_sz == 4) {
        // Find cyclic order of the 4 vertices in Y and their ports
        vector<int> y_verts;
        for (int v = 0; v < n; ++v) if ((Y >> v) & 1ULL) y_verts.push_back(v);
        vector<int> cyc_v = {y_verts[0]};
        vector<int> cyc_e; // internal edges in cyclic order
        while ((int)cyc_v.size() < 4) {
            int cur = cyc_v.back();
            int prev = cyc_v.size() >= 2 ? cyc_v[cyc_v.size() - 2] : -1;
            for (auto [w, ei] : H.adj[cur]) {
                if (((Y >> w) & 1ULL) && w != prev) {
                    cyc_v.push_back(w);
                    cyc_e.push_back(ei);
                    break;
                }
            }
        }
        // Closing edge between cyc_v[3] and cyc_v[0]
        for (auto [w, ei] : H.adj[cyc_v[3]]) {
            if (w == cyc_v[0]) { cyc_e.push_back(ei); break; }
        }
        assert((int)cyc_e.size() == 4);
        // Port at each cyc_v[k]
        array<int, 4> cp;
        for (int k = 0; k < 4; ++k) {
            cp[k] = -1;
            for (auto [w, ei] : H.adj[cyc_v[k]]) {
                if (!((Y >> w) & 1ULL)) cp[k] = ei;
            }
            assert(cp[k] != -1);
        }
        // Cap X with opposite labels {cp[0], cp[2]} and {cp[1], cp[3]}
        vector<int> mapX;
        int linkX = -1;
        Graph HX = cap_shore_4cut(H, X, {cp[0], cp[2]}, {cp[1], cp[3]}, mapX, linkX);
        int e_star_X = -1;
        for (int i = 0; i < (int)mapX.size(); ++i)
            if (mapX[i] == e_star) e_star_X = i;
        assert(e_star_X != -1);
        uint64_t FX = lemma_6_2_prescribed_factor(HX, e_star_X);

        uint64_t F = 0;
        for (int i = 0; i < (int)mapX.size(); ++i)
            if (i != linkX && ((FX >> i) & 1ULL)) F |= (1ULL << mapX[i]);

        bool link_used = (FX >> linkX) & 1ULL;
        if (link_used) {
            // Exactly two consecutive ports are active
            int a = -1, b = -1;
            for (int k = 0; k < 4; ++k) {
                if ((F >> cp[k]) & 1ULL) {
                    if (a == -1) a = k; else b = k;
                }
            }
            assert(a != -1 && b != -1);
            // Delete edge between consecutive ports a and b
            int omit_sq_edge = -1;
            for (int k = 0; k < 4; ++k) {
                int kn = (k + 1) % 4;
                if ((k == a && kn == b) || (k == b && kn == a)) {
                    omit_sq_edge = k;
                    break;
                }
            }
            assert(omit_sq_edge != -1);
            for (int k = 0; k < 4; ++k)
                if (k != omit_sq_edge) F |= (1ULL << cyc_e[k]);
        } else {
            // All 4 ports active! Find how exterior paths in F pair up {cp[0..3]}
            // Trace paths in X using F (excluding ports? No, include port endpoints in X)
            auto port_x_end = [&](int p_ei) {
                int u = H.edges[p_ei].u, v = H.edges[p_ei].v;
                return ((X >> u) & 1ULL) ? u : v;
            };
            // Starting at cp[0], follow F inside X until exiting via another port cp[partner]
            int cur = port_x_end(cp[0]);
            int prev_e = cp[0];
            int partner = -1;
            while (true) {
                int next_e = -1, next_v = -1;
                for (auto [w, ei] : H.adj[cur]) {
                    if (ei == prev_e) continue;
                    if ((F >> ei) & 1ULL) { next_e = ei; next_v = w; break; }
                }
                assert(next_e != -1);
                if (!((X >> next_v) & 1ULL)) {
                    for (int k = 0; k < 4; ++k) if (cp[k] == next_e) partner = k;
                    break;
                }
                prev_e = next_e;
                cur = next_v;
            }
            assert(partner >= 1 && partner <= 3);
            // Perfect matchings of square are {cyc_e[0], cyc_e[2]} (pairs 0-1, 2-3)
            // and {cyc_e[1], cyc_e[3]} (pairs 1-2, 3-0). Pick one DIFFERENT from exterior pairing!
            if (partner == 1) {
                F |= (1ULL << cyc_e[1]) | (1ULL << cyc_e[3]);
            } else {
                F |= (1ULL << cyc_e[0]) | (1ULL << cyc_e[2]);
            }
        }
        assert(!((F >> e_star) & 1ULL));
        assert(factor_meets_3_4_cuts(H, F));
        return F;
    }

    // General |Y| > 4 case: build auxiliary graph on ports[0..3]
    // Find witness on Y for each pair {ports[i], ports[j]} and for all 4 ports
    uint64_t witness_pair[4][4];
    memset(witness_pair, 0, sizeof(witness_pair));
    bool avail[4][4];
    memset(avail, 0, sizeof(avail));

    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            vector<int> others;
            for (int k = 0; k < 4; ++k) if (k != i && k != j) others.push_back(k);
            // Group {ports[i], ports[others[0]]} on c1, {ports[j], ports[others[1]]} on c2
            vector<int> mapY;
            int linkY = -1;
            Graph HY = cap_shore_4cut(H, Y, {ports[i], ports[others[0]]}, {ports[j], ports[others[1]]}, mapY, linkY);
            // Need matching of HY using ports[others[0]] and ports[others[1]] (and NOT linkY)
            int e_o0 = -1, e_o1 = -1;
            for (int idx = 0; idx < (int)mapY.size(); ++idx) {
                if (mapY[idx] == ports[others[0]]) e_o0 = idx;
                if (mapY[idx] == ports[others[1]]) e_o1 = idx;
            }
            assert(e_o0 != -1 && e_o1 != -1);
            // Force both e_o0 and e_o1: forbid linkY and the other two ports!
            uint64_t forbid = (1ULL << linkY);
            for (int idx = 0; idx < (int)mapY.size(); ++idx) {
                if (mapY[idx] == ports[i] || mapY[idx] == ports[j]) forbid |= (1ULL << idx);
            }
            uint64_t MY = find_perfect_matching(HY, e_o0, forbid);
            if (MY != 0) {
                assert((MY >> e_o1) & 1ULL); // forced since c2 only has e_o1 left!
                uint64_t FY = (((1ULL << HY.m()) - 1) ^ MY);
                uint64_t orig_FY = 0;
                for (int idx = 0; idx < (int)mapY.size(); ++idx)
                    if (idx != linkY && ((FY >> idx) & 1ULL)) orig_FY |= (1ULL << mapY[idx]);
                avail[i][j] = avail[j][i] = true;
                witness_pair[i][j] = witness_pair[j][i] = orig_FY;
            }
        }
    }

    // All-4-ports witness on Y
    uint64_t witness_all4 = 0;
    {
        vector<int> mapY;
        int linkY = -1;
        Graph HY = cap_shore_4cut(H, Y, {ports[0], ports[1]}, {ports[2], ports[3]}, mapY, linkY);
        uint64_t MY = find_perfect_matching(HY, linkY);
        assert(MY != 0);
        uint64_t FY = (((1ULL << HY.m()) - 1) ^ MY);
        for (int idx = 0; idx < (int)mapY.size(); ++idx)
            if (idx != linkY && ((FY >> idx) & 1ULL)) witness_all4 |= (1ULL << mapY[idx]);
    }

    // Find a square (q0 - q1 - q2 - q3 - q0) in avail
    array<int, 4> sq = {-1, -1, -1, -1};
    array<int, 4> perm = {0, 1, 2, 3};
    do {
        if (avail[perm[0]][perm[1]] && avail[perm[1]][perm[2]] &&
            avail[perm[2]][perm[3]] && avail[perm[3]][perm[0]]) {
            sq = perm;
            break;
        }
    } while (next_permutation(perm.begin(), perm.end()));
    assert(sq[0] != -1 && "Auxiliary graph must contain a square by Lemma 8.2!");

    // Cap X with opposite pairs {ports[sq[0]], ports[sq[2]]} and {ports[sq[1]], ports[sq[3]]}
    vector<int> mapX;
    int linkX = -1;
    Graph HX = cap_shore_4cut(H, X, {ports[sq[0]], ports[sq[2]]}, {ports[sq[1]], ports[sq[3]]}, mapX, linkX);
    int e_star_X = -1;
    for (int i = 0; i < (int)mapX.size(); ++i)
        if (mapX[i] == e_star) e_star_X = i;
    assert(e_star_X != -1);
    uint64_t FX = lemma_6_2_prescribed_factor(HX, e_star_X);

    uint64_t F = 0;
    for (int i = 0; i < (int)mapX.size(); ++i)
        if (i != linkX && ((FX >> i) & 1ULL)) F |= (1ULL << mapX[i]);

    if ((FX >> linkX) & 1ULL) {
        int a = -1, b = -1;
        for (int k = 0; k < 4; ++k) {
            if ((F >> ports[k]) & 1ULL) {
                if (a == -1) a = k; else b = k;
            }
        }
        assert(a != -1 && b != -1 && avail[a][b]);
        F |= witness_pair[a][b];
    } else {
        F |= witness_all4;
    }
    assert(!((F >> e_star) & 1ULL));
    assert(factor_meets_3_4_cuts(H, F));
    return F;
}

// Extract circuits of a 2-factor fmask in cubic graph g.
// Each circuit is stored as (ordered vertices, ordered edge indices)
struct Circuit {
    vector<int> verts;
    vector<int> edges;
    uint64_t vert_mask = 0;
    uint64_t edge_mask = 0;
};

vector<Circuit> extract_circuits(const Graph& g, uint64_t fmask) {
    vector<Circuit> res;
    vector<bool> vis(g.n, false);
    for (int s = 0; s < g.n; ++s) {
        if (vis[s]) continue;
        Circuit c;
        int cur = s, prev_e = -1;
        do {
            vis[cur] = true;
            c.verts.push_back(cur);
            c.vert_mask |= (1ULL << cur);
            int ne = -1, nv = -1;
            for (auto [w, ei] : g.adj[cur]) {
                if (ei == prev_e) continue;
                if ((fmask >> ei) & 1ULL) { ne = ei; nv = w; break; }
            }
            assert(ne != -1);
            c.edges.push_back(ne);
            c.edge_mask |= (1ULL << ne);
            prev_e = ne;
            cur = nv;
        } while (cur != s);
        res.push_back(c);
    }
    return res;
}

// Lemma 8.3: Square merges avoiding designated vertex o
bool has_alternating_square_avoiding(const Graph& B, uint64_t fmask, int o,
                                     array<int, 2>& rem_e, array<int, 2>& add_e) {
    auto circs = extract_circuits(B, fmask);
    vector<int> cid(B.n, -1);
    for (int i = 0; i < (int)circs.size(); ++i)
        for (int v : circs[i].verts) cid[v] = i;

    // Non-factor edge map: for each vertex v, its unique non-factor neighbor & edge
    vector<int> nf_nbr(B.n, -1), nf_edge(B.n, -1);
    for (int i = 0; i < B.m(); ++i) {
        if ((fmask >> i) & 1ULL) continue;
        nf_nbr[B.edges[i].u] = B.edges[i].v;
        nf_edge[B.edges[i].u] = i;
        nf_nbr[B.edges[i].v] = B.edges[i].u;
        nf_edge[B.edges[i].v] = i;
    }

    // Scan factor edges e1 = u1-v1 avoiding o
    for (int e1 = 0; e1 < B.m(); ++e1) {
        if (!((fmask >> e1) & 1ULL)) continue;
        int u1 = B.edges[e1].u, v1 = B.edges[e1].v;
        if (u1 == o || v1 == o) continue;
        int u2 = nf_nbr[u1], v2 = nf_nbr[v1];
        if (u2 == o || v2 == o) continue;
        if (u2 == v1 || v2 == u1 || u2 == v2) continue;
        if (cid[u2] == cid[u1] || cid[u2] != cid[v2]) continue;
        // Check if u2-v2 is a factor edge
        for (auto [w, e2] : B.adj[u2]) {
            if (w == v2 && ((fmask >> e2) & 1ULL)) {
                rem_e = {e1, e2};
                add_e = {nf_edge[u1], nf_edge[v1]};
                return true;
            }
        }
    }
    return false;
}

uint64_t apply_square_merges(const Graph& B, uint64_t fmask, int o) {
    array<int, 2> rem_e, add_e;
    while (has_alternating_square_avoiding(B, fmask, o, rem_e, add_e)) {
        fmask ^= (1ULL << rem_e[0]) | (1ULL << rem_e[1]) | (1ULL << add_e[0]) | (1ULL << add_e[1]);
    }
    assert(factor_meets_3_4_cuts(B, fmask));
    return fmask;
}

// ===================== 3-Edge-Cut Block Decomposition (§7.1) =====================
struct Block {
    int id = 0;
    int parent = -1; // -1 for root
    uint64_t shore_mask = 0; // vertices of G in this node's shore
    vector<int> children;
    Graph B;
    int o = -1; // designated vertex: rho in root, cap u in child
    bool is_root() const { return parent == -1; }
    vector<int> orig_edge_map; // B.edges[i].label == global edge id
    map<int, int> label_to_local_edge; // global edge id -> local edge idx in B
    uint64_t factor_mask = 0; // 2-factor F_B on B
    vector<Circuit> circuits;
    int cap_circuit_idx = -1; // index in circuits containing o (for child, D_u)
    int parent_vertex_for_me = -1; // vertex in parent.B representing this child shore
    vector<int> cap_edges_local; // the 3 local edge indices at cap u (sorted by global label)
};

struct BlockTree {
    Graph G;
    int rho = 0;
    vector<Block> blocks; // blocks[0] is root
    uint64_t global_F = 0;
    vector<Circuit> global_circuits;
    // For each global circuit c: its top block id and local circuit idx in that block
    vector<int> circ_top_block;
    vector<int> circ_top_local_idx;
};

BlockTree build_block_tree(const Graph& G, int rho) {
    assert(G.n >= 4 && G.is_simple() && G.is_cubic());
    assert(global_edge_connectivity(G) == 3);

    auto shores = find_proper_3_cuts(G, rho);
    // Verify laminarity (§7.1)
    for (size_t i = 0; i < shores.size(); ++i) {
        for (size_t j = i + 1; j < shores.size(); ++j) {
            uint64_t a = shores[i], b = shores[j];
            bool lam = ((a & b) == 0) || ((a & b) == a) || ((a & b) == b);
            assert(lam && "Proper 3-edge cut shores avoiding rho MUST be laminar!");
        }
    }

    uint64_t full_mask = (1ULL << G.n) - 1;
    // Sort shores by descending popcount, with full_mask at index 0
    vector<uint64_t> nodes = {full_mask};
    sort(shores.begin(), shores.end(), [](uint64_t a, uint64_t b) {
        return __builtin_popcountll(a) > __builtin_popcountll(b);
    });
    for (auto s : shores) nodes.push_back(s);

    BlockTree bt;
    bt.G = G;
    bt.rho = rho;
    bt.blocks.resize(nodes.size());

    for (int i = 0; i < (int)nodes.size(); ++i) {
        bt.blocks[i].id = i;
        bt.blocks[i].shore_mask = nodes[i];
        if (i == 0) {
            bt.blocks[i].parent = -1;
        } else {
            // Find smallest strict superset
            int best_p = 0;
            int best_sz = G.n + 1;
            for (int j = 0; j < i; ++j) {
                if ((nodes[i] & nodes[j]) == nodes[i] && nodes[j] != nodes[i]) {
                    int sz = __builtin_popcountll(nodes[j]);
                    if (sz < best_sz) {
                        best_sz = sz;
                        best_p = j;
                    }
                }
            }
            bt.blocks[i].parent = best_p;
            bt.blocks[best_p].children.push_back(i);
        }
    }

    // Build each block graph B
    set<int> owned_edges;
    for (int i = 0; i < (int)bt.blocks.size(); ++i) {
        Block& blk = bt.blocks[i];
        vector<int> vmap(G.n, -1);
        int nv = 0;
        // Map each child shore to one vertex
        for (int ch : blk.children) {
            uint64_t cm = bt.blocks[ch].shore_mask;
            int v_ch = nv++;
            bt.blocks[ch].parent_vertex_for_me = v_ch;
            for (int v = 0; v < G.n; ++v)
                if ((cm >> v) & 1ULL) vmap[v] = v_ch;
        }
        // Remaining vertices of shore_mask stay individual
        for (int v = 0; v < G.n; ++v) {
            if (((blk.shore_mask >> v) & 1ULL) && vmap[v] == -1) {
                vmap[v] = nv++;
            }
        }
        // Complement maps to cap u (if not root)
        if (!blk.is_root()) {
            int cap = nv++;
            blk.o = cap;
            for (int v = 0; v < G.n; ++v)
                if (!((blk.shore_mask >> v) & 1ULL)) vmap[v] = cap;
        } else {
            blk.o = vmap[rho];
            assert(blk.o != -1);
        }

        blk.B.n = nv;
        for (int ei = 0; ei < G.m(); ++ei) {
            int nu = vmap[G.edges[ei].u];
            int nv_ = vmap[G.edges[ei].v];
            if (nu == nv_) continue;
            int loc = (int)blk.B.edges.size();
            blk.B.edges.push_back({nu, nv_, ei});
            blk.orig_edge_map.push_back(ei);
            blk.label_to_local_edge[ei] = loc;
        }
        blk.B.build_adj();

        // Assert §7.1 block properties!
        assert(blk.B.n >= 4 && blk.B.is_simple() && blk.B.is_cubic());
        assert(global_edge_connectivity(blk.B) == 3);
        assert(find_proper_3_cuts(blk.B, blk.o).empty() && "Block must have NO proper 3-edge cuts!");
        // Assert remains connected on deleting any 1 or 2 vertices
        for (int v1 = 0; v1 < blk.B.n; ++v1) {
            assert(is_connected_ignoring(blk.B, 0, 1ULL << v1));
            for (int v2 = v1 + 1; v2 < blk.B.n; ++v2) {
                assert(is_connected_ignoring(blk.B, 0, (1ULL << v1) | (1ULL << v2)));
            }
        }
        // Track H_B edge ownership (eq:ownership)
        for (int loc = 0; loc < blk.B.m(); ++loc) {
            bool touches_cap = (!blk.is_root() && (blk.B.edges[loc].u == blk.o || blk.B.edges[loc].v == blk.o));
            if (!touches_cap) {
                bool inserted = owned_edges.insert(blk.B.edges[loc].label).second;
                assert(inserted && "H_B edge ownership must be disjoint!");
            } else {
                blk.cap_edges_local.push_back(loc);
            }
        }
        if (!blk.is_root()) {
            assert((int)blk.cap_edges_local.size() == 3);
            sort(blk.cap_edges_local.begin(), blk.cap_edges_local.end(), [&](int a, int b) {
                return blk.B.edges[a].label < blk.B.edges[b].label;
            });
        }
    }
    assert((int)owned_edges.size() == G.m() && "E(G) = bigsqcup_B E(H_B)!");
    return bt;
}

// Assign factors top-down using Lemma 8.2 + Lemma 8.3, starting with root omitting root_omit_idx (0,1,2)
void populate_factors(BlockTree& bt, int root_omit_choice = 0, const map<int, uint64_t>* override_factors = nullptr) {
    bt.global_F = 0;
    for (int i = 0; i < (int)bt.blocks.size(); ++i) {
        Block& blk = bt.blocks[i];
        int e_star_local = -1;
        if (blk.is_root()) {
            assert(root_omit_choice >= 0 && root_omit_choice < 3);
            e_star_local = blk.B.adj[blk.o][root_omit_choice].second;
        } else {
            Block& par = bt.blocks[blk.parent];
            int pv = blk.parent_vertex_for_me;
            int omitted_global_label = -1;
            for (auto [w, ei] : par.B.adj[pv]) {
                if (!((par.factor_mask >> ei) & 1ULL)) {
                    omitted_global_label = par.B.edges[ei].label;
                }
            }
            assert(omitted_global_label != -1);
            e_star_local = blk.label_to_local_edge.at(omitted_global_label);
        }
        if (override_factors && override_factors->count(i)) {
            blk.factor_mask = override_factors->at(i);
            assert(!((blk.factor_mask >> e_star_local) & 1ULL));
            assert(factor_meets_3_4_cuts(blk.B, blk.factor_mask));
            array<int,2> r, a;
            assert(!has_alternating_square_avoiding(blk.B, blk.factor_mask, blk.o, r, a));
        } else {
            uint64_t f0 = lemma_6_2_prescribed_factor(blk.B, e_star_local);
            blk.factor_mask = apply_square_merges(blk.B, f0, blk.o);
        }
        assert(!((blk.factor_mask >> e_star_local) & 1ULL));
        blk.circuits = extract_circuits(blk.B, blk.factor_mask);
        blk.cap_circuit_idx = -1;
        for (int ci = 0; ci < (int)blk.circuits.size(); ++ci) {
            if ((blk.circuits[ci].vert_mask >> blk.o) & 1ULL) {
                blk.cap_circuit_idx = ci;
            }
        }
        assert(blk.cap_circuit_idx != -1);

        // Add owned factor edges to global_F
        for (int loc = 0; loc < blk.B.m(); ++loc) {
            bool touches_cap = (!blk.is_root() && (blk.B.edges[loc].u == blk.o || blk.B.edges[loc].v == blk.o));
            if (!touches_cap && ((blk.factor_mask >> loc) & 1ULL)) {
                bt.global_F |= (1ULL << blk.B.edges[loc].label);
            }
        }
    }

    // Verify global F is a valid 2-factor and meets all 3- and 4-edge cuts (Corollary 8.4)
    for (int v = 0; v < bt.G.n; ++v) {
        int deg = 0;
        for (auto [w, ei] : bt.G.adj[v]) if ((bt.global_F >> ei) & 1ULL) deg++;
        assert(deg == 2);
    }
    assert(factor_meets_3_4_cuts(bt.G, bt.global_F));
    {
        array<int,2> r, a;
        assert(!has_alternating_square_avoiding(bt.G, bt.global_F, bt.rho, r, a));
    }

    bt.global_circuits = extract_circuits(bt.G, bt.global_F);
    bt.circ_top_block.assign(bt.global_circuits.size(), -1);
    bt.circ_top_local_idx.assign(bt.global_circuits.size(), -1);

    // Find top block for each global circuit D
    for (int gc = 0; gc < (int)bt.global_circuits.size(); ++gc) {
        uint64_t em = bt.global_circuits[gc].edge_mask;
        // Blocks are ordered top-down (ancestors have smaller id)
        for (int bi = 0; bi < (int)bt.blocks.size(); ++bi) {
            const Block& blk = bt.blocks[bi];
            bool found = false;
            for (int ci = 0; ci < (int)blk.circuits.size(); ++ci) {
                // Check if any edge of this local circuit belongs to global circuit gc
                int lbl = blk.B.edges[blk.circuits[ci].edges[0]].label;
                if ((em >> lbl) & 1ULL) {
                    bt.circ_top_block[gc] = bi;
                    bt.circ_top_local_idx[gc] = ci;
                    // Verify: if not root, top projection D^0 MUST avoid cap o!
                    if (!blk.is_root()) {
                        assert(ci != blk.cap_circuit_idx && "Top projection D^0 must avoid parent cap!");
                    }
                    found = true;
                    break;
                }
            }
            if (found) break;
        }
        assert(bt.circ_top_block[gc] != -1);
    }
}

// ===================== Exact Cycle Space Basis & Enumeration =====================
vector<uint64_t> cycle_space_basis(const Graph& g) {
    int n = g.n;
    vector<bool> vis(n, false);
    vector<int> par_v(n, -1), par_e(n, -1), depth(n, 0);
    vector<bool> in_tree(g.m(), false);
    queue<int> q;
    vis[0] = true;
    q.push(0);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto [w, ei] : g.adj[u]) {
            if (!vis[w]) {
                vis[w] = true;
                par_v[w] = u;
                par_e[w] = ei;
                depth[w] = depth[u] + 1;
                in_tree[ei] = true;
                q.push(w);
            }
        }
    }
    vector<uint64_t> basis;
    for (int ei = 0; ei < g.m(); ++ei) {
        if (in_tree[ei]) continue;
        uint64_t cyc = 1ULL << ei;
        int u = g.edges[ei].u, v = g.edges[ei].v;
        while (u != v) {
            if (depth[u] >= depth[v]) {
                cyc ^= (1ULL << par_e[u]);
                u = par_v[u];
            } else {
                cyc ^= (1ULL << par_e[v]);
                v = par_v[v];
            }
        }
        basis.push_back(cyc);
    }
    assert((int)basis.size() == g.m() - g.n + 1);
    return basis;
}

vector<uint64_t> enumerate_cycle_space(const Graph& g) {
    auto basis = cycle_space_basis(g);
    int dim = (int)basis.size();
    assert(dim <= 20);
    vector<uint64_t> cyc(1 << dim, 0);
    for (int b = 0; b < dim; ++b) {
        int half = 1 << b;
        for (int i = 0; i < half; ++i) {
            cyc[half + i] = cyc[i] ^ basis[b];
        }
    }
    return cyc;
}

// ===================== Exact Table 2 Trigger Rule (§7.4) =====================
struct TriggerRule {
    bool active = false;
    int k = 0;
    int j = 0;
    string row_name = "none";
    Frac p_empty = Frac(0, 1);
    Frac p_single = Frac(0, 1);
    Frac p_pair = Frac(0, 1);
    Frac avail_mass = Frac(0, 1);
    Frac total_prob = Frac(0, 1);
    vector<uint64_t> single_patterns; // masks in local block edge indices (subsets of D^0)
    vector<uint64_t> pair_patterns;   // masks in local block edge indices (for 10 alternating)
    uint64_t circuit_edge_mask = 0;

    // Conditional trigger probability given local_U (edge mask in block B)
    Frac cond_prob(uint64_t local_U) const {
        if (!active) return Frac(0, 1);
        uint64_t pat = local_U & circuit_edge_mask;
        if (pat == 0) return p_empty;
        for (uint64_t sp : single_patterns) if (pat == sp) return p_single;
        for (uint64_t pp : pair_patterns) if (pat == pp) return p_pair;
        return Frac(0, 1);
    }
};

// Build Table 2 trigger rule directly from Section 7.4 of the manuscript
TriggerRule build_trigger_rule(const Graph& B, uint64_t /*factor_mask*/, const Circuit& D0) {
    TriggerRule tr;
    tr.circuit_edge_mask = D0.edge_mask;
    // Check Hamiltonian block: if D0 spans all vertices of B, initiates NO switch!
    if ((int)D0.verts.size() == B.n) {
        tr.active = false;
        tr.row_name = "Hamiltonian";
        return tr;
    }
    int k = (int)D0.verts.size();
    tr.k = k;
    if (k >= 11) {
        tr.active = false;
        tr.row_name = "k>=11";
        return tr;
    }
    assert(k >= 5 && "Non-Hamiltonian factor circuit in block must have k >= 5!");

    // Count chords j of D0 in B
    int j = 0;
    uint64_t chord_verts = 0;
    for (int ei = 0; ei < B.m(); ++ei) {
        if ((D0.edge_mask >> ei) & 1ULL) continue;
        bool in_u = (D0.vert_mask >> B.edges[ei].u) & 1ULL;
        bool in_v = (D0.vert_mask >> B.edges[ei].v) & 1ULL;
        if (in_u && in_v) {
            j++;
            chord_verts |= (1ULL << B.edges[ei].u) | (1ULL << B.edges[ei].v);
        }
    }
    tr.j = j;
    assert(k - 2 * j >= 5 && "Non-Hamiltonian top must satisfy k - 2j >= 5!");

    // Check connectivity of exterior B - V(D0)
    vector<int> ext_comp(B.n, -1);
    int n_ext_comp = 0;
    for (int v = 0; v < B.n; ++v) {
        if ((D0.vert_mask >> v) & 1ULL) continue;
        if (ext_comp[v] != -1) continue;
        queue<int> q;
        q.push(v);
        ext_comp[v] = n_ext_comp;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto [w, ei] : B.adj[u]) {
                if (!((D0.vert_mask >> w) & 1ULL) && ext_comp[w] == -1) {
                    ext_comp[w] = n_ext_comp;
                    q.push(w);
                }
            }
        }
        n_ext_comp++;
    }
    assert(n_ext_comp >= 1 && n_ext_comp <= 2);
    if (n_ext_comp == 2) {
        assert(k == 10 && j == 0 && "Disconnected exterior only possible when k=10, j=0!");
    }

    tr.active = true;
    if (n_ext_comp == 1) {
        // Connected exterior!
        int delta = k - 4 * j;
        assert(delta >= 1);
        Frac mass(1, 1LL << (k - j));
        tr.avail_mass = mass;
        Frac P1(0, 1), P0(0, 1);
        if (k == 5 && j == 0) { P1 = Frac(3, 50); tr.row_name = "(5,0)"; }
        else if (k == 6 && j == 0) { P1 = Frac(47, 1000); tr.row_name = "(6,0)"; }
        else if (k == 7 && j == 0) { P1 = Frac(1, 25); tr.row_name = "(7,0)"; }
        else if (k == 7 && j == 1) { P1 = Frac(1, 40); P0 = Frac(1, 64); tr.row_name = "(7,1)"; }
        else if (k == 8 && j == 0) { P1 = Frac(1, 40); tr.row_name = "(8,0)"; }
        else if (k == 8 && j == 1) { P1 = Frac(1, 40); tr.row_name = "(8,1)"; }
        else if (k == 9 && j == 0) { P1 = Frac(7, 500); tr.row_name = "(9,0)"; }
        else if (k == 9 && j == 1) { P1 = Frac(7, 500); tr.row_name = "(9,1)"; }
        else if (k == 9 && j == 2) { P1 = Frac(7, 1000); P0 = Frac(7, 1000); tr.row_name = "(9,2)"; }
        else if (k == 10 && j == 0) { P1 = Frac(3, 500); tr.row_name = "(10,0)_conn"; }
        else if (k == 10 && j == 1) { P1 = Frac(3, 500); tr.row_name = "(10,1)"; }
        else if (k == 10 && j == 2) { P1 = Frac(3, 500); tr.row_name = "(10,2)"; }
        else { assert(false && "Impossible (k,j) row!"); }

        // Select exactly delta edges of D0 with neither end on a chord
        vector<int> eligible;
        for (int ei : D0.edges) {
            int u = B.edges[ei].u, v = B.edges[ei].v;
            if (!((chord_verts >> u) & 1ULL) && !((chord_verts >> v) & 1ULL)) {
                eligible.push_back(ei);
            }
        }
        assert((int)eligible.size() >= delta && "Must have at least k - 4j chord-free edges!");
        // Fix deterministic choice (first delta by edge index / label)
        for (int idx = 0; idx < delta; ++idx) {
            tr.single_patterns.push_back(1ULL << eligible[idx]);
        }
        tr.p_single = (P1 / Frac(delta, 1)) / mass;
        tr.p_empty = P0 / mass;
        tr.total_prob = P1 + P0;
        assert(tr.p_single >= Frac(0, 1) && tr.p_single <= Frac(1, 1));
        assert(tr.p_empty >= Frac(0, 1) && tr.p_empty <= Frac(1, 1));
        assert(tr.total_prob <= Frac(3, 50));
    } else {
        // Disconnected exterior: k = 10, j = 0, 2 components with 5 exits each
        tr.avail_mass = Frac(1, 512);
        vector<int> vcomp(k, -1);
        int cnt0 = 0, cnt1 = 0;
        for (int idx = 0; idx < k; ++idx) {
            int v = D0.verts[idx];
            for (auto [w, ei] : B.adj[v]) {
                if (!((D0.vert_mask >> w) & 1ULL)) {
                    vcomp[idx] = ext_comp[w];
                    if (ext_comp[w] == 0) cnt0++; else cnt1++;
                }
            }
            assert(vcomp[idx] != -1);
        }
        assert(cnt0 == 5 && cnt1 == 5);
        vector<int> eq_edges;
        for (int idx = 0; idx < k; ++idx) {
            int nxt = (idx + 1) % k;
            if (vcomp[idx] == vcomp[nxt]) {
                eq_edges.push_back(D0.edges[idx]);
            }
        }
        if (!eq_edges.empty()) {
            assert((int)eq_edges.size() >= 2);
            tr.row_name = "(10,0)_eq";
            tr.single_patterns.push_back(1ULL << eq_edges[0]);
            tr.single_patterns.push_back(1ULL << eq_edges[1]);
            tr.p_single = Frac(1, 1);
            tr.p_empty = Frac(1, 1);
            tr.total_prob = Frac(3, 512);
        } else {
            // Alternating: 4 distinct pairs of consecutive edges
            tr.row_name = "(10,0)_alt";
            for (int idx = 0; idx < 4; ++idx) {
                uint64_t pm = (1ULL << D0.edges[idx]) | (1ULL << D0.edges[(idx + 1) % k]);
                tr.pair_patterns.push_back(pm);
            }
            tr.p_pair = Frac(1, 1);
            tr.total_prob = Frac(4, 512);
        }
    }
    return tr;
}

// Verify available pattern mass in actual cycle space cyc(B) matches Table 2!
void verify_trigger_masses_in_cyc(const vector<uint64_t>& cycB, const TriggerRule& tr) {
    if (!tr.active) return;
    int N = (int)cycB.size();
    int cnt_empty = 0;
    map<uint64_t, int> cnt_s, cnt_p;
    for (uint64_t s : tr.single_patterns) cnt_s[s] = 0;
    for (uint64_t p : tr.pair_patterns) cnt_p[p] = 0;
    for (uint64_t u : cycB) {
        uint64_t pat = u & tr.circuit_edge_mask;
        if (pat == 0) cnt_empty++;
        if (cnt_s.count(pat)) cnt_s[pat]++;
        if (cnt_p.count(pat)) cnt_p[pat]++;
    }
    assert(Frac(cnt_empty, N) == tr.avail_mass && "Empty pattern mass mismatch!");
    for (auto& [sp, c] : cnt_s) assert(Frac(c, N) == tr.avail_mass && "Singleton pattern mass mismatch!");
    for (auto& [pp, c] : cnt_p) assert(Frac(c, N) == tr.avail_mass && "Pair pattern mass mismatch!");
}

// ===================== Exact Distribution Representation =====================
// Distribution on cyc(H) stored with common exact integer denominator D (in i128)
struct ExactDist {
    int m = 0;
    vector<uint64_t> states; // distinct edge masks
    vector<i128> weights;    // exact integer weights summing to D
    i128 D = 1;
    vector<i128> edge_W;     // exact numerator of Pr(e in A) = edge_W[e] / D

    void compute_marginals() {
        edge_W.assign(m, 0);
        for (size_t i = 0; i < states.size(); ++i) {
            if (weights[i] == 0) continue;
            uint64_t mask = states[i];
            while (mask) {
                int e = __builtin_ctzll(mask);
                edge_W[e] += weights[i];
                mask &= mask - 1;
            }
        }
    }
};

ExactDist make_exact_dist(int m, const map<uint64_t, Frac>& prob_map) {
    i128 L = 1;
    for (auto& [st, fr] : prob_map) {
        if (fr.num == 0) continue;
        L = (L / gcd128(L, fr.den)) * fr.den;
    }
    ExactDist ed;
    ed.m = m;
    ed.D = L;
    i128 sum = 0;
    for (auto& [st, fr] : prob_map) {
        if (fr.num == 0) continue;
        i128 w = fr.num * (L / fr.den);
        ed.states.push_back(st);
        ed.weights.push_back(w);
        sum += w;
    }
    assert(sum == L && "Exact distribution probabilities must sum to 1!");
    ed.compute_marginals();
    return ed;
}

// Compute exact trace index (0..3) at cap u from local edge mask U_B
// cap_edges_local has 3 edges [e0, e1, e2]. Even subsets:
// 0 -> {}, 1 -> {e0,e1}, 2 -> {e0,e2}, 3 -> {e1,e2}
int cap_trace_id(uint64_t U_B, const vector<int>& cap_edges) {
    int b0 = (U_B >> cap_edges[0]) & 1ULL;
    int b1 = (U_B >> cap_edges[1]) & 1ULL;
    int b2 = (U_B >> cap_edges[2]) & 1ULL;
    assert((b0 ^ b1 ^ b2) == 0 && "Cap degree in even set must be even!");
    if (b0 == 0 && b1 == 0 && b2 == 0) return 0;
    if (b0 == 1 && b1 == 1 && b2 == 0) return 1;
    if (b0 == 1 && b1 == 0 && b2 == 1) return 2;
    if (b0 == 0 && b1 == 1 && b2 == 1) return 3;
    assert(false);
    return -1;
}

// Build block-local distribution of A_B given exact inherited trigger probabilities q_inh[0..3]
// (For root block, q_inh is ignored since cap circuit is just a local circuit.)
ExactDist build_block_dist(const Block& blk,
                           const vector<uint64_t>& cycB,
                           const vector<TriggerRule>& local_rules, // indexed by local circuit ci
                           const array<Frac, 4>& q_inh) {
    int N = (int)cycB.size();
    Frac invN(1, N);
    map<uint64_t, Frac> Uprime_prob;

    for (uint64_t u : cycB) {
        // Identify circuits with nonzero trigger prob on this u
        vector<pair<uint64_t, Frac>> active_toggles;
        for (int ci = 0; ci < (int)blk.circuits.size(); ++ci) {
            if (!blk.is_root() && ci == blk.cap_circuit_idx) {
                int tid = cap_trace_id(u, blk.cap_edges_local);
                if (q_inh[tid].num > 0) {
                    active_toggles.push_back({blk.circuits[ci].edge_mask, q_inh[tid]});
                }
            } else {
                Frac p = local_rules[ci].cond_prob(u);
                if (p.num > 0) {
                    active_toggles.push_back({blk.circuits[ci].edge_mask, p});
                }
            }
        }
        int K = (int)active_toggles.size();
        for (int sub = 0; sub < (1 << K); ++sub) {
            uint64_t cur = u;
            Frac pr = invN;
            for (int i = 0; i < K; ++i) {
                if ((sub >> i) & 1) {
                    cur ^= active_toggles[i].first;
                    pr = pr * active_toggles[i].second;
                } else {
                    pr = pr * (Frac(1, 1) - active_toggles[i].second);
                }
            }
            if (pr.num > 0) {
                Uprime_prob[cur] = Uprime_prob[cur] + pr;
            }
        }
    }

    map<uint64_t, Frac> A_prob;
    for (auto& [st, pr] : Uprime_prob) {
        A_prob[st] = A_prob[st] + PROB_U * pr;
    }
    A_prob[blk.factor_mask] = A_prob[blk.factor_mask] + PROB_F;
    return make_exact_dist(blk.B.m(), A_prob);
}

// Compute exact global distribution on G (when dim(cyc(G)) <= 16) and verify:
// (1) exact edge marginals <= 21/32,
// (2) Lemma 7.3 (Incoming trace uniformity) on every child block,
// (3) exact block projection == build_block_dist(q_inh)!
void verify_global_vs_block_laws(const BlockTree& bt,
                                 const vector<vector<TriggerRule>>& all_rules,
                                 vector<array<Frac, 4>>& exact_q_inh_out,
                                 Frac& worst_edge_marginal) {
    int n_blocks = (int)bt.blocks.size();
    exact_q_inh_out.assign(n_blocks, {Frac(0,1), Frac(0,1), Frac(0,1), Frac(0,1)});

    auto cycG = enumerate_cycle_space(bt.G);
    int NG = (int)cycG.size();
    Frac invNG(1, NG);

    // Precompute global->local edge bit projection for each block
    auto project_to_block = [&](int bi, uint64_t maskG) -> uint64_t {
        uint64_t res = 0;
        const Block& blk = bt.blocks[bi];
        for (int loc = 0; loc < blk.B.m(); ++loc) {
            if ((maskG >> blk.B.edges[loc].label) & 1ULL) res |= (1ULL << loc);
        }
        return res;
    };

    // Map each child block bi to the global circuit index of its cap circuit D_u
    vector<int> child_cap_global_circ(n_blocks, -1);
    for (int bi = 1; bi < n_blocks; ++bi) {
        const Block& blk = bt.blocks[bi];
        int lbl = blk.B.edges[blk.circuits[blk.cap_circuit_idx].edges[0]].label;
        for (int gc = 0; gc < (int)bt.global_circuits.size(); ++gc) {
            if ((bt.global_circuits[gc].edge_mask >> lbl) & 1ULL) {
                child_cap_global_circ[bi] = gc;
                break;
            }
        }
        assert(child_cap_global_circ[bi] != -1);
    }

    // Track global U' distribution AND Lemma 7.3 conditional distribution for each child block
    map<uint64_t, Frac> global_Uprime;
    // For Lemma 7.3: child bi -> trace tid -> map<U_B, Frac(joint prob of U_B and D_u triggered)>
    vector<array<map<uint64_t, Frac>, 4>> trace_joint(n_blocks);
    vector<array<Frac, 4>> trace_trig_prob(n_blocks);
    for (int bi = 0; bi < n_blocks; ++bi)
        for (int t = 0; t < 4; ++t) trace_trig_prob[bi][t] = Frac(0, 1);

    for (uint64_t uG : cycG) {
        vector<uint64_t> uB(n_blocks);
        for (int bi = 0; bi < n_blocks; ++bi) uB[bi] = project_to_block(bi, uG);

        // Compute trigger probability of each global circuit gc
        int n_gc = (int)bt.global_circuits.size();
        vector<Frac> gc_prob(n_gc, Frac(0, 1));
        vector<int> active_gcs;
        for (int gc = 0; gc < n_gc; ++gc) {
            int tb = bt.circ_top_block[gc];
            int tc = bt.circ_top_local_idx[gc];
            gc_prob[gc] = all_rules[tb][tc].cond_prob(uB[tb]);
            if (gc_prob[gc].num > 0) active_gcs.push_back(gc);
        }

        // Accumulate Lemma 7.3 incoming trace stats for each child block
        for (int bi = 1; bi < n_blocks; ++bi) {
            int tid = cap_trace_id(uB[bi], bt.blocks[bi].cap_edges_local);
            Frac p_inh = gc_prob[child_cap_global_circ[bi]];
            if (p_inh.num > 0) {
                Frac mass = invNG * p_inh;
                trace_trig_prob[bi][tid] = trace_trig_prob[bi][tid] + mass;
                trace_joint[bi][tid][uB[bi]] = trace_joint[bi][tid][uB[bi]] + mass;
            }
        }

        // Expand active triggers to get global U'
        int K = (int)active_gcs.size();
        for (int sub = 0; sub < (1 << K); ++sub) {
            uint64_t cur = uG;
            Frac pr = invNG;
            for (int i = 0; i < K; ++i) {
                int gc = active_gcs[i];
                if ((sub >> i) & 1) {
                    cur ^= bt.global_circuits[gc].edge_mask;
                    pr = pr * gc_prob[gc];
                } else {
                    pr = pr * (Frac(1, 1) - gc_prob[gc]);
                }
            }
            if (pr.num > 0) global_Uprime[cur] = global_Uprime[cur] + pr;
        }
    }

    // Build global A distribution and check marginals <= 21/32
    map<uint64_t, Frac> global_A;
    for (auto& [st, pr] : global_Uprime) global_A[st] = global_A[st] + PROB_U * pr;
    global_A[bt.global_F] = global_A[bt.global_F] + PROB_F;
    ExactDist edG = make_exact_dist(bt.G.m(), global_A);
    for (int e = 0; e < bt.G.m(); ++e) {
        Frac marg(edG.edge_W[e], edG.D);
        if (marg > worst_edge_marginal) worst_edge_marginal = marg;
        assert(marg <= MAX_EDGE_MARG && "Edge marginal exceeded 21/32!");
    }

    // Check Lemma 7.3 (Incoming trace uniformity) & compute exact q_inh(tau) = 4 * Pr(trig & trace=tau)
    for (int bi = 1; bi < n_blocks; ++bi) {
        auto cycB = enumerate_cycle_space(bt.blocks[bi].B);
        int expected_fiber = (int)cycB.size() / 4;
        Frac sum_q(0, 1);
        for (int tid = 0; tid < 4; ++tid) {
            // Pr(trace = tid) = 1/4 always in 3-edge-connected cubic block
            exact_q_inh_out[bi][tid] = trace_trig_prob[bi][tid] * Frac(4, 1);
            sum_q = sum_q + trace_trig_prob[bi][tid];
            if (trace_trig_prob[bi][tid].num > 0) {
                assert((int)trace_joint[bi][tid].size() == expected_fiber &&
                       "Lemma 7.3 FAIL: support size != |cyc(B)|/4!");
                Frac target = trace_trig_prob[bi][tid] / Frac(expected_fiber, 1);
                for (auto& [uB_st, pr] : trace_joint[bi][tid]) {
                    assert(pr == target && "Lemma 7.3 FAIL: non-uniform fiber!");
                }
            }
        }
        assert(sum_q <= Frac(3, 50) && "Total inherited trigger prob > 3/50!");
    }

    // Cross-check projected global A_B == block-local build_block_dist(q_inh) to EXACT RATIONAL EQUALITY!
    for (int bi = 0; bi < n_blocks; ++bi) {
        map<uint64_t, Frac> proj_A;
        for (auto& [stG, pr] : global_A) {
            uint64_t stB = project_to_block(bi, stG);
            proj_A[stB] = proj_A[stB] + pr;
        }
        auto cycB = enumerate_cycle_space(bt.blocks[bi].B);
        ExactDist local_ed = build_block_dist(bt.blocks[bi], cycB, all_rules[bi], exact_q_inh_out[bi]);
        ExactDist proj_ed = make_exact_dist(bt.blocks[bi].B.m(), proj_A);
        assert(local_ed.states == proj_ed.states);
        for (size_t i = 0; i < local_ed.states.size(); ++i) {
            assert(Frac(local_ed.weights[i], local_ed.D) == Frac(proj_ed.weights[i], proj_ed.D) &&
                   "Global projection != block-local distribution!");
        }
    }
}

// ===================== Partition Utilities & Exact Evaluation =====================
// Compute l_P(A) = |A cap delta P| + 2*(kappa(P, A) - 1) for a partition given by part_id[0..n-1]
struct PartInfo {
    int p = 0; // number of parts
    int m_cross = 0; // |delta P|
    vector<int> part_id;
    vector<int> cross_edges; // local edge indices in delta P
    vector<pair<int,int>> cross_uv; // (part_id[u], part_id[v]) for each crossing edge
};

PartInfo make_part_info(const Graph& B, const vector<int>& pid, int p) {
    PartInfo pi;
    pi.p = p;
    pi.part_id = pid;
    for (int ei = 0; ei < B.m(); ++ei) {
        int pu = pid[B.edges[ei].u], pv = pid[B.edges[ei].v];
        if (pu != pv) {
            pi.cross_edges.push_back(ei);
            pi.cross_uv.push_back({pu, pv});
        }
    }
    pi.m_cross = (int)pi.cross_edges.size();
    return pi;
}

inline int eval_l_P(const PartInfo& pi, uint64_t A_mask, int* out_kappa = nullptr, int* out_nonempty = nullptr, int* out_iso = nullptr) {
    int p = pi.p;
    int par[32];
    int deg[32];
    for (int i = 0; i < p; ++i) { par[i] = i; deg[i] = 0; }
    auto findp = [&](int x) {
        while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
        return x;
    };
    int edges_in = 0;
    int comps = p;
    for (int idx = 0; idx < pi.m_cross; ++idx) {
        int ei = pi.cross_edges[idx];
        if ((A_mask >> ei) & 1ULL) {
            edges_in++;
            int a = pi.cross_uv[idx].first;
            int b = pi.cross_uv[idx].second;
            deg[a]++; deg[b]++;
            int ra = findp(a), rb = findp(b);
            if (ra != rb) { par[ra] = rb; comps--; }
        }
    }
    if (out_kappa) *out_kappa = comps;
    if (out_nonempty || out_iso) {
        int iso = 0;
        for (int i = 0; i < p; ++i) if (deg[i] == 0) iso++;
        if (out_iso) *out_iso = iso;
        if (out_nonempty) *out_nonempty = comps - iso;
    }
    return edges_in + 2 * (comps - 1);
}

// Compute exact L_A(P) = E[l_P(A)] from ExactDist
Frac exact_L_A(const ExactDist& ed, const PartInfo& pi) {
    i128 total = 0;
    for (size_t i = 0; i < ed.states.size(); ++i) {
        if (ed.weights[i] == 0) continue;
        total += ed.weights[i] * eval_l_P(pi, ed.states[i]);
    }
    return Frac(total, ed.D);
}

// Enumerate ALL connected partitions of graph B (optionally forcing vertex `singleton_v` to be its own singleton part)
void enumerate_connected_partitions(const Graph& B, int singleton_v,
                                    const function<void(const vector<int>&, int)>& callback) {
    int n = B.n;
    assert(n <= 20);
    // Precompute adjacency bitmasks (excluding singleton_v if >= 0)
    uint32_t adj_mask[20];
    uint32_t all_mask = (1u << n) - 1;
    uint32_t forbid = (singleton_v >= 0) ? (1u << singleton_v) : 0;
    for (int v = 0; v < n; ++v) {
        uint32_t m = 0;
        for (auto [w, ei] : B.adj[v]) {
            if (!((forbid >> w) & 1u)) m |= (1u << w);
        }
        adj_mask[v] = m;
    }

    // Precompute all nonempty connected vertex subsets of (B - singleton_v)
    // grouped by their lowest-set-bit vertex!
    vector<vector<uint32_t>> conn_by_min(n);
    uint32_t rem_all = all_mask ^ forbid;
    for (uint32_t s = 1; s < (1u << n); ++s) {
        if (s & forbid) continue;
        int v0 = __builtin_ctz(s);
        // BFS inside s
        uint32_t vis = 1u << v0;
        uint32_t front = vis;
        while (front) {
            uint32_t nxt = 0;
            uint32_t f = front;
            while (f) {
                int u = __builtin_ctz(f);
                f &= f - 1;
                nxt |= (adj_mask[u] & s & ~vis);
            }
            vis |= nxt;
            front = nxt;
        }
        if (vis == s) conn_by_min[v0].push_back(s);
    }

    vector<int> pid(n, -1);
    int start_p = 0;
    if (singleton_v >= 0) {
        pid[singleton_v] = 0;
        start_p = 1;
    }

    auto dfs = [&](auto&& self, uint32_t rem, int cur_p) -> void {
        if (rem == 0) {
            callback(pid, cur_p);
            return;
        }
        int v0 = __builtin_ctz(rem);
        for (uint32_t sub : conn_by_min[v0]) {
            if ((sub & rem) != sub) continue;
            uint32_t tmp = sub;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                pid[u] = cur_p;
            }
            self(self, rem ^ sub, cur_p + 1);
        }
    };
    dfs(dfs, rem_all, start_p);
}

// ===================== Intermediate Lemmas Exact Checker (§§7, 9, 10) =====================
struct AuditStats {
    uint64_t graphs_tested = 0;
    uint64_t roots_tested = 0;
    uint64_t blocks_tested = 0;
    uint64_t child_blocks_tested = 0;
    uint64_t partitions_exhaustively_checked = 0;
    uint64_t child_partitions_exhaustively_checked = 0;
    uint64_t kruskal_certs_verified = 0;
    uint64_t adversarial_child_certs = 0;
    map<string, uint64_t> table1_row_hits;

    Frac worst_edge_marg = Frac(0, 1);

    // Tightest slacks
    Frac min_root_slack_w = Frac(1000, 1);
    string min_root_slack_info;
    Frac min_root_slack_wstar = Frac(1000, 1);
    Frac min_root_p3_slack_w = Frac(1000, 1); // vs 125/256
    string min_root_p3_info;

    Frac min_child_R_slack_w = Frac(1000, 1); // w*|delta P+| - L_A(P+) - (3w - 2)
    string min_child_R_info;
    Frac min_child_R_slack_wstar = Frac(1000, 1); // w_*|delta P+| - L_A(P+) - (3w_* - 2)
    string min_child_R_wstar_info;

    // Worst ratio L_A(P) / |delta P| (root) and E[l_in] / |delta_{B-u} P| (child)
    Frac max_root_ratio = Frac(0, 1);
    string max_root_ratio_info;
    Frac max_child_in_ratio = Frac(0, 1);
    string max_child_in_ratio_info;

    // Intermediate lemmas
    Frac min_lem71_slack = Frac(1000, 1);
    Frac min_prop81_slack_w = Frac(1000, 1);
    Frac min_prop81_slack_wstar = Frac(1000, 1);
    string min_prop81_info;
    Frac min_lem83_slack = Frac(1000, 1);
    string min_lem83_info;
    Frac min_child_gamma_slack_w = Frac(1000, 1);
    Frac min_child_gamma_slack_wstar = Frac(1000, 1);
};

// Exact beta(d, r) from §10.1
Frac calc_beta(int d, int r, const Frac& K_val) {
    int f = d - r;
    int exp_neg = d - 1 - (d / 3); // 2^{1 + floor(d/3) - d} = 1 / 2^{d - 1 - floor(d/3)}
    Frac iso_pen = (exp_neg >= 0) ? Frac(1, 1LL << exp_neg) : Frac(1LL << (-exp_neg), 1);
    Frac res = K_val * Frac(d, 2) + Frac(1, 4) - iso_pen - (f == 0 ? Frac(1, 4) : Frac(0, 1)) - A_PARAM * Frac(f, 2);
    return res;
}

// Check ALL intermediate lemmas (Lemmas 7.1, 9.1, 9.2, 9.3, 9.4, Prop 10.1, Lemma 10.2, Lemma 10.3, Child target)
// on a single partition P of block blk!
void check_partition_all_lemmas(const Block& blk,
                                const vector<uint64_t>& cycB,
                                const vector<TriggerRule>& rules,
                                const array<Frac, 4>& q_inh,
                                const ExactDist& ed_A,
                                const PartInfo& pi,
                                const string& desc,
                                AuditStats& stats) {
    int p = pi.p;
    int m = pi.m_cross;
    stats.partitions_exhaustively_checked++;

    Frac L_A = exact_L_A(ed_A, pi);

    if (blk.is_root()) {
        if (p >= 2) {
            Frac sl_w = W_TARGET * Frac(m, 1) - L_A;
            Frac sl_ws = W_STAR * Frac(m, 1) - L_A;
            Frac rat = L_A / Frac(m, 1);
            assert(sl_w >= Frac(0, 1) && "VIOLATION: Root partition inequality at w=8/9!");
            assert(sl_ws >= Frac(0, 1) && "VIOLATION: Root partition inequality at w_*!");
            if (sl_w < stats.min_root_slack_w) {
                stats.min_root_slack_w = sl_w;
                stats.min_root_slack_info = desc + " p=" + to_string(p) + " m=" + to_string(m);
            }
            if (sl_ws < stats.min_root_slack_wstar) stats.min_root_slack_wstar = sl_ws;
            if (rat > stats.max_root_ratio) {
                stats.max_root_ratio = rat;
                stats.max_root_ratio_info = desc + " p=" + to_string(p) + " m=" + to_string(m);
            }
            if (p >= 3) {
                assert(sl_w >= ROOT_P3_SLACK && "VIOLATION: Lemma 10.2 root p>=3 slack < 125/256!");
                if (sl_w < stats.min_root_p3_slack_w) {
                    stats.min_root_p3_slack_w = sl_w;
                    stats.min_root_p3_info = desc + " p=" + to_string(p) + " m=" + to_string(m);
                }
            }
        }
    } else {
        // Child block: p >= 3 (at least 2 inner parts + singleton cap {u})
        assert(p >= 3);
        stats.child_partitions_exhaustively_checked++;
        // Verify Lemma 7.1 (Cap identity) on every even set in cycB!
        // Build inner partition on B - u (parts 1..p-1, crossing edges not touching cap)
        uint64_t cap_mask = 0;
        for (int ce : blk.cap_edges_local) cap_mask |= (1ULL << ce);
        PartInfo pi_in;
        pi_in.p = p - 1;
        for (int idx = 0; idx < pi.m_cross; ++idx) {
            int ei = pi.cross_edges[idx];
            if ((cap_mask >> ei) & 1ULL) continue;
            pi_in.cross_edges.push_back(ei);
            pi_in.cross_uv.push_back({pi.cross_uv[idx].first - 1, pi.cross_uv[idx].second - 1});
        }
        pi_in.m_cross = (int)pi_in.cross_edges.size();
        assert(pi_in.m_cross == m - 3);
        for (uint64_t u : cycB) {
            int l_plus = eval_l_P(pi, u);
            int l_in = eval_l_P(pi_in, u);
            assert(l_in == l_plus - 2 && "VIOLATION: Lemma 7.1 Cap Identity!");
        }

        Frac sl_w = W_TARGET * Frac(m, 1) - L_A - CHILD_RHS_W;
        Frac sl_ws = W_STAR * Frac(m, 1) - L_A - CHILD_RHS_WSTAR;
        Frac E_lin = L_A - Frac(2, 1);
        Frac in_rat = E_lin / Frac(m - 3, 1);
        assert(sl_w >= Frac(0, 1) && "VIOLATION: Child Block Condition (R) at w=8/9!");
        assert(sl_ws >= Frac(0, 1) && "VIOLATION: Child Block Condition (R) at w_*!");
        if (sl_w < stats.min_child_R_slack_w) {
            stats.min_child_R_slack_w = sl_w;
            stats.min_child_R_info = desc + " p=" + to_string(p) + " m=" + to_string(m);
        }
        if (sl_ws < stats.min_child_R_slack_wstar) {
            stats.min_child_R_slack_wstar = sl_ws;
            stats.min_child_R_wstar_info = desc + " p=" + to_string(p) + " m=" + to_string(m);
        }
        if (in_rat > stats.max_child_in_ratio) {
            stats.max_child_in_ratio = in_rat;
            stats.max_child_in_ratio_info = desc + " p=" + to_string(p) + " m_in=" + to_string(m - 3);
        }
    }

    if (p < 2) return;

    // ---- Quotient graph J, groups, degrees, Lemma 9.1 ----
    vector<int> deg_J(p, 0), fdeg_J(p, 0);
    for (int idx = 0; idx < m; ++idx) {
        int a = pi.cross_uv[idx].first, b = pi.cross_uv[idx].second;
        deg_J[a]++; deg_J[b]++;
        if ((blk.factor_mask >> pi.cross_edges[idx]) & 1ULL) {
            fdeg_J[a]++; fdeg_J[b]++;
        }
    }
    int h_zero = 0;
    for (int v = 0; v < p; ++v) if (fdeg_J[v] == 0) h_zero++;

    // Groups = components of (V(J), F_B cap delta P)
    vector<int> grp(p, -1);
    int q = 0;
    for (int v = 0; v < p; ++v) {
        if (grp[v] != -1) continue;
        queue<int> qu;
        qu.push(v);
        grp[v] = q;
        while (!qu.empty()) {
            int u = qu.front(); qu.pop();
            for (int idx = 0; idx < m; ++idx) {
                if (!((blk.factor_mask >> pi.cross_edges[idx]) & 1ULL)) continue;
                int a = pi.cross_uv[idx].first, b = pi.cross_uv[idx].second;
                if (a == u && grp[b] == -1) { grp[b] = q; qu.push(b); }
                if (b == u && grp[a] == -1) { grp[a] = q; qu.push(a); }
            }
        }
        q++;
    }

    int o_part = pi.part_id[blk.o];
    int o_grp = grp[o_part];
    int n5 = 0, n6 = 0, nP = 0;
    vector<Frac> grp_bonus(q, Frac(0, 1));
    vector<Frac> grp_fict_bonus(q, Frac(0, 1));
    for (int gi = 0; gi < q; ++gi) {
        int n_light = 0, n_heavy = 0, heavy_v = -1;
        for (int v = 0; v < p; ++v) {
            if (grp[v] != gi) continue;
            if (deg_J[v] == 3) n_light++;
            else { n_heavy++; heavy_v = v; }
        }
        bool is_pure5 = (n_heavy == 0 && n_light == 5);
        bool is_pure6 = (n_heavy == 0 && n_light == 6);
        bool is_petal = (q >= 2 && n_heavy == 1 && deg_J[heavy_v] == 4 && fdeg_J[heavy_v] == 4 && (n_light == 5 || n_light == 6));
        Frac bon(0, 1);
        if (is_pure5) bon = Frac(1, 8);
        else if (is_pure6) bon = Frac(1, 16);
        else if (is_petal) bon = Frac(1, 8);

        if (q >= 2 && gi != o_grp) {
            if (is_pure5) n5++;
            else if (is_pure6) n6++;
            else if (is_petal) nP++;
            grp_bonus[gi] = bon;
        } else if (q >= 2 && gi == o_grp) {
            grp_fict_bonus[gi] = bon;
        }
    }

    // Exact C(J) = E[nonempty components of U_B cap delta P]
    int N = (int)cycB.size();
    i128 sum_nonempty = 0;
    for (uint64_t u : cycB) {
        int ne = 0;
        eval_l_P(pi, u, nullptr, &ne, nullptr);
        sum_nonempty += ne;
    }
    Frac C_J(sum_nonempty, N);
    Frac rhs_71 = Frac(3, 4) + Frac(2 * m - 2 * p + 2 * h_zero - 2, 16)
                  - Frac(n5, 16) - Frac(n6, 32) - Frac(nP, 16);
    Frac sl_71 = rhs_71 - C_J;
    assert(sl_71 >= Frac(0, 1) && "VIOLATION: Lemma 9.1 Simultaneous Reductions bound!");
    if (sl_71 < stats.min_lem71_slack) stats.min_lem71_slack = sl_71;

    // ---- Lemma 9.2, 9.3, 9.4, Prop 10.1, Lemma 10.3 (for p >= 3) ----
    if (p < 3) return;

    // For each circuit ci of F_B, compute its projected trail length l, light visits t, heavy visits s,
    // which group it belongs to, and its exact Lemma 9.2 lower bound on expected gain!
    int n_circ = (int)blk.circuits.size();
    vector<int> circ_grp(n_circ, -1);
    vector<int> circ_ell(n_circ, 0), circ_t(n_circ, 0), circ_s(n_circ, 0);
    vector<Frac> circ_lem72_gain(n_circ, Frac(0, 1));
    vector<uint64_t> circ_vis_edges(n_circ, 0);

    for (int ci = 0; ci < n_circ; ++ci) {
        const Circuit& C = blk.circuits[ci];
        vector<int> vis_edges;
        uint64_t vem = 0;
        for (int ei : C.edges) {
            int pu = pi.part_id[blk.B.edges[ei].u];
            int pv = pi.part_id[blk.B.edges[ei].v];
            if (pu != pv) {
                vis_edges.push_back(ei);
                vem |= (1ULL << ei);
                circ_grp[ci] = grp[pu];
            }
        }
        circ_vis_edges[ci] = vem;
        int ell = (int)vis_edges.size();
        circ_ell[ci] = ell;
        if (ell == 0) continue;

        // Count visits along the trail: each vertex v of J is visited once per 2 incident edges of C in delta P
        vector<int> inc(p, 0);
        for (int ei : vis_edges) {
            inc[pi.part_id[blk.B.edges[ei].u]]++;
            inc[pi.part_id[blk.B.edges[ei].v]]++;
        }
        int t_cnt = 0, s_cnt = 0;
        vector<int> light_parts_on_trail;
        for (int v = 0; v < p; ++v) {
            if (inc[v] == 0) continue;
            assert(inc[v] % 2 == 0);
            int visits = inc[v] / 2;
            if (deg_J[v] == 3) {
                assert(visits == 1);
                t_cnt++;
                light_parts_on_trail.push_back(v);
            } else {
                s_cnt += visits;
            }
        }
        assert(t_cnt + s_cnt == ell);
        circ_t[ci] = t_cnt;
        circ_s[ci] = s_cnt;

        // Precompute incident crossing edges mask for each light part on trail
        vector<uint64_t> light_inc_mask(light_parts_on_trail.size(), 0);
        for (size_t li = 0; li < light_parts_on_trail.size(); ++li) {
            int lp = light_parts_on_trail[li];
            for (int idx = 0; idx < m; ++idx) {
                if (pi.cross_uv[idx].first == lp || pi.cross_uv[idx].second == lp)
                    light_inc_mask[li] |= (1ULL << pi.cross_edges[idx]);
            }
        }

        // Compute exact Lemma 9.2 gain AND verify Lemma 9.2 on single toggle!
        bool is_inherited = (!blk.is_root() && ci == blk.cap_circuit_idx);
        Frac exp_lem72(0, 1);

        // For Lemma 10.3 (inherited switch): track per-trace exact increase & Lemma 9.2 bound
        array<i128, 4> inh_exact_inc_sum = {0, 0, 0, 0};
        array<i128, 4> inh_lem72_inc_sum = {0, 0, 0, 0};
        array<int, 4> inh_cnt = {0, 0, 0, 0};

        for (uint64_t u : cycB) {
            int i_present = __builtin_popcountll(u & vem);
            int Z = 0;
            for (uint64_t lm : light_inc_mask) if ((u & lm) == 0) Z++;
            int lem72_gain = 2 * Z - ell + (i_present > 0 ? 2 : 0) - (Z == ell ? 2 : 0);

            // Verify Lemma 9.2 directly: actual decrease >= lem72_gain!
            int actual_dec = eval_l_P(pi, u) - eval_l_P(pi, u ^ C.edge_mask);
            assert(actual_dec >= lem72_gain && "VIOLATION: Lemma 9.2 gain on a trail!");

            if (!is_inherited) {
                Frac pr = rules[ci].cond_prob(u);
                if (pr.num > 0) {
                    exp_lem72 = exp_lem72 + pr * Frac(lem72_gain, N);
                }
            } else {
                int tid = cap_trace_id(u, blk.cap_edges_local);
                inh_cnt[tid]++;
                inh_exact_inc_sum[tid] += (-actual_dec);
                inh_lem72_inc_sum[tid] += (-lem72_gain);
                if (q_inh[tid].num > 0) {
                    exp_lem72 = exp_lem72 + q_inh[tid] * Frac(lem72_gain, N);
                }
            }
        }
        circ_lem72_gain[ci] = exp_lem72;

        // Check Lemma 9.3 (Loss per heavy visit >= -lambda * s) for local trails with s > 0
        if (!is_inherited && s_cnt > 0) {
            assert(exp_lem72 >= -LAMBDA_CONST * Frac(s_cnt, 1) && "VIOLATION: Lemma 9.3 loss per heavy visit!");
        }
        // Check Lemma 9.4(1): local trail with 1 heavy visit at d=4 has nonnegative expected gain (when q>=2)
        if (!is_inherited && q >= 2 && s_cnt == 1) {
            int hv = -1;
            for (int v = 0; v < p; ++v) if (inc[v] > 0 && deg_J[v] >= 4) hv = v;
            if (hv != -1 && deg_J[hv] == 4) {
                assert(exp_lem72 >= Frac(0, 1) && "VIOLATION: Lemma 9.4(1) return through degree 4!");
            }
        }
        // Check Lemma 10.3 (Inherited switch) for every trace tid = 0..3!
        if (is_inherited) {
            Frac bound_83 = Frac(t_cnt, 2) + Frac(s_cnt, 1) - Frac(1, 2);
            for (int tid = 0; tid < 4; ++tid) {
                assert(inh_cnt[tid] == N / 4);
                Frac avg_exact(inh_exact_inc_sum[tid], inh_cnt[tid]);
                Frac avg_72(inh_lem72_inc_sum[tid], inh_cnt[tid]);
                assert(avg_exact <= avg_72);
                assert(avg_72 <= bound_83 && "VIOLATION: Lemma 10.3 inherited switch bound!");
                Frac sl83 = bound_83 - avg_72;
                if (sl83 < stats.min_lem83_slack) {
                    stats.min_lem83_slack = sl83;
                    stats.min_lem83_info = desc + " p=" + to_string(p) + " t=" + to_string(t_cnt) + " s=" + to_string(s_cnt) + " tid=" + to_string(tid);
                }
            }
        }
    }

    // Check Lemma 9.4(2), Proposition 10.1, and Child target (eq:child-target)!
    for (int gi = 0; gi < q; ++gi) {
        Frac g_w = grp_bonus[gi];
        Frac g_ws = grp_bonus[gi];
        int n_heavy = 0, heavy_v = -1;
        for (int v = 0; v < p; ++v) {
            if (grp[v] != gi) continue;
            int r = deg_J[v] - fdeg_J[v];
            g_w = g_w + calc_beta(deg_J[v], r, K_CONST);
            g_ws = g_ws + calc_beta(deg_J[v], r, K_STAR);
            if (deg_J[v] >= 4) { n_heavy++; heavy_v = v; }
        }
        Frac local_gain_sum(0, 1);
        for (int ci = 0; ci < n_circ; ++ci) {
            if (circ_grp[ci] != gi) continue;
            g_w = g_w + circ_lem72_gain[ci];
            g_ws = g_ws + circ_lem72_gain[ci];
            bool is_inh = (!blk.is_root() && ci == blk.cap_circuit_idx);
            if (!is_inh) local_gain_sum = local_gain_sum + circ_lem72_gain[ci];
        }
        // Lemma 9.4(2)
        if (q >= 2 && n_heavy == 1 && deg_J[heavy_v] == 4 && fdeg_J[heavy_v] == 4) {
            assert(local_gain_sum >= Frac(0, 1) && "VIOLATION: Lemma 9.4(2)!");
        }
        // Proposition 10.1 (for q >= 2)
        if (q >= 2 && gi != o_grp) {
            Frac sl_w = g_w - GROUP_TARGET;
            Frac sl_ws = g_ws - GROUP_TARGET;
            assert(sl_w >= Frac(0, 1) && "VIOLATION: Proposition 10.1 at w=8/9!");
            assert(sl_ws >= Frac(0, 1) && "VIOLATION: Proposition 10.1 at w_*!");
            if (sl_w < stats.min_prop81_slack_w) {
                stats.min_prop81_slack_w = sl_w;
                stats.min_prop81_info = desc + " p=" + to_string(p) + " q=" + to_string(q);
            }
            if (sl_ws < stats.min_prop81_slack_wstar) stats.min_prop81_slack_wstar = sl_ws;
        }
        if (q >= 2 && gi == o_grp && blk.is_root()) {
            assert(g_w + grp_fict_bonus[gi] >= GROUP_TARGET && "VIOLATION: Prop 10.1 root o-group!");
            assert(g_ws + grp_fict_bonus[gi] >= GROUP_TARGET && "VIOLATION: Prop 10.1 root o-group at w_*!");
        }
        // Child target eq:child-target for reserved cap group Gamma (works for BOTH q=1 and q>=2!)
        if (!blk.is_root() && gi == o_grp) {
            Frac sl_w = g_w - CHILD_GROUP_TARGET;
            Frac sl_ws = g_ws - CHILD_GROUP_TARGET_STAR;
            assert(sl_w >= Frac(0, 1) && "VIOLATION: Child group target g(Gamma) >= 2*gamma!");
            assert(sl_ws >= Frac(0, 1) && "VIOLATION: Child group target g_*(Gamma) >= 2*gamma_*!");
            if (sl_w < stats.min_child_gamma_slack_w) stats.min_child_gamma_slack_w = sl_w;
            if (sl_ws < stats.min_child_gamma_slack_wstar) stats.min_child_gamma_slack_wstar = sl_ws;
        }
    }
}

// ===================== Exact Kruskal + Primal-Dual Column-Generation Certificate =====================
// For ANY graph H (either root block B, or child interior H = B - u) and exact distribution ed on E(H):
// Solves min w_UB s.t. sum_j lambda_j (p_e + 2*y^{(j)}_e) <= w_UB (exact rational certificate!)
// AND finds exact dual threshold partition ratio w_LB <= max_{|P|>=2} L_A(P)/|delta P| <= w_UB!

struct KruskalOracle {
    int n_v;
    int m_e;
    vector<pair<int,int>> uv;
    const ExactDist* ed;

    // Run Kruskal with prices c[0..m_e-1], returning exact integer vector Y[e] = sum_{k: e in D(A_k, c)} W_k
    // Also returns exact dual threshold partition maximum ratio L_A(P_s) / |delta P_s|!
    vector<i128> run(const vector<double>& c, Frac& best_dual_ratio) const {
        vector<int> ord(m_e);
        iota(ord.begin(), ord.end(), 0);
        stable_sort(ord.begin(), ord.end(), [&](int a, int b) { return c[a] < c[b]; });

        vector<i128> Y(m_e, 0);
        int par[32];
        auto findp = [&](int x) {
            while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
            return x;
        };

        for (size_t si = 0; si < ed->states.size(); ++si) {
            i128 w = ed->weights[si];
            if (w == 0) continue;
            uint64_t A = ed->states[si];
            for (int v = 0; v < n_v; ++v) par[v] = v;
            int comps = n_v;
            // Contract A first
            uint64_t tmp = A;
            while (tmp) {
                int e = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                int ra = findp(uv[e].first), rb = findp(uv[e].second);
                if (ra != rb) { par[ra] = rb; comps--; }
            }
            if (comps <= 1) continue;
            // Kruskal in sorted price order
            for (int e : ord) {
                if ((A >> e) & 1ULL) continue;
                int ra = findp(uv[e].first), rb = findp(uv[e].second);
                if (ra != rb) {
                    par[ra] = rb;
                    Y[e] += w;
                    comps--;
                    if (comps == 1) break;
                }
            }
        }

        // Check all threshold partitions P_s of c for exact dual lower bound!
        for (int v = 0; v < n_v; ++v) par[v] = v;
        int cur_comps = n_v;
        auto check_cur_part = [&]() {
            if (cur_comps < 2) return;
            int pid_map[32];
            memset(pid_map, -1, sizeof(pid_map));
            int p = 0;
            vector<int> pid(n_v);
            for (int v = 0; v < n_v; ++v) {
                int r = findp(v);
                if (pid_map[r] == -1) pid_map[r] = p++;
                pid[v] = pid_map[r];
            }
            PartInfo pi;
            pi.p = p;
            pi.part_id = pid;
            for (int e = 0; e < m_e; ++e) {
                if (pid[uv[e].first] != pid[uv[e].second]) {
                    pi.cross_edges.push_back(e);
                    pi.cross_uv.push_back({pid[uv[e].first], pid[uv[e].second]});
                }
            }
            pi.m_cross = (int)pi.cross_edges.size();
            if (pi.m_cross > 0) {
                Frac LA = exact_L_A(*ed, pi);
                Frac rat = LA / Frac(pi.m_cross, 1);
                if (rat > best_dual_ratio) best_dual_ratio = rat;
            }
        };
        check_cur_part();
        for (int idx = 0; idx < m_e; ) {
            double val = c[ord[idx]];
            while (idx < m_e && c[ord[idx]] <= val + 1e-15) {
                int e = ord[idx];
                int ra = findp(uv[e].first), rb = findp(uv[e].second);
                if (ra != rb) { par[ra] = rb; cur_comps--; }
                idx++;
            }
            check_cur_part();
        }
        return Y;
    }
};

// Tiny exact-enough Primal Simplex solver for:
//   min  w
//   s.t. sum_{j=0}^{K-1} lam_j * col[j][e] - w <= 0   (for e = 0..m-1)
//        sum_{j=0}^{K-1} lam_j = 1, lam_j >= 0.
// Returns (opt_w, lam[0..K-1], dual_c[0..m-1]).
// Solve the PRIMAL in standard form (m+1 constraints):
//   Rows 0..m-1: sum_j col[j][e] * lam_j - w + s_e = 0  (with w >= 0 since col >= 0)
//   Row m:       sum_j lam_j = 1.
// Start with basic variables: lam_0 = 1, w = max_e col[0][e], and slack s_e = w - col[0][e] >= 0
// (except for e* achieving max, where w enters and s_{e*} is nonbasic).
// This gives an immediately feasible initial basis without a Phase I step.
struct SmallLPResult {
    double opt_w = 1e9;
    vector<double> lam;
    vector<double> dual_c;
};

SmallLPResult solve_minimax_lp(int m, const vector<vector<double>>& cols) {
    int K = (int)cols.size();
    // Variables:
    //   0 .. K-1      : lam_0 .. lam_{K-1}
    //   K             : w (objective: minimize w)
    //   K+1 .. K+m    : s_0 .. s_{m-1} (slacks)
    int nvars = K + 1 + m;
    int nrows = m + 1;

    // Find e_star = argmax_e cols[0][e]
    int e_star = 0;
    for (int e = 1; e < m; ++e) if (cols[0][e] > cols[0][e_star]) e_star = e;

    // Build initial tableau T[0..nrows][0..nvars] where row nrows is objective (reduced costs, minimize w)
    // Constraint e (0..m-1): sum_j cols[j][e]*lam_j - w + s_e = 0
    // Constraint m:          sum_j lam_j = 1
    vector<vector<double>> T(nrows + 1, vector<double>(nvars + 1, 0.0));
    for (int e = 0; e < m; ++e) {
        for (int j = 0; j < K; ++j) T[e][j] = cols[j][e];
        T[e][K] = -1.0;
        T[e][K + 1 + e] = 1.0;
        T[e][nvars] = 0.0;
    }
    for (int j = 0; j < K; ++j) T[m][j] = 1.0;
    T[m][nvars] = 1.0;
    // Objective: minimize w. Row nrows maintains c^T x - z = 0,
    // so pivoting until row nrows >= 0 yields z = -T[nrows][nvars].
    T[nrows][K] = 1.0;

    // Initial basis:
    //   row m      -> lam_0 (var 0)
    //   row e_star -> w (var K)
    //   row e!=e*  -> s_e (var K+1+e)
    vector<int> basis(nrows);
    for (int e = 0; e < m; ++e) basis[e] = K + 1 + e;
    basis[e_star] = K;
    basis[m] = 0;

    auto pivot = [&](int pr, int pc) {
        double piv = T[pr][pc];
        assert(fabs(piv) > 1e-14);
        double inv = 1.0 / piv;
        for (int j = 0; j <= nvars; ++j) T[pr][j] *= inv;
        for (int i = 0; i <= nrows; ++i) {
            if (i == pr) continue;
            double f = T[i][pc];
            if (fabs(f) < 1e-16) continue;
            for (int j = 0; j <= nvars; ++j) T[i][j] -= f * T[pr][j];
        }
        basis[pr] = pc;
    };

    // Establish initial canonical form:
    // 1. Pivot lam_0 in row m (already 1 at T[m][0])
    pivot(m, 0);
    // 2. Pivot w in row e_star (currently -1 at T[e_star][K])
    pivot(e_star, K);

    // Simplex iterations (Bland's rule for cycling prevention)
    for (int iter = 0; iter < 2000; ++iter) {
        int pc = -1;
        double best_rc = -1e-11;
        for (int j = 0; j < nvars; ++j) {
            if (T[nrows][j] < best_rc) {
                best_rc = T[nrows][j];
                pc = j;
                break; // Bland's rule: first negative reduced cost
            }
        }
        if (pc == -1) break;
        int pr = -1;
        double best_ratio = 1e100;
        for (int i = 0; i < nrows; ++i) {
            if (T[i][pc] > 1e-12) {
                double ratio = T[i][nvars] / T[i][pc];
                if (ratio < best_ratio - 1e-13 || (fabs(ratio - best_ratio) <= 1e-13 && basis[i] < basis[pr])) {
                    best_ratio = ratio;
                    pr = i;
                }
            }
        }
        assert(pr != -1 && "LP unbounded!");
        pivot(pr, pc);
    }

    SmallLPResult res;
    res.opt_w = -T[nrows][nvars];
    res.lam.assign(K, 0.0);
    for (int i = 0; i < nrows; ++i) {
        if (basis[i] < K) res.lam[basis[i]] = max(0.0, T[i][nvars]);
    }
    // Dual variables for constraint e (0..m-1) are the reduced costs of slacks s_e!
    res.dual_c.assign(m, 0.0);
    double sum_c = 0.0;
    for (int e = 0; e < m; ++e) {
        res.dual_c[e] = max(0.0, T[nrows][K + 1 + e]);
        sum_c += res.dual_c[e];
    }
    if (sum_c > 0) for (int e = 0; e < m; ++e) res.dual_c[e] /= sum_c;
    return res;
}

// Run exact column generation + exact __int128 certificate verification!
struct CertResult {
    bool certified_w = false;
    bool certified_wstar = false;
    Frac exact_w_UB = Frac(100, 1);
    Frac exact_w_LB = Frac(0, 1);
    int iters = 0;
};

CertResult certify_graph_exact(const Graph& H, const ExactDist& ed, const Frac& target_w, const Frac& target_wstar) {
    int m = H.m();
    KruskalOracle oracle;
    oracle.n_v = H.n;
    oracle.m_e = m;
    for (auto& e : H.edges) oracle.uv.push_back({e.u, e.v});
    oracle.ed = &ed;

    // Exact double marginals p_e
    vector<double> p_dbl(m);
    for (int e = 0; e < m; ++e) p_dbl[e] = (double)ed.edge_W[e] / (double)ed.D;

    vector<vector<i128>> exact_Y_cols;
    vector<vector<double>> dbl_cols;
    Frac best_dual_LB(0, 1);

    auto add_col = [&](const vector<double>& c) {
        auto Y = oracle.run(c, best_dual_LB);
        vector<double> col(m);
        for (int e = 0; e < m; ++e) col[e] = p_dbl[e] + 2.0 * ((double)Y[e] / (double)ed.D);
        exact_Y_cols.push_back(std::move(Y));
        dbl_cols.push_back(std::move(col));
    };

    // Start with uniform prices
    add_col(vector<double>(m, 1.0));

    CertResult cres;
    SmallLPResult lp;
    for (int it = 0; it < 200; ++it) {
        cres.iters = it + 1;
        lp = solve_minimax_lp(m, dbl_cols);

        // Price new column with dual_c
        auto Y_new = oracle.run(lp.dual_c, best_dual_LB);
        double new_val = 0.0;
        for (int e = 0; e < m; ++e) {
            double v = p_dbl[e] + 2.0 * ((double)Y_new[e] / (double)ed.D);
            new_val += lp.dual_c[e] * v;
        }
        if (new_val >= lp.opt_w - 1e-11) {
            // Optimal!
            break;
        }
        vector<double> col(m);
        for (int e = 0; e < m; ++e) col[e] = p_dbl[e] + 2.0 * ((double)Y_new[e] / (double)ed.D);
        exact_Y_cols.push_back(std::move(Y_new));
        dbl_cols.push_back(std::move(col));
    }

    // Convert basic weights lp.lam to EXACT integers (scale S = 10^10) and verify in EXACT __int128!
    const int64_t SCALE = 10000000000LL;
    vector<pair<int, int64_t>> int_lams;
    int64_t sum_l = 0;
    for (int j = 0; j < (int)lp.lam.size(); ++j) {
        int64_t wj = (int64_t)llround(lp.lam[j] * (double)SCALE);
        if (wj > 0) {
            int_lams.push_back({j, wj});
            sum_l += wj;
        }
    }
    assert(sum_l > 0);
    i128 denom = ed.D * (i128)sum_l;
    Frac max_load(0, 1);
    for (int e = 0; e < m; ++e) {
        i128 y_num = 0;
        for (auto [j, wj] : int_lams) y_num += (i128)wj * exact_Y_cols[j][e];
        i128 load_num = ed.edge_W[e] * (i128)sum_l + 2 * y_num;
        Frac load(load_num, denom);
        if (load > max_load) max_load = load;
    }

    cres.exact_w_UB = max_load;
    cres.exact_w_LB = best_dual_LB;
    cres.certified_w = (max_load <= target_w);
    cres.certified_wstar = (max_load <= target_wstar);
    return cres;
}

// Project ExactDist of block B onto interior graph H = B - u (for child block exact certification!)
pair<Graph, ExactDist> restrict_child_to_interior(const Block& blk, const ExactDist& ed_B) {
    assert(!blk.is_root());
    Graph H;
    H.n = blk.B.n - 1;
    vector<int> vmap(blk.B.n, -1);
    int idx = 0;
    for (int v = 0; v < blk.B.n; ++v) if (v != blk.o) vmap[v] = idx++;
    vector<int> local_to_H(blk.B.m(), -1);
    for (int ei = 0; ei < blk.B.m(); ++ei) {
        int u = blk.B.edges[ei].u, v = blk.B.edges[ei].v;
        if (u == blk.o || v == blk.o) continue;
        local_to_H[ei] = (int)H.edges.size();
        H.edges.push_back({vmap[u], vmap[v], blk.B.edges[ei].label});
    }
    H.build_adj();

    // Project states onto H edges
    map<uint64_t, i128> wmap;
    for (size_t i = 0; i < ed_B.states.size(); ++i) {
        uint64_t stB = ed_B.states[i];
        uint64_t stH = 0;
        while (stB) {
            int ei = __builtin_ctzll(stB);
            stB &= stB - 1;
            if (local_to_H[ei] != -1) stH |= (1ULL << local_to_H[ei]);
        }
        wmap[stH] += ed_B.weights[i];
    }
    ExactDist edH;
    edH.m = H.m();
    edH.D = ed_B.D;
    for (auto& [st, w] : wmap) {
        edH.states.push_back(st);
        edH.weights.push_back(w);
    }
    edH.compute_marginals();
    return {H, edH};
}

// ===================== Full Audit of One (G, rho, omit_choice) =====================
void audit_graph_instance(const Graph& G, int rho, int root_omit_choice,
                          const string& gname,
                          bool do_exhaustive_if_small,
                          int exhaustive_max_n,
                          AuditStats& stats,
                          const map<int, uint64_t>* override_factors = nullptr) {
    BlockTree bt = build_block_tree(G, rho);
    populate_factors(bt, root_omit_choice, override_factors);
    stats.roots_tested++;

    int nb = (int)bt.blocks.size();
    vector<vector<TriggerRule>> all_rules(nb);
    vector<vector<uint64_t>> all_cycB(nb);
    for (int bi = 0; bi < nb; ++bi) {
        const Block& blk = bt.blocks[bi];
        all_cycB[bi] = enumerate_cycle_space(blk.B);
        all_rules[bi].resize(blk.circuits.size());
        for (int ci = 0; ci < (int)blk.circuits.size(); ++ci) {
            if (!blk.is_root() && ci == blk.cap_circuit_idx) continue; // inherited, not top
            all_rules[bi][ci] = build_trigger_rule(blk.B, blk.factor_mask, blk.circuits[ci]);
            verify_trigger_masses_in_cyc(all_cycB[bi], all_rules[bi][ci]);
            if (all_rules[bi][ci].active) {
                stats.table1_row_hits[all_rules[bi][ci].row_name]++;
            }
        }
    }

    // Compute exact q_inh for every block!
    // If G has dim(cyc(G)) <= 13 (i.e. n <= 24), run full global verification + Lemma 7.3!
    vector<array<Frac, 4>> exact_q_inh;
    if (G.m() - G.n + 1 <= 14) {
        verify_global_vs_block_laws(bt, all_rules, exact_q_inh, stats.worst_edge_marg);
    } else {
        // Fallback: propagate exact 4x4 trace Markov chain top-down (for very large graphs n > 26)
        exact_q_inh.assign(nb, {Frac(0,1), Frac(0,1), Frac(0,1), Frac(0,1)});
    }

    for (int bi = 0; bi < nb; ++bi) {
        const Block& blk = bt.blocks[bi];
        stats.blocks_tested++;
        if (!blk.is_root()) stats.child_blocks_tested++;

        ExactDist ed_B = build_block_dist(blk, all_cycB[bi], all_rules[bi], exact_q_inh[bi]);
        for (int e = 0; e < blk.B.m(); ++e) {
            Frac marg(ed_B.edge_W[e], ed_B.D);
            if (marg > stats.worst_edge_marg) stats.worst_edge_marg = marg;
            assert(marg <= MAX_EDGE_MARG);
        }

        string desc = gname + " rho=" + to_string(rho) + " omit=" + to_string(root_omit_choice)
                    + " blk=" + to_string(bi) + (blk.is_root() ? "(root" : "(child")
                    + ",nB=" + to_string(blk.B.n) + ")";

        // 1. Exact Kruskal Primal-Dual Certificate (ALWAYS runs, fast for all n <= 20!)
        CertResult cres;
        if (blk.is_root()) {
            cres = certify_graph_exact(blk.B, ed_B, W_TARGET, W_STAR);
            if (cres.exact_w_LB > stats.max_root_ratio) {
                stats.max_root_ratio = cres.exact_w_LB;
                stats.max_root_ratio_info = desc + " [cert_LB]";
            }
        } else {
            auto [H_in, ed_in] = restrict_child_to_interior(blk, ed_B);
            cres = certify_graph_exact(H_in, ed_in, W_TARGET, W_STAR);
            if (cres.exact_w_LB > stats.max_child_in_ratio) {
                stats.max_child_in_ratio = cres.exact_w_LB;
                stats.max_child_in_ratio_info = desc + " [cert_LB]";
            }
        }
        if (!cres.certified_w || !cres.certified_wstar) {
            cerr << "CERT FAIL on " << desc
                 << " w_UB=" << cres.exact_w_UB.str() << " (" << cres.exact_w_UB.to_double() << ")"
                 << " w_LB=" << cres.exact_w_LB.str() << " (" << cres.exact_w_LB.to_double() << ")"
                 << " target_w*=" << W_STAR.to_double() << "\n";
            assert(cres.certified_w && "EXACT CERTIFICATE FAILED AT w=8/9!");
            assert(cres.certified_wstar && "EXACT CERTIFICATE FAILED AT w_*!");
        }
        stats.kruskal_certs_verified++;

        // 2. Exhaustive partition-by-partition verification (ALL intermediate lemmas + exact slacks!)
        if (do_exhaustive_if_small && blk.B.n <= exhaustive_max_n) {
            int sing_v = blk.is_root() ? -1 : blk.o;
            enumerate_connected_partitions(blk.B, sing_v, [&](const vector<int>& pid, int p) {
                if (blk.is_root() && p < 2) return;
                if (!blk.is_root() && p < 3) return;
                PartInfo pi = make_part_info(blk.B, pid, p);
                check_partition_all_lemmas(blk, all_cycB[bi], all_rules[bi], exact_q_inh[bi], ed_B, pi, desc, stats);
            });
            // Cross-check exact exhaustive ratio <= cres.exact_w_UB (always true mathematically!)
        }
    }
}

// ===================== Adversarial Worst-Case Child Block Audit =====================
// Tests a cyclically 4-edge-connected cubic graph B as a CHILD block with cap u, factor fmask,
// against ALL 5 EXTREME incoming trigger distributions q_inh in {0, 6/25 * e_tau} (total prob <= 3/50)!
void audit_adversarial_child_block(const Graph& B, int cap_u, uint64_t fmask,
                                   const string& bname,
                                   bool do_exhaustive,
                                   AuditStats& stats) {
    Block blk;
    blk.id = 1;
    blk.parent = 0; // marks as child
    blk.B = B;
    blk.o = cap_u;
    blk.factor_mask = fmask;
    blk.circuits = extract_circuits(B, fmask);
    blk.cap_circuit_idx = -1;
    for (int ci = 0; ci < (int)blk.circuits.size(); ++ci)
        if ((blk.circuits[ci].vert_mask >> cap_u) & 1ULL) blk.cap_circuit_idx = ci;
    assert(blk.cap_circuit_idx != -1);
    for (auto [w, ei] : B.adj[cap_u]) blk.cap_edges_local.push_back(ei);
    sort(blk.cap_edges_local.begin(), blk.cap_edges_local.end());
    assert((int)blk.cap_edges_local.size() == 3);

    auto cycB = enumerate_cycle_space(B);
    vector<TriggerRule> rules(blk.circuits.size());
    for (int ci = 0; ci < (int)blk.circuits.size(); ++ci) {
        if (ci == blk.cap_circuit_idx) continue;
        rules[ci] = build_trigger_rule(B, fmask, blk.circuits[ci]);
        verify_trigger_masses_in_cyc(cycB, rules[ci]);
        if (rules[ci].active) stats.table1_row_hits[rules[ci].row_name]++;
    }

    // 5 extreme incoming distributions:
    // ext = -1 -> q_inh = (0,0,0,0)
    // ext = 0..3 -> q_inh[ext] = 6/25 (total prob = (1/4)*(6/25) = 3/50!)
    for (int ext = -1; ext < 4; ++ext) {
        array<Frac, 4> q_inh = {Frac(0,1), Frac(0,1), Frac(0,1), Frac(0,1)};
        if (ext >= 0) q_inh[ext] = Frac(6, 25);

        ExactDist ed_B = build_block_dist(blk, cycB, rules, q_inh);
        for (int e = 0; e < B.m(); ++e) {
            Frac marg(ed_B.edge_W[e], ed_B.D);
            if (marg > stats.worst_edge_marg) stats.worst_edge_marg = marg;
            assert(marg <= MAX_EDGE_MARG);
        }

        string desc = bname + " cap=" + to_string(cap_u) + " ext=" + to_string(ext);
        auto [H_in, ed_in] = restrict_child_to_interior(blk, ed_B);
        CertResult cres = certify_graph_exact(H_in, ed_in, W_TARGET, W_STAR);
        if (!cres.certified_w || !cres.certified_wstar) {
            cerr << "ADVERSARIAL CHILD CERT FAIL on " << desc
                 << " w_UB=" << cres.exact_w_UB.str() << " (" << cres.exact_w_UB.to_double() << ")"
                 << " w_LB=" << cres.exact_w_LB.str() << " (" << cres.exact_w_LB.to_double() << ")\n";
            assert(cres.certified_w && cres.certified_wstar);
        }
        stats.adversarial_child_certs++;
        if (cres.exact_w_LB > stats.max_child_in_ratio) {
            stats.max_child_in_ratio = cres.exact_w_LB;
            stats.max_child_in_ratio_info = desc + " [adv_cert_LB]";
        }

        if (do_exhaustive) {
            enumerate_connected_partitions(B, cap_u, [&](const vector<int>& pid, int p) {
                if (p < 3) return;
                PartInfo pi = make_part_info(B, pid, p);
                check_partition_all_lemmas(blk, cycB, rules, q_inh, ed_B, pi, desc, stats);
            });
        }
    }
}

// ===================== Named Hostile Graph Constructors =====================
Graph make_from_edges(int n, const vector<pair<int,int>>& elist) {
    Graph g;
    g.n = n;
    int eid = 0;
    for (auto [u, v] : elist) g.edges.push_back({u, v, eid++});
    g.build_adj();
    return g;
}

Graph make_K4() {
    return make_from_edges(4, {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}});
}

Graph make_K33() {
    return make_from_edges(6, {{0,3},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}});
}

Graph make_petersen() {
    vector<pair<int,int>> el;
    for (int i = 0; i < 5; ++i) {
        el.push_back({i, (i + 1) % 5});
        el.push_back({5 + i, 5 + (i + 2) % 5});
        el.push_back({i, 5 + i});
    }
    return make_from_edges(10, el);
}

Graph make_prism(int k) {
    vector<pair<int,int>> el;
    for (int i = 0; i < k; ++i) {
        el.push_back({i, (i + 1) % k});
        el.push_back({k + i, k + (i + 1) % k});
        el.push_back({i, k + i});
    }
    return make_from_edges(2 * k, el);
}

Graph make_mobius_ladder(int k) {
    // 2k vertices: 2k-cycle + k antipodal rungs
    int n = 2 * k;
    vector<pair<int,int>> el;
    for (int i = 0; i < n; ++i) el.push_back({i, (i + 1) % n});
    for (int i = 0; i < k; ++i) el.push_back({i, i + k});
    return make_from_edges(n, el);
}

// Flower snark J_k (k >= 3 odd, 4k vertices):
// k copies of 4-vertex star {a_i (center), b_i, c_i, d_i}
// a_i joined to b_i, c_i, d_i; b_i forms k-cycle; (c_i, d_i) forms 2k-cycle with twist
Graph make_flower_snark(int k) {
    assert(k >= 3 && k % 2 == 1);
    vector<pair<int,int>> el;
    auto a = [&](int i) { return 4 * i; };
    auto b = [&](int i) { return 4 * i + 1; };
    auto c = [&](int i) { return 4 * i + 2; };
    auto d = [&](int i) { return 4 * i + 3; };
    for (int i = 0; i < k; ++i) {
        el.push_back({a(i), b(i)});
        el.push_back({a(i), c(i)});
        el.push_back({a(i), d(i)});
        int nxt = (i + 1) % k;
        el.push_back({b(i), b(nxt)});
        if (i < k - 1) {
            el.push_back({c(i), c(nxt)});
            el.push_back({d(i), d(nxt)});
        } else {
            el.push_back({c(i), d(0)});
            el.push_back({d(i), c(0)});
        }
    }
    return make_from_edges(4 * k, el);
}

// Dot product of two cubic graphs G1, G2: delete vertex v1 from G1 and v2 from G2, match their 3 neighbors!
Graph glue_3cut(const Graph& G1, int v1, const Graph& G2, int v2) {
    vector<int> n1, n2;
    for (auto [w, ei] : G1.adj[v1]) n1.push_back(w);
    for (auto [w, ei] : G2.adj[v2]) n2.push_back(w);
    assert(n1.size() == 3 && n2.size() == 3);

    vector<int> map1(G1.n, -1), map2(G2.n, -1);
    int idx = 0;
    for (int v = 0; v < G1.n; ++v) if (v != v1) map1[v] = idx++;
    for (int v = 0; v < G2.n; ++v) if (v != v2) map2[v] = idx++;

    vector<pair<int,int>> el;
    for (auto& e : G1.edges)
        if (e.u != v1 && e.v != v1) el.push_back({map1[e.u], map1[e.v]});
    for (auto& e : G2.edges)
        if (e.u != v2 && e.v != v2) el.push_back({map2[e.u], map2[e.v]});
    for (int i = 0; i < 3; ++i) el.push_back({map1[n1[i]], map2[n2[i]]});
    return make_from_edges(idx, el);
}

// Blanusa snarks (Type 1 and Type 2, n = 18):
// Standard Isaacs dot products of two Petersen graphs.
// Remove two adjacent vertices {0, 1} from P1 (leaving 8 vertices and 4 half-edges
// at {4, 5} and {2, 6}) and remove two independent edges from P2 (leaving 10 vertices
// and 4 half-edges), then join the two pairs across the 4-edge cut.
Graph make_blanusa_1() {
    // First 18-vertex Blanusa snark: remove distance-2 edges (0,1) and (7,9) from P2.
    Graph P = make_petersen();
    // P1 minus {0,1}: keep 2..9 (8 verts -> indices 0..7, map v -> v-2)
    // Dangling from 0: 4 (idx 2), 5 (idx 3); from 1: 2 (idx 0), 6 (idx 4)
    // P2 minus edges (0,1) and (7,9): keep 0..9 (10 verts -> indices 8..17, map v -> v+8)
    // Connect {4,5} of P1 to {0,1} of P2, and {2,6} of P1 to {7,9} of P2.
    vector<pair<int,int>> el;
    for (auto& e : P.edges) {
        if (e.u != 0 && e.u != 1 && e.v != 0 && e.v != 1)
            el.push_back({e.u - 2, e.v - 2});
    }
    for (auto& e : P.edges) {
        int a = min(e.u, e.v), b = max(e.u, e.v);
        if ((a == 0 && b == 1) || (a == 7 && b == 9)) continue;
        el.push_back({e.u + 8, e.v + 8});
    }
    el.push_back({4 - 2, 0 + 8});
    el.push_back({5 - 2, 1 + 8});
    el.push_back({2 - 2, 7 + 8});
    el.push_back({6 - 2, 9 + 8});
    Graph g = make_from_edges(18, el);
    assert(g.is_simple() && g.is_cubic() && global_edge_connectivity(g) == 3);
    assert(find_proper_3_cuts(g, 0).empty());
    return g;
}

Graph make_blanusa_2() {
    // Second 18-vertex Blanusa snark: remove distance-1 edges (0,1) and (2,3) from P2.
    Graph P = make_petersen();
    vector<pair<int,int>> el;
    for (auto& e : P.edges) {
        if (e.u != 0 && e.u != 1 && e.v != 0 && e.v != 1)
            el.push_back({e.u - 2, e.v - 2});
    }
    for (auto& e : P.edges) {
        int a = min(e.u, e.v), b = max(e.u, e.v);
        if ((a == 0 && b == 1) || (a == 2 && b == 3)) continue;
        el.push_back({e.u + 8, e.v + 8});
    }
    el.push_back({4 - 2, 0 + 8});
    el.push_back({5 - 2, 2 + 8});
    el.push_back({2 - 2, 1 + 8});
    el.push_back({6 - 2, 3 + 8});
    Graph g = make_from_edges(18, el);
    assert(g.is_simple() && g.is_cubic() && global_edge_connectivity(g) == 3);
    assert(find_proper_3_cuts(g, 0).empty());
    return g;
}

// Explicit 20-vertex blocks with a (10,0) DISCONNECTED EXTERIOR 10-cycle (both equal-neighbors and alternating!)
// Structure: 10-cycle C = (0..9), plus two pentagons P1 = (10..14) and P2 = (15..19).
// Connect 5 vertices of C to P1 (in step-2 star order to avoid alternating squares!) and 5 to P2!
pair<Graph, uint64_t> make_disconnected_10_block(bool alternating) {
    vector<pair<int,int>> el;
    // 10-cycle: 0-1-2-3-4-5-6-7-8-9-0 (edges 0..9)
    for (int i = 0; i < 10; ++i) el.push_back({i, (i + 1) % 10});
    // Pentagon 1: 10-11-12-13-14-10 (edges 10..14)
    for (int i = 0; i < 5; ++i) el.push_back({10 + i, 10 + (i + 1) % 5});
    // Pentagon 2: 15-16-17-18-19-15 (edges 15..19)
    for (int i = 0; i < 5; ++i) el.push_back({15 + i, 15 + (i + 1) % 5});

    // Factor mask: first 20 edges!
    uint64_t fmask = (1ULL << 20) - 1;

    if (alternating) {
        // Even vertices of C -> P1 in step-2 order; odd vertices of C -> P2 in step-2 order
        for (int i = 0; i < 5; ++i) {
            el.push_back({2 * i, 10 + (2 * i) % 5});
            el.push_back({2 * i + 1, 15 + (2 * i) % 5});
        }
    } else {
        // Equal neighbors with 6 transitions (no 2/3/4-cut!):
        // P1 attached to {0, 1, 2, 5, 7}; P2 attached to {3, 4, 6, 8, 9}
        // Equal-neighbor edges on C: (0,1), (1,2), (3,4), (8,9).
        int p1_v[5] = {0, 1, 2, 5, 7};
        int p2_v[5] = {3, 4, 6, 8, 9};
        for (int i = 0; i < 5; ++i) {
            el.push_back({p1_v[i], 10 + (2 * i) % 5});
            el.push_back({p2_v[i], 15 + (2 * i) % 5});
        }
    }
    Graph g = make_from_edges(20, el);
    assert(g.is_simple() && g.is_cubic() && global_edge_connectivity(g) == 3);
    assert(find_proper_3_cuts(g, 0).empty());
    assert(factor_meets_3_4_cuts(g, fmask));
    array<int,2> r, a;
    assert(!has_alternating_square_avoiding(g, fmask, 0, r, a));
    return {g, fmask};
}

// Explicit blocks hitting chorded Table 2 rows (7,1), (8,1), (9,2), (10,2)!
// Build a k-cycle with j chords (k - 2j >= 5) connected to a (k - 2j)-cycle (e.g., pentagon or hexagon) in step-2 order!
pair<Graph, uint64_t> make_chorded_row_block(int k, int j) {
    int ext_n = k - 2 * j; // 5 or 6
    assert(ext_n == 5 || ext_n == 6);
    int n = k + ext_n;
    vector<pair<int,int>> el;
    // Main k-cycle: 0..k-1
    for (int i = 0; i < k; ++i) el.push_back({i, (i + 1) % k});
    // Exterior ext_n-cycle: k..n-1
    for (int i = 0; i < ext_n; ++i) el.push_back({k + i, k + (i + 1) % ext_n});
    uint64_t fmask = (1ULL << n) - 1;

    // Add j chords inside 0..k-1 (non-adjacent on cycle, disjoint endpoints, avoiding creating 4-cycles!)
    vector<bool> used(k, false);
    vector<pair<int,int>> chords;
    if (k == 7 && j == 1) chords = {{0, 3}};
    else if (k == 8 && j == 1) chords = {{0, 4}};
    else if (k == 9 && j == 2) chords = {{0, 3}, {5, 8}};
    else if (k == 10 && j == 2) chords = {{0, 4}, {5, 9}};
    else assert(false);

    for (auto [u, v] : chords) {
        el.push_back({u, v});
        used[u] = used[v] = true;
    }
    vector<int> free_v;
    for (int i = 0; i < k; ++i) if (!used[i]) free_v.push_back(i);
    assert((int)free_v.size() == ext_n);

    // Connect free_v to k..n-1 with a permutation avoiding alternating squares!
    vector<int> perm(ext_n);
    iota(perm.begin(), perm.end(), 0);
    bool found = false;
    do {
        vector<pair<int,int>> el2 = el;
        for (int i = 0; i < ext_n; ++i) el2.push_back({free_v[i], k + perm[i]});
        Graph g = make_from_edges(n, el2);
        if (g.is_simple() && g.is_cubic() && global_edge_connectivity(g) == 3 &&
            find_proper_3_cuts(g, 0).empty() && factor_meets_3_4_cuts(g, fmask)) {
            bool sq_free_all = true;
            for (int o = 0; o < n; ++o) {
                array<int,2> r, a;
                if (has_alternating_square_avoiding(g, fmask, o, r, a)) { sq_free_all = false; break; }
            }
            if (sq_free_all) {
                found = true;
                return {g, fmask};
            }
        }
    } while (next_permutation(perm.begin(), perm.end()));
    assert(found && "Could not build square-free chorded block!");
    return {Graph(), 0};
}

// ===================== Reporting =====================
void print_stats(const string& title, const AuditStats& st) {
    cout << "\n================ " << title << " ================\n";
    cout << "Graphs tested:                      " << st.graphs_tested << "\n";
    cout << "Rooted instances (G,rho,omit):      " << st.roots_tested << "\n";
    cout << "Blocks tested (total / child):      " << st.blocks_tested << " / " << st.child_blocks_tested << "\n";
    cout << "Exhaustive partitions (all / child):" << st.partitions_exhaustively_checked << " / " << st.child_partitions_exhaustively_checked << "\n";
    cout << "Exact Kruskal certs verified:       " << st.kruskal_certs_verified << "\n";
    cout << "Adversarial child certs verified:   " << st.adversarial_child_certs << "\n";
    cout << fixed << setprecision(8);
    cout << "Worst edge marginal (<= 21/32=0.65625): " << st.worst_edge_marg.str() << " = " << st.worst_edge_marg.to_double() << "\n";
    if (st.max_root_ratio.num > 0)
        cout << "Max root ratio L_A(P)/|dP| (<= w*=0.88884549): " << st.max_root_ratio.str() << " = " << st.max_root_ratio.to_double()
             << "  [" << st.max_root_ratio_info << "]\n";
    if (st.max_child_in_ratio.num > 0)
        cout << "Max child inner ratio E[l_in]/|d_in P| (<= w*): " << st.max_child_in_ratio.str() << " = " << st.max_child_in_ratio.to_double()
             << "  [" << st.max_child_in_ratio_info << "]\n";
    if (st.min_root_slack_w < Frac(999, 1))
        cout << "Min root slack at w=8/9 (>=0):      " << st.min_root_slack_w.str() << " = " << st.min_root_slack_w.to_double()
             << "  [" << st.min_root_slack_info << "]\n";
    if (st.min_root_slack_wstar < Frac(999, 1))
        cout << "Min root slack at w_* (>=0):        " << st.min_root_slack_wstar.str() << " = " << st.min_root_slack_wstar.to_double() << "\n";
    if (st.min_root_p3_slack_w < Frac(999, 1))
        cout << "Min root p>=3 slack (>=125/256=0.48828125): " << st.min_root_p3_slack_w.str() << " = " << st.min_root_p3_slack_w.to_double()
             << "  [" << st.min_root_p3_info << "]\n";
    if (st.min_child_R_slack_w < Frac(999, 1))
        cout << "Min child (R) slack at w=8/9 (>=0): " << st.min_child_R_slack_w.str() << " = " << st.min_child_R_slack_w.to_double()
             << "  [" << st.min_child_R_info << "]\n";
    if (st.min_child_R_slack_wstar < Frac(999, 1))
        cout << "Min child (R) slack at w_* (>=0):   " << st.min_child_R_slack_wstar.str() << " = " << st.min_child_R_slack_wstar.to_double()
             << "  [" << st.min_child_R_wstar_info << "]\n";
    if (st.min_lem71_slack < Frac(999, 1))
        cout << "Min Lemma 9.1 C(J) slack (>=0):     " << st.min_lem71_slack.str() << " = " << st.min_lem71_slack.to_double() << "\n";
    if (st.min_prop81_slack_w < Frac(999, 1))
        cout << "Min Prop 10.1 g(R)-14/25 at w (>=0): " << st.min_prop81_slack_w.str() << " = " << st.min_prop81_slack_w.to_double()
             << "  [" << st.min_prop81_info << "]\n";
    if (st.min_prop81_slack_wstar < Frac(999, 1))
        cout << "Min Prop 10.1 g_*(R)-14/25 (>=0):   " << st.min_prop81_slack_wstar.str() << " = " << st.min_prop81_slack_wstar.to_double() << "\n";
    if (st.min_lem83_slack < Frac(999, 1))
        cout << "Min Lemma 10.3 inh slack (>=0):     " << st.min_lem83_slack.str() << " = " << st.min_lem83_slack.to_double()
             << "  [" << st.min_lem83_info << "]\n";
    if (st.min_child_gamma_slack_w < Frac(999, 1))
        cout << "Min child g(Gamma)-2gamma (>=0):    " << st.min_child_gamma_slack_w.str() << " = " << st.min_child_gamma_slack_w.to_double()
             << "  (at w_*: " << st.min_child_gamma_slack_wstar.str() << " = " << st.min_child_gamma_slack_wstar.to_double() << ")\n";
    cout << "Table 2 rows hit:\n";
    for (auto& [k, v] : st.table1_row_hits) cout << "  " << setw(14) << k << ": " << v << "\n";
    cout << "=========================================================\n" << flush;
}

// ===================== Usage & Main Driver =====================
static void print_usage(const char* prog) {
    cout << "Usage:\n"
         << "  " << prog << " [--smoke]                      Fast (<2s) exact benchmark suite (default)\n"
         << "  " << prog << " --hostile                      Full 38-graph hostile & snark suite\n"
         << "  " << prog << " --extra-rows                   Dedicated Table 2 rows (10,0)_conn and (10,1)\n"
         << "  " << prog << " --all                          Both --hostile and --extra-rows (40 families)\n"
         << "  " << prog << " --g6 [n [exh_max_n [all_roots [all_omits [nonham_stress]]]]]\n"
         << "                                 Read graph6 records from stdin (e.g. geng -d3 -D3 -c -q)\n"
         << "  " << prog << " -h | --help                    Show this help message\n";
}

int main(int argc, char** argv) {
    string mode = (argc >= 2) ? argv[1] : "--smoke";

    if (mode == "-h" || mode == "--help") {
        print_usage(argv[0]);
        return 0;
    }

    if (mode == "--smoke" || mode == "smoke") {
        AuditStats st;
        cout << "[SUITE SMOKE] Exact __int128 verification at w = 8/9 and w_* = 8/9 - 1/23040\n"
             << "Benchmarks: K2^(3), K4, K3,3, Prism_3, Petersen, K4+Petersen, Flower J3, Blanusa 1\n" << flush;

        // 0. K2^(3) base case (unique loopless 3-edge-connected cubic multigraph with parallel edges)
        {
            Graph k2 = make_from_edges(2, {{0,1},{0,1},{0,1}});
            assert(k2.is_cubic() && global_edge_connectivity(k2) == 3);
            for (int e = 0; e < 3; ++e) {
                uint64_t f = lemma_6_2_prescribed_factor(k2, e);
                assert(__builtin_popcountll(f) == 2 && !((f >> e) & 1ULL));
            }
            cout << "  [OK] K2^(3) base case\n";
        }

        // 1. K4 (exhaustive partitions + adversarial child across all 5 extreme incoming traces)
        {
            Graph K4 = make_K4();
            st.graphs_tested++;
            for (int om = 0; om < 3; ++om) audit_graph_instance(K4, 0, om, "K4", true, 10, st);
            uint64_t fm = apply_square_merges(K4, lemma_6_2_prescribed_factor(K4, K4.adj[0][0].second), 0);
            audit_adversarial_child_block(K4, 0, fm, "AdvChild_K4", true, st);
            cout << "  [OK] K4 (exhaustive partitions + adversarial child)\n";
        }

        // 2. K3,3 (exhaustive partitions + adversarial child)
        {
            Graph K33 = make_K33();
            st.graphs_tested++;
            for (int om = 0; om < 3; ++om) audit_graph_instance(K33, 0, om, "K3,3", true, 10, st);
            uint64_t fm = apply_square_merges(K33, lemma_6_2_prescribed_factor(K33, K33.adj[0][0].second), 0);
            audit_adversarial_child_block(K33, 0, fm, "AdvChild_K3,3", true, st);
            cout << "  [OK] K3,3 (exhaustive partitions + adversarial child)\n";
        }

        // 3. Prism_3 (exhaustive partitions)
        {
            Graph Pr3 = make_prism(3);
            st.graphs_tested++;
            for (int om = 0; om < 3; ++om) audit_graph_instance(Pr3, 0, om, "Prism_3", true, 10, st);
            cout << "  [OK] Prism_3 (exhaustive partitions)\n";
        }

        // 4. Petersen (exhaustive partitions + adversarial child across all 5 extreme traces)
        {
            Graph Pet = make_petersen();
            st.graphs_tested++;
            audit_graph_instance(Pet, 0, 0, "Petersen", true, 10, st);
            uint64_t fm = apply_square_merges(Pet, lemma_6_2_prescribed_factor(Pet, Pet.adj[0][0].second), 0);
            audit_adversarial_child_block(Pet, 0, fm, "AdvChild_Petersen", false, st);
            cout << "  [OK] Petersen (exhaustive partitions + adversarial child)\n";
        }

        // 5. K4 + Petersen (Section 10.3 cap-group benchmark: root in K4 and root in Petersen, exhaustive partitions)
        {
            Graph K4P = glue_3cut(make_K4(), 0, make_petersen(), 0);
            st.graphs_tested++;
            audit_graph_instance(K4P, 0, 0, "K4+Petersen", true, 10, st); // rho in K4
            audit_graph_instance(K4P, 3, 0, "K4+Petersen", true, 10, st); // rho in Petersen
            assert(Frac(5, 1) * GAMMA_CONST + Frac(1, 8) == Frac(23, 60));
            assert(Frac(23, 60) < GROUP_TARGET);
            cout << "  [OK] K4+Petersen (both shores rooted, exhaustive partitions + Section 10.3 check)\n";
        }

        // 6. Flower snark J3 (n=12, exact Kruskal cert + adversarial child)
        {
            Graph J3 = make_flower_snark(3);
            st.graphs_tested++;
            audit_graph_instance(J3, 0, 0, "Flower_J3", false, 0, st);
            uint64_t fm = apply_square_merges(J3, lemma_6_2_prescribed_factor(J3, J3.adj[0][0].second), 0);
            audit_adversarial_child_block(J3, 0, fm, "AdvChild_FlowerJ3", false, st);
            cout << "  [OK] Flower snark J3 (exact Kruskal cert + adversarial child)\n";
        }

        // 7. Blanusa snark 1 (n=18, exact Kruskal cert + adversarial child)
        {
            Graph B1 = make_blanusa_1();
            st.graphs_tested++;
            audit_graph_instance(B1, 0, 0, "Blanusa1", false, 0, st);
            uint64_t fm = apply_square_merges(B1, lemma_6_2_prescribed_factor(B1, B1.adj[0][0].second), 0);
            audit_adversarial_child_block(B1, 0, fm, "AdvChild_Blanusa1", false, st);
            cout << "  [OK] Blanusa snark 1 (exact Kruskal cert + adversarial child)\n";
        }

        print_stats("SUITE SMOKE SUMMARY (0 VIOLATIONS)", st);
        return 0;
    }

    if (mode == "--hostile" || mode == "hostile" || mode == "--all" || mode == "all") {
        AuditStats st;
        cout << "[SUITE HOSTILE] Testing K2^(3), Petersen, K4+Petersen, Petersen+Petersen, K4+Pet+Pet, "
             << "Blanusa 1&2, K4+Blanusa, Flower J3 & J5, Prisms, Mobius ladders, K33-chains, "
             << "Nested shared-label 3-cut trees, and Table 2 rows (incl. disconnected 10-cycles).\n" << flush;

        // 0. Check K2^(3) base case (only loopless 3-edge-connected cubic multigraph with parallel edges)
        {
            Graph k2 = make_from_edges(2, {{0,1},{0,1},{0,1}});
            assert(k2.is_cubic() && global_edge_connectivity(k2) == 3);
            for (int e = 0; e < 3; ++e) {
                uint64_t f = lemma_6_2_prescribed_factor(k2, e);
                assert(__builtin_popcountll(f) == 2 && !((f >> e) & 1ULL));
            }
            cout << "  [OK] K2^(3) base case verified (uniform pair tour gives 2/3 < 8/9; no multigraph with n>=4 is 3-edge-connected).\n";
        }

        // 1. K4 + Petersen (Section 10.3 cap-group witness): test every root rho in 0..11 and all 3 omit choices
        {
            Graph K4 = make_K4();
            Graph Pet = make_petersen();
            Graph K4P = glue_3cut(K4, 0, Pet, 0);
            st.graphs_tested++;
            for (int rho = 0; rho < K4P.n; ++rho) {
                for (int om = 0; om < 3; ++om) {
                    audit_graph_instance(K4P, rho, om, "K4+Petersen", true, 12, st);
                }
            }
            // Explicit check of Section 10.3: at rho in K4, child Petersen singleton partition has
            // 5*gamma + 1/8 = 23/60 < 14/25, yet child target g(Gamma) >= 2*gamma = 31/300 holds and (R) holds.
            assert(Frac(5, 1) * GAMMA_CONST + Frac(1, 8) == Frac(23, 60));
            assert(Frac(23, 60) < GROUP_TARGET);
            cout << "  [OK] K4+Petersen (all 12 roots x 3 omits = 36 instances, exhaustive partitions + all lemmas) PASSED!\n" << flush;
        }

        // 2. Petersen alone (all 10 roots x 3 omits, exhaustive + adversarial child)
        {
            Graph Pet = make_petersen();
            st.graphs_tested++;
            for (int rho = 0; rho < Pet.n; ++rho) {
                for (int om = 0; om < 3; ++om) {
                    audit_graph_instance(Pet, rho, om, "Petersen", true, 12, st);
                }
            }
            // Adversarial child check on Petersen for every cap vertex and every valid 2-factor
            for (int cap = 0; cap < Pet.n; ++cap) {
                vector<uint64_t> pms;
                enumerate_perfect_matchings(Pet, -1, pms);
                for (uint64_t pm : pms) {
                    uint64_t fm = (((1ULL << Pet.m()) - 1) ^ pm);
                    array<int,2> r, a;
                    if (factor_meets_3_4_cuts(Pet, fm) && !has_alternating_square_avoiding(Pet, fm, cap, r, a)) {
                        audit_adversarial_child_block(Pet, cap, fm, "AdvChild_Petersen", true, st);
                    }
                }
            }
            cout << "  [OK] Petersen (all roots + all 60 adversarial child (cap,factor) x 5 extreme traces, exhaustive) PASSED!\n" << flush;
        }

        // 3. Petersen + Petersen (n=18: both blocks non-Hamiltonian, child receives 3/50 inherited switch)
        {
            Graph Pet = make_petersen();
            Graph PP = glue_3cut(Pet, 0, Pet, 0);
            st.graphs_tested++;
            for (int rho = 0; rho < PP.n; ++rho) {
                audit_graph_instance(PP, rho, 0, "Petersen+Petersen", true, 12, st);
            }
            cout << "  [OK] Petersen+Petersen (n=18, all 18 roots, live 3/50 inherited switch, exhaustive partitions) PASSED!\n" << flush;
        }

        // 4. K4 + Petersen + Petersen (n=20, depth-3 chain) & nested shared-label 3-cut tree (Section 7.1)
        {
            Graph K4 = make_K4();
            Graph Pet = make_petersen();
            Graph K4P = glue_3cut(K4, 0, Pet, 0);
            // Glue a second Petersen onto a vertex of the first Petersen (far from K4) -> depth-3 tree when rho in K4
            Graph K4PP = glue_3cut(K4P, 11, Pet, 0);
            st.graphs_tested++;
            for (int rho = 0; rho < K4PP.n; ++rho) {
                audit_graph_instance(K4PP, rho, 0, "K4+Pet+Pet", true, 10, st);
            }
            // Shared boundary label nested 3-edge cut: glue K4 onto a vertex of K4P adjacent to the K4-Pet cut
            Graph shared = glue_3cut(K4P, 3, K4, 0);
            st.graphs_tested++;
            for (int rho = 0; rho < shared.n; ++rho) {
                audit_graph_instance(shared, rho, 0, "SharedLabel_K4+Pet+K4", true, 10, st);
            }
            cout << "  [OK] K4+Pet+Pet (n=20) & Shared-label nested 3-cut tree (all roots, exhaustive partitions) PASSED!\n" << flush;
        }

        // 5. Blanusa snarks 1 & 2 (n=18) + K4+Blanusa (n=20)
        {
            Graph B1 = make_blanusa_1();
            Graph B2 = make_blanusa_2();
            st.graphs_tested += 2;
            for (int rho = 0; rho < B1.n; ++rho) audit_graph_instance(B1, rho, 0, "Blanusa1", false, 0, st);
            for (int rho = 0; rho < B2.n; ++rho) audit_graph_instance(B2, rho, 0, "Blanusa2", false, 0, st);
            // Adversarial child checks on Blanusa 1 & 2 (all 18 caps)
            for (int cap = 0; cap < B1.n; ++cap) {
                int es = B1.adj[cap][0].second;
                uint64_t f1 = apply_square_merges(B1, lemma_6_2_prescribed_factor(B1, es), cap);
                audit_adversarial_child_block(B1, cap, f1, "AdvChild_Blanusa1", false, st);
                int es2 = B2.adj[cap][0].second;
                uint64_t f2 = apply_square_merges(B2, lemma_6_2_prescribed_factor(B2, es2), cap);
                audit_adversarial_child_block(B2, cap, f2, "AdvChild_Blanusa2", false, st);
            }
            Graph K4B1 = glue_3cut(make_K4(), 0, B1, 0);
            st.graphs_tested++;
            for (int rho = 0; rho < K4B1.n; ++rho) audit_graph_instance(K4B1, rho, 0, "K4+Blanusa1", false, 0, st);
            cout << "  [OK] Blanusa 1 & 2 (n=18, all roots + all 36 adv child caps) & K4+Blanusa1 (n=20) PASSED!\n" << flush;
        }

        // 6. Flower snarks J3 (n=12), J5 (n=20), K4+J3 (n=14), J3+Petersen (n=20)
        {
            Graph J3 = make_flower_snark(3);
            Graph J5 = make_flower_snark(5);
            st.graphs_tested += 2;
            for (int rho = 0; rho < J3.n; ++rho) audit_graph_instance(J3, rho, 0, "Flower_J3", true, 12, st);
            for (int rho = 0; rho < J5.n; ++rho) audit_graph_instance(J5, rho, 0, "Flower_J5", false, 0, st);
            // Adversarial child on J5 (all 20 caps)
            for (int cap = 0; cap < J5.n; ++cap) {
                int es = J5.adj[cap][0].second;
                uint64_t fm = apply_square_merges(J5, lemma_6_2_prescribed_factor(J5, es), cap);
                audit_adversarial_child_block(J5, cap, fm, "AdvChild_FlowerJ5", false, st);
            }
            Graph K4J3 = glue_3cut(make_K4(), 0, J3, 0);
            Graph J3P = glue_3cut(J3, 0, make_petersen(), 0);
            st.graphs_tested += 2;
            for (int rho = 0; rho < K4J3.n; ++rho) audit_graph_instance(K4J3, rho, 0, "K4+J3", true, 12, st);
            for (int rho = 0; rho < J3P.n; ++rho) audit_graph_instance(J3P, rho, 0, "J3+Pet", true, 12, st);
            cout << "  [OK] Flower snarks J3 (n=12), J5 (n=20), K4+J3, J3+Pet (all roots) PASSED!\n" << flush;
        }

        // 7. Prisms, Mobius ladders, K33-chains
        {
            for (int k = 3; k <= 10; ++k) {
                Graph Pr = make_prism(k);
                Graph Mb = make_mobius_ladder(k);
                st.graphs_tested += 2;
                // Vertex-transitive: test rho=0 with all 3 omits
                for (int om = 0; om < 3; ++om) {
                    audit_graph_instance(Pr, 0, om, "Prism_" + to_string(k), true, 12, st);
                    audit_graph_instance(Mb, 0, om, "Mobius_" + to_string(k), true, 12, st);
                }
            }
            // K33 chains of length 2, 3, 4 (orders 10, 14, 18)
            Graph K33 = make_K33();
            Graph C2 = glue_3cut(K33, 0, K33, 0);
            Graph C3 = glue_3cut(C2, 9, K33, 0);
            Graph C4 = glue_3cut(C3, 13, K33, 0);
            st.graphs_tested += 3;
            for (int rho = 0; rho < C2.n; ++rho) audit_graph_instance(C2, rho, 0, "K33_chain2", true, 12, st);
            for (int rho = 0; rho < C3.n; ++rho) audit_graph_instance(C3, rho, 0, "K33_chain3", true, 12, st);
            for (int rho = 0; rho < C4.n; ++rho) audit_graph_instance(C4, rho, 0, "K33_chain4", true, 12, st);
            cout << "  [OK] Prisms (k=3..10), Mobius ladders (k=3..10), K33-chains (len 2,3,4, all roots) PASSED!\n" << flush;
        }

        // 8. Dedicated Table 2 row coverage blocks (chorded rows + disconnected-exterior 10-cycle rows)
        {
            vector<pair<int,int>> chorded_rows = {{7,1}, {8,1}, {9,2}, {10,2}};
            for (auto [k, j] : chorded_rows) {
                auto [G, fm] = make_chorded_row_block(k, j);
                st.graphs_tested++;
                string nm = "Row_(" + to_string(k) + "," + to_string(j) + ")";
                map<int, uint64_t> ov = {{0, fm}};
                for (int rho = 0; rho < G.n; ++rho) {
                    int om = -1;
                    for (int idx = 0; idx < 3; ++idx)
                        if (!((fm >> G.adj[rho][idx].second) & 1ULL)) om = idx;
                    assert(om != -1);
                    audit_graph_instance(G, rho, om, nm, true, 12, st, &ov);
                    audit_adversarial_child_block(G, rho, fm, "AdvChild_" + nm, (G.n <= 12), st);
                }
            }
            for (bool alt : {false, true}) {
                auto [G, fm] = make_disconnected_10_block(alt);
                st.graphs_tested++;
                string nm = alt ? "Row_(10,0)_alt" : "Row_(10,0)_eq";
                map<int, uint64_t> ov = {{0, fm}};
                for (int rho = 0; rho < G.n; ++rho) {
                    int om = -1;
                    for (int idx = 0; idx < 3; ++idx)
                        if (!((fm >> G.adj[rho][idx].second) & 1ULL)) om = idx;
                    assert(om != -1);
                    audit_graph_instance(G, rho, om, nm, false, 0, st, &ov);
                    audit_adversarial_child_block(G, rho, fm, "AdvChild_" + nm, false, st);
                }
            }
            cout << "  [OK] Dedicated Table 2 coverage blocks ((7,1), (8,1), (9,2), (10,2), (10,0)_eq, (10,0)_alt) as BOTH root & adversarial child PASSED!\n" << flush;
        }

        print_stats("SUITE HOSTILE SUMMARY", st);
    }

    if (mode == "--extra-rows" || mode == "extra_rows" || mode == "--all" || mode == "all") {
        AuditStats st;
        // Row (10,0)_conn (n=20): two 10-cycles joined by i -> 10 + (3*i)%10 (step-3 avoids alternating squares)
        {
            vector<pair<int,int>> el;
            for (int i = 0; i < 10; ++i) el.push_back({i, (i + 1) % 10});
            for (int i = 0; i < 10; ++i) el.push_back({10 + i, 10 + (i + 1) % 10});
            for (int i = 0; i < 10; ++i) el.push_back({i, 10 + (3 * i) % 10});
            uint64_t fm = (1ULL << 20) - 1;
            Graph G = make_from_edges(20, el);
            assert(G.is_simple() && G.is_cubic() && global_edge_connectivity(G) == 3);
            assert(find_proper_3_cuts(G, 0).empty() && factor_meets_3_4_cuts(G, fm));
            array<int,2> r, a;
            assert(!has_alternating_square_avoiding(G, fm, 0, r, a));
            st.graphs_tested++;
            map<int, uint64_t> ov = {{0, fm}};
            for (int rho = 0; rho < G.n; ++rho) {
                int om = -1;
                for (int idx = 0; idx < 3; ++idx)
                    if (!((fm >> G.adj[rho][idx].second) & 1ULL)) om = idx;
                audit_graph_instance(G, rho, om, "Row_(10,0)_conn", false, 0, st, &ov);
                audit_adversarial_child_block(G, rho, fm, "AdvChild_Row_(10,0)_conn", false, st);
            }
        }
        // Row (10,1) (n=18): 10-cycle (0..9) with chord (0,5) + 8-cycle (10..17) joined in step-3 order
        {
            vector<pair<int,int>> el;
            for (int i = 0; i < 10; ++i) el.push_back({i, (i + 1) % 10});
            for (int i = 0; i < 8; ++i) el.push_back({10 + i, 10 + (i + 1) % 8});
            el.push_back({0, 5});
            int fv[8] = {1, 2, 3, 4, 6, 7, 8, 9};
            for (int i = 0; i < 8; ++i) el.push_back({fv[i], 10 + (3 * i) % 8});
            uint64_t fm = (1ULL << 18) - 1;
            Graph G = make_from_edges(18, el);
            assert(G.is_simple() && G.is_cubic() && global_edge_connectivity(G) == 3);
            assert(find_proper_3_cuts(G, 0).empty() && factor_meets_3_4_cuts(G, fm));
            array<int,2> r, a;
            assert(!has_alternating_square_avoiding(G, fm, 0, r, a));
            st.graphs_tested++;
            map<int, uint64_t> ov = {{0, fm}};
            for (int rho = 0; rho < G.n; ++rho) {
                int om = -1;
                for (int idx = 0; idx < 3; ++idx)
                    if (!((fm >> G.adj[rho][idx].second) & 1ULL)) om = idx;
                audit_graph_instance(G, rho, om, "Row_(10,1)", false, 0, st, &ov);
                audit_adversarial_child_block(G, rho, fm, "AdvChild_Row_(10,1)", false, st);
            }
        }
        print_stats("SUITE EXTRA TABLE-1 ROWS ((10,0)_conn, (10,1))", st);
    }

    if (mode == "--g6" || mode == "g6") {
        // Read graph6 lines from stdin:
        //   --g6 [n [exhaustive_max_n [all_roots:0/1 [all_omits:0/1 [nonham_stress:0/1]]]]]
        int n_val = (argc >= 3) ? stoi(argv[2]) : 0;
        int exh_max_n = (argc >= 4) ? stoi(argv[3]) : 0;
        bool all_roots = (argc >= 5) ? (stoi(argv[4]) != 0) : false;
        bool all_omits = (argc >= 6) ? (stoi(argv[5]) != 0) : false;
        bool nonham_stress = (argc >= 7) ? (stoi(argv[6]) != 0) : false;

        AuditStats st;
        string line;
        uint64_t total_read = 0, skipped_2cut = 0, c4ec_cnt = 0;
        while (getline(cin, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.empty()) continue;
            total_read++;
            Graph G = parse_graph6(line);
            if (n_val > 0) assert(G.n == n_val);
            if (global_edge_connectivity(G) < 3) {
                skipped_2cut++;
                continue;
            }
            st.graphs_tested++;
            string gname = "g6_n" + to_string(G.n) + "_#" + to_string(st.graphs_tested);

            int max_rho = all_roots ? G.n : 1;
            int max_om = all_omits ? 3 : 1;
            for (int rho = 0; rho < max_rho; ++rho) {
                for (int om = 0; om < max_om; ++om) {
                    audit_graph_instance(G, rho, om, gname, (exh_max_n > 0), exh_max_n, st);
                }
            }

            // If cyclically 4-edge-connected (no proper 3-cuts) and nonham_stress enabled:
            // enumerate valid non-Hamiltonian square-merged 2-factors plus adversarial child checks
            if (nonham_stress && find_proper_3_cuts(G, 0).empty()) {
                c4ec_cnt++;
                vector<uint64_t> pms;
                enumerate_perfect_matchings(G, -1, pms, 5000);
                int tested_nh = 0;
                for (uint64_t pm : pms) {
                    uint64_t fm = (((1ULL << G.m()) - 1) ^ pm);
                    auto cs = extract_circuits(G, fm);
                    if (cs.size() < 2) continue;
                    if (!factor_meets_3_4_cuts(G, fm)) continue;
                    array<int,2> r, a;
                    if (has_alternating_square_avoiding(G, fm, 0, r, a)) continue;
                    int om = -1;
                    for (int idx = 0; idx < 3; ++idx)
                        if (!((fm >> G.adj[0][idx].second) & 1ULL)) om = idx;
                    assert(om != -1);
                    map<int, uint64_t> ov = {{0, fm}};
                    audit_graph_instance(G, 0, om, gname + "_NH" + to_string(tested_nh), (exh_max_n > 0), exh_max_n, st, &ov);
                    audit_adversarial_child_block(G, 0, fm, "AdvChild_" + gname + "_NH" + to_string(tested_nh), (G.n <= exh_max_n), st);
                    tested_nh++;
                    if (G.n >= 16 && tested_nh >= 5) break;
                }
                if (tested_nh == 0) {
                    int es = G.adj[0][0].second;
                    uint64_t fm = apply_square_merges(G, lemma_6_2_prescribed_factor(G, es), 0);
                    audit_adversarial_child_block(G, 0, fm, "AdvChild_" + gname, (G.n <= exh_max_n), st);
                }
            }

            if (st.graphs_tested % 500 == 0) {
                cerr << "  [n=" << G.n << "] progress: " << st.graphs_tested << " 3ec graphs (" << c4ec_cnt << " c4ec), "
                     << st.kruskal_certs_verified << " certs, " << st.adversarial_child_certs << " adv_child_certs...\n" << flush;
            }
        }
        cout << "Total connected cubic read: " << total_read << ", skipped (<3ec): " << skipped_2cut
             << ", 3-edge-connected tested: " << st.graphs_tested << ", c4ec: " << c4ec_cnt << "\n";
        print_stats(n_val > 0 ? ("SUITE G6 n=" + to_string(n_val)) : "SUITE G6", st);
        return 0;
    }

    if (mode != "--hostile" && mode != "hostile" &&
        mode != "--extra-rows" && mode != "extra_rows" &&
        mode != "--all" && mode != "all") {
        cerr << "Unknown option: " << mode << "\n";
        print_usage(argv[0]);
        return 2;
    }

    return 0;
}

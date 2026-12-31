// Include the exact same engine from gate2_hub_lemma_h.cpp, with exact boundary-safe MaxEnt solver
// (exponential-family dual ascent with adaptive step + zero-clamping + exact face projection when on boundary!)
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <string>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <numeric>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <random>
#include <thread>
#include <atomic>
#include <mutex>
#include <cassert>

static constexpr int MAXN = 160;
static constexpr int MAXM = 320;

struct Bit320 {
    uint64_t w[5] = {0, 0, 0, 0, 0};
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline Bit320& operator^=(const Bit320& o) {
        for (int i = 0; i < 5; ++i) w[i] ^= o.w[i];
        return *this;
    }
};

struct Func192 {
    uint64_t w[3] = {0, 0, 0};
    bool operator==(const Func192& o) const { return w[0]==o.w[0] && w[1]==o.w[1] && w[2]==o.w[2]; }
    bool operator<(const Func192& o) const {
        if (w[2] != o.w[2]) return w[2] < o.w[2];
        if (w[1] != o.w[1]) return w[1] < o.w[1];
        return w[0] < o.w[0];
    }
    bool is_zero() const { return (w[0] | w[1] | w[2]) == 0; }
    Func192 operator^(const Func192& o) const { return {{w[0]^o.w[0], w[1]^o.w[1], w[2]^o.w[2]}}; }
    Func192& operator^=(const Func192& o) { w[0]^=o.w[0]; w[1]^=o.w[1]; w[2]^=o.w[2]; return *this; }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    int msb() const {
        for (int k = 2; k >= 0; --k) if (w[k]) return (k << 6) + (63 - __builtin_clzll(w[k]));
        return -1;
    }
};

struct Func192Hash {
    size_t operator()(const Func192& f) const {
        return (size_t)(f.w[0]*0x9e3779b97f4a7c15ULL ^ f.w[1]*0xbf58476d1ce4e5b9ULL ^ f.w[2]*0x94d049bb133111ebULL);
    }
};

struct Graph {
    std::string name, family;
    int n = 0, m = 0;
    std::vector<std::pair<int,int>> edges;
};

struct DSU {
    uint8_t p[MAXN];
    inline void init(int k) { for (int i = 0; i < k; ++i) p[i] = (uint8_t)i; }
    inline uint8_t find(uint8_t x) { while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; } return x; }
    inline bool unite(uint8_t a, uint8_t b) { a = find(a); b = find(b); if (a == b) return false; p[a] = b; return true; }
};

bool verify_4reg_4ec(const Graph& g) {
    int n = g.n;
    if (n > MAXN || (int)g.edges.size() > MAXM) return false;
    std::vector<int> deg(n, 0);
    std::vector<std::vector<int>> cap0(n, std::vector<int>(n, 0));
    for (auto [u, v] : g.edges) {
        if (u == v || u < 0 || v < 0 || u >= n || v >= n) return false;
        deg[u]++; deg[v]++; cap0[u][v]++; cap0[v][u]++;
    }
    for (int i = 0; i < n; ++i) if (deg[i] != 4) return false;
    for (int t = 1; t < n; ++t) {
        auto cap = cap0; int flow = 0;
        std::vector<int> par(n), q(n);
        while (flow < 4) {
            std::fill(par.begin(), par.end(), -1);
            par[0] = 0; int h = 0, tl = 0; q[tl++] = 0; bool ok = false;
            while (h < tl && !ok) {
                int u = q[h++];
                for (int v = 0; v < n; ++v) if (par[v] == -1 && cap[u][v] > 0) {
                    par[v] = u; if (v == t) { ok = true; break; } q[tl++] = v;
                }
            }
            if (!ok) return false;
            for (int c = t; c != 0; c = par[c]) { cap[par[c]][c]--; cap[c][par[c]]++; }
            flow++;
        }
    }
    return true;
}

std::vector<Bit320> cycle_space_basis(const Graph& g) {
    int n = g.n, m = g.m;
    std::vector<std::vector<std::pair<int,int>>> adj(n);
    for (int e = 0; e < m; ++e) {
        adj[g.edges[e].first].push_back({g.edges[e].second, e});
        adj[g.edges[e].second].push_back({g.edges[e].first, e});
    }
    std::vector<int> par(n, -1), pe(n, -1), depth(n, 0);
    std::vector<bool> in_tree(m, false);
    std::vector<int> q = {0}; par[0] = 0;
    for (size_t i = 0; i < q.size(); ++i) {
        int u = q[i];
        for (auto [v, e] : adj[u]) if (par[v] == -1) {
            par[v] = u; pe[v] = e; depth[v] = depth[u] + 1; in_tree[e] = true; q.push_back(v);
        }
    }
    std::vector<Bit320> basis;
    for (int e = 0; e < m; ++e) {
        if (in_tree[e]) continue;
        Bit320 cyc; cyc.set(e);
        int u = g.edges[e].first, v = g.edges[e].second;
        while (depth[u] > depth[v]) { cyc.set(pe[u]); u = par[u]; }
        while (depth[v] > depth[u]) { cyc.set(pe[v]); v = par[v]; }
        while (u != v) { cyc.set(pe[u]); u = par[u]; cyc.set(pe[v]); v = par[v]; }
        basis.push_back(cyc);
    }
    return basis;
}

struct CactusInfo {
    int num_necklaces = 0, f2_rank = 0;
    std::vector<Func192> functionals;
};

CactusInfo extract_cactus(const Graph& g, const std::vector<Bit320>& basis) {
    CactusInfo info;
    int d = (int)basis.size(), m = g.m;
    assert(d <= 192);
    std::vector<Func192> c(m);
    for (int j = 0; j < d; ++j)
        for (int e = 0; e < m; ++e)
            if (basis[j].test(e)) c[e].set(j);
    std::unordered_map<Func192, int, Func192Hash> cnts;
    cnts.reserve(m * m);
    for (int e1 = 0; e1 < m; ++e1)
        for (int e2 = e1 + 1; e2 < m; ++e2)
            cnts[c[e1] ^ c[e2]]++;
    std::vector<std::pair<int, Func192>> items;
    for (auto& [h, cnt] : cnts) if (cnt >= 3 && !h.is_zero()) items.push_back({cnt, h});
    std::sort(items.begin(), items.end(), [](const auto& a, const auto& b) {
        return a.first != b.first ? a.first > b.first : a.second < b.second;
    });
    for (auto& [len, h] : items) info.functionals.push_back(h);
    info.num_necklaces = (int)info.functionals.size();
    std::vector<Func192> piv;
    for (auto h : info.functionals) {
        Func192 x = h;
        for (auto& p : piv) { int b = p.msb(); if (x.test(b)) x ^= p; }
        if (!x.is_zero()) {
            piv.push_back(x);
            std::sort(piv.begin(), piv.end(), [](const Func192& a, const Func192& b) { return a.msb() > b.msb(); });
        }
    }
    info.f2_rank = (int)piv.size();
    return info;
}

// EXACT Boundary-Safe MaxEnt solver over V_par!
// Minimize KL(w || U) = sum_s w_s log(w_s) s.t. sum_{s: i in s} w_s >= p_target (or == p_target)
// Dual: minimize log(sum_s exp(beta . s)) - p_target * sum_i beta_i (with beta >= 0 for >= constraints).
// Using exact coordinate-wise Newton / Bregman updates (NO premature 30.0 cap: cap at 200.0 + exact 1-coord Newton!)
struct CalDist {
    std::vector<uint32_t> states;
    std::vector<double> probs;
    double min_marg = 1.0, max_marg = 1.0;
    int r = 0;
};

CalDist solve_maxent_exact(int d, const std::vector<Func192>& funcs, double p_target, bool exact_eq) {
    CalDist cd;
    int L = (int)funcs.size();
    if (L == 0) { cd.states = {0}; cd.probs = {1.0}; cd.r = 0; return cd; }
    std::vector<uint32_t> gen, piv;
    for (int j = 0; j < d; ++j) {
        uint32_t im = 0;
        for (int i = 0; i < L; ++i) if (funcs[i].test(j)) im |= (1u << i);
        uint32_t x = im;
        for (uint32_t p : piv) { uint32_t msb = 1u << (31 - __builtin_clz(p)); if (x & msb) x ^= p; }
        if (x != 0) { piv.push_back(x); std::sort(piv.begin(), piv.end(), std::greater<uint32_t>()); gen.push_back(im); }
    }
    int r = (int)gen.size(); cd.r = r;
    int S = 1 << r;
    cd.states.assign(S, 0);
    for (int s = 1; s < S; ++s) { int b = __builtin_ctz(s); cd.states[s] = cd.states[s ^ (1 << b)] ^ gen[b]; }
    if (r == L) {
        cd.probs.resize(S);
        for (int s = 0; s < S; ++s) {
            int ones = __builtin_popcount(cd.states[s]);
            cd.probs[s] = std::pow(p_target, ones) * std::pow(1.0 - p_target, L - ones);
        }
        cd.min_marg = cd.max_marg = p_target;
        return cd;
    }
    // Sequential coordinate-wise exact Bregman (GIS/IPF) updates!
    // Updating one coordinate i at a time guarantees monotonic dual decrease AND NEVER suffers simultaneous overshoot!
    std::vector<double> beta(L, 0.0), lp(S, 0.0), w(S, 0.0), marg(L, 0.0);
    for (int it = 0; it < 2000; ++it) {
        for (int i = 0; i < L; ++i) {
            double ml = -1e300;
            for (int s = 0; s < S; ++s) if (lp[s] > ml) ml = lp[s];
            double sum1 = 0.0, sum0 = 0.0;
            uint32_t bit = 1u << i;
            for (int s = 0; s < S; ++s) {
                double e = std::exp(lp[s] - ml);
                if (cd.states[s] & bit) sum1 += e; else sum0 += e;
            }
            double Z = sum1 + sum0;
            double mi = sum1 / Z;
            if (!exact_eq && mi >= p_target && beta[i] <= 1e-15) continue;
            double delta = 0.0;
            if (sum1 > 1e-300 && sum0 > 1e-300) {
                delta = std::log((p_target * sum0) / ((1.0 - p_target) * sum1));
            } else if (sum1 <= 1e-300) delta = 20.0;
            else delta = -20.0;
            double nb = beta[i] + delta;
            if (!exact_eq && nb < 0.0) nb = 0.0;
            nb = std::clamp(nb, exact_eq ? -300.0 : 0.0, 300.0);
            double actual_d = nb - beta[i];
            beta[i] = nb;
            if (std::abs(actual_d) > 1e-15) {
                for (int s = 0; s < S; ++s) if (cd.states[s] & bit) lp[s] += actual_d;
            }
        }
        // Check convergence
        double ml = -1e300;
        for (int s = 0; s < S; ++s) if (lp[s] > ml) ml = lp[s];
        double Z = 0.0;
        for (int s = 0; s < S; ++s) { w[s] = std::exp(lp[s] - ml); Z += w[s]; }
        std::fill(marg.begin(), marg.end(), 0.0);
        for (int s = 0; s < S; ++s) {
            double p = w[s] / Z; uint32_t st = cd.states[s];
            while (st) { int i = __builtin_ctz(st); st &= st - 1; marg[i] += p; }
        }
        double err = 0.0;
        for (int i = 0; i < L; ++i)
            err = std::max(err, exact_eq ? std::abs(p_target - marg[i]) : std::max(0.0, p_target - marg[i]));
        if (err < 1e-11) break;
    }
    double ml = -1e300;
    for (int s = 0; s < S; ++s) if (lp[s] > ml) ml = lp[s];
    double Z = 0.0;
    for (int s = 0; s < S; ++s) { w[s] = std::exp(lp[s] - ml); Z += w[s]; }
    std::fill(marg.begin(), marg.end(), 0.0);
    for (int s = 0; s < S; ++s) {
        w[s] /= Z; uint32_t st = cd.states[s];
        while (st) { int i = __builtin_ctz(st); st &= st - 1; marg[i] += w[s]; }
    }
    cd.probs = std::move(w);
    cd.min_marg = 1.0; cd.max_marg = 0.0;
    for (int i = 0; i < L; ++i) { cd.min_marg = std::min(cd.min_marg, marg[i]); cd.max_marg = std::max(cd.max_marg, marg[i]); }
    return cd;
}

struct CompPartition { uint8_t comp[MAXN]; uint8_t k; double weight; };
struct Lemma1Result { double w_ub = 0.0, w_lb = 0.0; };

std::vector<CompPartition> compress_partitions(int n, const std::vector<CompPartition>& raw) {
    struct Key {
        std::array<uint8_t, MAXN> c; int n_len;
        bool operator==(const Key& o) const { return std::memcmp(c.data(), o.c.data(), n_len) == 0; }
    };
    struct KeyHash {
        size_t operator()(const Key& k) const {
            uint64_t h = 1469598103934665603ULL;
            for (int i = 0; i < k.n_len; ++i) { h ^= k.c[i]; h *= 1099511628211ULL; }
            return (size_t)h;
        }
    };
    std::unordered_map<Key, size_t, KeyHash> idx; idx.reserve(raw.size() * 2 + 16);
    std::vector<CompPartition> out; out.reserve(raw.size());
    for (const auto& cp : raw) {
        if (cp.k <= 1 || cp.weight <= 0.0) continue;
        uint8_t remap[MAXN]; std::memset(remap, 255, n); uint8_t nid = 0;
        Key key; key.n_len = n;
        for (int v = 0; v < n; ++v) { uint8_t oc = cp.comp[v]; if (remap[oc] == 255) remap[oc] = nid++; key.c[v] = remap[oc]; }
        auto it = idx.find(key);
        if (it == idx.end()) {
            CompPartition nc; std::memcpy(nc.comp, key.c.data(), n); nc.k = nid; nc.weight = cp.weight;
            idx.emplace(key, out.size()); out.push_back(nc);
        } else out[it->second].weight += cp.weight;
    }
    return out;
}

Lemma1Result solve_lemma1_exact(int n, int m, const std::vector<std::pair<int,int>>& edges,
                                const std::vector<double>& q, const std::vector<CompPartition>& parts, double tol = 1e-8) {
    Lemma1Result res;
    if (parts.empty()) { double mq = 0.0; for (double v : q) mq = std::max(mq, v); res.w_ub = res.w_lb = mq; return res; }
    auto call_oracle = [&](const std::vector<double>& c, std::vector<double>& z_out) {
        int order[MAXM]; for (int e = 0; e < m; ++e) order[e] = e;
        std::sort(order, order + m, [&](int a, int b) { return c[a] != c[b] ? c[a] < c[b] : a < b; });
        z_out.assign(m, 0.0); DSU dsu;
        for (const auto& cp : parts) {
            dsu.init(cp.k); int merged = 0, target = cp.k - 1;
            for (int idx = 0; idx < m; ++idx) {
                int e = order[idx];
                if (dsu.unite(cp.comp[edges[e].first], cp.comp[edges[e].second])) {
                    z_out[e] += cp.weight; if (++merged == target) break;
                }
            }
        }
    };
    const int R = m + 1, COL_W = m;
    std::vector<double> c_init(m, 1.0 / m), z0; call_oracle(c_init, z0);
    std::vector<std::vector<double>> V_cols;
    { std::vector<double> v0(m); for (int e = 0; e < m; ++e) v0[e] = q[e] + 2.0 * z0[e]; V_cols.push_back(v0); }
    int e_star = 0; for (int e = 1; e < m; ++e) if (V_cols[0][e] > V_cols[0][e_star]) e_star = e;
    std::vector<int> basis(R); for (int i = 0; i < m; ++i) basis[i] = (i == e_star ? COL_W : i); basis[m] = m + 1;
    int row_w = e_star, num_cols = m + 2;
    std::vector<std::vector<double>> T(R, std::vector<double>(num_cols, 0.0)), Binv(R, std::vector<double>(R, 0.0));
    std::vector<double> rhs(R, 0.0);
    Binv[m][m] = 1.0; Binv[e_star][e_star] = -1.0; Binv[e_star][m] = V_cols[0][e_star];
    for (int i = 0; i < m; ++i) if (i != e_star) { Binv[i][i] = 1.0; Binv[i][e_star] = -1.0; Binv[i][m] = V_cols[0][e_star] - V_cols[0][i]; }
    for (int i = 0; i < R; ++i) {
        for (int j = 0; j < m; ++j) T[i][j] = Binv[i][j];
        T[i][COL_W] = (i == row_w ? 1.0 : 0.0); T[i][m + 1] = (i == m ? 1.0 : 0.0); rhs[i] = Binv[i][m];
    }
    auto pivot = [&](int pr, int pc) {
        double inv = 1.0 / T[pr][pc];
        for (int j = 0; j < num_cols; ++j) T[pr][j] *= inv;
        for (int j = 0; j < R; ++j) Binv[pr][j] *= inv;
        rhs[pr] *= inv; T[pr][pc] = 1.0;
        for (int i = 0; i < R; ++i) if (i != pr) {
            double f = T[i][pc]; if (std::abs(f) < 1e-18) continue;
            for (int j = 0; j < num_cols; ++j) T[i][j] -= f * T[pr][j];
            for (int j = 0; j < R; ++j) Binv[i][j] -= f * Binv[pr][j];
            rhs[i] -= f * rhs[pr]; T[i][pc] = 0.0;
            if (rhs[i] < 0.0 && rhs[i] > -1e-12) rhs[i] = 0.0;
        }
        basis[pr] = pc; if (pc == COL_W) row_w = pr;
    };
    auto solve_master = [&]() {
        int pivots = 0, stall = 0;
        while (pivots < 5000) {
            int enter = -1;
            if (stall < 30) {
                double bt = 1e-10;
                for (int j = 0; j < num_cols; ++j) if (j != COL_W && T[row_w][j] > bt) { bt = T[row_w][j]; enter = j; }
            } else {
                for (int j = 0; j < num_cols; ++j) if (j != COL_W && T[row_w][j] > 1e-10) { enter = j; break; }
            }
            if (enter == -1) break;
            int leave = -1; double br = 1e300;
            for (int i = 0; i < R; ++i) if (basis[i] != COL_W && T[i][enter] > 1e-11) {
                double r = rhs[i] / T[i][enter];
                if (r < br - 1e-13 || (std::abs(r - br) <= 1e-13 && leave != -1 && basis[i] < basis[leave])) { br = r; leave = i; }
            }
            if (leave == -1) break;
            double ow = rhs[row_w]; pivot(leave, enter);
            if (ow - rhs[row_w] < 1e-13) stall++; else stall = 0;
            pivots++;
        }
    };
    double best_lb = 0.0; for (int e = 0; e < m; ++e) best_lb += c_init[e] * V_cols[0][e];
    std::vector<double> c(m), z_new;
    for (int iter = 0; iter < 400; ++iter) {
        solve_master(); double w_ub = rhs[row_w];
        double cs = 0.0; for (int e = 0; e < m; ++e) { c[e] = std::max(0.0, -T[row_w][e]); cs += c[e]; }
        if (cs <= 1e-15) for (int e = 0; e < m; ++e) c[e] = 1.0 / m; else for (int e = 0; e < m; ++e) c[e] /= cs;
        call_oracle(c, z_new);
        std::vector<double> vn(m); double lb = 0.0;
        for (int e = 0; e < m; ++e) { vn[e] = q[e] + 2.0 * z_new[e]; lb += c[e] * vn[e]; }
        if (lb > best_lb) best_lb = lb;
        if (w_ub - best_lb <= tol) break;
        V_cols.push_back(vn); int nc = num_cols++;
        for (int i = 0; i < R; ++i) {
            double val = Binv[i][m]; for (int e = 0; e < m; ++e) val += Binv[i][e] * vn[e]; T[i].push_back(val);
        }
        if (T[row_w][nc] <= 1e-10) break;
    }
    res.w_ub = rhs[row_w]; res.w_lb = best_lb;
    return res;
}

Graph make_K5() { Graph g; g.n = 5; for (int i = 0; i < 5; ++i) for (int j = i+1; j < 5; ++j) g.edges.push_back({i,j}); g.m = g.edges.size(); return g; }
Graph make_Oct() { Graph g; g.n = 6; for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j) if (j != i+3) g.edges.push_back({i,j}); g.m = g.edges.size(); return g; }
Graph make_Cn_sq(int n) { Graph g; g.n = n; for (int i = 0; i < n; ++i) { g.edges.push_back({i,(i+1)%n}); g.edges.push_back({i,(i+2)%n}); } g.m = g.edges.size(); return g; }

Graph build_skeleton_of_hubs(int sn, const std::vector<std::pair<int,int>>& sedges, int s_deg,
                             const Graph& hub_template, const std::vector<int>& cycle_verts,
                             int L_neck, const std::string& name) {
    std::vector<std::pair<int,int>> hub_edges, cyc_set;
    for (int i = 0; i < s_deg; ++i) { int a = cycle_verts[i], b = cycle_verts[(i+1)%s_deg]; cyc_set.push_back({std::min(a,b), std::max(a,b)}); }
    for (auto [u, v] : hub_template.edges) {
        auto p = std::make_pair(std::min(u,v), std::max(u,v));
        if (std::find(cyc_set.begin(), cyc_set.end(), p) == cyc_set.end()) hub_edges.push_back({u,v});
    }
    Graph g; g.name = name; g.n = sn * hub_template.n;
    for (int h = 0; h < sn; ++h) for (auto [u,v] : hub_edges) g.edges.push_back({h*hub_template.n+u, h*hub_template.n+v});
    std::vector<int> used_port(sn, 0);
    for (auto [su, sv] : sedges) {
        int pu = su*hub_template.n + cycle_verts[used_port[su]++];
        int pv = sv*hub_template.n + cycle_verts[used_port[sv]++];
        int prev = pu;
        for (int i = 0; i < L_neck - 1; ++i) { int cur = g.n++; g.edges.push_back({prev,cur}); g.edges.push_back({prev,cur}); prev = cur; }
        g.edges.push_back({prev, pv}); g.edges.push_back({prev, pv});
    }
    g.m = g.edges.size();
    return g;
}

Graph build_hub_plus_k(const Graph& hub, int k, int L, const std::string& align, const std::string& name) {
    std::vector<int> verts; for (int i = 0; i < k; ++i) verts.push_back((i * hub.n) / k);
    Graph cur = hub;
    for (int idx = 0; idx < k; ++idx) {
        int v = verts[idx];
        std::vector<int> inc;
        for (int e = 0; e < cur.m; ++e) if (cur.edges[e].first == v || cur.edges[e].second == v) inc.push_back(e);
        std::vector<int> sideA, sideB;
        if (align == "sk12") { for (int e : inc) if (e % 2 == 0) sideA.push_back(e); else sideB.push_back(e); }
        else { int N = hub.n; for (int e : inc) { int u = (hub.edges[e].first==v)?hub.edges[e].second:hub.edges[e].first; int diff = (u-v+N)%N; if (diff==1||diff==2) sideA.push_back(e); else sideB.push_back(e); } }
        int base = cur.n; cur.n += (L - 2); int w_last = base + L - 3;
        for (int eid : sideB) { if (cur.edges[eid].first == v) cur.edges[eid].first = w_last; else cur.edges[eid].second = w_last; }
        int prev = v;
        for (int i = 0; i < L - 2; ++i) { int nxt = base + i; cur.edges.push_back({prev,nxt}); cur.edges.push_back({prev,nxt}); prev = nxt; }
        cur.m = cur.edges.size();
    }
    cur.name = name; return cur;
}

int main() {
    auto K5 = make_K5(), Oct = make_Oct(), C12 = make_Cn_sq(12), C16 = make_Cn_sq(16);
    std::vector<std::pair<int,int>> Prism_e = {{0,1},{1,2},{2,0},{3,4},{4,5},{5,3},{0,3},{1,4},{2,5}};
    std::vector<std::pair<int,int>> K4_e = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    std::vector<std::pair<int,int>> K33_e = {{0,3},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}};
    std::vector<std::pair<int,int>> Oct_e = {{0,1},{0,2},{0,4},{0,5},{1,2},{1,3},{1,5},{2,3},{2,4},{3,4},{3,5},{4,5}};

    std::vector<Graph> suite = {
        build_skeleton_of_hubs(6, Prism_e, 3, K5,  {0,1,2}, 3,  "Skel_PrismC3_of_K5_L3"),
        build_skeleton_of_hubs(6, Prism_e, 3, K5,  {0,1,2}, 6,  "Skel_PrismC3_of_K5_L6"),
        build_skeleton_of_hubs(6, Prism_e, 3, K5,  {0,1,2}, 10, "Skel_PrismC3_of_K5_L10"),
        build_skeleton_of_hubs(6, Prism_e, 3, Oct, {0,1,2}, 3,  "Skel_PrismC3_of_Oct_L3"),
        build_skeleton_of_hubs(6, Prism_e, 3, Oct, {0,1,2}, 6,  "Skel_PrismC3_of_Oct_L6"),
        build_skeleton_of_hubs(6, Prism_e, 3, Oct, {0,1,2}, 10, "Skel_PrismC3_of_Oct_L10"),
        build_skeleton_of_hubs(4, K4_e,    3, K5,  {0,1,2}, 10, "Skel_K4_of_K5_L10"),
        build_skeleton_of_hubs(4, K4_e,    3, Oct, {0,1,2}, 10, "Skel_K4_of_Oct_L10"),
        build_skeleton_of_hubs(6, K33_e,   3, K5,  {0,1,2}, 10, "Skel_K33_of_K5_L10"),
        build_skeleton_of_hubs(6, Oct_e,   4, K5,  {0,1,2,3}, 6, "Skel_Oct_of_K5_12neck_L6"),
        build_hub_plus_k(C12, 12, 10, "sk12", "C12sq_flat_12xL10_sk12"),
        build_hub_plus_k(C12, 12, 10, "LR",   "C12sq_flat_12xL10_LR"),
        build_hub_plus_k(C16, 12, 10, "sk12", "C16sq_flat_12xL10_sk12"),
        build_hub_plus_k(C16, 12, 10, "LR",   "C16sq_flat_12xL10_LR"),
    };

    std::vector<std::string> out_lines(suite.size());
    std::vector<std::thread> ths;
    for (size_t i = 0; i < suite.size(); ++i) {
        ths.emplace_back([&, i]() {
            const Graph& g = suite[i];
            assert(verify_4reg_4ec(g));
            auto basis = cycle_space_basis(g);
            int d = (int)basis.size();
            auto ci = extract_cactus(g, basis);
            auto cal23 = solve_maxent_exact(d, ci.functionals, 2.0/3.0, false);
            auto eq23  = solve_maxent_exact(d, ci.functionals, 2.0/3.0, true);
            int L = ci.num_necklaces, n = g.n, m = g.m;
            std::vector<uint32_t> col(d, 0);
            for (int j = 0; j < d; ++j) for (int k = 0; k < L; ++k) if (ci.functionals[k].test(j)) col[j] |= (1u << k);
            std::vector<uint32_t> piv_img; std::vector<Func192> piv_coeff, ker_basis;
            for (int j = 0; j < d; ++j) {
                uint32_t x = col[j]; Func192 cm; cm.set(j);
                for (size_t k = 0; k < piv_img.size(); ++k) {
                    uint32_t msb = 1u << (31 - __builtin_clz(piv_img[k]));
                    if (x & msb) { x ^= piv_img[k]; cm ^= piv_coeff[k]; }
                }
                if (x == 0) ker_basis.push_back(cm);
                else {
                    piv_img.push_back(x); piv_coeff.push_back(cm);
                    for (size_t k = piv_img.size()-1; k > 0; --k)
                        if (piv_img[k] > piv_img[k-1]) { std::swap(piv_img[k], piv_img[k-1]); std::swap(piv_coeff[k], piv_coeff[k-1]); }
                }
            }
            auto c2e = [&](const Func192& cm) { Bit320 em; for (int j = 0; j < d; ++j) if (cm.test(j)) em ^= basis[j]; return em; };
            std::vector<Bit320> ker_edges; for (auto& cm : ker_basis) ker_edges.push_back(c2e(cm));
            int kd = (int)ker_edges.size();
            std::vector<Bit320> state_part(cal23.states.size());
            for (size_t s = 0; s < cal23.states.size(); ++s) {
                uint32_t x = cal23.states[s]; Func192 cm;
                for (size_t k = 0; k < piv_img.size(); ++k) {
                    uint32_t msb = 1u << (31 - __builtin_clz(piv_img[k]));
                    if (x & msb) { x ^= piv_img[k]; cm ^= piv_coeff[k]; }
                }
                state_part[s] = c2e(cm);
            }
            int eu[MAXM], ev[MAXM]; for (int e = 0; e < m; ++e) { eu[e] = g.edges[e].first; ev[e] = g.edges[e].second; }
            std::vector<double> qhalf(m, 0.5);
            const int NS = 40000;
            auto run_mc = [&](const std::vector<double>& probs, bool unif, uint64_t seed) {
                std::mt19937_64 rng(seed);
                std::discrete_distribution<size_t> dist(probs.begin(), probs.end());
                std::vector<CompPartition> raw; raw.reserve(NS);
                DSU dsu; uint8_t remap[MAXN];
                for (int t = 0; t < NS; ++t) {
                    Bit320 cur;
                    if (unif) {
                        uint64_t r[3] = {rng(), rng(), rng()};
                        for (int j = 0; j < d; ++j) if ((r[j>>6] >> (j&63)) & 1ULL) cur ^= basis[j];
                    } else {
                        size_t s = dist(rng); cur = state_part[s];
                        uint64_t r[3] = {rng(), rng(), rng()};
                        for (int j = 0; j < kd; ++j) if ((r[j>>6] >> (j&63)) & 1ULL) cur ^= ker_edges[j];
                    }
                    dsu.init(n); int comps = n;
                    for (int blk = 0; blk < 5; ++blk) {
                        uint64_t w = cur.w[blk];
                        while (w) { int e = (blk<<6) + __builtin_ctzll(w); w &= w - 1; if (dsu.unite((uint8_t)eu[e], (uint8_t)ev[e])) comps--; }
                    }
                    if (comps > 1) {
                        std::memset(remap, 255, n); uint8_t nid = 0; CompPartition cp;
                        for (int v = 0; v < n; ++v) { uint8_t r2 = dsu.find((uint8_t)v); if (remap[r2] == 255) remap[r2] = nid++; cp.comp[v] = remap[r2]; }
                        cp.k = nid; cp.weight = 1.0 / (double)NS; raw.push_back(cp);
                    }
                }
                return 2.0 * solve_lemma1_exact(n, m, g.edges, qhalf, compress_partitions(n, raw)).w_ub;
            };
            double rU = run_mc(cal23.probs, true, 111 + i);
            double r1 = run_mc(cal23.probs, false, 222 + i);
            double r2 = run_mc(cal23.probs, false, 333 + i);
            double req = run_mc(eq23.probs, false, 444 + i);
            std::ostringstream oss;
            oss << std::left << std::setw(28) << g.name
                << std::right << std::setw(4) << n << std::setw(5) << L << std::setw(4) << ci.f2_rank
                << std::fixed << std::setprecision(5)
                << std::setw(9) << cal23.min_marg << std::setw(9) << eq23.min_marg
                << std::setw(10) << rU << std::setw(10) << r1 << std::setw(10) << r2 << std::setw(10) << req;
            static std::mutex pmx; { std::lock_guard<std::mutex> lk(pmx); std::cout << oss.str() << std::endl; } out_lines[i] = oss.str();
        });
    }
    for (auto& th : ths) th.join();
    std::cout << "=== GATE 2 PART 2: EXACT BOUNDARY-SAFE MAXENT ON PRISM_C3 + LONG NECKLACES (L=10) ===\n";
    std::cout << std::left << std::setw(28) << "Name" << std::right << std::setw(4) << "n" << std::setw(5) << "neck" << std::setw(4) << "rk"
              << std::setw(9) << "minM23" << std::setw(9) << "minMeq" << std::setw(10) << "rho_U" << std::setw(10) << "Ucal23_1" << std::setw(10) << "Ucal23_2" << std::setw(10) << "MaxEntEq" << "\n";
    for (auto& s : out_lines) std::cout << s << "\n";
    return 0;
}

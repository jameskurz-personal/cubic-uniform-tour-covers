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

static constexpr int MAXN = 128;
static constexpr int MAXM = 256;

struct Bit256 {
    uint64_t w[4] = {0, 0, 0, 0};
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline Bit256 operator^(const Bit256& o) const {
        return {{w[0]^o.w[0], w[1]^o.w[1], w[2]^o.w[2], w[3]^o.w[3]}};
    }
    inline Bit256& operator^=(const Bit256& o) {
        w[0]^=o.w[0]; w[1]^=o.w[1]; w[2]^=o.w[2]; w[3]^=o.w[3]; return *this;
    }
};

struct Graph {
    std::string name;
    std::string family;
    int n = 0, m = 0;
    int target_k_neck = 0;
    std::vector<std::pair<int,int>> edges;
};

struct DSU {
    uint8_t p[MAXN];
    inline void init(int k) { for (int i = 0; i < k; ++i) p[i] = (uint8_t)i; }
    inline uint8_t find(uint8_t x) {
        while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; }
        return x;
    }
    inline bool unite(uint8_t a, uint8_t b) {
        a = find(a); b = find(b);
        if (a == b) return false;
        p[a] = b; return true;
    }
};

// Verify loopless, 4-regular, 4-edge-connected (exact max-flow from v=0 to every v=1..n-1)
bool verify_4reg_4ec(const Graph& g) {
    int n = g.n;
    if (n > MAXN || (int)g.edges.size() > MAXM) return false;
    std::vector<int> deg(n, 0);
    std::vector<std::vector<int>> cap0(n, std::vector<int>(n, 0));
    for (auto [u, v] : g.edges) {
        if (u == v || u < 0 || v < 0 || u >= n || v >= n) return false;
        deg[u]++; deg[v]++;
        cap0[u][v]++; cap0[v][u]++;
    }
    for (int i = 0; i < n; ++i) if (deg[i] != 4) return false;
    for (int t = 1; t < n; ++t) {
        auto cap = cap0;
        int flow = 0;
        std::vector<int> par(n), q(n);
        while (flow < 4) {
            std::fill(par.begin(), par.end(), -1);
            par[0] = 0; int h = 0, tl = 0; q[tl++] = 0;
            bool ok = false;
            while (h < tl && !ok) {
                int u = q[h++];
                for (int v = 0; v < n; ++v) {
                    if (par[v] == -1 && cap[u][v] > 0) {
                        par[v] = u;
                        if (v == t) { ok = true; break; }
                        q[tl++] = v;
                    }
                }
            }
            if (!ok) return false;
            for (int c = t; c != 0; c = par[c]) { cap[par[c]][c]--; cap[c][par[c]]++; }
            flow++;
        }
    }
    return true;
}

std::vector<Bit256> cycle_space_basis(const Graph& g) {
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
        for (auto [v, e] : adj[u]) {
            if (par[v] == -1) {
                par[v] = u; pe[v] = e; depth[v] = depth[u] + 1;
                in_tree[e] = true; q.push_back(v);
            }
        }
    }
    std::vector<Bit256> basis;
    for (int e = 0; e < m; ++e) {
        if (in_tree[e]) continue;
        Bit256 cyc; cyc.set(e);
        int u = g.edges[e].first, v = g.edges[e].second;
        while (depth[u] > depth[v]) { cyc.set(pe[u]); u = par[u]; }
        while (depth[v] > depth[u]) { cyc.set(pe[v]); v = par[v]; }
        while (u != v) { cyc.set(pe[u]); u = par[u]; cyc.set(pe[v]); v = par[v]; }
        basis.push_back(cyc);
    }
    return basis;
}

// 128-bit functional key (supports d up to 128!)
struct Func128 {
    uint64_t lo = 0, hi = 0;
    bool operator==(const Func128& o) const { return lo == o.lo && hi == o.hi; }
    bool operator<(const Func128& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
    bool is_zero() const { return lo == 0 && hi == 0; }
    Func128 operator^(const Func128& o) const { return {lo ^ o.lo, hi ^ o.hi}; }
    Func128& operator^=(const Func128& o) { lo ^= o.lo; hi ^= o.hi; return *this; }
    inline void set(int b) { if (b < 64) lo |= (1ULL << b); else hi |= (1ULL << (b - 64)); }
    inline bool test(int b) const { return b < 64 ? ((lo >> b) & 1ULL) : ((hi >> (b - 64)) & 1ULL); }
    int msb() const {
        if (hi) return 64 + (63 - __builtin_clzll(hi));
        if (lo) return 63 - __builtin_clzll(lo);
        return -1;
    }
};

struct Func128Hash {
    size_t operator()(const Func128& f) const {
        return (size_t)(f.lo * 0x9e3779b97f4a7c15ULL ^ (f.hi * 0xbf58476d1ce4e5b9ULL));
    }
};

struct CactusInfo {
    int num_digons = 0;
    int num_necklaces = 0;
    int f2_rank = 0;
    std::vector<Func128> functionals;
    std::vector<int> lengths;
};

CactusInfo extract_cactus(const Graph& g, const std::vector<Bit256>& basis) {
    CactusInfo info;
    int d = (int)basis.size(), m = g.m;
    assert(d <= 128);
    std::map<std::pair<int,int>, int> ec;
    for (int e = 0; e < m; ++e) ec[{std::min(g.edges[e].first, g.edges[e].second), std::max(g.edges[e].first, g.edges[e].second)}]++;
    for (auto& [uv, cnt] : ec) if (cnt >= 2) info.num_digons++;

    std::vector<Func128> c(m);
    for (int j = 0; j < d; ++j)
        for (int e = 0; e < m; ++e)
            if (basis[j].test(e)) c[e].set(j);

    std::unordered_map<Func128, int, Func128Hash> cnts;
    cnts.reserve(m * m);
    for (int e1 = 0; e1 < m; ++e1)
        for (int e2 = e1 + 1; e2 < m; ++e2)
            cnts[c[e1] ^ c[e2]]++;

    std::vector<std::pair<int, Func128>> items;
    for (auto& [h, cnt] : cnts) if (cnt >= 3 && !h.is_zero()) items.push_back({cnt, h});
    std::sort(items.begin(), items.end(), [](const auto& a, const auto& b) {
        if (a.first != b.first) return a.first > b.first;
        return a.second < b.second;
    });
    for (auto& [len, h] : items) { info.functionals.push_back(h); info.lengths.push_back(len); }
    info.num_necklaces = (int)info.functionals.size();

    std::vector<Func128> piv;
    for (auto h : info.functionals) {
        Func128 x = h;
        for (auto& p : piv) { int b = p.msb(); if (x.test(b)) x ^= p; }
        if (!x.is_zero()) {
            piv.push_back(x);
            std::sort(piv.begin(), piv.end(), [](const Func128& a, const Func128& b) { return a.msb() > b.msb(); });
        }
    }
    info.f2_rank = (int)piv.size();
    return info;
}

// Lemma 1 Exact Solver (supports MAXN=128, MAXM=256!)
struct CompPartition {
    uint8_t comp[MAXN];
    uint8_t k;
    double weight;
};

struct Lemma1Result {
    double w_ub = 0.0, w_lb = 0.0, best_part_ratio = 0.0;
    int best_num_parts = 0, best_cut_m = 0;
    bool converged = true;
};

std::vector<CompPartition> compress_partitions(int n, const std::vector<CompPartition>& raw) {
    struct Key {
        std::array<uint8_t, MAXN> c;
        int n_len;
        bool operator==(const Key& o) const { return std::memcmp(c.data(), o.c.data(), n_len) == 0; }
    };
    struct KeyHash {
        size_t operator()(const Key& k) const {
            uint64_t h = 1469598103934665603ULL;
            for (int i = 0; i < k.n_len; ++i) { h ^= k.c[i]; h *= 1099511628211ULL; }
            return (size_t)h;
        }
    };
    std::unordered_map<Key, size_t, KeyHash> idx;
    idx.reserve(raw.size() * 2 + 16);
    std::vector<CompPartition> out;
    out.reserve(raw.size());
    for (const auto& cp : raw) {
        if (cp.k <= 1 || cp.weight <= 0.0) continue;
        uint8_t remap[MAXN]; std::memset(remap, 255, n); uint8_t nid = 0;
        Key key; key.n_len = n;
        for (int v = 0; v < n; ++v) {
            uint8_t oc = cp.comp[v];
            if (remap[oc] == 255) remap[oc] = nid++;
            key.c[v] = remap[oc];
        }
        auto it = idx.find(key);
        if (it == idx.end()) {
            CompPartition nc; std::memcpy(nc.comp, key.c.data(), n);
            nc.k = nid; nc.weight = cp.weight;
            idx.emplace(key, out.size()); out.push_back(nc);
        } else {
            out[it->second].weight += cp.weight;
        }
    }
    return out;
}

double eval_partition_ratio(int n, int m, const std::vector<std::pair<int,int>>& edges,
                            const std::vector<double>& q, const std::vector<CompPartition>& parts,
                            const uint8_t* part_id, int num_parts, int& out_cut_m) {
    int cut_m = 0; double q_sum = 0.0;
    for (int e = 0; e < m; ++e) {
        if (part_id[edges[e].first] != part_id[edges[e].second]) { cut_m++; q_sum += q[e]; }
    }
    out_cut_m = cut_m;
    if (cut_m == 0 || num_parts <= 1) return 0.0;
    DSU dsu; double exp_def = 0.0;
    for (const auto& cp : parts) {
        dsu.init(num_parts);
        uint8_t first_part[MAXN]; std::memset(first_part, 255, cp.k);
        int comps = num_parts;
        for (int v = 0; v < n; ++v) {
            uint8_t c = cp.comp[v], pv = part_id[v];
            if (first_part[c] == 255) first_part[c] = pv;
            else if (dsu.unite(first_part[c], pv)) { if (--comps == 1) break; }
        }
        if (comps > 1) exp_def += cp.weight * (double)(comps - 1);
    }
    return (q_sum + 2.0 * exp_def) / (double)cut_m;
}

Lemma1Result solve_lemma1_exact(int n, int m, const std::vector<std::pair<int,int>>& edges,
                                const std::vector<double>& q, const std::vector<CompPartition>& parts,
                                double tol = 1e-8) {
    Lemma1Result res;
    if (parts.empty()) {
        double mq = 0.0; for (double v : q) mq = std::max(mq, v);
        res.w_ub = res.w_lb = mq; return res;
    }
    auto call_oracle = [&](const std::vector<double>& c, std::vector<double>& z_out) {
        int order[MAXM];
        for (int e = 0; e < m; ++e) order[e] = e;
        std::sort(order, order + m, [&](int a, int b) { return c[a] != c[b] ? c[a] < c[b] : a < b; });
        z_out.assign(m, 0.0);
        DSU dsu;
        for (const auto& cp : parts) {
            dsu.init(cp.k); int merged = 0, target = cp.k - 1;
            for (int idx = 0; idx < m; ++idx) {
                int e = order[idx];
                if (dsu.unite(cp.comp[edges[e].first], cp.comp[edges[e].second])) {
                    z_out[e] += cp.weight;
                    if (++merged == target) break;
                }
            }
        }
    };
    const int R = m + 1, COL_W = m;
    std::vector<double> c_init(m, 1.0 / m), z0;
    call_oracle(c_init, z0);
    std::vector<std::vector<double>> V_cols;
    { std::vector<double> v0(m); for (int e = 0; e < m; ++e) v0[e] = q[e] + 2.0 * z0[e]; V_cols.push_back(v0); }
    int e_star = 0;
    for (int e = 1; e < m; ++e) if (V_cols[0][e] > V_cols[0][e_star]) e_star = e;
    std::vector<int> basis(R);
    for (int i = 0; i < m; ++i) basis[i] = (i == e_star ? COL_W : i);
    basis[m] = m + 1;
    int row_w = e_star, num_cols = m + 2;
    std::vector<std::vector<double>> T(R, std::vector<double>(num_cols, 0.0));
    std::vector<double> rhs(R, 0.0);
    std::vector<std::vector<double>> Binv(R, std::vector<double>(R, 0.0));
    Binv[m][m] = 1.0; Binv[e_star][e_star] = -1.0; Binv[e_star][m] = V_cols[0][e_star];
    for (int i = 0; i < m; ++i) {
        if (i == e_star) continue;
        Binv[i][i] = 1.0; Binv[i][e_star] = -1.0; Binv[i][m] = V_cols[0][e_star] - V_cols[0][i];
    }
    for (int i = 0; i < R; ++i) {
        for (int j = 0; j < m; ++j) T[i][j] = Binv[i][j];
        T[i][COL_W] = (i == row_w ? 1.0 : 0.0);
        T[i][m + 1] = (i == m ? 1.0 : 0.0);
        rhs[i] = Binv[i][m];
    }
    auto pivot = [&](int pr, int pc) {
        double inv = 1.0 / T[pr][pc];
        for (int j = 0; j < num_cols; ++j) T[pr][j] *= inv;
        for (int j = 0; j < R; ++j) Binv[pr][j] *= inv;
        rhs[pr] *= inv; T[pr][pc] = 1.0;
        for (int i = 0; i < R; ++i) {
            if (i == pr) continue;
            double f = T[i][pc]; if (std::abs(f) < 1e-18) continue;
            for (int j = 0; j < num_cols; ++j) T[i][j] -= f * T[pr][j];
            for (int j = 0; j < R; ++j) Binv[i][j] -= f * Binv[pr][j];
            rhs[i] -= f * rhs[pr]; T[i][pc] = 0.0;
            if (rhs[i] < 0.0 && rhs[i] > -1e-12) rhs[i] = 0.0;
        }
        basis[pr] = pc;
        if (pc == COL_W) row_w = pr;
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
            for (int i = 0; i < R; ++i) {
                if (basis[i] == COL_W) continue;
                double a = T[i][enter];
                if (a > 1e-11) {
                    double r = rhs[i] / a;
                    if (r < br - 1e-13 || (std::abs(r - br) <= 1e-13 && leave != -1 && basis[i] < basis[leave])) { br = r; leave = i; }
                }
            }
            if (leave == -1) break;
            double ow = rhs[row_w]; pivot(leave, enter);
            if (ow - rhs[row_w] < 1e-13) stall++; else stall = 0;
            pivots++;
        }
    };
    double best_lb = 0.0;
    std::vector<double> best_c(m, 1.0 / m), c(m), z_new;
    for (int e = 0; e < m; ++e) best_lb += c_init[e] * V_cols[0][e];
    double w_ub = rhs[row_w];
    for (int iter = 0; iter < 400; ++iter) {
        solve_master(); w_ub = rhs[row_w];
        double cs = 0.0;
        for (int e = 0; e < m; ++e) { c[e] = std::max(0.0, -T[row_w][e]); cs += c[e]; }
        if (cs <= 1e-15) for (int e = 0; e < m; ++e) c[e] = 1.0 / m;
        else for (int e = 0; e < m; ++e) c[e] /= cs;
        call_oracle(c, z_new);
        std::vector<double> vn(m); double lb = 0.0;
        for (int e = 0; e < m; ++e) { vn[e] = q[e] + 2.0 * z_new[e]; lb += c[e] * vn[e]; }
        if (lb > best_lb) { best_lb = lb; best_c = c; }
        if (w_ub - best_lb <= tol) break;
        V_cols.push_back(vn); int nc = num_cols++;
        for (int i = 0; i < R; ++i) {
            double val = Binv[i][m];
            for (int e = 0; e < m; ++e) val += Binv[i][e] * vn[e];
            T[i].push_back(val);
        }
        if (T[row_w][nc] <= 1e-10) break;
    }
    res.w_ub = rhs[row_w]; res.w_lb = best_lb;
    // Extract best threshold partition from best_c
    std::vector<double> thr;
    for (double v : best_c) thr.push_back(v);
    std::sort(thr.begin(), thr.end());
    thr.erase(std::unique(thr.begin(), thr.end(), [](double a, double b){ return std::abs(a-b) < 1e-12; }), thr.end());
    DSU dsu;
    for (double t : thr) {
        dsu.init(n);
        for (int e = 0; e < m; ++e) if (best_c[e] <= t + 1e-13) dsu.unite((uint8_t)edges[e].first, (uint8_t)edges[e].second);
        uint8_t pid[MAXN], rmap[MAXN]; std::memset(rmap, 255, n); int np = 0;
        for (int v = 0; v < n; ++v) { uint8_t r = dsu.find((uint8_t)v); if (rmap[r] == 255) rmap[r] = (uint8_t)np++; pid[v] = rmap[r]; }
        if (np <= 1) continue;
        int cm = 0;
        double rat = eval_partition_ratio(n, m, edges, q, parts, pid, np, cm);
        if (rat > res.best_part_ratio) { res.best_part_ratio = rat; res.best_num_parts = np; res.best_cut_m = cm; }
    }
    return res;
}

// Solve MaxEnt over V_par for L <= 32 functionals (r <= 18 exact state space, else exact factorized or Gibbs/MCMC?
// Notice: for our constructions, L <= 20 and r <= 16 -> 2^r <= 65536 states, 100% EXACT MaxEnt in milliseconds!)
struct CalDist {
    std::vector<uint32_t> states;
    std::vector<double> probs;
    double min_marg = 1.0, max_marg = 1.0;
    int r = 0;
};

CalDist solve_maxent_cal(int d, const std::vector<Func128>& funcs, double p_target, bool exact_eq) {
    CalDist cd;
    int L = (int)funcs.size();
    assert(L <= 30);
    if (L == 0) { cd.states = {0}; cd.probs = {1.0}; cd.r = 0; return cd; }
    std::vector<uint32_t> gen, piv;
    for (int j = 0; j < d; ++j) {
        uint32_t im = 0;
        for (int i = 0; i < L; ++i) if (funcs[i].test(j)) im |= (1u << i);
        uint32_t x = im;
        for (uint32_t p : piv) { uint32_t msb = 1u << (31 - __builtin_clz(p)); if (x & msb) x ^= p; }
        if (x != 0) { piv.push_back(x); std::sort(piv.begin(), piv.end(), std::greater<uint32_t>()); gen.push_back(im); }
    }
    int r = (int)gen.size();
    cd.r = r;
    assert(r <= 20);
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
    std::vector<double> beta(L, 0.5), w(S), marg(L);
    for (int it = 0; it < 1500; ++it) {
        double ml = -1e300;
        for (int s = 0; s < S; ++s) {
            double lp = 0.0; uint32_t st = cd.states[s];
            while (st) { int i = __builtin_ctz(st); st &= st - 1; lp += beta[i]; }
            w[s] = lp; if (lp > ml) ml = lp;
        }
        double Z = 0.0;
        for (int s = 0; s < S; ++s) { w[s] = std::exp(w[s] - ml); Z += w[s]; }
        std::fill(marg.begin(), marg.end(), 0.0);
        for (int s = 0; s < S; ++s) {
            double p = w[s] / Z; uint32_t st = cd.states[s];
            while (st) { int i = __builtin_ctz(st); st &= st - 1; marg[i] += p; }
        }
        double err = 0.0;
        for (int i = 0; i < L; ++i) {
            err = std::max(err, exact_eq ? std::abs(p_target - marg[i]) : std::max(0.0, p_target - marg[i]));
        }
        if (err < 1e-11) break;
        for (int i = 0; i < L; ++i) {
            double mi = std::clamp(marg[i], 1e-14, 1.0 - 1e-14);
            beta[i] += 0.5 * std::log((p_target * (1.0 - mi)) / ((1.0 - p_target) * mi));
            if (!exact_eq && beta[i] < 0.0) beta[i] = 0.0;
            beta[i] = std::clamp(beta[i], exact_eq ? -30.0 : 0.0, 30.0);
        }
    }
    double ml = -1e300;
    for (int s = 0; s < S; ++s) {
        double lp = 0.0; uint32_t st = cd.states[s];
        while (st) { int i = __builtin_ctz(st); st &= st - 1; lp += beta[i]; }
        w[s] = lp; if (lp > ml) ml = lp;
    }
    double Z = 0.0;
    for (int s = 0; s < S; ++s) { w[s] = std::exp(w[s] - ml); Z += w[s]; }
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

struct EvalOut {
    std::string name, family;
    int n, m, dig, neck, rk, target_k;
    bool exact;
    double min_m23, max_m23, min_meq, max_meq;
    double rho_U;
    double rho_cal23_s1, rho_cal23_s2;
    double rho_eq23;
    int p23_parts, p23_cutm;
};

EvalOut eval_graph(const Graph& g) {
    assert(verify_4reg_4ec(g));
    EvalOut eo;
    eo.name = g.name; eo.family = g.family; eo.n = g.n; eo.m = g.m; eo.target_k = g.target_k_neck;
    auto basis = cycle_space_basis(g);
    int d = (int)basis.size();
    auto ci = extract_cactus(g, basis);
    eo.dig = ci.num_digons; eo.neck = ci.num_necklaces; eo.rk = ci.f2_rank;

    auto cal23 = solve_maxent_cal(d, ci.functionals, 2.0/3.0, false);
    auto eq23  = solve_maxent_cal(d, ci.functionals, 2.0/3.0, true);
    eo.min_m23 = cal23.min_marg; eo.max_m23 = cal23.max_marg;
    eo.min_meq = eq23.min_marg;  eo.max_meq = eq23.max_marg;

    int n = g.n, m = g.m;
    int eu[MAXM], ev[MAXM];
    for (int e = 0; e < m; ++e) { eu[e] = g.edges[e].first; ev[e] = g.edges[e].second; }
    std::vector<double> qhalf(m, 0.5);

    if (d <= 21) {
        eo.exact = true;
        uint64_t total = 1ULL << d;
        double coset_sz = (double)(1ULL << (d - ci.f2_rank));
        std::unordered_map<uint32_t, double> p23, peq;
        for (size_t s = 0; s < cal23.states.size(); ++s) {
            p23[cal23.states[s]] = cal23.probs[s];
            peq[eq23.states[s]] = eq23.probs[s];
        }
        std::vector<uint32_t> b_img(d, 0);
        for (int j = 0; j < d; ++j)
            for (int i = 0; i < ci.num_necklaces; ++i)
                if (ci.functionals[i].test(j)) b_img[j] |= (1u << i);

        struct Key {
            std::array<uint8_t, 32> c; int nl;
            bool operator==(const Key& o) const { return std::memcmp(c.data(), o.c.data(), nl) == 0; }
        };
        struct KeyHash {
            size_t operator()(const Key& k) const {
                uint64_t h = 1469598103934665603ULL;
                for (int i = 0; i < k.nl; ++i) { h ^= k.c[i]; h *= 1099511628211ULL; }
                return (size_t)h;
            }
        };
        std::unordered_map<Key, uint32_t, KeyHash> k2id;
        std::vector<std::array<uint8_t, 32>> pcomps;
        std::vector<uint8_t> pk;
        std::vector<double> pwU, pw23, pweq;

        Bit256 cur; uint32_t st = 0;
        DSU dsu; uint8_t remap[MAXN];
        for (uint64_t idx = 0; idx < total; ++idx) {
            if (idx > 0) { int b = __builtin_ctzll(idx); cur ^= basis[b]; st ^= b_img[b]; }
            dsu.init(n); int comps = n;
            for (int blk = 0; blk < 4; ++blk) {
                uint64_t w = cur.w[blk];
                while (w) { int e = (blk << 6) + __builtin_ctzll(w); w &= w - 1; if (dsu.unite((uint8_t)eu[e], (uint8_t)ev[e])) comps--; }
            }
            if (comps <= 1) continue;
            std::memset(remap, 255, n); uint8_t nid = 0;
            Key key; key.nl = n;
            for (int v = 0; v < n; ++v) { uint8_t r2 = dsu.find((uint8_t)v); if (remap[r2] == 255) remap[r2] = nid++; key.c[v] = remap[r2]; }
            auto it = k2id.find(key);
            uint32_t pid;
            if (it == k2id.end()) {
                pid = (uint32_t)pcomps.size(); k2id.emplace(key, pid);
                pcomps.push_back(key.c); pk.push_back(nid);
                pwU.push_back(0.0); pw23.push_back(0.0); pweq.push_back(0.0);
            } else pid = it->second;
            pwU[pid] += 1.0 / (double)total;
            pw23[pid] += p23[st] / coset_sz;
            pweq[pid] += peq[st] / coset_sz;
        }
        auto mk = [&](const std::vector<double>& pw) {
            std::vector<CompPartition> out; out.reserve(pcomps.size());
            for (size_t i = 0; i < pcomps.size(); ++i) if (pw[i] > 1e-16) {
                CompPartition cp; std::memcpy(cp.comp, pcomps[i].data(), n); cp.k = pk[i]; cp.weight = pw[i]; out.push_back(cp);
            }
            return out;
        };
        eo.rho_U = 2.0 * solve_lemma1_exact(n, m, g.edges, qhalf, mk(pwU)).w_ub;
        auto r23 = solve_lemma1_exact(n, m, g.edges, qhalf, mk(pw23));
        eo.rho_cal23_s1 = eo.rho_cal23_s2 = 2.0 * r23.w_ub;
        eo.p23_parts = r23.best_num_parts; eo.p23_cutm = r23.best_cut_m;
        eo.rho_eq23 = 2.0 * solve_lemma1_exact(n, m, g.edges, qhalf, mk(pweq)).w_ub;
    } else {
        eo.exact = false;
        int L = ci.num_necklaces;
        std::vector<uint32_t> col(d, 0);
        for (int j = 0; j < d; ++j)
            for (int i = 0; i < L; ++i) if (ci.functionals[i].test(j)) col[j] |= (1u << i);
        // Gaussian elimination with Func128 coefficient vectors (d <= 128!)
        std::vector<uint32_t> piv_img;
        std::vector<Func128> piv_coeff, ker_basis;
        for (int j = 0; j < d; ++j) {
            uint32_t x = col[j];
            Func128 cm; cm.set(j);
            for (size_t k = 0; k < piv_img.size(); ++k) {
                uint32_t msb = 1u << (31 - __builtin_clz(piv_img[k]));
                if (x & msb) { x ^= piv_img[k]; cm ^= piv_coeff[k]; }
            }
            if (x == 0) ker_basis.push_back(cm);
            else {
                piv_img.push_back(x); piv_coeff.push_back(cm);
                for (size_t k = piv_img.size() - 1; k > 0; --k)
                    if (piv_img[k] > piv_img[k - 1]) { std::swap(piv_img[k], piv_img[k - 1]); std::swap(piv_coeff[k], piv_coeff[k - 1]); }
            }
        }
        auto coeff_to_edges = [&](const Func128& cm) {
            Bit256 em;
            for (int j = 0; j < d; ++j) if (cm.test(j)) em ^= basis[j];
            return em;
        };
        std::vector<Bit256> ker_edges; ker_edges.reserve(ker_basis.size());
        for (auto& cm : ker_basis) ker_edges.push_back(coeff_to_edges(cm));
        int kd = (int)ker_edges.size();

        std::vector<Bit256> state_part(cal23.states.size());
        for (size_t s = 0; s < cal23.states.size(); ++s) {
            uint32_t x = cal23.states[s]; Func128 cm;
            for (size_t k = 0; k < piv_img.size(); ++k) {
                uint32_t msb = 1u << (31 - __builtin_clz(piv_img[k]));
                if (x & msb) { x ^= piv_img[k]; cm ^= piv_coeff[k]; }
            }
            assert(x == 0);
            state_part[s] = coeff_to_edges(cm);
        }

        const int NS = 150000;
        auto sample_law = [&](const std::vector<double>& probs, bool uniform_all, uint64_t seed) {
            std::mt19937_64 rng(seed);
            std::discrete_distribution<size_t> dist(probs.begin(), probs.end());
            std::vector<CompPartition> raw; raw.reserve(NS);
            DSU dsu; uint8_t remap[MAXN];
            for (int t = 0; t < NS; ++t) {
                Bit256 cur;
                if (uniform_all) {
                    uint64_t r0 = rng(), r1 = rng();
                    for (int j = 0; j < d; ++j) {
                        bool bit = (j < 64) ? ((r0 >> j) & 1ULL) : ((r1 >> (j - 64)) & 1ULL);
                        if (bit) cur ^= basis[j];
                    }
                } else {
                    size_t s = dist(rng);
                    cur = state_part[s];
                    uint64_t r0 = rng(), r1 = rng();
                    for (int j = 0; j < kd; ++j) {
                        bool bit = (j < 64) ? ((r0 >> j) & 1ULL) : ((r1 >> (j - 64)) & 1ULL);
                        if (bit) cur ^= ker_edges[j];
                    }
                }
                dsu.init(n); int comps = n;
                for (int blk = 0; blk < 4; ++blk) {
                    uint64_t w = cur.w[blk];
                    while (w) { int e = (blk << 6) + __builtin_ctzll(w); w &= w - 1; if (dsu.unite((uint8_t)eu[e], (uint8_t)ev[e])) comps--; }
                }
                if (comps > 1) {
                    std::memset(remap, 255, n); uint8_t nid = 0;
                    CompPartition cp;
                    for (int v = 0; v < n; ++v) { uint8_t r2 = dsu.find((uint8_t)v); if (remap[r2] == 255) remap[r2] = nid++; cp.comp[v] = remap[r2]; }
                    cp.k = nid; cp.weight = 1.0 / (double)NS;
                    raw.push_back(cp);
                }
            }
            return compress_partitions(n, raw);
        };
        eo.rho_U = 2.0 * solve_lemma1_exact(n, m, g.edges, qhalf, sample_law(cal23.probs, true, 1001 + n * 17)).w_ub;
        auto r23_1 = solve_lemma1_exact(n, m, g.edges, qhalf, sample_law(cal23.probs, false, 2002 + n * 31));
        auto r23_2 = solve_lemma1_exact(n, m, g.edges, qhalf, sample_law(cal23.probs, false, 9999 + n * 73));
        eo.rho_cal23_s1 = 2.0 * r23_1.w_ub;
        eo.rho_cal23_s2 = 2.0 * r23_2.w_ub;
        eo.p23_parts = r23_1.best_num_parts; eo.p23_cutm = r23_1.best_cut_m;
        eo.rho_eq23 = 2.0 * solve_lemma1_exact(n, m, g.edges, qhalf, sample_law(eq23.probs, false, 3003 + n * 41)).w_ub;
    }
    return eo;
}

// === GRAPH BUILDERS ===
Graph make_Cn_sq(int n) {
    Graph g; g.n = n;
    for (int i = 0; i < n; ++i) {
        g.edges.push_back({i, (i + 1) % n});
        g.edges.push_back({i, (i + 2) % n});
    }
    g.m = (int)g.edges.size();
    return g;
}

Graph make_K44() {
    Graph g; g.n = 8;
    for (int i = 0; i < 4; ++i)
        for (int j = 4; j < 8; ++j)
            g.edges.push_back({i, j});
    g.m = (int)g.edges.size();
    return g;
}

Graph make_K5() {
    Graph g; g.n = 5;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            g.edges.push_back({i, j});
    g.m = (int)g.edges.size();
    return g;
}

Graph make_Octahedron() {
    Graph g; g.n = 6;
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j)
            if (j != i + 3) g.edges.push_back({i, j});
    g.m = (int)g.edges.size();
    return g;
}

Graph make_Q4() {
    Graph g; g.n = 16;
    for (int u = 0; u < 16; ++u)
        for (int b = 0; b < 4; ++b) { int v = u ^ (1 << b); if (u < v) g.edges.push_back({u, v}); }
    g.m = (int)g.edges.size();
    return g;
}

Graph make_LPet() {
    std::vector<std::pair<int,int>> pet = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    Graph g; g.n = 15;
    for (int i = 0; i < 15; ++i)
        for (int j = i + 1; j < 15; ++j)
            if (pet[i].first==pet[j].first || pet[i].first==pet[j].second ||
                pet[i].second==pet[j].first || pet[i].second==pet[j].second)
                g.edges.push_back({i, j});
    g.m = (int)g.edges.size();
    return g;
}

// 4-sum a doubled cycle 2C_L onto vertex v of g, splitting v's 4 incident edges into pair A = {idx0, idx1} and pair B = {idx2, idx3}!
// Replaces vertex v with a chain of (L-1) vertices w_0..w_{L-2}, with 2 parallel edges between w_i and w_{i+1},
// pair A incident to w_0, pair B incident to w_{L-2}! (Wait: verify 4-regularity: w_0 gets 2 from A + 2 to w_1 = 4;
// internal w_i get 2+2 = 4; w_{L-2} gets 2 from w_{L-3} + 2 from B = 4! Length of necklace = L bundles!)
Graph attach_necklace_at_vertex(const Graph& g, int v, int L, int pairing_mode, std::mt19937& rng) {
    assert(L >= 3);
    std::vector<int> inc;
    for (int e = 0; e < g.m; ++e) if (g.edges[e].first == v || g.edges[e].second == v) inc.push_back(e);
    assert(inc.size() == 4);

    // Choose which 2 incident edges go to end A (w_0) and which 2 go to end B (w_{L-2})
    // Pairing modes:
    // 0: (0,1) | (2,3)
    // 1: (0,2) | (1,3)
    // 2: (0,3) | (1,2)
    // 3: random
    // 4 (for C_n^2): skip-1 vs skip-2! (neighbors at dist 1 mod n vs dist 2 mod n)
    // 5 (for C_n^2): left {v-2, v-1} vs right {v+1, v+2}!
    int pm = pairing_mode;
    if (pm == 3) pm = rng() % 3;
    std::vector<int> sideA, sideB;
    if (pm == 4 || pm == 5) {
        // Identify neighbor positions relative to v mod g.n (only valid on original C_n^2 vertices before n grows, so pass mod_n!)
        // Handled by caller sorting edges; fallback to 0/1 below
        pm = (pm == 4) ? 0 : 1;
    }
    if (pm == 0) { sideA = {inc[0], inc[1]}; sideB = {inc[2], inc[3]}; }
    else if (pm == 1) { sideA = {inc[0], inc[2]}; sideB = {inc[1], inc[3]}; }
    else { sideA = {inc[0], inc[3]}; sideB = {inc[1], inc[2]}; }

    // Replace v by w_0 (reuses id v) and w_1 .. w_{L-2} (new ids g.n .. g.n + L - 3)
    Graph out = g;
    int base = g.n;
    out.n = g.n + (L - 2);
    int w_last = (L == 2) ? v : (base + L - 3);
    // Redirect sideB edges from v to w_last
    for (int eid : sideB) {
        if (out.edges[eid].first == v) out.edges[eid].first = w_last;
        else out.edges[eid].second = w_last;
    }
    // Add doubled path v == w_1 == ... == w_{L-2}
    int prev = v;
    for (int i = 0; i < L - 2; ++i) {
        int cur = base + i;
        out.edges.push_back({prev, cur});
        out.edges.push_back({prev, cur});
        prev = cur;
    }
    out.m = (int)out.edges.size();
    return out;
}

// Attach k necklaces of length L at k distinct vertices of hub H with specified pairing alignment
Graph build_hub_plus_k_necklaces(const Graph& hub, int k, int L, const std::string& align, int seed, const std::string& name, const std::string& fam) {
    assert(k <= hub.n);
    std::mt19937 rng(seed);
    // Choose k vertices (spread evenly around 0..hub.n-1)
    std::vector<int> verts;
    for (int i = 0; i < k; ++i) verts.push_back((i * hub.n) / k);

    Graph cur = hub;
    for (int idx = 0; idx < k; ++idx) {
        int v = verts[idx];
        // Find 4 incident edges of v in cur
        std::vector<int> inc;
        for (int e = 0; e < cur.m; ++e) if (cur.edges[e].first == v || cur.edges[e].second == v) inc.push_back(e);
        assert(inc.size() == 4);
        std::vector<int> sideA, sideB;
        if (align == "skip1_vs_skip2") {
            // Works on C_N^2 where original edges were added as (i, i+1) then (i, i+2) for i=0..N-1:
            // Even edge indices in hub are skip-1, odd edge indices are skip-2!
            for (int e : inc) { if (e % 2 == 0) sideA.push_back(e); else sideB.push_back(e); }
        } else if (align == "left_vs_right") {
            // Use ORIGINAL hub.edges[e] since edge indices 0..hub.m-1 are preserved!
            int N = hub.n;
            for (int e : inc) {
                int u = (hub.edges[e].first == v) ? hub.edges[e].second : hub.edges[e].first;
                int diff = (u - v + N) % N;
                if (diff == 1 || diff == 2) sideA.push_back(e); else sideB.push_back(e);
            }
        } else if (align == "mode0") {
            sideA = {inc[0], inc[1]}; sideB = {inc[2], inc[3]};
        } else if (align == "mode1") {
            sideA = {inc[0], inc[2]}; sideB = {inc[1], inc[3]};
        } else {
            // random pairing
            int pm = rng() % 3;
            if (pm == 0) { sideA = {inc[0], inc[1]}; sideB = {inc[2], inc[3]}; }
            else if (pm == 1) { sideA = {inc[0], inc[2]}; sideB = {inc[1], inc[3]}; }
            else { sideA = {inc[0], inc[3]}; sideB = {inc[1], inc[2]}; }
        }
        assert(sideA.size() == 2 && sideB.size() == 2);
        int base = cur.n;
        cur.n += (L - 2);
        int w_last = base + L - 3;
        for (int eid : sideB) {
            if (cur.edges[eid].first == v) cur.edges[eid].first = w_last;
            else cur.edges[eid].second = w_last;
        }
        int prev = v;
        for (int i = 0; i < L - 2; ++i) {
            int nxt = base + i;
            cur.edges.push_back({prev, nxt});
            cur.edges.push_back({prev, nxt});
            prev = nxt;
        }
        cur.m = (int)cur.edges.size();
    }
    cur.name = name; cur.family = fam; cur.target_k_neck = k;
    return cur;
}

// Build a skeleton graph S (e.g. K_4, Prism_C3, K_{3,3}, K_5, Octahedron) where:
// Each vertex of S is replaced by a copy of an atom hub H (size >= deg_S(v)),
// and each edge (u, v) of S is replaced by a doubled-cycle necklace of length L_neck joining a distinct port vertex of hub u
// to a distinct port vertex of hub v! (Wait: a necklace joining two hubs u, v is formed by 4-summing two hubs at port vertices
// with a chain of (L_neck - 2) digon-linked vertices? Wait: between hub u and hub v, if you delete a vertex p_u of H_u (4 stubs)
// and split its 4 stubs into 2 going into a doubled path to H_v and 2 going somewhere else? NO!
// Even simpler and exact: take two vertices p_u in H_u and p_v in H_v. Delete p_u and p_v (4 stubs each), OR take a 2-edge bundle
// between H_u and H_v! To make a 4-regular 4-EC graph whose cactus skeleton is a cubic graph S (like K_4, Prism_C3, K_{3,3}):
// Start with the 4-regular multigraph 2*S? No, 2*S is 6-regular!
// In a cubic skeleton S, each vertex of S becomes a hub H_u with 3 port-pairs (total 6 stubs? Wait: a 4-cut around H_u has ONLY 4 edges!).
// Aha! Look at how K_4 / Prism_C3 / K_{3,3} skeletons of hubs work in 4-regular 4-EC graphs:
// Replace each vertex of cubic S with a TRIANGLE (3 vertices of deg 3 -> line graph / Tri(S) is 4-regular? Wait: in Tri_k(S),
// each edge of S is replaced by a doubled path of length k (2-edge bundles!), and at each vertex of cubic S we have 3 incident
// 2-edge bundles = 6 incident half-edges -> connect them into a HUB of 6-port boundary (e.g. a hub H with 3 vertices deleted?
// NO: a 4-regular hub H with 1 edge deleted has 2 stubs; with 3 independent vertices replaced by 3 2-edge bundles: wait,
// a hub H has degree 4 at every vertex! If you take a hub H (like K_5 or Octahedron or C_6^2) and pick 3 edges e_1, e_2, e_3,
// and SUBDIVIDE each e_i with a 2-edge bundle? No, subdividing an edge gives degree 2, not 4!
// How DO you attach 3 doubled-cycle necklaces (each a 2-edge bundle!) to a hub H so every vertex stays degree 4?!
// EASY! Delete 3 edges? No: pick 3 vertices v_1, v_2, v_3 in H? Each deleted vertex leaves 4 stubs, not 2!
// Take a hub H and pick a vertex v (4 stubs) -> splits into TWO 2-edge bundles!
// So a 3-way junction of THREE 2-edge bundles has 6 stubs total -> replace any vertex of cubic S by a TRIANGLE of 3 vertices
// (each vertex of the triangle gets 2 internal edges + 2 stubs from one of the 3 incident bundles = degree 4!!),
// OR replace that triangle by ANY 4-regular atom H minus 3 edges of a triangle / K_3 (3 vertices of deg 2 -> 6 stubs!!)!
// YES!! Take ANY simple 4-regular atom H containing a triangle {a, b, c} (e.g. K_5, Octahedron, C_8^2, C_10^2, C_12^2!):
// Delete the 3 edges of the triangle {a, b, c}! Now vertices a, b, c each have degree 2 inside H - E(T) -> 2 open stubs each!
// Attach the 3 incident doubled-cycle necklaces of cubic skeleton S directly to {a}, {b}, {c} (2 stubs each)!
// CHECK DEGREE: a, b, c each have 2 internal edges + 2 necklace edges = degree 4! All other vertices of H have degree 4!
// CHECK 4-EC: every cut separating H from the rest of S crosses 3 doubled-cycle necklaces = 6 edges >= 4!
// Every cut inside a necklace crosses 2 bundles = 4 edges! And each necklace is a GENUINE doubled-cycle necklace of length L!
// AND FOR A 4-REGULAR SKELETON (K_5, Octahedron): delete a 4-cycle {a,b,c,d} from hub H (e.g. K_{4,4}, C_8^2, C_{12}^2) -> 4 ports of 2 stubs each!!
Graph build_skeleton_of_hubs(
    int sn, const std::vector<std::pair<int,int>>& sedges, int s_deg,
    const Graph& hub_template, const std::vector<int>& cycle_verts, // length s_deg: cycle edges removed from hub_template!
    int L_neck, int extra_ears_per_hub, const std::string& name, const std::string& fam
) {
    assert((int)cycle_verts.size() == s_deg);
    // Build port-hub template = hub_template minus the s_deg edges of cycle_verts
    std::vector<std::pair<int,int>> hub_edges;
    std::vector<std::pair<int,int>> cyc_set;
    for (int i = 0; i < s_deg; ++i) {
        int a = cycle_verts[i], b = cycle_verts[(i + 1) % s_deg];
        cyc_set.push_back({std::min(a, b), std::max(a, b)});
    }
    for (auto [u, v] : hub_template.edges) {
        auto p = std::make_pair(std::min(u, v), std::max(u, v));
        if (std::find(cyc_set.begin(), cyc_set.end(), p) == cyc_set.end()) hub_edges.push_back({u, v});
    }
    assert((int)hub_edges.size() == hub_template.m - s_deg);

    Graph g;
    g.name = name; g.family = fam;
    g.n = sn * hub_template.n;
    for (int h = 0; h < sn; ++h) {
        int off = h * hub_template.n;
        for (auto [u, v] : hub_edges) g.edges.push_back({off + u, off + v});
    }
    std::vector<int> used_port(sn, 0);
    for (auto [su, sv] : sedges) {
        int pu = su * hub_template.n + cycle_verts[used_port[su]++];
        int pv = sv * hub_template.n + cycle_verts[used_port[sv]++];
        // Connect pu to pv via a doubled path of length L_neck (i.e. L_neck-1 internal vertices, L_neck 2-edge bundles!)
        // Wait: if L_neck == 1, just 2 parallel edges directly (pu, pv) x 2 (not a necklace of >= 3 bundles).
        // If L_neck >= 3, L_neck - 1 internal vertices -> L_neck bundles in the necklace!
        int prev = pu;
        for (int i = 0; i < L_neck - 1; ++i) {
            int cur = g.n++;
            g.edges.push_back({prev, cur});
            g.edges.push_back({prev, cur});
            prev = cur;
        }
        g.edges.push_back({prev, pv});
        g.edges.push_back({prev, pv});
    }
    g.m = (int)g.edges.size();
    // Optionally attach extra ear-necklaces of length 3 to non-port vertices of hub 0 (or all hubs)!
    std::mt19937 rng(777);
    if (extra_ears_per_hub > 0) {
        std::vector<int> non_ports;
        for (int v = 0; v < hub_template.n; ++v)
            if (std::find(cycle_verts.begin(), cycle_verts.end(), v) == cycle_verts.end()) non_ports.push_back(v);
        for (int h = 0; h < sn; ++h) {
            for (int e = 0; e < std::min(extra_ears_per_hub, (int)non_ports.size()); ++e) {
                g = attach_necklace_at_vertex(g, h * hub_template.n + non_ports[e], 3, 0, rng);
            }
        }
    }
    g.target_k_neck = (int)sedges.size() + sn * extra_ears_per_hub;
    return g;
}

int main(int argc, char** argv) {
    std::string csv_path = (argc > 1) ? argv[1] : "gate2_hub_results.csv";
    unsigned int hw = std::thread::hardware_concurrency();
    int max_threads = (argc > 2) ? std::max(1, std::stoi(argv[2])) : (hw ? (int)hw : 4);
    std::vector<Graph> suite;
    auto C12 = make_Cn_sq(12);
    auto C16 = make_Cn_sq(16);
    auto K44 = make_K44();
    auto K5  = make_K5();
    auto Oct = make_Octahedron();
    auto Q4  = make_Q4();
    auto LPet = make_LPet();

    // === FAMILY A: SINGLE HUB + 6, 7, 8, 10, 12 INCIDENT NECKLACES (FLAT, BOTH ALIGNED/DEPENDENT & RANDOM!) ===
    // 1. K_{4,4} with 6, 7, 8 incident necklaces (L=3 is EXACT d <= 17; L=4, 6 also tested!)
    for (int k : {6, 7, 8}) {
        suite.push_back(build_hub_plus_k_necklaces(K44, k, 3, "mode0", 10+k, "K44_flat_" + std::to_string(k) + "xL3_m0", "A_flat_K44"));
        suite.push_back(build_hub_plus_k_necklaces(K44, k, 3, "rand",  20+k, "K44_flat_" + std::to_string(k) + "xL3_rnd", "A_flat_K44"));
        suite.push_back(build_hub_plus_k_necklaces(K44, k, 5, "mode0", 30+k, "K44_flat_" + std::to_string(k) + "xL5_m0", "A_flat_K44"));
    }
    // 2. C_{12}^2 with 6, 7, 8, 10, 12 incident necklaces (skip1_vs_skip2, left_vs_right, random!)
    for (int k : {6, 7, 8, 10, 12}) {
        suite.push_back(build_hub_plus_k_necklaces(C12, k, 3, "skip1_vs_skip2", 100+k, "C12sq_flat_" + std::to_string(k) + "xL3_sk12", "A_flat_C12sq"));
        suite.push_back(build_hub_plus_k_necklaces(C12, k, 3, "left_vs_right",  200+k, "C12sq_flat_" + std::to_string(k) + "xL3_LR",   "A_flat_C12sq"));
        suite.push_back(build_hub_plus_k_necklaces(C12, k, 3, "rand",           300+k, "C12sq_flat_" + std::to_string(k) + "xL3_rnd",  "A_flat_C12sq"));
        if (k == 6 || k == 8 || k == 10 || k == 12) {
            suite.push_back(build_hub_plus_k_necklaces(C12, k, 6, "skip1_vs_skip2", 400+k, "C12sq_flat_" + std::to_string(k) + "xL6_sk12", "A_flat_C12sq_long"));
            suite.push_back(build_hub_plus_k_necklaces(C12, k, 6, "left_vs_right",  500+k, "C12sq_flat_" + std::to_string(k) + "xL6_LR",   "A_flat_C12sq_long"));
        }
    }
    // 3. C_{16}^2 with 6, 8, 10, 12 incident necklaces (L=3 and L=5)
    for (int k : {6, 8, 10, 12}) {
        suite.push_back(build_hub_plus_k_necklaces(C16, k, 3, "skip1_vs_skip2", 600+k, "C16sq_flat_" + std::to_string(k) + "xL3_sk12", "A_flat_C16sq"));
        suite.push_back(build_hub_plus_k_necklaces(C16, k, 3, "left_vs_right",  700+k, "C16sq_flat_" + std::to_string(k) + "xL3_LR",   "A_flat_C16sq"));
        suite.push_back(build_hub_plus_k_necklaces(C16, k, 5, "skip1_vs_skip2", 800+k, "C16sq_flat_" + std::to_string(k) + "xL5_sk12", "A_flat_C16sq"));
    }
    // 4. Q_4 (16v) and L(Petersen) (15v) with 6, 8, 10, 12 incident necklaces!
    for (int k : {6, 8, 10, 12}) {
        suite.push_back(build_hub_plus_k_necklaces(Q4,   k, 3, "mode0", 900+k,  "Q4_flat_"   + std::to_string(k) + "xL3_m0",  "A_flat_Q4"));
        suite.push_back(build_hub_plus_k_necklaces(Q4,   k, 3, "rand",  950+k,  "Q4_flat_"   + std::to_string(k) + "xL3_rnd", "A_flat_Q4"));
        suite.push_back(build_hub_plus_k_necklaces(LPet, k, 3, "mode0", 1000+k, "LPet_flat_" + std::to_string(k) + "xL3_m0",  "A_flat_LPet"));
        suite.push_back(build_hub_plus_k_necklaces(LPet, k, 3, "rand",  1050+k, "LPet_flat_" + std::to_string(k) + "xL3_rnd", "A_flat_LPet"));
    }

    // === FAMILY B: NESTED MULTI-NECKLACE HUBS (NECKLACES INSIDE NECKLACES!) ===
    {
        std::mt19937 rng(2026);
        // B1: K44 + 6 necklaces (L=4) + sub-necklace (L=3) attached inside EVERY one of the 6 necklaces -> 12 nested necklaces!
        Graph b1 = build_hub_plus_k_necklaces(K44, 6, 4, "mode0", 11, "tmp", "B_nested");
        // Internal vertices of necklaces are indices 8..19 (2 per necklace): attach L=3 at 8,10,12,14,16,18!
        for (int i = 0; i < 6; ++i) b1 = attach_necklace_at_vertex(b1, 8 + 2*i, 3, 1, rng); // mode 1 splits the 2 digon bundles -> genuine nested necklace!
        b1.name = "Nested_K44_6xL4_plus_6sub"; b1.family = "B_nested"; b1.target_k_neck = 12;
        suite.push_back(b1);

        // B2: K44 + 8 necklaces (L=4) + 8 sub-necklaces (L=3) -> 16 nested necklaces!
        Graph b2 = build_hub_plus_k_necklaces(K44, 8, 4, "mode0", 12, "tmp", "B_nested");
        for (int i = 0; i < 8; ++i) b2 = attach_necklace_at_vertex(b2, 8 + 2*i, 3, 1, rng);
        b2.name = "Nested_K44_8xL4_plus_8sub"; b2.family = "B_nested"; b2.target_k_neck = 16;
        suite.push_back(b2);

        // B3: C12^2 + 6 necklaces (L=4) + 6 sub-necklaces (L=3, crossing pairing!) -> 12 nested necklaces!
        Graph b3 = build_hub_plus_k_necklaces(C12, 6, 4, "skip1_vs_skip2", 13, "tmp", "B_nested");
        for (int i = 0; i < 6; ++i) b3 = attach_necklace_at_vertex(b3, 12 + 2*i, 3, 1, rng);
        b3.name = "Nested_C12sq_6xL4_plus_6sub"; b3.family = "B_nested"; b3.target_k_neck = 12;
        suite.push_back(b3);

        // B4: C12^2 + 8 necklaces (L=4) + 8 sub-necklaces (L=3) -> 16 nested necklaces!
        Graph b4 = build_hub_plus_k_necklaces(C12, 8, 4, "left_vs_right", 14, "tmp", "B_nested");
        for (int i = 0; i < 8; ++i) b4 = attach_necklace_at_vertex(b4, 12 + 2*i, 3, 1, rng);
        b4.name = "Nested_C12sq_8xL4_plus_8sub"; b4.family = "B_nested"; b4.target_k_neck = 16;
        suite.push_back(b4);

        // B5: C12^2 + 10 necklaces (L=4) + 10 sub-necklaces (L=3) -> 20 nested necklaces! (n = 12 + 20 + 10 = 42!)
        Graph b5 = build_hub_plus_k_necklaces(C12, 10, 4, "skip1_vs_skip2", 15, "tmp", "B_nested");
        for (int i = 0; i < 10; ++i) b5 = attach_necklace_at_vertex(b5, 12 + 2*i, 3, 1, rng);
        b5.name = "Nested_C12sq_10xL4_plus_10sub"; b5.family = "B_nested"; b5.target_k_neck = 20;
        suite.push_back(b5);
    }

    // === FAMILY C: K_4, PRISM_C3, K_{3,3}, K_5, OCTAHEDRON SKELETONS OF HUBS JOINED BY NECKLACES ===
    std::vector<std::pair<int,int>> K4_e = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    std::vector<std::pair<int,int>> Prism_e = {{0,1},{1,2},{2,0},{3,4},{4,5},{5,3},{0,3},{1,4},{2,5}};
    std::vector<std::pair<int,int>> K33_e = {{0,3},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}};
    std::vector<std::pair<int,int>> K5_e = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
    std::vector<std::pair<int,int>> Oct_e = {{0,1},{0,2},{0,4},{0,5},{1,2},{1,3},{1,5},{2,3},{2,4},{3,4},{3,5},{4,5}};

    // K4 skeleton (6 inter-hub necklaces) of K5, Oct, C12^2 hubs, with L=3, 5, and extra ears!
    suite.push_back(build_skeleton_of_hubs(4, K4_e, 3, K5,  {0,1,2}, 3, 0, "Skel_K4_of_K5_L3",         "C_skel_K4"));
    suite.push_back(build_skeleton_of_hubs(4, K4_e, 3, K5,  {0,1,2}, 6, 0, "Skel_K4_of_K5_L6",         "C_skel_K4"));
    suite.push_back(build_skeleton_of_hubs(4, K4_e, 3, Oct, {0,1,2}, 3, 0, "Skel_K4_of_Oct_L3",        "C_skel_K4"));
    suite.push_back(build_skeleton_of_hubs(4, K4_e, 3, Oct, {0,1,2}, 6, 0, "Skel_K4_of_Oct_L6",        "C_skel_K4"));
    suite.push_back(build_skeleton_of_hubs(4, K4_e, 3, C12, {0,1,2}, 3, 0, "Skel_K4_of_C12sq_L3",      "C_skel_K4"));
    suite.push_back(build_skeleton_of_hubs(4, K4_e, 3, Oct, {0,1,2}, 3, 3, "Skel_K4_of_Oct_L3_3ears",  "C_skel_K4_ears"));

    // Prism_C3 skeleton (9 inter-hub necklaces!) of K5, Oct, C10^2
    suite.push_back(build_skeleton_of_hubs(6, Prism_e, 3, K5,  {0,1,2}, 3, 0, "Skel_PrismC3_of_K5_L3",  "C_skel_Prism"));
    suite.push_back(build_skeleton_of_hubs(6, Prism_e, 3, K5,  {0,1,2}, 6, 0, "Skel_PrismC3_of_K5_L6",  "C_skel_Prism"));
    suite.push_back(build_skeleton_of_hubs(6, Prism_e, 3, Oct, {0,1,2}, 3, 0, "Skel_PrismC3_of_Oct_L3", "C_skel_Prism"));
    suite.push_back(build_skeleton_of_hubs(6, Prism_e, 3, Oct, {0,1,2}, 5, 0, "Skel_PrismC3_of_Oct_L5", "C_skel_Prism"));

    // K_{3,3} skeleton (9 inter-hub necklaces!) of K5, Oct
    suite.push_back(build_skeleton_of_hubs(6, K33_e, 3, K5,  {0,1,2}, 3, 0, "Skel_K33_of_K5_L3",        "C_skel_K33"));
    suite.push_back(build_skeleton_of_hubs(6, K33_e, 3, K5,  {0,1,2}, 6, 0, "Skel_K33_of_K5_L6",        "C_skel_K33"));
    suite.push_back(build_skeleton_of_hubs(6, K33_e, 3, Oct, {0,1,2}, 3, 0, "Skel_K33_of_Oct_L3",       "C_skel_K33"));
    suite.push_back(build_skeleton_of_hubs(6, K33_e, 3, Oct, {0,1,2}, 5, 0, "Skel_K33_of_Oct_L5",       "C_skel_K33"));

    // 4-regular skeletons: K_5 skeleton (10 necklaces!) & Octahedron skeleton (12 necklaces!) of K5 / Oct / K44 hubs
    suite.push_back(build_skeleton_of_hubs(5, K5_e,  4, K5,  {0,1,2,3}, 3, 0, "Skel_K5_of_K5_10neck_L3",    "C_skel_4reg"));
    suite.push_back(build_skeleton_of_hubs(5, K5_e,  4, Oct, {0,1,3,4}, 3, 0, "Skel_K5_of_Oct_10neck_L3",   "C_skel_4reg"));
    suite.push_back(build_skeleton_of_hubs(5, K5_e,  4, K44, {0,4,1,5}, 3, 0, "Skel_K5_of_K44_10neck_L3",   "C_skel_4reg"));
    suite.push_back(build_skeleton_of_hubs(6, Oct_e, 4, K5,  {0,1,2,3}, 3, 0, "Skel_Oct_of_K5_12neck_L3",   "C_skel_4reg"));
    suite.push_back(build_skeleton_of_hubs(6, Oct_e, 4, Oct, {0,1,3,4}, 3, 0, "Skel_Oct_of_Oct_12neck_L3",  "C_skel_4reg"));

    int nthreads = std::min((int)suite.size(), max_threads);
    std::cout << "=== GATE 2 HUB LEMMA H: EVALUATING " << suite.size() << " MULTI-NECKLACE INSTANCES ON " << nthreads << " THREADS ===" << std::endl;

    std::vector<EvalOut> results(suite.size());
    std::atomic<size_t> next_idx{0};
    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) {
        ths.emplace_back([&]() {
            while (true) {
                size_t i = next_idx.fetch_add(1);
                if (i >= suite.size()) break;
                results[i] = eval_graph(suite[i]);
            }
        });
    }
    for (auto& th : ths) th.join();

    std::cout << std::left << std::setw(32) << "Name"
              << std::right << std::setw(4) << "n"
              << std::setw(5) << "neck" << std::setw(4) << "rk"
              << std::setw(7) << "mode"
              << std::setw(9) << "minM23"
              << std::setw(10) << "rho_U"
              << std::setw(10) << "Ucal23_1"
              << std::setw(10) << "Ucal23_2"
              << std::setw(10) << "MaxEntEq"
              << std::setw(6) << "pts" << std::setw(5) << "cut" << "\n";
    double max_cal23 = 0.0, max_eq23 = 0.0, max_U = 0.0;
    std::string worst_cal23, worst_eq23;
    int gt_11_8 = 0, gt_7_5 = 0;
    std::ofstream csv(csv_path);
    csv << "name,family,n,m,neck,rk,exact,min_m23,max_m23,min_meq,rho_U,rho_cal23_s1,rho_cal23_s2,rho_eq23,parts,cutm\n";
    for (auto& r : results) {
        double c23 = 0.5 * (r.rho_cal23_s1 + r.rho_cal23_s2);
        if (c23 > max_cal23) { max_cal23 = c23; worst_cal23 = r.name; }
        if (r.rho_eq23 > max_eq23) { max_eq23 = r.rho_eq23; worst_eq23 = r.name; }
        if (r.rho_U > max_U) max_U = r.rho_U;
        if (std::max(r.rho_cal23_s1, r.rho_cal23_s2) > 1.375) gt_11_8++;
        if (std::max(r.rho_cal23_s1, r.rho_cal23_s2) > 1.400) gt_7_5++;
        std::cout << std::left << std::setw(32) << r.name
                  << std::right << std::setw(4) << r.n
                  << std::setw(5) << r.neck << std::setw(4) << r.rk
                  << std::setw(7) << (r.exact ? "EXACT" : "MC150K")
                  << std::fixed << std::setprecision(4) << std::setw(9) << r.min_m23
                  << std::setprecision(5) << std::setw(10) << r.rho_U
                  << std::setw(10) << r.rho_cal23_s1
                  << std::setw(10) << r.rho_cal23_s2
                  << std::setw(10) << r.rho_eq23
                  << std::setw(6) << r.p23_parts << std::setw(5) << r.p23_cutm << "\n";
        csv << r.name << "," << r.family << "," << r.n << "," << r.m << "," << r.neck << "," << r.rk << ","
            << (r.exact ? 1 : 0) << "," << r.min_m23 << "," << r.max_m23 << "," << r.min_meq << ","
            << r.rho_U << "," << r.rho_cal23_s1 << "," << r.rho_cal23_s2 << "," << r.rho_eq23 << ","
            << r.p23_parts << "," << r.p23_cutm << "\n";
    }
    std::cout << "\n=== GATE 2 SUMMARY ===\n";
    std::cout << "Total instances: " << results.size() << "\n";
    std::cout << "Max rho(U_0.50):   " << std::fixed << std::setprecision(6) << max_U << "\n";
    std::cout << "Max rho(U_cal23):  " << max_cal23 << " (" << worst_cal23 << ")\n";
    std::cout << "Max rho(MaxEntEq): " << max_eq23 << " (" << worst_eq23 << ")\n";
    std::cout << "Violations of 11/8 (1.375): " << gt_11_8 << " / " << results.size() << "\n";
    std::cout << "Violations of 7/5  (1.400): " << gt_7_5 << " / " << results.size() << "\n";
    return 0;
}

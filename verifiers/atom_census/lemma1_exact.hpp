#pragma once
#include <vector>
#include <array>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <unordered_map>
#include <iostream>
#include <iomanip>
#include <string>
#include <cstring>

static constexpr int MAXN = 64;
static constexpr int MAXM = 128;

struct CompPartition {
    uint8_t comp[MAXN];
    uint8_t k;       // number of components (>= 2)
    double weight;
};

struct Lemma1Result {
    double w_ub = 0.0;
    double w_lb = 0.0;
    double best_part_ratio = 0.0;
    double max_q = 0.0;
    int best_num_parts = 0;
    int best_cut_m = 0;
    bool tight_on_edge = false;
    bool converged = true;
    int iters = 0;
    std::vector<uint8_t> best_part; // vertex -> part id
};

struct DSU {
    uint8_t p[MAXN];
    inline void init(int k) {
        for (int i = 0; i < k; ++i) p[i] = (uint8_t)i;
    }
    inline uint8_t find(uint8_t x) {
        while (p[x] != x) {
            p[x] = p[p[x]];
            x = p[x];
        }
        return x;
    }
    inline bool unite(uint8_t a, uint8_t b) {
        a = find(a); b = find(b);
        if (a == b) return false;
        p[a] = b;
        return true;
    }
};

inline std::vector<CompPartition> compress_partitions(int n, const std::vector<CompPartition>& raw) {
    struct Key {
        std::array<uint8_t, MAXN> c;
        int n_len;
        bool operator==(const Key& o) const {
            return std::memcmp(c.data(), o.c.data(), n_len) == 0;
        }
    };
    struct KeyHash {
        size_t operator()(const Key& k) const {
            uint64_t h = 1469598103934665603ULL;
            for (int i = 0; i < k.n_len; ++i) {
                h ^= k.c[i];
                h *= 1099511628211ULL;
            }
            return (size_t)h;
        }
    };
    std::unordered_map<Key, size_t, KeyHash> idx;
    idx.reserve(raw.size() * 2 + 16);
    std::vector<CompPartition> out;
    out.reserve(raw.size());
    for (const auto& cp : raw) {
        if (cp.k <= 1 || cp.weight <= 0.0) continue;
        uint8_t remap[MAXN];
        std::memset(remap, 255, n);
        uint8_t next_id = 0;
        Key key;
        key.n_len = n;
        for (int v = 0; v < n; ++v) {
            uint8_t oldc = cp.comp[v];
            if (remap[oldc] == 255) remap[oldc] = next_id++;
            key.c[v] = remap[oldc];
        }
        auto it = idx.find(key);
        if (it == idx.end()) {
            CompPartition nc;
            std::memcpy(nc.comp, key.c.data(), n);
            nc.k = next_id;
            nc.weight = cp.weight;
            idx.emplace(key, out.size());
            out.push_back(nc);
        } else {
            out[it->second].weight += cp.weight;
        }
    }
    return out;
}

inline double eval_partition_ratio(
    int n, int m,
    const std::vector<std::pair<int,int>>& edges,
    const std::vector<double>& q,
    const std::vector<CompPartition>& parts,
    const uint8_t* part_id, int num_parts,
    int& out_cut_m
) {
    int cut_m = 0;
    double q_sum = 0.0;
    for (int e = 0; e < m; ++e) {
        int u = edges[e].first, v = edges[e].second;
        if (part_id[u] != part_id[v]) {
            cut_m++;
            q_sum += q[e];
        }
    }
    out_cut_m = cut_m;
    if (cut_m == 0 || num_parts <= 1) return 0.0;

    DSU dsu;
    double exp_def = 0.0;
    for (const auto& cp : parts) {
        dsu.init(num_parts);
        uint8_t first_part[MAXN];
        std::memset(first_part, 255, cp.k);
        int comps = num_parts;
        for (int v = 0; v < n; ++v) {
            uint8_t c = cp.comp[v];
            uint8_t pv = part_id[v];
            if (first_part[c] == 255) {
                first_part[c] = pv;
            } else {
                if (dsu.unite(first_part[c], pv)) {
                    if (--comps == 1) break;
                }
            }
        }
        if (comps > 1) exp_def += cp.weight * (double)(comps - 1);
    }
    return (q_sum + 2.0 * exp_def) / (double)cut_m;
}

inline Lemma1Result solve_lemma1_exact(
    int n, int m,
    const std::vector<std::pair<int,int>>& edges,
    const std::vector<double>& q,
    const std::vector<CompPartition>& parts,
    double tol = 1e-10
) {
    Lemma1Result res;
    res.max_q = 0.0;
    for (int e = 0; e < m; ++e) res.max_q = std::max(res.max_q, q[e]);

    if (parts.empty()) {
        res.w_ub = res.w_lb = res.max_q;
        res.tight_on_edge = true;
        res.converged = true;
        return res;
    }

    auto call_oracle = [&](const std::vector<double>& c, std::vector<double>& z_out) {
        int order[MAXM];
        for (int e = 0; e < m; ++e) order[e] = e;
        std::sort(order, order + m, [&](int a, int b) {
            if (c[a] != c[b]) return c[a] < c[b];
            return a < b;
        });
        z_out.assign(m, 0.0);
        DSU dsu;
        for (const auto& cp : parts) {
            dsu.init(cp.k);
            int merged = 0;
            int target = cp.k - 1;
            for (int idx = 0; idx < m; ++idx) {
                int e = order[idx];
                uint8_t a = cp.comp[edges[e].first];
                uint8_t b = cp.comp[edges[e].second];
                if (dsu.unite(a, b)) {
                    z_out[e] += cp.weight;
                    if (++merged == target) break;
                }
            }
        }
    };

    const int R = m + 1;
    const int COL_W = m;

    std::vector<double> c_init(m, 1.0 / m), z0;
    call_oracle(c_init, z0);
    std::vector<std::vector<double>> V_cols;
    V_cols.reserve(256);
    {
        std::vector<double> v0(m);
        for (int e = 0; e < m; ++e) v0[e] = q[e] + 2.0 * z0[e];
        V_cols.push_back(v0);
    }

    int e_star = 0;
    for (int e = 1; e < m; ++e) if (V_cols[0][e] > V_cols[0][e_star]) e_star = e;

    std::vector<int> basis(R);
    for (int i = 0; i < m; ++i) basis[i] = (i == e_star ? COL_W : i);
    basis[m] = m + 1;
    int row_w = e_star;

    int num_cols = m + 2;
    std::vector<std::vector<double>> T(R, std::vector<double>(num_cols, 0.0));
    std::vector<double> rhs(R, 0.0);
    std::vector<std::vector<double>> Binv(R, std::vector<double>(R, 0.0));

    Binv[m][m] = 1.0;
    Binv[e_star][e_star] = -1.0;
    Binv[e_star][m] = V_cols[0][e_star];
    for (int i = 0; i < m; ++i) {
        if (i == e_star) continue;
        Binv[i][i] = 1.0;
        Binv[i][e_star] = -1.0;
        Binv[i][m] = V_cols[0][e_star] - V_cols[0][i];
    }

    for (int i = 0; i < R; ++i) {
        for (int j = 0; j < m; ++j) T[i][j] = Binv[i][j];
        T[i][COL_W] = (i == row_w ? 1.0 : 0.0);
        T[i][m + 1] = (i == m ? 1.0 : 0.0);
        rhs[i] = Binv[i][m];
    }

    auto pivot = [&](int pr, int pc) {
        double piv = T[pr][pc];
        double inv = 1.0 / piv;
        for (int j = 0; j < num_cols; ++j) T[pr][j] *= inv;
        for (int j = 0; j < R; ++j) Binv[pr][j] *= inv;
        rhs[pr] *= inv;
        T[pr][pc] = 1.0;
        for (int i = 0; i < R; ++i) {
            if (i == pr) continue;
            double f = T[i][pc];
            if (std::abs(f) < 1e-18) continue;
            for (int j = 0; j < num_cols; ++j) T[i][j] -= f * T[pr][j];
            for (int j = 0; j < R; ++j) Binv[i][j] -= f * Binv[pr][j];
            rhs[i] -= f * rhs[pr];
            T[i][pc] = 0.0;
            if (rhs[i] < 0.0 && rhs[i] > -1e-12) rhs[i] = 0.0;
        }
        basis[pr] = pc;
        if (pc == COL_W) row_w = pr;
    };

    auto solve_master = [&]() {
        int pivots = 0;
        int stall = 0;
        const int max_pivots = 4000;
        while (pivots < max_pivots) {
            int enter = -1;
            if (stall < 30) {
                double best_t = 1e-11;
                for (int j = 0; j < num_cols; ++j) {
                    if (j == COL_W) continue;
                    if (T[row_w][j] > best_t) {
                        best_t = T[row_w][j];
                        enter = j;
                    }
                }
            } else {
                for (int j = 0; j < num_cols; ++j) {
                    if (j == COL_W) continue;
                    if (T[row_w][j] > 1e-11) {
                        enter = j;
                        break;
                    }
                }
            }
            if (enter == -1) break;

            int leave = -1;
            double best_ratio = 1e300;
            for (int i = 0; i < R; ++i) {
                if (basis[i] == COL_W) continue;
                double a = T[i][enter];
                if (a > 1e-11) {
                    double r = rhs[i] / a;
                    if (r < best_ratio - 1e-13 ||
                        (std::abs(r - best_ratio) <= 1e-13 && leave != -1 && basis[i] < basis[leave])) {
                        best_ratio = r;
                        leave = i;
                    }
                }
            }
            if (leave == -1) break;
            double old_w = rhs[row_w];
            pivot(leave, enter);
            if (old_w - rhs[row_w] < 1e-13) stall++;
            else stall = 0;
            pivots++;
        }
    };

    double best_lb = 0.0;
    std::vector<double> best_c(m, 1.0 / m);
    double w_ub = rhs[row_w];
    int max_outer = 300;
    std::vector<double> c(m), z_new;

    {
        double lb0 = 0.0;
        for (int e = 0; e < m; ++e) lb0 += c_init[e] * V_cols[0][e];
        best_lb = lb0;
        best_c = c_init;
    }

    for (int iter = 0; iter < max_outer; ++iter) {
        res.iters = iter + 1;
        solve_master();
        w_ub = rhs[row_w];

        double c_sum = 0.0;
        for (int e = 0; e < m; ++e) {
            c[e] = std::max(0.0, -T[row_w][e]);
            c_sum += c[e];
        }
        if (c_sum <= 1e-15) {
            for (int e = 0; e < m; ++e) c[e] = 1.0 / m;
        } else {
            for (int e = 0; e < m; ++e) c[e] /= c_sum;
        }

        call_oracle(c, z_new);
        std::vector<double> v_new(m);
        double lb = 0.0;
        for (int e = 0; e < m; ++e) {
            v_new[e] = q[e] + 2.0 * z_new[e];
            lb += c[e] * v_new[e];
        }
        if (lb > best_lb) {
            best_lb = lb;
            best_c = c;
        }
        if (w_ub - best_lb <= tol) {
            res.converged = true;
            break;
        }

        V_cols.push_back(v_new);
        int new_col = num_cols++;
        for (int i = 0; i < R; ++i) {
            double val = Binv[i][m];
            for (int e = 0; e < m; ++e) val += Binv[i][e] * v_new[e];
            T[i].push_back(val);
        }
        if (T[row_w][new_col] <= 1e-11) {
            break;
        }
    }

    // Recompute exact primal UB from current basic lambda weights
    {
        std::vector<double> load(m, 0.0);
        double lam_sum = 0.0;
        for (int i = 0; i < R; ++i) {
            if (basis[i] >= m + 1 && rhs[i] > 0.0) {
                int col_idx = basis[i] - (m + 1);
                lam_sum += rhs[i];
                for (int e = 0; e < m; ++e) load[e] += rhs[i] * V_cols[col_idx][e];
            }
        }
        if (lam_sum > 1e-9) {
            double exact_ub = 0.0;
            for (int e = 0; e < m; ++e) exact_ub = std::max(exact_ub, load[e] / lam_sum);
            w_ub = exact_ub;
        }
    }

    // Extract exact worst-case threshold partition from best_c
    std::vector<double> thresh;
    thresh.reserve(m + 2);
    thresh.push_back(-1.0);
    for (int e = 0; e < m; ++e) thresh.push_back(best_c[e]);
    std::sort(thresh.begin(), thresh.end());

    double best_p_ratio = 0.0;
    int best_np = 0, best_cm = 0;
    std::vector<uint8_t> best_pid(n, 0);

    DSU dsu;
    uint8_t pid[MAXN];
    for (size_t ti = 0; ti < thresh.size(); ++ti) {
        if (ti > 0 && thresh[ti] - thresh[ti - 1] < 1e-12) continue;
        double t = thresh[ti];
        dsu.init(n);
        for (int e = 0; e < m; ++e) {
            if (best_c[e] <= t + 1e-12) {
                dsu.unite((uint8_t)edges[e].first, (uint8_t)edges[e].second);
            }
        }
        uint8_t remap[MAXN];
        std::memset(remap, 255, n);
        int np = 0;
        for (int v = 0; v < n; ++v) {
            uint8_t r = dsu.find((uint8_t)v);
            if (remap[r] == 255) remap[r] = (uint8_t)(np++);
            pid[v] = remap[r];
        }
        if (np >= 2) {
            int cm = 0;
            double ratio = eval_partition_ratio(n, m, edges, q, parts, pid, np, cm);
            if (ratio > best_p_ratio) {
                best_p_ratio = ratio;
                best_np = np;
                best_cm = cm;
                best_pid.assign(pid, pid + n);
            }
        }
    }

    res.w_ub = w_ub;
    res.best_part_ratio = best_p_ratio;
    res.w_lb = std::max({best_lb, best_p_ratio, res.max_q});
    res.best_num_parts = best_np;
    res.best_cut_m = best_cm;
    res.best_part = best_pid;
    res.tight_on_edge = (res.max_q > best_p_ratio + 1e-10);
    res.converged = (res.w_ub - res.w_lb <= 1e-8);
    return res;
}

// Brute-force connected-parts partition enumerator (exact verification for n <= 14)
inline double solve_lemma1_bruteforce(
    int n, int m,
    const std::vector<std::pair<int,int>>& edges,
    const std::vector<double>& q,
    const std::vector<CompPartition>& parts,
    uint64_t& num_partitions_checked
) {
    uint32_t adj[MAXN] = {0};
    for (int e = 0; e < m; ++e) {
        adj[edges[e].first] |= (1u << edges[e].second);
        adj[edges[e].second] |= (1u << edges[e].first);
    }
    double best = 0.0;
    for (int e = 0; e < m; ++e) best = std::max(best, q[e]);

    uint8_t pid[MAXN];
    num_partitions_checked = 0;

    auto rec = [&](auto&& self, uint32_t rem_mask, int part_idx) -> void {
        if (rem_mask == 0) {
            if (part_idx >= 2) {
                num_partitions_checked++;
                int cm = 0;
                double r = eval_partition_ratio(n, m, edges, q, parts, pid, part_idx, cm);
                if (r > best) best = r;
            }
            return;
        }
        int root = __builtin_ctz(rem_mask);
        uint32_t avail = rem_mask & ~(1u << root);
        auto enum_conn = [&](auto&& econn, uint32_t S, uint32_t frontier, uint32_t allowed) -> void {
            uint32_t tmp = S;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                pid[v] = (uint8_t)part_idx;
                tmp &= tmp - 1;
            }
            self(self, rem_mask & ~S, part_idx + 1);

            uint32_t f = frontier;
            uint32_t next_allowed = allowed;
            while (f) {
                int u = __builtin_ctz(f);
                f &= f - 1;
                next_allowed &= ~(1u << u);
                uint32_t newS = S | (1u << u);
                uint32_t new_front = (frontier | (adj[u] & next_allowed)) & next_allowed;
                econn(econn, newS, new_front, next_allowed);
            }
        };
        uint32_t S0 = (1u << root);
        enum_conn(enum_conn, S0, adj[root] & avail, avail);
    };
    rec(rec, (1u << n) - 1, 0);
    return best;
}

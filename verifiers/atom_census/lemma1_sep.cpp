#include "lemma1_exact.hpp"

extern "C" {
// Given inner graph (n_in vertices, m_in edges), K compressed component partitions
// (comp_flat[k * n_in + v], k_arr[k], w_arr[k]),
// computes exact beta_ub = max_P E[c_P - 1] / m_P = 0.5 * w_ub (with q = 0),
// exact beta_lb = 0.5 * w_lb, and writes best violating partition part_out[0..n_in-1]
// plus best_part_ratio (= E[c_P - 1] / m_P), num_parts, cut_m.
void solve_rooted_sep(
    int n_in, int m_in,
    const int* eu, const int* ev,
    int K, const uint8_t* comp_flat, const uint8_t* k_arr, const double* w_arr,
    double* out_beta_ub, double* out_beta_lb,
    double* out_part_ratio, int* out_num_parts, int* out_cut_m,
    uint8_t* out_part
) {
    std::vector<std::pair<int,int>> edges(m_in);
    for (int e = 0; e < m_in; ++e) edges[e] = {eu[e], ev[e]};
    std::vector<double> q(m_in, 0.0);
    std::vector<CompPartition> raw;
    raw.reserve(K);
    for (int i = 0; i < K; ++i) {
        if (k_arr[i] <= 1 || w_arr[i] <= 0.0) continue;
        CompPartition cp;
        std::memcpy(cp.comp, comp_flat + (size_t)i * n_in, n_in);
        cp.k = k_arr[i];
        cp.weight = w_arr[i];
        raw.push_back(cp);
    }
    auto parts = compress_partitions(n_in, raw);
    auto res = solve_lemma1_exact(n_in, m_in, edges, q, parts, 1e-11);
    *out_beta_ub = 0.5 * res.w_ub;
    *out_beta_lb = 0.5 * res.w_lb;
    *out_part_ratio = 0.5 * res.best_part_ratio;
    *out_num_parts = res.best_num_parts;
    *out_cut_m = res.best_cut_m;
    if ((int)res.best_part.size() == n_in) {
        std::memcpy(out_part, res.best_part.data(), n_in);
    } else {
        for (int v = 0; v < n_in; ++v) out_part[v] = (uint8_t)v;
        *out_num_parts = n_in;
    }
}
}

#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include <array>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
#include <iomanip>

using namespace std;

bool parse_g6(const string& s, int& n, vector<uint32_t>& adj) {
    if (s.empty()) return false;
    int pos = 0;
    if (s[0] == 62) pos = 10;
    if (pos >= (int)s.size()) return false;
    n = s[pos++] - 63;
    // 32-bit edge masks require m = 2n < 32, so only even 4-regular graphs with n <= 14
    // are supported here; use gate1_even_exhaust64.cpp for even orders 16 <= n <= 30.
    if (n <= 0 || n > 14 || (n & 1) != 0) return false;
    adj.assign(n, 0);
    int bit = 0, val = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit == 0) {
                if (pos >= (int)s.size()) return false;
                val = s[pos++] - 63;
                bit = 6;
            }
            bit--;
            if ((val >> bit) & 1) {
                adj[i] |= (1u << j);
                adj[j] |= (1u << i);
            }
        }
    }
    for (int u = 0; u < n; ++u) {
        if (__builtin_popcount(adj[u]) != 4) return false;
    }
    return true;
}

bool flow_ge_5(int n, const vector<uint32_t>& adj, int s1, int s2, int t1, int t2) {
    uint8_t cap[30][30];
    memset(cap, 0, sizeof(cap));
    int mp[30];
    for (int i = 0; i < n; ++i) mp[i] = i;
    mp[s2] = s1; mp[t2] = t1;
    for (int u = 0; u < n; ++u) {
        uint32_t m = adj[u];
        int mu = mp[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            int mv = mp[v];
            if (mu != mv) cap[mu][mv]++;
        }
    }
    int S = s1, T = t1, flow = 0;
    int par[30], q[30];
    while (flow < 5) {
        memset(par, -1, sizeof(par));
        par[S] = S;
        int head = 0, tail = 0;
        q[tail++] = S;
        bool found = false;
        while (head < tail && !found) {
            int u = q[head++];
            for (int v = 0; v < n; ++v) {
                if (par[v] == -1 && cap[u][v] > 0) {
                    par[v] = u;
                    if (v == T) { found = true; break; }
                    q[tail++] = v;
                }
            }
        }
        if (!found) return false;
        int cur = T;
        while (cur != S) {
            int p = par[cur];
            cap[p][cur]--;
            cap[cur][p]++;
            cur = p;
        }
        flow++;
    }
    return true;
}

bool is_atom(int n, const vector<uint32_t>& adj) {
    if (n < 5) return false;
    uint32_t vis = 1u, front = 1u;
    while (front) {
        uint32_t nxt = 0;
        while (front) {
            int u = __builtin_ctz(front);
            front &= front - 1;
            nxt |= adj[u];
        }
        nxt &= ~vis; vis |= nxt; front = nxt;
    }
    if (__builtin_popcount(vis) != n) return false;
    vector<pair<int,int>> edges;
    for (int u = 0; u < n; ++u) {
        uint32_t m = adj[u] & (~((1u << (u + 1)) - 1u));
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            edges.push_back({u, v});
        }
    }
    uint32_t m0 = adj[0];
    while (m0) {
        int u = __builtin_ctz(m0);
        m0 &= m0 - 1;
        for (auto [x, y] : edges) {
            if (x == 0 || y == 0 || x == u || y == u) continue;
            if (!flow_ge_5(n, adj, 0, u, x, y)) return false;
        }
    }
    return true;
}

bool is_2ec(int n, const uint32_t g_adj[30]) {
    int tin[30], low[30];
    memset(tin, -1, sizeof(tin));
    int timer = 0;
    bool has_bridge = false;
    auto dfs = [&](auto&& self, int u, int p) -> void {
        tin[u] = low[u] = timer++;
        uint32_t m = g_adj[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (v == p) continue;
            if (tin[v] != -1) {
                low[u] = min(low[u], tin[v]);
            } else {
                self(self, v, u);
                low[u] = min(low[u], low[v]);
                if (low[v] > tin[u]) has_bridge = true;
            }
        }
    };
    dfs(dfs, 0, -1);
    return (timer == n && !has_bridge);
}

bool is_3ec(int n, uint32_t g_adj[30]) {
    if (!is_2ec(n, g_adj)) return false;
    for (int u = 0; u < n; ++u) {
        uint32_t m = g_adj[u] & (~((1u << (u + 1)) - 1u));
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            g_adj[u] ^= (1u << v);
            g_adj[v] ^= (1u << u);
            bool ok = is_2ec(n, g_adj);
            g_adj[u] ^= (1u << v);
            g_adj[v] ^= (1u << u);
            if (!ok) return false;
        }
    }
    return true;
}

void enum_3ec_pms(int n, const vector<uint32_t>& adj, const int eid[30][30],
                  uint32_t unmatched, uint32_t cur_mask, uint32_t g_adj[30],
                  vector<uint32_t>& out_pms) {
    if (unmatched == 0) {
        if (is_3ec(n, g_adj)) out_pms.push_back(cur_mask);
        return;
    }
    int best_u = -1, best_deg = 99;
    uint32_t rem = unmatched;
    while (rem) {
        int u = __builtin_ctz(rem);
        rem &= rem - 1;
        int d = __builtin_popcount(adj[u] & unmatched);
        if (d == 0) return;
        if (d < best_deg) { best_deg = d; best_u = u; if (d == 1) break; }
    }
    uint32_t cand = adj[best_u] & unmatched;
    uint32_t next_unm_base = unmatched ^ (1u << best_u);
    while (cand) {
        int v = __builtin_ctz(cand);
        cand &= cand - 1;
        g_adj[best_u] ^= (1u << v);
        g_adj[v] ^= (1u << best_u);
        enum_3ec_pms(n, adj, eid, next_unm_base ^ (1u << v),
                     cur_mask | (1u << eid[best_u][v]), g_adj, out_pms);
        g_adj[best_u] ^= (1u << v);
        g_adj[v] ^= (1u << best_u);
    }
}

int check_quarter_hull(int m, const vector<uint32_t>& pms) {
    if (m <= 0 || m >= 32) return 0;
    int K = (int)pms.size();
    if (K == 0) return 0;
    uint32_t cov = 0;
    for (uint32_t pm : pms) cov |= pm;
    if (cov != ((1u << m) - 1u)) return 0;

    double x[32];
    for (int e = 0; e < m; ++e) x[e] = 0.0;
    for (uint32_t pm : pms) {
        uint32_t tmp = pm;
        while (tmp) { int e = __builtin_ctz(tmp); tmp &= tmp - 1; x[e] += 1.0; }
    }
    double max_dev = 0.0;
    for (int e = 0; e < m; ++e) { x[e] /= (double)K; max_dev = max(max_dev, fabs(x[e] - 0.25)); }
    if (max_dev < 1e-12) return 1;

    vector<double> alpha(K, 1.0 / K);
    for (int it = 0; it < 3000; ++it) {
        double g[32];
        double norm2 = 0.0;
        double g_dot_target = 0.0;
        for (int e = 0; e < m; ++e) {
            g[e] = x[e] - 0.25;
            norm2 += g[e] * g[e];
            g_dot_target += g[e] * 0.25;
        }
        if (norm2 < 1e-22) return 1;

        int best_fw = -1, best_aw = -1;
        double min_gv = 1e300, max_gv = -1e300;
        for (int k = 0; k < K; ++k) {
            double gv = 0.0;
            uint32_t tmp = pms[k];
            while (tmp) { int e = __builtin_ctz(tmp); tmp &= tmp - 1; gv += g[e]; }
            if (gv < min_gv) { min_gv = gv; best_fw = k; }
            if (alpha[k] > 1e-15 && gv > max_gv) { max_gv = gv; best_aw = k; }
        }
        if (min_gv > g_dot_target + 1e-9) {
            return 0;
        }

        double gx = 0.0;
        for (int e = 0; e < m; ++e) gx += g[e] * x[e];
        double gap_fw = gx - min_gv;
        double gap_aw = (best_aw >= 0) ? (max_gv - gx) : -1.0;

        double dir[32];
        double gamma_max = 1.0;
        bool is_fw = true;
        if (gap_fw >= gap_aw || best_aw < 0) {
            is_fw = true;
            for (int e = 0; e < m; ++e) dir[e] = (((pms[best_fw] >> e) & 1u) ? 1.0 : 0.0) - x[e];
            gamma_max = 1.0;
        } else {
            is_fw = false;
            for (int e = 0; e < m; ++e) dir[e] = x[e] - (((pms[best_aw] >> e) & 1u) ? 1.0 : 0.0);
            gamma_max = alpha[best_aw] / (1.0 - alpha[best_aw]);
            if (gamma_max > 1e6) gamma_max = 1e6;
        }
        double denom = 0.0, numer = 0.0;
        for (int e = 0; e < m; ++e) {
            denom += dir[e] * dir[e];
            numer -= g[e] * dir[e];
        }
        if (denom < 1e-24) break;
        double gamma = min(gamma_max, max(0.0, numer / denom));
        for (int e = 0; e < m; ++e) x[e] += gamma * dir[e];
        if (is_fw) {
            for (int k = 0; k < K; ++k) alpha[k] *= (1.0 - gamma);
            alpha[best_fw] += gamma;
        } else {
            for (int k = 0; k < K; ++k) alpha[k] *= (1.0 + gamma);
            alpha[best_aw] -= gamma;
            if (alpha[best_aw] < 1e-15) alpha[best_aw] = 0.0;
        }
    }
    return -1;
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int num_threads = (argc > 1) ? stoi(argv[1]) : 48;
    vector<string> lines;
    string line;
    while (getline(cin, line)) {
        if (!line.empty()) lines.push_back(line);
    }
    atomic<long long> total{0}, rejected{0}, atoms{0}, ex_pass{0}, ex_fail{0}, u_pass{0}, u_fail{0}, u_unc{0};
    vector<vector<string>> ex_fails(num_threads), u_fails(num_threads), u_uncs(num_threads);
    vector<thread> threads;
    size_t N = lines.size();
    for (int t = 0; t < num_threads; ++t) {
        threads.emplace_back([&, t]() {
            int n = 0;
            vector<uint32_t> adj;
            vector<uint32_t> pms;
            pms.reserve(256);
            for (size_t idx = t; idx < N; idx += num_threads) {
                if (!parse_g6(lines[idx], n, adj)) {
                    rejected.fetch_add(1, memory_order_relaxed);
                    continue;
                }
                total.fetch_add(1, memory_order_relaxed);
                if (!is_atom(n, adj)) continue;
                atoms.fetch_add(1, memory_order_relaxed);
                int eid[30][30];
                memset(eid, -1, sizeof(eid));
                int m = 0;
                for (int u = 0; u < n; ++u) {
                    uint32_t mk = adj[u] & (~((1u << (u + 1)) - 1u));
                    while (mk) {
                        int v = __builtin_ctz(mk); mk &= mk - 1;
                        eid[u][v] = eid[v][u] = m++;
                    }
                }
                if (m <= 0 || m >= 32) {
                    rejected.fetch_add(1, memory_order_relaxed);
                    continue;
                }
                uint32_t g_adj[30];
                for (int i = 0; i < n; ++i) g_adj[i] = adj[i];
                pms.clear();
                enum_3ec_pms(n, adj, eid, (1u << n) - 1u, 0u, g_adj, pms);
                if (!pms.empty()) {
                    ex_pass.fetch_add(1, memory_order_relaxed);
                    int st = check_quarter_hull(m, pms);
                    if (st == 1) u_pass.fetch_add(1, memory_order_relaxed);
                    else if (st == 0) {
                        u_fail.fetch_add(1, memory_order_relaxed);
                        u_fails[t].push_back(lines[idx]);
                    } else {
                        u_unc.fetch_add(1, memory_order_relaxed);
                        u_uncs[t].push_back(lines[idx]);
                    }
                } else {
                    ex_fail.fetch_add(1, memory_order_relaxed);
                    ex_fails[t].push_back(lines[idx]);
                }
            }
        });
    }
    for (auto& th : threads) th.join();
    if (rejected.load() > 0) {
        cerr << "ERROR: rejected " << rejected.load()
             << " unsupported graph(s); gate1_even_exhaust requires simple even 4-regular graphs"
             << " with n <= 14 (m < 32). Use gate1_even_exhaust64 for even 16 <= n <= 30.\n";
    }
    cout << "total=" << total.load() << " atoms=" << atoms.load()
         << " ex_pass=" << ex_pass.load() << " ex_fail=" << ex_fail.load()
         << " unif_pass=" << u_pass.load() << " unif_fail=" << u_fail.load()
         << " unif_unc=" << u_unc.load() << "\n";
    for (auto& v : ex_fails) for (auto& s : v) cout << "EX_FAIL: " << s << "\n";
    for (auto& v : u_fails) for (auto& s : v) cout << "UNIF_FAIL: " << s << "\n";
    for (auto& v : u_uncs) for (auto& s : v) cout << "UNIF_UNC: " << s << "\n";
    return (rejected.load() > 0) ? 1 : 0;
}

#include <iostream>
#include <string>
#include <vector>
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <thread>
#include <atomic>

using namespace std;

bool parse_g6(const string& s, int& n, vector<uint32_t>& adj) {
    if (s.empty()) return false;
    int pos = 0;
    if (s[0] == 62) pos = 10;
    n = s[pos++] - 63;
    if (n <= 0 || n > 30) return false;
    adj.assign(n, 0);
    int bit = 0, val = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit == 0) { val = s[pos++] - 63; bit = 6; }
            bit--;
            if ((val >> bit) & 1) {
                adj[i] |= (1u << j);
                adj[j] |= (1u << i);
            }
        }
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
        uint32_t m = adj[u]; int mu = mp[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            int mv = mp[v];
            if (mu != mv) cap[mu][mv]++;
        }
    }
    int S = s1, T = t1, flow = 0;
    int par[30], q[30];
    while (flow < 5) {
        memset(par, -1, sizeof(par));
        par[S] = S; int head = 0, tail = 0; q[tail++] = S;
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
        while (cur != S) { int p = par[cur]; cap[p][cur]--; cap[cur][p]++; cur = p; }
        flow++;
    }
    return true;
}

bool is_atom(int n, const vector<uint32_t>& adj) {
    if (n < 5) return false;
    uint32_t vis = 1u, front = 1u;
    while (front) {
        uint32_t nxt = 0;
        while (front) { int u = __builtin_ctz(front); front &= front - 1; nxt |= adj[u]; }
        nxt &= ~vis; vis |= nxt; front = nxt;
    }
    if (__builtin_popcount(vis) != n) return false;
    vector<pair<int,int>> edges;
    for (int u = 0; u < n; ++u) {
        uint32_t m = adj[u] & (~((1u << (u + 1)) - 1u));
        while (m) { int v = __builtin_ctz(m); m &= m - 1; edges.push_back({u, v}); }
    }
    uint32_t m0 = adj[0];
    while (m0) {
        int u = __builtin_ctz(m0); m0 &= m0 - 1;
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
            int v = __builtin_ctz(m); m &= m - 1;
            if (v == p) continue;
            if (tin[v] != -1) low[u] = min(low[u], tin[v]);
            else {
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
            int v = __builtin_ctz(m); m &= m - 1;
            g_adj[u] ^= (1u << v); g_adj[v] ^= (1u << u);
            bool ok = is_2ec(n, g_adj);
            g_adj[u] ^= (1u << v); g_adj[v] ^= (1u << u);
            if (!ok) return false;
        }
    }
    return true;
}

bool find_3ec_npm_rec(int n, const vector<uint32_t>& adj, uint32_t unmatched, uint32_t g_adj[30]) {
    if (unmatched == 0) return is_3ec(n, g_adj);
    int best_u = -1, best_deg = 99;
    uint32_t rem = unmatched;
    while (rem) {
        int u = __builtin_ctz(rem); rem &= rem - 1;
        int d = __builtin_popcount(adj[u] & unmatched);
        if (d == 0) return false;
        if (d < best_deg) { best_deg = d; best_u = u; if (d == 1) break; }
    }
    uint32_t cand = adj[best_u] & unmatched;
    uint32_t next_unm_base = unmatched ^ (1u << best_u);
    while (cand) {
        int v = __builtin_ctz(cand); cand &= cand - 1;
        g_adj[best_u] ^= (1u << v); g_adj[v] ^= (1u << best_u);
        if (find_3ec_npm_rec(n, adj, next_unm_base ^ (1u << v), g_adj)) return true;
        g_adj[best_u] ^= (1u << v); g_adj[v] ^= (1u << best_u);
    }
    return false;
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int num_threads = (argc > 1) ? stoi(argv[1]) : 48;
    bool check_all_v0 = (argc > 2 && string(argv[2]) == "1");
    vector<string> lines;
    string line;
    while (getline(cin, line)) {
        if (!line.empty()) lines.push_back(line);
    }
    atomic<long long> total{0}, atoms{0}, weak_pass{0}, weak_fail{0}, strong_pass{0}, strong_fail{0};
    vector<vector<string>> w_fails(num_threads), s_fails(num_threads);
    vector<thread> threads;
    size_t N = lines.size();
    for (int t = 0; t < num_threads; ++t) {
        threads.emplace_back([&, t]() {
            int n = 0;
            vector<uint32_t> adj;
            uint32_t g_adj[30];
            for (size_t idx = t; idx < N; idx += num_threads) {
                if (!parse_g6(lines[idx], n, adj)) continue;
                total.fetch_add(1, memory_order_relaxed);
                if (!is_atom(n, adj)) continue;
                atoms.fetch_add(1, memory_order_relaxed);
                uint32_t allv = (1u << n) - 1u;
                bool any_ok = false;
                bool all_ok = true;
                for (int v0 = 0; v0 < n; ++v0) {
                    for (int i = 0; i < n; ++i) g_adj[i] = adj[i];
                    bool ok = find_3ec_npm_rec(n, adj, allv ^ (1u << v0), g_adj);
                    if (ok) any_ok = true;
                    else all_ok = false;
                    if (!check_all_v0 && any_ok) break;
                }
                if (any_ok) weak_pass.fetch_add(1, memory_order_relaxed);
                else { weak_fail.fetch_add(1, memory_order_relaxed); w_fails[t].push_back(lines[idx]); }
                if (check_all_v0) {
                    if (all_ok) strong_pass.fetch_add(1, memory_order_relaxed);
                    else { strong_fail.fetch_add(1, memory_order_relaxed); s_fails[t].push_back(lines[idx]); }
                }
            }
        });
    }
    for (auto& th : threads) th.join();
    cout << "total=" << total.load() << " atoms=" << atoms.load()
         << " weak_pass=" << weak_pass.load() << " weak_fail=" << weak_fail.load()
         << " strong_pass=" << strong_pass.load() << " strong_fail=" << strong_fail.load() << "\n";
    for (auto& v : w_fails) for (auto& s : v) cout << "WEAK_FAIL: " << s << "\n";
    for (auto& v : s_fails) for (auto& s : v) cout << "STRONG_FAIL: " << s << "\n";
    return 0;
}

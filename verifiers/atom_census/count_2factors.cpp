#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <cstdint>
#include <cstring>
#include <algorithm>
using namespace std;

bool parse_g6(const string& s, int& n, vector<pair<int,int>>& edges) {
    if (s.empty()) return false;
    int pos = (s[0] == 62) ? 10 : 0;
    n = s[pos++] - 63;
    edges.clear();
    int bit = 0, val = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i) {
            if (bit == 0) { val = s[pos++] - 63; bit = 6; }
            bit--;
            if ((val >> bit) & 1) edges.push_back({i, j});
        }
    return true;
}

long long count_2f(int n, const vector<pair<int,int>>& edges) {
    int m = (int)edges.size();
    vector<vector<pair<int,int>>> adj(n);
    for (int i = 0; i < m; ++i) {
        adj[edges[i].first].push_back({edges[i].second, i});
        adj[edges[i].second].push_back({edges[i].first, i});
    }
    int deg[32] = {0}, rem[32];
    for (int i = 0; i < n; ++i) rem[i] = 4;
    long long cnt = 0;
    auto bt = [&](auto&& self, int eidx) -> void {
        if (eidx == m) { cnt++; return; }
        int u = edges[eidx].first, v = edges[eidx].second;
        rem[u]--; rem[v]--;
        // Try excluding eidx
        if (deg[u] + rem[u] >= 2 && deg[v] + rem[v] >= 2) {
            self(self, eidx + 1);
        }
        // Try including eidx
        if (deg[u] < 2 && deg[v] < 2) {
            deg[u]++; deg[v]++;
            self(self, eidx + 1);
            deg[u]--; deg[v]--;
        }
        rem[u]++; rem[v]++;
    };
    bt(bt, 0);
    return cnt;
}

int main(int argc, char** argv) {
    string data_dir = (argc > 1) ? argv[1] : ".";
    for (int n : {5, 6, 7, 8, 9, 10, 11}) {
        string path = data_dir + "/atoms_n" + to_string(n) + ".g6";
        ifstream f(path);
        if (!f) {
            cerr << "skipping missing file: " << path << "\n";
            continue;
        }
        string line;
        long long mx = 0, tot = 0, ng = 0;
        while (getline(f, line)) {
            if (line.empty()) continue;
            int nn; vector<pair<int,int>> es;
            parse_g6(line, nn, es);
            long long c = count_2f(nn, es);
            mx = max(mx, c); tot += c; ng++;
        }
        cout << "n=" << n << " atoms=" << ng << " max_2f=" << mx
             << " avg_2f=" << (ng ? (tot / ng) : 0) << "\n";
    }
    // C_12^2
    vector<pair<int,int>> c12;
    for (int i = 0; i < 12; ++i) {
        c12.push_back({min(i,(i+1)%12), max(i,(i+1)%12)});
        c12.push_back({min(i,(i+2)%12), max(i,(i+2)%12)});
    }
    cout << "C_12^2 2f=" << count_2f(12, c12) << "\n";
    // L(Petersen) (15v)
    vector<pair<int,int>> pet = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    vector<pair<int,int>> lp;
    for (int i = 0; i < 15; ++i)
        for (int j = i+1; j < 15; ++j)
            if (pet[i].first==pet[j].first || pet[i].first==pet[j].second ||
                pet[i].second==pet[j].first || pet[i].second==pet[j].second)
                lp.push_back({i, j});
    cout << "L(Petersen) 2f=" << count_2f(15, lp) << "\n";
}

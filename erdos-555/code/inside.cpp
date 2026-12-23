// inside LIST COVERS : LIST has graph6 lines, COVERS one graph per line as neighbour bitmasks.
// Writes the graphs of the list that are not isomorphic to a subgraph of any cover; the counts go to stderr.
#include <bits/stdc++.h>
using namespace std;
typedef vector<vector<int>> M;
static bool place(const M &g, const M &h, vector<int> &f, vector<char> &used, int v) {
    int n = g.size(); if (v == n) return true;
    for (int x = 0; x < n; x++) {
        if (used[x]) continue; bool ok = true;
        for (int w = 0; w < v && ok; w++) if (g[v][w] && !h[x][f[w]]) ok = false;
        if (!ok) continue;
        f[v] = x; used[x] = 1; if (place(g, h, f, used, v + 1)) return true; used[x] = 0;
    }
    return false;
}
int main(int, char **arg) {
    ifstream a(arg[1]), b(arg[2]); vector<M> H; string l, s; int total = 0, in = 0;
    while (getline(b, l)) {
        istringstream t(l); vector<unsigned> r; unsigned x; while (t >> x) r.push_back(x);
        int n = r.size(); if (!n) continue; M h(n, vector<int>(n));
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) h[i][j] = r[i] >> j & 1;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (h[i][j] != h[j][i] || h[i][i]) return puts("bad cover"), 1;
        H.push_back(h);
    }
    while (a >> s) {
        int n = s[0] - 63, k = 0; M g(n, vector<int>(n)), q = g;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, k++) g[i][j] = g[j][i] = (s[1 + k / 6] - 63) >> (5 - k % 6) & 1;
        vector<int> o(n), deg(n); vector<char> done(n);
        for (int i = 0; i < n; i++) deg[i] = accumulate(g[i].begin(), g[i].end(), 0);
        for (int p = 0; p < n; p++) { int best = -1; for (int x = 0; x < n; x++) if (!done[x]) { int e = deg[x]; for (int w = 0; w < p; w++) e += 100 * g[x][o[w]]; if (e > best) best = e, o[p] = x; } done[o[p]] = 1; }
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) q[i][j] = g[o[i]][o[j]];
        bool y = false; for (auto &h : H) { vector<int> f(n); vector<char> u(n); if ((int)h.size() == n && place(q, h, f, u, 0)) { y = true; break; } }
        total++; in += y; if (!y) puts(s.c_str());
    }
    fprintf(stderr, "%d of %d graphs inside one of %zu covers\n", in, total, H.size());
}

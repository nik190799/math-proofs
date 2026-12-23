// Can a safe colouring of 14 vertices get one more vertex?  Plain backtracking, no solver.
// Input per case: n, then a colour for each pair i<j in lexicographic order: 1 or 2 = fixed in class 2 or 3 (no 8-cycle),
// 0 = free.  The edges at the new vertex are free as well.  Classes: 0 has no 6-cycle, 1 and 2 have no 8-cycle.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
static int N; static U g[3][32]; static const int L[3] = {6, 8, 8}; static long nodes, found;
static bool path(const U *a, int x, int t, U free, int left) {
    if (left == 1) return a[x] >> t & 1;
    for (U m = a[x] & free; m; m &= m - 1) { int y = __builtin_ctz(m); if (path(a, y, t, free & ~(1u << y), left - 1)) return true; }
    return false;
}
static bool fits(int c, int x, int y) { return !path(g[c], x, y, ((1u << N) - 1) & ~(1u << x) & ~(1u << y), L[c] - 1); }
static void go(vector<array<int, 2>> f) {
    nodes++; if (f.empty()) { found++; return; }
    int best = 9, at = 0; U mask = 0;
    for (size_t i = 0; i < f.size(); i++) {
        U m = 0; for (int c = 0; c < 3; c++) if (fits(c, f[i][0], f[i][1])) m |= 1u << c;
        int k = __builtin_popcount(m); if (!k) return; if (k < best) best = k, at = i, mask = m;
    }
    auto e = f[at]; f.erase(f.begin() + at);
    for (int c = 0; c < 3; c++) if (mask >> c & 1) {
        g[c][e[0]] |= 1u << e[1]; g[c][e[1]] |= 1u << e[0]; go(f); g[c][e[0]] &= ~(1u << e[1]); g[c][e[1]] &= ~(1u << e[0]);
    }
}
int main(int, char **arg) {
    int n, extra = atoi(arg[1]);
    while (cin >> n) {
        memset(g, 0, sizeof g); nodes = found = 0; N = n + extra; vector<array<int, 2>> f;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { int k; cin >> k; if (k) { g[k][i] |= 1u << j; g[k][j] |= 1u << i; } else f.push_back({i, j}); }
        for (int c = 1; c < 3; c++) for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (g[c][i] >> j & 1 && !fits(c, i, j)) return puts("fixed class has an 8-cycle"), 1;
        for (int w = n; w < N; w++) for (int i = 0; i < w; i++) f.push_back({i, w});
        go(f); printf("new vertices %d free edges %zu search nodes %ld safe colourings %ld\n", extra, f.size(), nodes, found);
    }
}

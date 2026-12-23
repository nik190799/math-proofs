// Edge-maximal graphs without a 6-cycle.  Reads graph6 lines of graphs without a 6-cycle, writes graph6 lines.
//   hexagon_maximal same     keeps the edge-maximal ones
//   hexagon_maximal extend   adds one vertex of degree 1 to 4 in every way that gives an edge-maximal graph; for degree 3 and 4
//                            only when the new vertex has the smallest degree
// The number of graphs read goes to stderr.
#include <cstdio>
#include <cstring>
#include <string>
typedef unsigned U;
static int n; static U a[32];
static bool path(int x, int t, U free, int left) {
    if (left == 1) return a[x] >> t & 1;
    for (U m = a[x] & free; m; m &= m - 1) { int y = __builtin_ctz(m); if (path(y, t, free & ~(1u << y), left - 1)) return true; }
    return false;
}
static bool can_add(int x, int y) { return x != y && !(a[x] >> y & 1) && !path(x, y, ((1u << n) - 1) & ~(1u << x) & ~(1u << y), 5); }
static int hx = 0, hy = 0;
static bool maximal() {
    if (hx < n && hy < n && can_add(hx, hy)) return false;
    for (int x = n - 1; x > 0; x--) for (int y = 0; y < x; y++) if (can_add(x, y)) { hx = x; hy = y; return false; }
    return true;
}
static void put() {
    std::string o(1, char(63 + n)); int k = 0, c = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { c = c * 2 + (a[i] >> j & 1); if (++k == 6) { o += char(63 + c); k = c = 0; } }
    if (k) o += char(63 + (c << (6 - k)));
    puts(o.c_str());
}
static void with_vertex(U N, int v) {
    a[v] = N; for (U q = N; q; q &= q - 1) a[__builtin_ctz(q)] |= 1u << v;
    if (maximal()) put();
    for (U q = N; q; q &= q - 1) a[__builtin_ctz(q)] &= ~(1u << v);
    a[v] = 0;
}
int main(int c, char **arg) {
    bool ext = c > 1 && !strcmp(arg[1], "extend"); char s[99]; long total = 0;
    while (fgets(s, 99, stdin)) {
        int m = s[0] - 63, k = 0; memset(a, 0, sizeof a); total++;
        for (int j = 1; j < m; j++) for (int i = 0; i < j; i++, k++) if ((s[1 + k / 6] - 63) >> (5 - k % 6) & 1) { a[i] |= 1u << j; a[j] |= 1u << i; }
        if (!ext) { n = m; if (maximal()) put(); continue; }
        U full = (1u << m) - 1, ok[32]; n = m + 1;
        // ok[x]: vertices y such that x and y can both be neighbours of the new vertex
        for (int x = 0; x < m; x++) { ok[x] = 0; for (int y = 0; y < m; y++) if (x != y && !path(x, y, full & ~(1u << x) & ~(1u << y), 4)) ok[x] |= 1u << y; }
        for (int S = 1; S <= 4; S++) {
            U need = 0; // vertices that must be neighbours, so that no degree drops below S (S >= 3) or stays 0
            bool skip = false;
            for (int i = 0; i < m; i++) { int d = __builtin_popcount(a[i]), least = S >= 3 ? S : 1; if (d < least) need |= 1u << i; if (d < least - 1) skip = true; }
            if (skip || __builtin_popcount(need) > S) continue;
            for (U N = (1u << S) - 1; N <= full;) {
                if ((N & need) == need) {
                    bool good = true;
                    for (U q = N; q && good; q &= q - 1) { int x = __builtin_ctz(q); if (N & ~(1u << x) & ~ok[x]) good = false; }
                    if (good) with_vertex(N, m);
                }
                U low = N & -N, r = N + low; N = (((r ^ N) >> 2) / low) | r;
            }
        }
    }
    fprintf(stderr, "%ld\n", total);
}

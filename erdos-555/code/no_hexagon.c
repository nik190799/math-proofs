/* pruning rule for nauty's geng: keep only graphs without a 6-cycle.
   geng adds the vertices one at a time, so it is enough to look for 6-cycles through the last vertex. */
#include "gtools.h"
static int path(graph *g, int x, int t, setword free, int left)
{
    setword m;
    if (left == 1) return (g[x] & bit[t]) != 0;
    m = g[x] & free;
    while (m) {
        int y = FIRSTBITNZ(m);
        m ^= bit[y];
        if (path(g, y, t, free & ~bit[y], left - 1)) return 1;
    }
    return 0;
}
int no_hexagon(graph *g, int n, int maxn)
{
    int v = n - 1;
    setword a = g[v], all = ALLMASK(n) & ~bit[v];
    while (a) {
        int x = FIRSTBITNZ(a);
        setword b;
        a ^= bit[x];
        for (b = a; b;) {
            int y = FIRSTBITNZ(b);
            b ^= bit[y];
            if (path(g, x, y, all & ~bit[x] & ~bit[y], 4)) return 1;
        }
    }
    return 0;
}

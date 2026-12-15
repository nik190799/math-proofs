/* pc_c10_c15.c -- pc_c9.c generalised to any unit A and non-generic E1 cells.
   Labels: 0 A(+1) 1 n-A(-1) 2 2A(+2) 3 n-2A(-2) [long]; 4 3A mod n (+3) 5 n-(3A mod n) (-3) [short, arcs <= LAM];
   6.. lifts rho+n (rho<=m, rho == k*A mod n, |k|<=3) [short, arcs <= m+1-rho].
   PC: union of all arcs misses <= 1 residue. Prefix Lemma: b = r+1+t-l-d (long, l>=1), t in {0,1}; shorts worst r+1-d.
   mode bit0: helper rule (t=1 only if l and l+d are values in D, n counts); bit1: no-BCP exclusion (n in D, b_n=1).
   usage: pc_c10_c15_h cell rlo rhi mode [tdrop] [dropmask] [LAM] [verbose] [brute]
   cell: 9 A=(n+e)/4 |e|<=9 ; 10 even n A<=9 ; 11 n-2A in [1,9] ; 12 odd n A<=9 ; 14 any unit A ; 15 odd n, 3|n, m<=1, any A
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define INF 1000000000
#define MXL 12
static int n, A, r, m, T, TGT, LAM = 9, NL;
static int val[MXL], stp[MXL], islong[MXL], lamd[MXL];
static int nst[MXL], st[MXL][3];
static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a < 0 ? -a : a; }
static int md(long x) { x %= n; return (int)(x < 0 ? x + n : x); }

static int pc_points(const int *len) {
    static unsigned char cov[2048];
    memset(cov, 0, n);
    for (int d = 0; d < NL; d++) if (len[d] > 0)
        for (int k = 0; k < nst[d]; k++) for (int t = 0; t < len[d] && t < n; t++) cov[md(st[d][k] + t)] = 1;
    int miss = 0; for (int z = 0; z < n; z++) miss += !cov[z];
    return miss <= 1;
}
typedef struct { int i, j, M; } Ent;
typedef struct { int x, y, f; Ent *e; int ne; } Sig;
static Sig sig[256]; static int nsig;
static int dropmask = 0;
static void build_sig(int x, int y, int f) {
    Sig *s = &sig[nsig++]; s->x = x; s->y = y; s->f = f;
    int vx = val[x], vy = val[y], vf = f >= 0 ? val[f] : 0;
    int *G = malloc(sizeof(int) * n), *H = malloc(sizeof(int) * n), *G0 = malloc(sizeof(int) * n);
    int *Mp = malloc(sizeof(int) * n * n);
    for (int z = 0; z < n; z++) G0[z] = INF;
    G0[0] = 0;
    for (int i = 0; i < n; i++) {
        if (i > 0) { int z = md((long)i * vx); if ((long)i * vx < G0[z]) G0[z] = i * vx; }
        memcpy(G, G0, sizeof(int) * n);
        for (int j = 0; j < n; j++) {
            if (j > 0) { int vyr = vy % n;
                for (int z = 0; z < n; z++) { int zz = z - vyr; if (zz < 0) zz += n; int c = G[zz] < INF ? G[zz] + vy : INF; H[z] = G[z] < c ? G[z] : c; }
                memcpy(G, H, sizeof(int) * n); }
            int M = 0;
            if (f < 0) { for (int z = 0; z < n; z++) if (G[z] > M) M = G[z]; }
            else { int vfr = vf % n; for (int z = 0; z < n; z++) { int zz = z - vfr; if (zz < 0) zz += n; int c = G[zz] < INF ? G[zz] + vf : INF; int v = G[z] < c ? G[z] : c; if (v > M) M = v; } }
            Mp[i * n + j] = M;
        }
    }
    s->e = malloc(sizeof(Ent) * n * n); s->ne = 0;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
        int M = Mp[i * n + j]; if (M >= INF) continue;
        if (i > 0 && Mp[(i - 1) * n + j] <= M) continue;
        if (j > 0 && Mp[i * n + j - 1] <= M) continue;
        s->e[s->ne].i = i; s->e[s->ne].j = j; s->e[s->ne].M = M; s->ne++;
    }
    free(G); free(H); free(G0); free(Mp);
}
static int exactM(const int *cnt) {
    int *D = malloc(sizeof(int) * n), *E = malloc(sizeof(int) * n);
    for (int z = 0; z < n; z++) D[z] = INF; D[0] = 0;
    for (int d = 0; d < NL; d++) for (int k = 0; k < cnt[d]; k++) {
        for (int z = 0; z < n; z++) { int zz = md(z - val[d]); int c = D[zz] < INF ? D[zz] + val[d] : INF; E[z] = D[z] < c ? D[z] : c; }
        memcpy(D, E, sizeof(int) * n);
    }
    int M = 0; for (int z = 0; z < n; z++) if (D[z] > M) M = D[z];
    free(D); free(E); return M;
}
static int bot[MXL], pres[MXL];
static long best_cost(int *wsig, int *wi, int *wj) {
    long best = (long)INF * 4; *wsig = -1;
    for (int s = 0; s < nsig; s++) {
        if (dropmask >> s & 1) continue;
        Sig *S = &sig[s];
        if (S->f >= 0 && !pres[S->f]) continue;
        int bf = S->f >= 0 ? bot[S->f] : 0;
        for (int k = 0; k < S->ne; k++) {
            Ent *E = &S->e[k];
            if (E->i > 0 && !pres[S->x]) continue;
            if (E->j > 0 && !pres[S->y]) continue;
            long c = (long)E->i * bot[S->x] + (long)E->j * bot[S->y] + bf + E->M + (E->M + r + n - 1) / n;
            if (c < best) { best = c; *wsig = s; *wi = E->i; *wj = E->j; }
        }
    }
    return best;
}
/* fallback: any 3 present labels, all counts (x,y,z copies), exact M; returns cost<=TGT found, fills cnt */
static long triple_search(int *cnt) {
    int *a1 = malloc(sizeof(int) * n), *a2 = malloc(sizeof(int) * n), *a3 = malloc(sizeof(int) * n);
    long res = -1;
    for (int p = 0; p < NL && res < 0; p++) if (pres[p]) for (int q = p + 1; q < NL && res < 0; q++) if (pres[q]) for (int s = q + 1; s < NL && res < 0; s++) if (pres[s]) {
        for (int x = 1; x < n && res < 0; x++) { if ((long)x * bot[p] + n - 1 > TGT) break;
            for (int t = 0; t < n; t++) a1[t] = INF;
            for (int a = 0; a <= x; a++) { int rr = md((long)a * val[p]); if (a * val[p] < a1[rr]) a1[rr] = a * val[p]; }
            memcpy(a2, a1, sizeof(int) * n);
            for (int y = 1; y < n && res < 0; y++) { if ((long)x * bot[p] + (long)y * bot[q] + n - 1 > TGT) break;
                for (int t = 0; t < n; t++) { int v = a1[md((long)t - (long)y * val[q])]; if (v < INF && v + y * val[q] < a2[t]) a2[t] = v + y * val[q]; }
                memcpy(a3, a2, sizeof(int) * n);
                for (int z = 1; z < n; z++) { long sb = (long)x * bot[p] + (long)y * bot[q] + (long)z * bot[s]; if (sb + n - 1 > TGT) break;
                    for (int t = 0; t < n; t++) { int v = a2[md((long)t - (long)z * val[s])]; if (v < INF && v + z * val[s] < a3[t]) a3[t] = v + z * val[s]; }
                    long M = 0; for (int t = 0; t < n; t++) { if (a3[t] >= INF) { M = -1; break; } if (a3[t] > M) M = a3[t]; }
                    if (M >= 0) { long C = sb + M + (M + r + n - 1) / n; if (C <= TGT) { res = C; memset(cnt, 0, sizeof(int) * MXL); cnt[p] = x; cnt[q] = y; cnt[s] = z; break; } }
                } } } }
    free(a1); free(a2); free(a3); return res;
}

static long gsearch(int K, const int *v, const long *b, int *cx, char *desc) {
    int *a1 = malloc(sizeof(int) * n), *a2 = malloc(sizeof(int) * n), *a3 = malloc(sizeof(int) * n);
    long res = -1;
    for (int p = 0; p < K && res < 0; p++) for (int q = 0; q < K && res < 0; q++) if (q != p) for (int s = q + 1; s <= K && res < 0; s++) if (s != p) {
        /* s == K means pair (p,q) only */
        for (int x = 1; x < n && res < 0; x++) { if ((long)x * b[p] + n - 1 > TGT) break;
            for (int t = 0; t < n; t++) a1[t] = INF;
            for (int a = 0; a <= x; a++) { int rr = md((long)a * v[p]); if (a * v[p] < a1[rr]) a1[rr] = a * v[p]; }
            memcpy(a2, a1, sizeof(int) * n);
            for (int y = 1; y < n && res < 0; y++) { if ((long)x * b[p] + (long)y * b[q] + n - 1 > TGT) break;
                for (int t = 0; t < n; t++) { int w = a1[md((long)t - (long)y * v[q])]; if (w < INF && w + y * v[q] < a2[t]) a2[t] = w + y * v[q]; }
                if (s == K) { long M = 0; for (int t = 0; t < n; t++) { if (a2[t] >= INF) { M = -1; break; } if (a2[t] > M) M = a2[t]; }
                    if (M >= 0) { long C = (long)x * b[p] + (long)y * b[q] + M + (M + r + n - 1) / n; if (C <= TGT) { res = C; sprintf(desc, "%dx%d %dx%d", v[p], x, v[q], y); } }
                    continue; }
                memcpy(a3, a2, sizeof(int) * n);
                for (int z = 1; z < n; z++) { long sb = (long)x * b[p] + (long)y * b[q] + (long)z * b[s]; if (sb + n - 1 > TGT) break;
                    for (int t = 0; t < n; t++) { int w = a2[md((long)t - (long)z * v[s])]; if (w < INF && w + z * v[s] < a3[t]) a3[t] = w + z * v[s]; }
                    long M = 0; for (int t = 0; t < n; t++) { if (a3[t] >= INF) { M = -1; break; } if (a3[t] > M) M = a3[t]; }
                    if (M >= 0) { long C = sb + M + (M + r + n - 1) / n; if (C <= TGT) { res = C; sprintf(desc, "%dx%d %dx%d %dx%d", v[p], x, v[q], y, v[s], z); break; } }
                } } } }
    free(a1); free(a2); free(a3); (void)cx; return res;
}
#define HS (1 << 21)
static unsigned long long *hset; static unsigned *hused; static int nhused;
static int hins(unsigned long long key) {
    unsigned long long h = key * 0x9E3779B97F4A7C15ULL; unsigned idx = (unsigned)(h >> 43) & (HS - 1);
    while (hset[idx]) { if (hset[idx] == key) return 0; idx = (idx + 1) & (HS - 1); }
    hset[idx] = key; hused[nhused++] = idx; return 1;
}
static void hclear(void) { for (int i = 0; i < nhused; i++) hset[hused[i]] = 0; nhused = 0; }
static int cell;
static unsigned long long vkey(const int *len) { unsigned long long k = 0;
    for (int d = 0; d < 4; d++) k = k * 1031 + (unsigned)(len[d] + 1);
    for (int d = 4; d < 6; d++) k = k * 16 + (unsigned)(len[d] + 1);
    for (int d = 6; d < NL; d++) k = k * 8 + (unsigned)(len[d] + 1);
    return k + 1; }
static int infam(void) {
    switch (cell) {
    case 9: { int e = 4 * A - n; return e != 0 && e >= -9 && e <= 9; }
    case 10: return n % 2 == 0 && A <= 9;
    case 11: return n - 2 * A >= 1 && n - 2 * A <= 9;
    case 12: return n % 2 == 1 && A <= 9;
    case 14: return 1;
    case 15: return n % 2 == 1 && n % 3 == 0;
    case 16: return n % 3 == 0;
    }
    return 0;
}
/* family tag for reporting (cell 14): S small A<=9, H ||2A||<=9, Q |4A-n|<=9, V |3A-n|<=9, G generic */
static char famtag(void) {
    if (A <= 9) return 'S'; if (n - 2 * A <= 9) return 'H';
    int e4 = 4 * A - n; if (e4 >= -9 && e4 <= 9) return 'Q';
    int e3 = 3 * A - n; if (e3 >= -9 && e3 <= 9) return 'V';
    return 'G';
}
int main(int argc, char **argv) {
    cell = atoi(argv[1]); int rlo = atoi(argv[2]), rhi = atoi(argv[3]); int mode = atoi(argv[4]);
    int tdrop = argc > 5 ? atoi(argv[5]) : 0;
    dropmask = argc > 6 ? (int)strtol(argv[6], 0, 0) : 0;
    if (argc > 7) LAM = atoi(argv[7]);
    int verbose = argc > 8 ? atoi(argv[8]) : 0;
    int brute = argc > 9 ? atoi(argv[9]) : 0;
    int mmax = (cell == 15 || cell == 16) ? 1 : 3;
    int notriple = getenv("NOTRIPLE") != 0;
    hset = calloc(HS, sizeof(unsigned long long)); hused = malloc(sizeof(unsigned) * HS);
    static long nvec[2000], nfail[2000], ncomb[2000], minmar[2000], nexcl[2000], ntrip[2000];
    static long ffam[2000][5], nolong[2000], f3n[2000]; int capm[4] = {9, 8, 8, 7};
    for (int i = 0; i < 2000; i++) minmar[i] = 1L << 40;
    for (n = rlo - mmax; n <= rhi; n++) {
        if (n < 20) continue;
        for (A = 1; 2 * A < n; A++) {
            if (gcd(A, n) != 1 || !infam()) continue;
            char ft = famtag();
            int v3 = (3 * A) % n;
            int base[6] = {A, n - A, 2 * A, n - 2 * A, v3, n - v3}, bst[6] = {1, -1, 2, -2, 3, -3};
            int any = 0; for (m = 0; m <= mmax; m++) if (n + m >= rlo && n + m <= rhi) any = 1;
            if (!any) continue;
            for (int d = 0; d < 6; d++) val[d] = base[d];
            nsig = 0;
            for (int x = 0; x < 6; x++) for (int y = x + 1; y < 6; y++) build_sig(x, y, -1);
            for (int k = 0; k < 6; k++) if (bst[k] & 1) build_sig(2, 3, k);
            int nbase = nsig;
            for (m = 0; m <= mmax; m++) {
                r = n + m; if (r < rlo || r > rhi) continue;
                NL = 0;
                for (int d = 0; d < 6; d++) { val[NL] = base[d]; stp[NL] = bst[d]; islong[NL] = d < 4; NL++; }
                for (int rho = 1; rho <= m; rho++) for (int k = 0; k < 6; k++) if (md(rho - (long)bst[k] * A) == 0) {
                    val[NL] = n + rho; stp[NL] = bst[k]; islong[NL] = 0; lamd[NL] = m + 1 - rho; NL++; }
                for (int d = 0; d < NL; d++) {
                    int j = stp[d]; nst[d] = abs(j);
                    for (int k = 0; k < abs(j); k++) st[d][k] = j > 0 ? md((long)k * A) : md(n - (long)(abs(j) - k) * A);
                    if (md(val[d] - (long)stp[d] * A) != 0) { printf("BAD val\n"); return 1; }
                }
                for (int d = 4; d < 6; d++) lamd[d] = LAM < r - val[d] ? LAM : r - val[d];
                T = r * (r + 4) / 3; TGT = T + n - r - tdrop;
                ncomb[r]++;
                nsig = nbase;
                for (int x = 0; x < NL; x++) for (int y = x + 1; y < NL; y++) if (y >= 6) build_sig(x, y, -1);
                for (int k = 6; k < NL; k++) if (stp[k] & 1) build_sig(2, 3, k);
                hclear();
                int lmax[MXL]; for (int d = 0; d < NL; d++) lmax[d] = d < 4 ? r - val[d] : lamd[d];
                long nmin_enum = 0;
                for (int P = 0; P < (1 << NL); P++) {
                    int odd = 0; for (int d = 0; d < NL; d++) if ((P >> d & 1) && (stp[d] & 1)) odd = 1;
                    if (!odd) continue; /* F4 */
                    if (!(P & 15)) { nolong[r]++; continue; } /* only +-3theta (+lifts): relabel theta'=3theta (3 !| n) or gcd 3 (3 | n) */
                    int len[MXL];
                    for (int d = 0; d < NL; d++) pres[d] = P >> d & 1;
                    if (mode & 4) { int cp = capm[m] < LAM ? capm[m] : LAM; if (pres[0] || pres[1]) cp = cp < 4 - m ? cp : 4 - m;
                        for (int d = 4; d < 6; d++) { lamd[d] = cp < r - val[d] ? cp : r - val[d]; lmax[d] = lamd[d]; } }
                    int ss[40], ns = 0;
                    for (int d = 0; d < NL; d++) if (pres[d]) for (int k = 0; k < nst[d]; k++) {
                        int s = st[d][k], dup = 0; for (int q = 0; q < ns; q++) if (ss[q] == s) dup = 1;
                        if (!dup) ss[ns++] = s; }
                    for (int a = 0; a < ns; a++) for (int b = a + 1; b < ns; b++) if (ss[b] < ss[a]) { int t = ss[a]; ss[a] = ss[b]; ss[b] = t; }
                    int g0[40], gl[40], ng = ns;
                    for (int q = 0; q < ns; q++) { g0[q] = ss[q]; gl[q] = (q + 1 < ns ? ss[q + 1] : ss[0] + n) - ss[q]; }
                    int dist[40][MXL], rs[40];
                    for (int q = 0; q < ng; q++) {
                        rs[q] = -INF;
                        for (int d = 0; d < NL; d++) {
                            dist[q][d] = INF; if (!pres[d]) continue;
                            for (int k = 0; k < nst[d]; k++) { int dd = md(g0[q] - st[d][k]); if (dd < dist[q][d]) dist[q][d] = dd; }

                        }
                    }
                    for (int miss = 0; miss < ng; miss++) {
                        int need[40], cand[40][MXL], nc[40], ok = 1;
                        for (int q = 0; q < ng; q++) {
                            need[q] = gl[q] - (q == miss); nc[q] = 0;
                            if (rs[q] >= need[q]) { nc[q] = -1; continue; }
                            for (int d = 0; d < NL; d++) if (pres[d] && need[q] + dist[q][d] <= lmax[d]) cand[q][nc[q]++] = d;
                            if (!nc[q]) ok = 0;
                        }
                        if (!ok) continue;
                        int idx[40] = {0};
                        for (;;) {
                            for (int d = 0; d < NL; d++) len[d] = pres[d] ? 0 : -1;
                            for (int q = 0; q < ng; q++) if (nc[q] > 0) {
                                int d = cand[q][idx[q]], L = need[q] + dist[q][d];
                                if (L > len[d]) len[d] = L; }
                            if (!pc_points(len)) { printf("BUG: assignment vector not PC n=%d A=%d\n", n, A); return 1; }
                            int minimal = 1;
                            for (int d = 0; d < NL && minimal; d++) if (len[d] >= 1) { len[d]--; if (pc_points(len)) minimal = 0; len[d]++; }
                            if (minimal) {
                                unsigned long long key = vkey(len);
                                if (hins(key)) {
                                    nmin_enum++;
                                    if (mode & 8) { /* helpers arbitrary: branch t_d in {0,1} for the 4 E1 long labels; t=1 puts l_d, l_d+d in D */
                                        int ld[4], nl = 0; for (int d = 0; d < 4; d++) if (pres[d] && len[d] >= 1) ld[nl++] = d;
                                        long worst = 1L << 40; int allex = 1;
                                        for (int tm = 0; tm < (1 << nl); tm++) {
                                            int V[MXL + 8], K = 0, bad = 0; long Bv[MXL + 8];
                                            for (int d = 0; d < NL; d++) if (pres[d]) {
                                                int t = 1; for (int k = 0; k < nl; k++) if (ld[k] == d) t = tm >> k & 1;
                                                int b = len[d] >= 1 ? r + 1 + t - len[d] - val[d] : r + 1 - val[d];
                                                if (b < (val[d] < n ? 2 : 1)) bad = 1;
                                                bot[d] = b; V[K] = val[d]; Bv[K] = b; K++; } else bot[d] = 0;
                                            for (int k = 0; k < nl && !bad; k++) if (tm >> k & 1) { int d = ld[k]; int hh[2] = {len[d], len[d] + val[d]};
                                                for (int u = 0; u < 2; u++) { int h = hh[u]; if (h == n) continue; if (h > r) { bad = 1; break; }
                                                    long hb = r + 1 - h; if (h < n && hb < 2) { bad = 1; break; }
                                                    int f = -1; for (int z = 0; z < K; z++) if (V[z] == h) f = z;
                                                    if (f >= 0) { if (hb < Bv[f]) Bv[f] = hb; } else { V[K] = h; Bv[K] = hb; K++; } } }
                                            if (bad) continue;
                                            if (mode & 2) { int bcp = 0; for (int p = 0; p < K && !bcp; p++) { if (gcd(V[p], n) == 1 && (Bv[p] > 1 ? Bv[p] : 1) + V[p] + n <= r + 2) bcp = 1;
                                                    for (int q = p + 1; q < K; q++) if (gcd(V[p], V[q]) == 1 && (Bv[p] > Bv[q] ? Bv[p] : Bv[q]) + V[p] + V[q] <= r + 2) bcp = 1; }
                                                if (bcp) continue; }
                                            allex = 0;
                                            /* helper-reduced bottoms of present labels */
                                            for (int d = 0; d < NL; d++) if (pres[d]) for (int z = 0; z < K; z++) if (V[z] == val[d] && Bv[z] < bot[d]) bot[d] = Bv[z];
                                            int ws, wi, wj; long c = best_cost(&ws, &wi, &wj); char desc[200] = "sig";
                                            if (c > TGT && K > 0) { int cx[3]; long c2 = gsearch(K, V, Bv, cx, desc); if (c2 >= 0) c = c2; }
                                            if (TGT - c < worst) worst = TGT - c;
                                            if (c > TGT && verbose) { printf("FAILH r=%d n=%d A=%d m=%d tm=%d labels:", r, n, A, m, tm); for (int z = 0; z < K; z++) printf(" %d/%ld", V[z], Bv[z]); printf("\n"); }
                                            if (verbose > 1 && c <= TGT) { printf("OKH r=%d n=%d A=%d m=%d P=%d tm=%d len=", r, n, A, m, P, tm); for (int d = 0; d < NL; d++) printf("%d%s", len[d], d + 1 < NL ? "," : ""); if (!strcmp(desc, "sig")) { Sig *S = &sig[ws]; sprintf(desc, "%dx%d %dx%d", val[S->x], wi, val[S->y], wj); if (S->f >= 0) sprintf(desc + strlen(desc), " %dx1", val[S->f]); } printf(" cover=%s cost=%ld TGT=%d labels:", desc, c, TGT); for (int z = 0; z < K; z++) printf(" %d/%ld", V[z], Bv[z]); printf("\n"); }
                                        }
                                        if (allex) { nexcl[r]++; continue; }
                                        nvec[r]++;
                                        if (worst < minmar[r]) minmar[r] = worst;
                                        if (worst < 0) { nfail[r]++; ffam[r][ft == 'S' ? 0 : ft == 'H' ? 1 : ft == 'Q' ? 2 : ft == 'V' ? 3 : 4]++; }
                                        continue;
                                    }
                                    int infeas = 0;
                                    for (int d = 0; d < NL; d++) if (pres[d]) {
                                        int b = r + 1 - val[d];
                                        if (len[d] >= 1) {
                                            int t = 1;
                                            if (mode & 1) { int h1 = len[d], h2 = len[d] + val[d], ok1 = (h1 == n), ok2 = (h2 == n);
                                                for (int k = 0; k < NL; k++) if (pres[k]) { if (val[k] == h1) ok1 = 1; if (val[k] == h2) ok2 = 1; }
                                                t = ok1 && ok2; }
                                            b = r + 1 + t - len[d] - val[d];
                                        }
                                        bot[d] = b;
                                        if (b < (val[d] < n ? 2 : 1)) { if (mode & 1) infeas = 1; else { printf("BUG bottom n=%d A=%d d=%d b=%d\n", n, A, val[d], b); return 1; } }
                                    } else bot[d] = 0;
                                    if ((mode & 2) && !infeas) {
                                        for (int p = 0; p < NL; p++) if (pres[p]) {
                                            if (gcd(val[p], n) == 1 && (bot[p] > 1 ? bot[p] : 1) + val[p] + n <= r + 2) infeas = 2;
                                            for (int q = p + 1; q < NL; q++)
                                                if (pres[q] && gcd(val[p], val[q]) == 1 && (bot[p] > bot[q] ? bot[p] : bot[q]) + val[p] + val[q] <= r + 2) infeas = 2; }
                                    }
                                    if (infeas) { nexcl[r]++; continue; }
                                    int ws, wi, wj; long c = best_cost(&ws, &wi, &wj);
                                    nvec[r]++;
                                    int cnt[MXL] = {0};
                                    long mar = (long)TGT - c;
                                    if (mar >= 0) { Sig *S = &sig[ws]; cnt[S->x] += wi; cnt[S->y] += wj; if (S->f >= 0) cnt[S->f] += 1; }
                                    else if (!notriple) { long c3 = triple_search(cnt); if (c3 >= 0) { c = c3; mar = TGT - c; ntrip[r]++; } }
                                    if (mar < minmar[r] && mar > -1000000) minmar[r] = mar;
                                    if (mar < 0 && n % 3 == 0 && m >= 2) f3n[r]++;
                                    if (mar < 0) {
                                        nfail[r]++; ffam[r][ft == 'S' ? 0 : ft == 'H' ? 1 : ft == 'Q' ? 2 : ft == 'V' ? 3 : 4]++;
                                        if (verbose) { printf("FAIL r=%d n=%d A=%d m=%d fam=%c P=%d len=", r, n, A, m, ft, P); for (int d = 0; d < 4; d++) printf("%d,", len[d]); printf(" bots="); for (int d = 0; d < NL; d++) if (pres[d]) printf("%d/%d ", val[d], bot[d]); printf("best=%ld TGT=%d\n", c, TGT); }
                                    } else {
                                        int M = exactM(cnt); long cc = 0;
                                        for (int d = 0; d < NL; d++) cc += (long)cnt[d] * (cnt[d] ? bot[d] : 0);
                                        cc += M + (M + r + n - 1) / n;
                                        if (cc != c) { printf("BUG cost mismatch %ld %ld\n", cc, c); return 1; }
                                        if (verbose > 1) { printf("OK r=%d n=%d A=%d m=%d P=%d len=", r, n, A, m, P); for (int d = 0; d < NL; d++) printf("%d%s", len[d], d + 1 < NL ? "," : ""); printf(" cnt="); for (int d = 0; d < NL; d++) printf("%d%s", cnt[d], d + 1 < NL ? "," : ""); printf(" M=%d cost=%ld TGT=%d\n", M, c, TGT); }
                                    }
                                }
                            }
                            int q = 0;
                            for (; q < ng; q++) { if (nc[q] <= 0) continue; if (++idx[q] < nc[q]) break; idx[q] = 0; }
                            if (q == ng) break;
                        }
                    }
                }
                if (brute) { /* brute force: ALL length vectors (every label), PC + minimal, compare with enumerated set */
                    long nb = 0, miss = 0, bskip = 0, btest = 0;
                    for (int P = 0; P < (1 << NL); P++) {
                        int odd = 0; for (int d = 0; d < NL; d++) if ((P >> d & 1) && (stp[d] & 1)) odd = 1;
                        if (!odd || !(P & 15)) continue;
                        int lm[MXL]; for (int d = 0; d < NL; d++) lm[d] = d < 4 ? r - val[d] : lamd[d];
                        if (mode & 4) { int cp = capm[m] < LAM ? capm[m] : LAM; if ((P & 1) || (P & 2)) cp = cp < 4 - m ? cp : 4 - m;
                            for (int d = 4; d < 6; d++) lm[d] = cp < r - val[d] ? cp : r - val[d]; }
                        int len[MXL]; for (int d = 0; d < NL; d++) len[d] = (P >> d & 1) ? 0 : -1;
                        double box = 1; for (int d = 0; d < NL; d++) if (P >> d & 1) box *= lm[d] + 1;
                        if (box > brute * 1e5) { bskip++; continue; } btest++;
                        for (;;) {
                            if (pc_points(len)) { int minimal = 1;
                                for (int d = 0; d < NL && minimal; d++) if (len[d] >= 1) { len[d]--; if (pc_points(len)) minimal = 0; len[d]++; }
                                if (minimal) { nb++; if (hins(vkey(len))) miss++; } }
                            int d = 0;
                            for (; d < NL; d++) { if (len[d] < 0) continue; if (++len[d] <= lm[d]) break; len[d] = 0; }
                            if (d == NL) break;
                        }
                    }
                    printf("BRUTE n=%d A=%d m=%d enumerated=%ld brute=%ld brute_not_enumerated=%ld patterns_tested=%ld skipped=%ld\n", n, A, m, nmin_enum, nb, miss, btest, bskip);
                }
                for (int s = nbase; s < nsig; s++) free(sig[s].e);
            }
            for (int s = 0; s < nbase; s++) free(sig[s].e);
        }
    }
    for (int rr = rlo; rr <= rhi; rr++) if (ncomb[rr])
        printf("r=%d combos=%ld vectors=%ld excluded=%ld fail=%ld (S%ld H%ld Q%ld V%ld G%ld) bytriple=%ld nolongP=%ld fail3n_m>=2=%ld minmargin=%ld\n", rr, ncomb[rr], nvec[rr], nexcl[rr], nfail[rr], ffam[rr][0], ffam[rr][1], ffam[rr][2], ffam[rr][3], ffam[rr][4], ntrip[rr], nolong[rr], f3n[rr], minmar[rr]);
    return 0;
}

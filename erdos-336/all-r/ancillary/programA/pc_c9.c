/* pc_c9.c -- independent engine for cell C9 (Q4 family A=(n+e)/4), written from the cell model (F1-F5).
   Labels (index: value, theta-step): 0 A (A,+1) 1 A' (n-A,-1) 2 B (2A,+2) 3 B' (n-2A,-2) 4 S3 (3A,+3) 5 S3' (n-3A,-3)
   Arcs (PC, F2): step j>0: starts 0,A,..,(j-1)A ; j<0: n-|j|A,..,n-A ; all of length l_d. Union misses <= 1 point.
   Prefix Lemma (F1): b_d <= min(r+1-d, r+2-l_d-d), l_d <= r-d. Shorts (4,5): arcs <= LAM (F3), bottom worst r+1-d.
   F4: some odd-step label (0,1,4,5) present.
   Cost C(F) = sum b + M + ceil((M+r)/n), M = max over residues of least sub-multiset sum. TGT = T+n-r.
   usage: pc_c9 rlo rhi [tdrop] [dropmask] [lam] [verbose]
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define INF 1000000000
#define NL 6
static int n, A, e, r, m, T, TGT, LAM = 9;
static int val[NL], stp[NL];
static int nst[NL], st[NL][3];

static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }
static int md(int x) { x %= n; return x < 0 ? x + n : x; }

/* ---------- PC by direct point coverage (independent of gap logic) ---------- */
static int pc_points(const int *len) {
    static unsigned char cov[1024];
    memset(cov, 0, n);
    for (int d = 0; d < NL; d++) if (len[d] > 0)
        for (int k = 0; k < nst[d]; k++) for (int t = 0; t < len[d] && t < n; t++) cov[md(st[d][k] + t)] = 1;
    int miss = 0; for (int z = 0; z < n; z++) miss += !cov[z];
    return miss <= 1;
}

/* ---------- cover menu ---------- */
typedef struct { int i, j, M; } Ent;
typedef struct { int x, y, f; Ent *e; int ne; } Sig;
static Sig sig[64]; static int nsig;
static int dropmask = 0;

static void build_sig(int x, int y, int f) {
    Sig *s = &sig[nsig++]; s->x = x; s->y = y; s->f = f;
    int vx = val[x], vy = val[y], vf = f >= 0 ? val[f] : 0;
    int *G = malloc(sizeof(int) * n), *H = malloc(sizeof(int) * n), *G0 = malloc(sizeof(int) * n);
    int *Mp = malloc(sizeof(int) * n * n);  /* M(i,j) */
    for (int z = 0; z < n; z++) G0[z] = INF;
    G0[0] = 0;
    for (int i = 0; i < n; i++) {
        if (i > 0) { int z = md((long)i * vx); if ((long)i * vx < G0[z]) G0[z] = i * vx; }
        memcpy(G, G0, sizeof(int) * n);
        for (int j = 0; j < n; j++) {
            if (j > 0) { /* add one copy of y */
                for (int z = 0; z < n; z++) { int zz = z - vy; if (zz < 0) zz += n; int c = G[zz] < INF ? G[zz] + vy : INF; H[z] = G[z] < c ? G[z] : c; }
                memcpy(G, H, sizeof(int) * n);
            }
            int M = 0;
            if (f < 0) { for (int z = 0; z < n; z++) if (G[z] > M) M = G[z]; }
            else for (int z = 0; z < n; z++) { int zz = z - vf; if (zz < 0) zz += n; int c = G[zz] < INF ? G[zz] + vf : INF; int v = G[z] < c ? G[z] : c; if (v > M) M = v; }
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

/* exact M by independent DP straight from a count vector (used to re-verify winning covers) */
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

static int bot[NL], pres[NL];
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

/* ---------- hash set of checked vectors ---------- */
#define HS (1 << 22)
static unsigned long long *hset;
static int hins(unsigned long long key) {
    unsigned long long h = key * 0x9E3779B97F4A7C15ULL; unsigned idx = (unsigned)(h >> 42) & (HS - 1);
    while (hset[idx]) { if (hset[idx] == key) return 0; idx = (idx + 1) & (HS - 1); }
    hset[idx] = key; return 1;
}

int main(int argc, char **argv) {
    int rlo = atoi(argv[1]), rhi = atoi(argv[2]);
    int tdrop = argc > 3 ? atoi(argv[3]) : 0;
    dropmask = argc > 4 ? (int)strtol(argv[4], 0, 0) : 0;
    if (argc > 5) LAM = atoi(argv[5]);
    int verbose = argc > 6 ? atoi(argv[6]) : 0;
    int mode = argc > 7 ? atoi(argv[7]) : 0; /* bit0: Prefix-Lemma helpers in E1 decide t_d; bit1: no-BCP exclusion */
    static long nexcl[2000];
    hset = calloc(HS, sizeof(unsigned long long));
    /* per-r stats */
    static long nvec[2000], nfail[2000], ncomb[2000], minmar[2000];
    for (int i = 0; i < 2000; i++) minmar[i] = 1L << 40;
    for (n = rlo - 3; n <= rhi; n++) {
        if (n < 50) continue;
        for (e = -9; e <= 9; e++) {
            if (e == 0 || (n + e) % 4) continue;
            A = (n + e) / 4;
            if (A < 1 || 2 * A >= n || gcd(A, n) != 1) continue;
            val[0] = A; val[1] = n - A; val[2] = 2 * A; val[3] = n - 2 * A; val[4] = 3 * A; val[5] = n - 3 * A;
            stp[0] = 1; stp[1] = -1; stp[2] = 2; stp[3] = -2; stp[4] = 3; stp[5] = -3;
            for (int d = 0; d < NL; d++) {
                int j = stp[d]; nst[d] = abs(j);
                for (int k = 0; k < abs(j); k++) st[d][k] = j > 0 ? md(k * A) : md(n - (abs(j) - k) * A);
            }
            /* sanity: residues of val = step*A */
            for (int d = 0; d < NL; d++) if (md(val[d] - stp[d] * A) != 0) { printf("BAD val\n"); return 1; }
            nsig = 0;
            for (int x = 0; x < NL; x++) for (int y = x + 1; y < NL; y++) build_sig(x, y, -1);
            int fills[4] = {0, 1, 4, 5};
            for (int k = 0; k < 4; k++) build_sig(2, 3, fills[k]);
            for (m = 0; m <= 3; m++) {
                r = n + m; if (r < rlo || r > rhi) continue;
                T = r * (r + 4) / 3; TGT = T + n - r - tdrop;
                ncomb[r]++;
                memset(hset, 0, sizeof(unsigned long long) * HS);
                int lmax[NL]; for (int d = 0; d < NL; d++) lmax[d] = r - val[d];
                int lamd[NL]; for (int d = 4; d < 6; d++) lamd[d] = LAM < lmax[d] ? LAM : lmax[d];
                for (int P = 0; P < 64; P++) {
                    if (!(P & 0x33)) continue; /* F4: an odd-step label (A, A', S3, S3') present */
                    int len[NL];
                    for (int d = 0; d < NL; d++) pres[d] = P >> d & 1;
                    /* starts of present labels */
                    int ss[16], ns = 0;
                    for (int d = 0; d < NL; d++) if (pres[d]) for (int k = 0; k < nst[d]; k++) {
                        int s = st[d][k], dup = 0; for (int q = 0; q < ns; q++) if (ss[q] == s) dup = 1;
                        if (!dup) ss[ns++] = s;
                    }
                    for (int a = 0; a < ns; a++) for (int b = a + 1; b < ns; b++) if (ss[b] < ss[a]) { int t = ss[a]; ss[a] = ss[b]; ss[b] = t; }
                    int g0[16], gl[16], ng = ns;
                    for (int q = 0; q < ns; q++) { g0[q] = ss[q]; gl[q] = (q + 1 < ns ? ss[q + 1] : ss[0] + n) - ss[q]; }
                    /* dist of label d's nearest start before g0 */
                    int dist[16][NL], rs[16];
                    for (int q = 0; q < ng; q++) {
                        rs[q] = -INF;
                        for (int d = 0; d < NL; d++) {
                            dist[q][d] = INF; if (!pres[d]) continue;
                            for (int k = 0; k < nst[d]; k++) { int dd = md(g0[q] - st[d][k]); if (dd < dist[q][d]) dist[q][d] = dd; }
                            if (d >= 4) { int R = lamd[d] - dist[q][d]; if (R > rs[q]) rs[q] = R; }
                        }
                    }
                    for (int miss = 0; miss < ng; miss++) {
                        int need[16], cand[16][4], nc[16], ok = 1;
                        for (int q = 0; q < ng; q++) {
                            need[q] = gl[q] - (q == miss); nc[q] = 0;
                            if (rs[q] >= need[q]) { nc[q] = -1; continue; }
                            for (int d = 0; d < 4; d++) if (pres[d] && need[q] + dist[q][d] <= lmax[d]) cand[q][nc[q]++] = d;
                            if (!nc[q]) ok = 0;
                        }
                        if (!ok) continue;
                        int idx[16] = {0};
                        for (;;) {
                            for (int d = 0; d < NL; d++) len[d] = pres[d] ? 0 : -1;
                            for (int d = 4; d < 6; d++) if (pres[d]) len[d] = lamd[d];
                            for (int q = 0; q < ng; q++) if (nc[q] > 0) {
                                int d = cand[q][idx[q]], L = need[q] + dist[q][d];
                                if (L > len[d]) len[d] = L;
                            }
                            /* PC must hold; minimality: shortening any long arc breaks PC */
                            int good = pc_points(len);
                            if (!good) { printf("BUG: assignment vector not PC n=%d e=%d\n", n, e); return 1; }
                            int minimal = 1;
                            for (int d = 0; d < 4 && minimal; d++) if (len[d] >= 1) { len[d]--; if (pc_points(len)) minimal = 0; len[d]++; }
                            if (minimal) {
                                unsigned long long key = (unsigned long long)P;
                                for (int d = 0; d < 4; d++) key = key * 1031 + (unsigned)(len[d] + 1);
                                key += 1;
                                if (hins(key)) {
                                    int infeas = 0;
                                    if (verbose == 3) printf("VEC %d %d %d %d %d %d %d %d\n", r, e, P, len[0], len[1], len[2], len[3], n);
                                    for (int d = 0; d < NL; d++) if (pres[d]) {
                                        int b = r + 1 - val[d];
                                        if (d < 4 && len[d] >= 1) {
                                            int t = 1;
                                            if (mode & 1) { /* t_d = 1 needs helpers len and len+d in D (all labels in E1: F5) */
                                                int h1 = len[d], h2 = len[d] + val[d], ok1 = (h1 == n), ok2 = (h2 == n);
                                                for (int k = 0; k < NL; k++) if (pres[k]) { if (val[k] == h1) ok1 = 1; if (val[k] == h2) ok2 = 1; }
                                                t = ok1 && ok2;
                                            }
                                            b = r + 1 + t - len[d] - val[d];
                                        }
                                        bot[d] = b; if (b < 2) { if (mode & 1) infeas = 1; else { printf("BUG bottom\n"); return 1; } }
                                    } else bot[d] = 0;
                                    if ((mode & 2) && !infeas) /* BCP at the max bottoms => every real profile above is BCP */
                                        for (int p = 0; p < NL; p++) for (int q = p + 1; q < NL; q++)
                                            if (pres[p] && pres[q] && gcd(val[p], val[q]) == 1 && (bot[p] > bot[q] ? bot[p] : bot[q]) + val[p] + val[q] <= r + 2) infeas = 2;
                                    if (infeas) { nexcl[r]++; continue; }
                                    int ws, wi, wj; long c = best_cost(&ws, &wi, &wj);
                                    nvec[r]++;
                                    long mar = (long)TGT - c;
                                    if (mar < minmar[r]) minmar[r] = mar;
                                    if (mar < 0) {
                                        nfail[r]++;
                                        if (verbose) printf("FAIL r=%d n=%d e=%d m=%d A=%d P=%d len=%d,%d,%d,%d best=%ld TGT=%d\n", r, n, e, m, A, P, len[0], len[1], len[2], len[3], c, TGT);
                                    } else {
                                        /* re-verify winning cover with an independent DP from counts */
                                        int cnt[NL] = {0}; Sig *S = &sig[ws]; cnt[S->x] += wi; cnt[S->y] += wj; if (S->f >= 0) cnt[S->f] += 1;
                                        int M = exactM(cnt); long cc = 0;
                                        for (int d = 0; d < NL; d++) cc += (long)cnt[d] * (cnt[d] ? bot[d] : 0);
                                        cc += M + (M + r + n - 1) / n;
                                        if (cc != c) { printf("BUG cost mismatch %ld %ld\n", cc, c); return 1; }
                                        if (verbose > 1) printf("OK r=%d n=%d e=%d m=%d P=%d len=%d,%d,%d,%d sig=(%d,%d,%d) i=%d j=%d M=%d cost=%ld TGT=%d\n", r, n, e, m, P, len[0], len[1], len[2], len[3], S->x, S->y, S->f, wi, wj, M, c, TGT);
                                    }
                                }
                            }
                            int q = 0;
                            for (; q < ng; q++) { if (nc[q] <= 0) continue; if (++idx[q] < nc[q]) break; idx[q] = 0; }
                            if (q == ng) break;
                        }
                    }
                }
            }
            for (int s = 0; s < nsig; s++) free(sig[s].e);
        }
    }
    for (int rr = rlo; rr <= rhi; rr++)
        printf("r=%d combos=%ld vectors=%ld excluded=%ld fail=%ld minmargin=%ld\n", rr, ncomb[rr], nvec[rr], nexcl[rr], nfail[rr], minmar[rr]);
    return 0;
}

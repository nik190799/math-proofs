// independent enumerator of minimal connected case-L profiles + cover-form certification.
// Written from the definitions only.
// Usage: enum r [part K] [dumpfile]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

int r, T, Kpart = 1, part = 0;
int Dlist[32], nD;          // differences in D (current subset), order used by DFS
bool inD[64];
int bot[32];                // bottom per difference value (index by d); 0 = undetermined
int flagb[32][32];          // flag[d][b] for current D
u64 FULL;                   // bits 1..r

static inline u64 rangeMask(int lo, int hi) { // bits lo..hi inclusive, empty if lo>hi
    if (lo > hi) return 0;
    return ((~0ULL) >> (63 - hi)) & ~((1ULL << lo) - 1);
}
// interval of positions x carrying the edge x -- x+d, given bottom b and D-membership function
static inline int effLow(int d, int b, const bool* D) {
    // top-edge flag: differences r+2-b and r+2-b-d present (both >= 1)
    int d1 = r + 2 - b, d2 = r + 2 - b - d;
    int f = (b >= 2 && d2 >= 1 && d1 <= r && D[d1] && D[d2]) ? 1 : 0;
    return b - f;
}
// reachability closure from start mask using intervals I[d] for d in list
static inline u64 closure(u64 R, const int* ds, const u64* I, int m) {
    while (true) {
        u64 old = R;
        for (int i = 0; i < m; i++) {
            int d = ds[i]; u64 Id = I[i];
            R |= ((R & Id) << d) | ((R >> d) & Id);
        }
        if (R == old) return R;
    }
}

// ---- H(P) computed directly from definitions (independent check used at leaves) ----
bool connectedDirect(const int* b /*index d, 0=absent*/) {
    // pairs: (x,y) in P iff d=y-x present, x>=b_d, y<=r+1
    auto inP = [&](int x, int y) { int d = y - x; if (d < 1 || d > r || y > r + 1 || x < 1) return false; return b[d] && x >= b[d]; };
    int par[40]; for (int i = 0; i <= r; i++) par[i] = i;
    function<int(int)> f = [&](int x) { return par[x] == x ? x : par[x] = f(par[x]); };
    for (int x = 1; x <= r; x++) for (int y = x + 1; y <= r; y++) if (inP(x, y)) par[f(x)] = f(y);
    for (int s1 = 1; s1 <= r; s1++) for (int s2 = s1 + 1; s2 <= r; s2++)
        if (inP(s1, r + 1) && inP(s2, r + 1) && inP(s1 + 1, s2 + 1)) par[f(s1)] = f(s2);
    for (int x = 2; x <= r; x++) if (f(x) != f(1)) return false;
    return true;
}

// fast connectivity of the profile given bottoms b[d] (0 = absent)
bool connectedFast(const int* b) {
    bool D[64] = {0}; int ds[32]; u64 I[32]; int m = 0;
    for (int d = 1; d <= r; d++) if (b[d]) D[d] = true;
    for (int d = 1; d <= r; d++) if (b[d]) { int e = effLow(d, b[d], D); u64 msk = rangeMask(e, r - d); if (msk) { ds[m] = d; I[m] = msk; m++; } }
    return closure(2ULL, ds, I, m) == FULL;
}

// ---------------- certification ----------------
long long cntCover = 0, cntFallback = 0, cntFail = 0;
int worstMargin = 1 << 30;
map<int, long long> marginHist;

struct Gen { int b, d; };
int bestVal; int curN; int nG; Gen G[32];
int cnts[32]; int bestCnt[32]; int bestNsave;
int supLimit = 3; int earlyK = 1000;
static inline int ceildiv(int a, int b) { return (a + b - 1) / b; }

int stopVal = -1000; bool stopNow = false;
void coverDFS(int i, int sumb, const int* arr, int support) {
    if (stopNow) return;
    int n = curN;
    // evaluate current
    int M = 0; for (int k = 0; k < n; k++) { if (arr[k] > M) M = arr[k]; }
    if (M < 100000) {
        int v = sumb + M + ceildiv(M + r, n) - 1 - n + r;
        if (v < bestVal) { bestVal = v; bestNsave = n; for (int k = 0; k < nG; k++) bestCnt[k] = cnts[k]; if (v <= stopVal) { stopNow = true; return; } }
    }
    int lbConst = (n - 1) + ceildiv(n - 1 + r, n) - 1 - n + r;
    for (int j = i; j < nG; j++) {
        if (sumb + G[j].b + lbConst >= bestVal) continue;
        if (cnts[j] == 0 && support >= supLimit) continue;
        int d = G[j].d, dm = d % n;
        int na[32]; bool ch = false;
        for (int k = 0; k < n; k++) {
            int src = arr[(k - dm + n) % n] + d; int v = arr[k];
            if (src < v) { v = src; ch = true; }
            na[k] = v;
        }
        if (!ch) continue; // adding this copy changes nothing: dominated
        cnts[j]++;
        coverDFS(j, sumb + G[j].b, na, support + (cnts[j] == 1));
        cnts[j]--;
    }
}

// exact fallback: search multisets of all generators, subset sums as bitset (<=256 bits)
typedef bitset<512> BS;
int exBest;
void exactDFS(int i, int sumb, const BS& S, const vector<Gen>& g, int depth) {
    // least u with [u-r+1,u] subset S
    int run = 0;
    for (int u = 0; u < 512 && sumb + u < exBest; u++) {
        if (S[u]) { run++; if (run >= r) { exBest = sumb + u; break; } } else run = 0;
    }
    if (depth > 60) return;
    for (int j = i; j < (int)g.size(); j++) {
        if (sumb + g[j].b + r - 1 >= exBest) continue;
        BS S2 = S | (S << g[j].d);
        if (S2 == S) continue;
        exactDFS(j, sumb + g[j].b, S2, g, depth + 1);
    }
}

FILE* dumpf = nullptr;
long long leafCount = 0, nodeCount = 0;
int Tm1;

void certify(const int* b) {
    // generators
    int best = Tm1 + 1; stopNow = false; stopVal = Tm1 - earlyK;
    vector<Gen> all;
    for (int d = 1; d <= r; d++) if (b[d]) all.push_back({b[d], d});
    for (int n = 1; n <= r; n++) if (b[n] == 1) {
        curN = n; nG = 0;
        for (auto& g : all) if (g.d % n != 0) G[nG++] = g;
        bestVal = best; for (int k = 0; k < nG; k++) cnts[k] = 0;
        int arr[32]; for (int k = 0; k < n; k++) arr[k] = 1000000; arr[0] = 0;
        coverDFS(0, 0, arr, 0);
        if (bestVal < best) best = bestVal;
        if (stopNow) break;
    }
    stopNow = false; stopVal = -1000;
    if (best <= Tm1) cntCover++;
    else {
        // widen support
        int save = supLimit; supLimit = 6;
        for (int n = 1; n <= r; n++) if (b[n] == 1) {
            curN = n; nG = 0;
            for (auto& g : all) if (g.d % n != 0) G[nG++] = g;
            bestVal = best; for (int k = 0; k < nG; k++) cnts[k] = 0;
            int arr[32]; for (int k = 0; k < n; k++) arr[k] = 1000000; arr[0] = 0;
            coverDFS(0, 0, arr, 0);
            if (bestVal < best) best = bestVal;
        }
        supLimit = save;
        if (best <= Tm1) cntCover++;
        else {
            exBest = Tm1 + 1; BS S; S[0] = 1;
            exactDFS(0, 0, S, all, 0);
            if (exBest <= Tm1) { cntFallback++; best = exBest; }
            else { cntFail++; fprintf(stderr, "FAIL r=%d:", r); for (int d = 1; d <= r; d++) if (b[d]) fprintf(stderr, " %d:%d", d, b[d]); fprintf(stderr, " best=%d\n", best); }
        }
    }
    int margin = Tm1 - best;
    marginHist[margin]++;
    if (margin < worstMargin) {
        worstMargin = margin;
        fprintf(stderr, "r=%d new worst margin %d at", r, margin); for (int d = 1; d <= r; d++) if (b[d]) fprintf(stderr, " %d:%d", d, b[d]); fprintf(stderr, "\n");
    }
}

// ---------------- enumeration ----------------
int bcpNeed[32][32]; // for coprime p,q in D: r+3-p-q (need max(b_p,b_q) >= this), else 0
int loB[32];
int b_cur[32];
bool Dcur[64];
long long minimalCount = 0;
bool doCert = true;

bool leafCheck() {
    // independent recheck of connectivity from the raw definition
    if (!connectedDirect(b_cur)) { fprintf(stderr, "BUG: fast/direct mismatch\n"); exit(1); }
    // minimality
    int b2[32];
    for (int d = 1; d <= r; d++) if (b_cur[d]) {
        memcpy(b2, b_cur, sizeof(b2));
        if (b_cur[d] < r + 1 - d) b2[d] = b_cur[d] + 1; else b2[d] = 0;
        if (connectedFast(b2)) return false;
    }
    return true;
}

void dfs(int k) {
    nodeCount++;
    // build determined intervals + upper bound
    int ds[32]; u64 Idet[32]; int m = 0;
    u64 Iub[32]; int dsu[32]; int mu = 0;
    for (int i = 0; i < nD; i++) {
        int d = Dlist[i];
        if (i < k) {
            int e = effLow(d, b_cur[d], Dcur); u64 msk = rangeMask(e, r - d);
            if (msk) { ds[m] = d; Idet[m] = msk; m++; dsu[mu] = d; Iub[mu] = msk; mu++; }
        } else {
            int lo = loB[d];
            for (int j = 0; j < k; j++) { int p = Dlist[j]; int need = bcpNeed[p][d]; if (need && b_cur[p] < need && lo < need) lo = need; }
            if (lo > r + 1 - d) return; // infeasible
            int e = effLow(d, lo, Dcur); u64 msk = rangeMask(e, r - d);
            if (msk) { dsu[mu] = d; Iub[mu] = msk; mu++; }
        }
    }
    if (closure(2ULL, dsu, Iub, mu) != FULL) return;
    // dead-difference pruning: d at top bottom r+1-d with no own edge must serve as d1 or d2 of a flag
    for (int i = 0; i < k; i++) {
        int d = Dlist[i]; if (b_cur[d] != r + 1 - d) continue;
        if (effLow(d, b_cur[d], Dcur) <= r - d) continue; // has its (flagged) edge
        bool possible = false;
        for (int j = 0; j < nD && !possible; j++) {
            int de = Dlist[j]; if (de == d) continue;
            // d as d1 = r+2-b_de, needs d-de in D
            if (d - de >= 1 && Dcur[d - de]) { int need = r + 2 - d; if (need >= 2 && need <= r + 1 - de) { if (b_cur[de] == 0 || b_cur[de] == need) possible = true; } }
            // d as d2 = r+2-b_de-de, needs d+de in D
            if (d + de <= r && Dcur[d + de]) { int need = r + 2 - d - de; if (need >= 2 && need <= r + 1 - de) { if (b_cur[de] == 0 || b_cur[de] == need) possible = true; } }
        }
        if (!possible) return;
    }
    // minimality pruning on determined (non-deletion raises only)
    for (int i = 0; i < m; i++) {
        int d = ds[i], b = b_cur[d];
        if (b >= r + 1 - d) continue;
        int e0 = effLow(d, b, Dcur), e1 = effLow(d, b + 1, Dcur);
        // removed positions [e0, e1-1]
        u64 saveI = Idet[i];
        u64 newI = rangeMask(e1, r - d);
        Idet[i] = newI;
        bool redundant = true;
        for (int x = e0; x < e1 && x <= r - d; x++) {
            u64 R = closure(1ULL << x, ds, Idet, m);
            if (!((R >> (x + d)) & 1)) { redundant = false; break; }
        }
        Idet[i] = saveI;
        if (redundant) return;
    }
    if (k == nD) {
        leafCount++;
        if (closure(2ULL, ds, Idet, m) != FULL) return;
        if (!leafCheck()) return;
        minimalCount++;
        if (dumpf) { for (int d = 1; d <= r; d++) if (b_cur[d]) fprintf(dumpf, "%d:%d ", d, b_cur[d]); fprintf(dumpf, "\n"); }
        if (doCert) certify(b_cur);
        return;
    }
    int d = Dlist[k];
    int lo = loB[d];
    for (int j = 0; j < k; j++) { int p = Dlist[j]; int need = bcpNeed[p][d]; if (need && b_cur[p] < need && lo < need) lo = need; }
    for (int b = lo; b <= r + 1 - d; b++) {
        b_cur[d] = b;
        dfs(k + 1);
    }
    b_cur[d] = 0;
}

int main(int argc, char** argv) {
    r = atoi(argv[1]);
    if (argc > 3) { part = atoi(argv[2]); Kpart = atoi(argv[3]); }
    if (argc > 4 && strcmp(argv[4], "-") != 0) dumpf = fopen(argv[4], "w");
    if (argc > 5) doCert = atoi(argv[5]);
    if (argc > 6) earlyK = atoi(argv[6]);
    T = r * (r + 4) / 3; Tm1 = T - 1;
    FULL = rangeMask(1, r);
    auto t0 = chrono::steady_clock::now();
    for (int d = 1; d <= r; d++) loB[d] = (2 * d > r + 3) ? 1 : 2; // b_d = 1 allowed only if d > (r+3)/2
    long long idx = 0;
    for (u64 S = 1; S < (1ULL << r); S++) {
        // D = bits of S as differences 1..r
        int g = 0; bool big = false; nD = 0;
        memset(Dcur, 0, sizeof(Dcur));
        for (int d = 1; d <= r; d++) if ((S >> (d - 1)) & 1) { g = __gcd(g, d); if (2 * d > r + 3) big = true; Dcur[d] = true; }
        if (g != 1 || !big) continue;
        if ((idx++ % Kpart) != part) continue;
        for (int d = 1; d <= r; d++) if (Dcur[d]) Dlist[nD++] = d; // ascending
        for (int i = 0; i < nD; i++) for (int j = 0; j < nD; j++) {
            int p = Dlist[i], q = Dlist[j];
            bcpNeed[p][q] = (p != q && __gcd(p, q) == 1 && p + q <= r + 1) ? (r + 3 - p - q) : 0;
            // if p+q >= r+2 then r+3-p-q <= 1 and the condition holds automatically
        }
        memset(b_cur, 0, sizeof(b_cur));
        dfs(0);
    }
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("r=%d part=%d/%d minimal=%lld nodes=%lld leaves=%lld cover=%lld fallback=%lld fail=%lld worstMargin=%d time=%.1fs\n",
           r, part, Kpart, minimalCount, nodeCount, leafCount, cntCover, cntFallback, cntFail, doCert ? worstMargin : -999, secs);
    printf("hist:"); for (auto& kv : marginHist) printf(" %d:%lld", kv.first, kv.second); printf("\n");
    if (dumpf) fclose(dumpf);
}

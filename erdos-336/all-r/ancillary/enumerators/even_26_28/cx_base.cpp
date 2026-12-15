// connectivity of H(P), BCP, exact mintop, exact best cover value (COV), enumeration of
// minimal connected profiles, and adversarial hill-climbing.  Written independently from the definitions in
// the paper (H(P) with top edges, cover form).
//
// Profile: b[d] for d in 1..r, 0 = absent, else 1 <= b[d] <= r+1-d.
// Pairs (x, x+d), b_d <= x, x+d <= r+1.  H on [1,r]: pair edges x~x+d (b_d<=x<=r-d); top edges s1~s2 (s1<s2) iff
// r+1-s1 in D, r+1-s2 in D, s2-s1 in D with b_{s2-s1} <= s1+1.
// mintop = min over multisets (c_d) of  sum c_d b_d + u, [u-r+1,u] subset of S = {sum x_d d, 0<=x_d<=c_d}.
// cover W = min over n (b_n=1), F: sum_F b + M + ceil((M+r)/n) - 1 - n + r   (COV <=> W <= T-1).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long ull;
const int NB = 1024;
typedef bitset<NB> BS;

int R;  // r
int FORCEN = 0;
static inline int Tval(int r) { return r * (r + 4) / 3; }

struct Prof { int b[64]; };

bool connectedH(const Prof &P, int r) {
    // shift-based closure from vertex 1 (bits 1..r)
    int dl[64], n = 0; ull ml[64];
    int pl[64], np = 0;
    for (int d = 1; d <= r; d++) if (P.b[d]) { pl[np++] = d; if (d < r && P.b[d] <= r - d) { dl[n] = d; ml[n] = (((1ULL << (r - d + 1)) - 1) >> P.b[d]) << P.b[d]; n++; } }
    int ts1[64], ts2[64], nt = 0;
    // top edge s1 < s2: d1 = r+1-s1 > d2 = r+1-s2, both present; de = d1-d2 present with b_de == s1+1 (b_de <= s1 is a pair edge)
    for (int i = 0; i < np; i++) for (int j = 0; j < i; j++) { int d1 = pl[i], d2 = pl[j], de = d1 - d2, s1 = r + 1 - d1;
        if (P.b[de] == s1 + 1) { ts1[nt] = s1; ts2[nt] = r + 1 - d2; nt++; } }
    ull all = ((1ULL << (r + 1)) - 1) & ~1ULL;
    ull X = 2, Y;
    do { Y = X;
        for (int i = 0; i < n; i++) X |= ((X & ml[i]) << dl[i]) | ((X >> dl[i]) & ml[i]);
        for (int i = 0; i < nt; i++) { if (X >> ts1[i] & 1) X |= 1ULL << ts2[i]; if (X >> ts2[i] & 1) X |= 1ULL << ts1[i]; }
    } while (X != Y && X != all);
    return X == all;
}
bool connectedH_slow(const Prof &P, int r) {
    ull adj[64];
    for (int x = 1; x <= r; x++) adj[x] = 0;
    for (int d = 1; d <= r; d++) if (P.b[d]) {
        for (int x = P.b[d]; x + d <= r; x++) { adj[x] |= 1ULL << (x + d); adj[x + d] |= 1ULL << x; }
    }
    for (int s1 = 1; s1 <= r; s1++) { int d1 = r + 1 - s1; if (d1 < 1 || d1 > r || !P.b[d1]) continue;
        for (int s2 = s1 + 1; s2 <= r; s2++) { int d2 = r + 1 - s2; if (!P.b[d2]) continue;
            int de = s2 - s1; if (P.b[de] && P.b[de] <= s1 + 1) { adj[s1] |= 1ULL << s2; adj[s2] |= 1ULL << s1; } } }
    ull all = 0; for (int x = 1; x <= r; x++) all |= 1ULL << x;
    ull seen = 2, fr = 2;
    while (fr) { ull nf = 0; ull f = fr; while (f) { int x = __builtin_ctzll(f); f &= f - 1; nf |= adj[x]; } nf &= ~seen; seen |= nf; fr = nf; }
    return seen == all;
}

bool hasBCP(const Prof &P, int r) {
    for (int p = 1; p <= r; p++) if (P.b[p]) for (int q = p + 1; q <= r; q++) if (P.b[q])
        if (std::gcd(p, q) == 1 && max(P.b[p], P.b[q]) + p + q <= r + 2) return true;
    return false;
}

bool inClassL(const Prof &P, int r) { // case L + non-window
    if (hasBCP(P, r)) return false; int n = 0;
    for (int d = 1; d <= r; d++) if (P.b[d] == 1) { if (2 * d <= r + 3) return false; if (!n) n = d; }
    if (!n) return false; int m = r - n; bool nw = false;
    for (int d = 1; d <= r; d++) if (d != n && P.b[d] && P.b[d] <= m) nw = true;
    if (getenv("WINDOW")) return !nw;
    if (getenv("D2")) { int c = 0; for (int d = 1; d <= r; d++) if (P.b[d] == 1) c++; return c >= 2; }
    return nw; }
bool isMinimal(const Prof &P, int r) {  // assumes connected
    for (int d = 1; d <= r; d++) if (P.b[d]) {
        Prof Q = P; if (Q.b[d] == r + 1 - d) Q.b[d] = 0; else Q.b[d]++;
        if (connectedH(Q, r)) return false;
    }
    return true;
}

void minimalize(Prof &P, int r, mt19937_64 &rng) {  // raise bottoms randomly while connected
    vector<int> ds; for (int d = 1; d <= r; d++) if (P.b[d]) ds.push_back(d);
    bool ch = true;
    while (ch) { ch = false; shuffle(ds.begin(), ds.end(), rng);
        for (int d : ds) if (P.b[d]) {
            Prof Q = P; if (Q.b[d] == r + 1 - d) Q.b[d] = 0; else Q.b[d]++;
            if (connectedH(Q, r)) { P = Q; ch = true; } } }
}

// ---------- run / cover evaluation on subset-sum bitsets ----------
static inline int runEnd(const BS &S, int r) {  // least u with [u-r+1,u] in S, or -1
    BS A = S; int len = 1;
    while (len < r) { int k = min(len, r - len); A &= (A >> k); len += k; }
    size_t i = A._Find_first(); if (i >= (size_t)NB) return -1;
    if ((int)i + r - 1 >= NB) return -1;  // truncated
    return (int)i + r - 1;
}
int ns_list[64], nn;  // differences with b=1
static inline int coverCost(const BS &S, int r, int lim) {  // min_n (M + ceil((M+r)/n) - 1 - n + r), or big
    int best = 1 << 29;
    for (int k = 0; k < nn; k++) { int n = ns_list[k];
        static unsigned char seen[64]; memset(seen, 0, n); int cnt = 0, M = -1;
        for (size_t i = S._Find_first(); i < (size_t)min(lim + 1, NB); i = S._Find_next(i)) {
            int rr = i % n; if (!seen[rr]) { seen[rr] = 1; cnt++; if (cnt == n) { M = i; break; } } }
        if (M < 0) continue;
        int v = M + (M + r + n - 1) / n - 1 - n + r; best = min(best, v);
    }
    return best;
}

// DFS branch and bound
int nd; int dd[64], bb[64];
int Bbest; int bestc[64], curc[64];
int MODE;  // 0 mintop, 1 cover
int SUPL = 99, NZ = 0;
long long nodes;
static inline int evalS(const BS &S, int r) {
    if (MODE == 0) { int u = runEnd(S, r); return u < 0 ? (1 << 29) : u; }
    return coverCost(S, r, Bbest);
}
void dfs(int i, int base, const BS &S) {
    nodes++;
    if (i == nd) { int v = base + evalS(S, R); if (v < Bbest) { Bbest = v; memcpy(bestc, curc, sizeof(int) * nd); } return; }
    // lower bound with superset
    if (i + 1 < nd || true) {
        BS Ss = S; int room = Bbest - 1 - base;  // we need final value <= Bbest-1
        if (room < 0) return;
        for (int j = i; j < nd; j++) { int cm = room / (dd[j] + bb[j]); for (int c = 0; c < cm; c++) { BS t = Ss << dd[j]; if (t == (Ss | t) && false) break; Ss |= t; } }
        int lb = base + evalS(Ss, R); if (lb >= Bbest) return;
    }
    int room = Bbest - 1 - base; int cm = room / (dd[i] + bb[i]);
    BS cur = S;
    for (int c = 0; c <= cm; c++) {
        if (c == 1) { NZ++; if (NZ > SUPL) { NZ--; break; } }
        curc[i] = c; dfs(i + 1, base + c * bb[i], cur);
        cur |= (cur << dd[i]);
        if (base + (c + 1) * (bb[i] + dd[i]) > Bbest - 1) { if (c >= 1) NZ--; curc[i] = 0; return; }
    }
    if (curc[i] >= 1) NZ--;
    curc[i] = 0;
}
// returns optimal value (or >= cap meaning none below cap); fills witness
int solve(const Prof &P, int r, int mode, int cap, vector<pair<int,int>> *wit = nullptr, long long *nodecount = nullptr) {
    R = r; MODE = mode; nd = 0; nn = 0;
    vector<pair<int,int>> v;
    for (int d = 1; d <= r; d++) if (P.b[d]) { v.push_back({d, P.b[d]}); if (P.b[d] == 1 && (!FORCEN || d == FORCEN)) ns_list[nn++] = d; }
    // order: by b+d ascending (cheap and useful first)
    sort(v.begin(), v.end(), [](auto a, auto b) { return a.first + a.second < b.first + b.second; });
    for (auto &x : v) { dd[nd] = x.first; bb[nd] = x.second; nd++; }
    if (mode == 1 && nn == 0) return 1 << 29;
    Bbest = cap; nodes = 0; BS S; S[0] = 1;
    for (int i = 0; i < nd; i++) curc[i] = 0, bestc[i] = 0;
    dfs(0, 0, S);
    if (nodecount) *nodecount = nodes;
    if (wit && Bbest < cap) { wit->clear(); for (int i = 0; i < nd; i++) if (bestc[i]) wit->push_back({dd[i], bestc[i]}); }
    return Bbest;
}

string profStr(const Prof &P, int r) {
    string s = "{"; bool f = true;
    for (int d = 1; d <= r; d++) if (P.b[d]) { if (!f) s += ", "; f = false; s += to_string(d) + ":" + to_string(P.b[d]); }
    return s + "}";
}
bool parseProf(const string &s, Prof &P) {  // "d:b,d:b,..."
    memset(P.b, 0, sizeof(P.b)); string t; for (char c : s) t += (c == ',' || c == '{' || c == '}' || c == ' ') ? ' ' : c;
    stringstream ss(t); string tok;
    while (ss >> tok) { int d, b; if (sscanf(tok.c_str(), "%d:%d", &d, &b) != 2) return false; P.b[d] = b; }
    return true;
}
bool valid(const Prof &P, int r) { for (int d = 1; d <= r; d++) if (P.b[d] && (P.b[d] < 1 || P.b[d] > r + 1 - d)) return false; return true; }

// ---------- enumeration of minimal connected profiles ----------
int ordE[64]; long long enumNodes; int Rr; int SPLITK = -1, NJOBS = 1, JOB = 0; long long splitCtr = 0;
vector<Prof> outList;
Prof cur;
bool decided[64];
int enumRec(int k) {  // returns 1 if check (1) failed
    enumNodes++;
    int r = Rr;
    // check (1): undecided at bottom 1 must be connected
    Prof Mx = cur; for (int d = 1; d <= r; d++) if (!decided[d]) Mx.b[d] = 1;
    if (!connectedH(Mx, r)) return 1;
    // check (2): min graph (undecided absent); each decided present d raised must disconnect
    Prof Mn = cur; for (int d = 1; d <= r; d++) if (!decided[d]) Mn.b[d] = 0;
    for (int d = 1; d <= r; d++) if (decided[d] && cur.b[d]) {
        Prof Q = Mn; if (Q.b[d] == r + 1 - d) Q.b[d] = 0; else Q.b[d]++;
        if (connectedH(Q, r)) return 0;
    }
    if (k == r) { if (connectedH(cur, r)) outList.push_back(cur); return 0; }
    if (k == SPLITK) { long long id = splitCtr++; if (id % NJOBS != JOB) return 0; }
    if (connectedH(Mn, r)) {  // all undecided must be absent
        if (isMinimal(Mn, r)) outList.push_back(Mn); return 0; }
    int d = ordE[k]; decided[d] = true;
    bool ok = true;
    for (int b = 1; b <= r + 1 - d; b++) { cur.b[d] = b; if (enumRec(k + 1)) { ok = false; break; } }
    if (ok) { cur.b[d] = 0; enumRec(k + 1); }
    cur.b[d] = 0; decided[d] = false; return 0;
}
vector<Prof> enumMinimal(int r, int order) {
    Rr = r; outList.clear(); memset(cur.b, 0, sizeof(cur.b)); memset(decided, 0, sizeof(decided)); enumNodes = 0;
    for (int k = 0; k < r; k++) ordE[k] = order ? (k + 1) : (r - k);
    enumRec(0);
    return outList;
}

// ---------- families ----------
Prof famFq(int r, int q) { Prof P; memset(P.b, 0, sizeof(P.b)); int be = r - 2 * q + 1;
    P.b[q] = be + 1; P.b[q + 1] = be; P.b[2 * q] = be; P.b[2 * q + 1] = 1; return P; }


// ---------- adversarial search ----------
bool repair(Prof &P, int r, mt19937_64 &rng) {  // lower bottoms / add differences until connected
    for (int it = 0; it < 400 && !connectedH(P, r); it++) {
        int d = 1 + rng() % r;
        if (!P.b[d]) { if (rng() % 3 == 0) P.b[d] = 1 + rng() % (r + 1 - d); }
        else if (P.b[d] > 1) P.b[d] -= 1 + rng() % min(3, P.b[d] - 1);
    }
    return connectedH(P, r);
}
int objective(const Prof &P, int r, int obj) {
    int T1 = Tval(r) - 1;
    if (obj == 0) return solve(P, r, 0, T1 + 60) - T1;
    return solve(P, r, 1, T1 + 100) - T1;
}
vector<Prof> seeds(int r, mt19937_64 &rng) {
    vector<Prof> S; Prof P;
    if (getenv("NOFAM")) {  // random seeds only, no families
        for (int t = 0; t < 60; t++) { memset(P.b, 0, sizeof(P.b)); int k = 3 + rng() % 6; for (int i = 0; i < k; i++) { int d = 1 + rng() % r; P.b[d] = 1 + rng() % (r + 1 - d); } S.push_back(P); }
    } else {
    for (int q = 1; 2 * q + 1 <= r; q++) { P = famFq(r, q); if (valid(P, r) && connectedH(P, r)) S.push_back(P); }
    const char *fixed[][2] = {{"24", "5:14,7:18,12:1,19:2"}, {"22", "5:13,6:14,7:11,11:12,12:1"}, {"16", "5:10,7:9,8:5,9:4,13:1"}};
    for (auto &f : fixed) if (atoi(f[0]) == r) { parseProf(f[1], P); S.push_back(P); }
    for (int k = 2; k <= r / 2; k++) { memset(P.b, 0, sizeof(P.b)); P.b[1] = k; for (int j = 0; j < k; j++) P.b[r + 1 - k + j] = k - j; if (valid(P, r)) S.push_back(P); }
    // windows q,q+1,q+2 with helpers 2q+1, 2q+2
    for (int q = 2; 2 * q + 2 <= r; q++) for (int h = 0; h < 2; h++) { memset(P.b, 0, sizeof(P.b)); int be = max(1, r - 2 * q);
        for (int d = q; d <= q + 2; d++) P.b[d] = min(be, r + 1 - d); P.b[2 * q + 1] = h ? 1 : min(be, r - 2 * q); P.b[2 * q + 2] = h ? min(be, r - 2 * q - 1) : 1; if (valid(P, r)) S.push_back(P); }
    // parity type
    for (int t = 0; t < 6; t++) { memset(P.b, 0, sizeof(P.b)); P.b[1] = r; for (int d = 2; d <= r; d += 2) if (rng() % 2) P.b[d] = 1 + rng() % (r + 1 - d); S.push_back(P); }
    // F_q hybrids: F_q plus an extra expensive coprime label
    for (int q = 2; 2 * q + 1 <= r; q++) for (int t = 0; t < 3; t++) { P = famFq(r, q); int d = 2 + rng() % (r - 1); if (!P.b[d]) P.b[d] = max(1, (int)(r + 1 - d - rng() % 3)); if (valid(P, r)) S.push_back(P); }
    for (int t = 0; t < 400; t++) { memset(P.b, 0, sizeof(P.b)); int n = (r + 4) / 2 + rng() % (r - (r + 4) / 2 + 1); P.b[n] = 1; int m = r - n;
        int e = 2 + rng() % (r - 1); if (e != n && e <= r) P.b[e] = 1 + rng() % max(1, min(m, r + 1 - e));
        if (getenv("D2")) { int e2 = n + 1 + rng() % max(1, r - n); if (e2 <= r) P.b[e2] = 1; }
        int k = 1 + rng() % 4; for (int i = 0; i < k; i++) { int d = 2 + rng() % (r - 1); if (d != n && !P.b[d]) P.b[d] = 2 + rng() % max(1, r - d); if (P.b[d] > r + 1 - d) P.b[d] = r + 1 - d; } S.push_back(P); }
    for (int t = 0; t < 10; t++) { memset(P.b, 0, sizeof(P.b)); int k = 3 + rng() % 4; for (int i = 0; i < k; i++) { int d = 1 + rng() % r; P.b[d] = 1 + rng() % (r + 1 - d); } S.push_back(P); }
    }
    vector<Prof> out;
    for (auto Q : S) { if (!valid(Q, r)) continue; if (!repair(Q, r, rng)) continue; minimalize(Q, r, rng); if (!inClassL(Q, r)) continue; out.push_back(Q); }
    return out;
}
Prof mutate(const Prof &P0, int r, mt19937_64 &rng) {
    Prof P = P0; int nm = 1 + rng() % 3;
    for (int m = 0; m < nm; m++) {
        int t = rng() % 6, d = 1 + rng() % r;
        if (t <= 1) { if (P.b[d]) P.b[d] = max(1, P.b[d] - 1 - (int)(rng() % 3)); }
        else if (t == 2) { if (P.b[d]) P.b[d] = 1 + rng() % (r + 1 - d); }
        else if (t == 3) { if (!P.b[d]) P.b[d] = 1 + rng() % (r + 1 - d); }
        else if (t == 4) { P.b[d] = 0; }
        else { if (P.b[d] && d + 1 <= r && !P.b[d + 1]) { P.b[d + 1] = min(P.b[d], r - d); P.b[d] = 0; } }  // shift label
    }
    return P;
}

int cx_main(int argc, char **argv) {
    if (getenv("SUPL")) SUPL = atoi(getenv("SUPL"));
    if (argc < 2) { fprintf(stderr, "modes: enum r order | eval r prof | fq r q | censusmin r [cap] | climb r iters seed obj tlimit\n"); return 1; }
    string mode = argv[1];
    if (mode == "enum") {
        int r = atoi(argv[2]); int order = argc > 3 ? atoi(argv[3]) : 0;
        auto t0 = clock(); auto L = enumMinimal(r, order);
        int nob = 0; for (auto &P : L) if (!hasBCP(P, r)) nob++;
        printf("r=%d minimal connected %zu  noBCP %d  nodes %lld  time %.1fs\n", r, L.size(), nob, enumNodes, (clock() - t0) / (double)CLOCKS_PER_SEC);
        // sanity: each is connected and minimal
        int bad = 0; for (auto &P : L) if (!connectedH(P, r) || !isMinimal(P, r)) bad++;
        printf("sanity failures %d\n", bad);
        if (argc > 4) { FILE *f = fopen(argv[4], "w"); for (auto &P : L) fprintf(f, "%s %d\n", profStr(P, r).c_str(), hasBCP(P, r) ? 1 : 0); fclose(f); }
        return 0;
    }
    if (mode == "xconn") {  // random profiles: fast vs slow connectivity
        int r = atoi(argv[2]); long long N = atoll(argv[3]); mt19937_64 rng(5); long long mis = 0, con = 0;
        for (long long it = 0; it < N; it++) { Prof P; memset(P.b, 0, sizeof(P.b));
            int dens = rng() % 4;
            for (int d = 1; d <= r; d++) if (rng() % 4 <= dens) P.b[d] = 1 + rng() % (r + 1 - d);
            bool a = connectedH(P, r), b = connectedH_slow(P, r); con += a; if (a != b) mis++; }
        printf("r=%d tested %lld connected %lld mismatches %lld\n", r, N, con, mis); return 0; }
    if (mode == "eval") {
        int r = atoi(argv[2]); Prof P; parseProf(argv[3], P); int cap = argc > 4 ? atoi(argv[4]) : Tval(r) + 200;
        printf("r=%d %s valid=%d conn=%d BCP=%d minimal=%d T-1=%d\n", r, profStr(P, r).c_str(), valid(P, r), connectedH(P, r), hasBCP(P, r), isMinimal(P, r), Tval(r) - 1);
        vector<pair<int,int>> w; long long nc;
        int m = solve(P, r, 0, cap, &w, &nc); printf("mintop %d (nodes %lld) witness:", m, nc); for (auto &x : w) printf(" %dx%d", x.second, x.first); printf("\n");
        int c = solve(P, r, 1, cap, &w, &nc); printf("cover W %d (nodes %lld) witness F:", c, nc); for (auto &x : w) printf(" %dx%d", x.second, x.first); printf("\n");
        return 0;
    }
    if (mode == "fq") {  // F_q for given r (all q if q=0)
        int r = atoi(argv[2]); int q0 = atoi(argv[3]);
        for (int q = 1; 2 * q + 1 <= r; q++) { if (q0 && q != q0) continue; int be = r - 2 * q + 1; if (be < 1) continue;
            Prof P = famFq(r, q); if (!valid(P, r)) continue;
            long long nc; int m = solve(P, r, 0, Tval(r) + 200, nullptr, &nc); int c = solve(P, r, 1, Tval(r) + 200);
            printf("r=%d q=%d %s conn=%d BCP=%d min=%d mintop=%d cover=%d T-1=%d\n", r, q, profStr(P, r).c_str(), connectedH(P, r), hasBCP(P, r), isMinimal(P, r), m, c, Tval(r) - 1); }
        return 0;
    }
    if (getenv("NJOBS")) { NJOBS = atoi(getenv("NJOBS")); JOB = atoi(getenv("JOB")); SPLITK = 4; }
    if (mode == "climb") {  // climb r secs seed obj
        int r = atoi(argv[2]); double secs = atof(argv[3]); mt19937_64 rng(atoll(argv[4])); int obj = atoi(argv[5]);
        auto t0 = chrono::steady_clock::now(); auto el = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
        auto S = seeds(r, rng); int T1 = Tval(r) - 1;
        int gbest = -1e9; Prof gP; long long evals = 0; map<string,int> top;
        // score all seeds
        vector<pair<int,int>> sc; for (int i = 0; i < (int)S.size(); i++) { int v = objective(S[i], r, obj); evals++; sc.push_back({v, i}); top[profStr(S[i], r)] = v; if (v > gbest) { gbest = v; gP = S[i]; } }
        sort(sc.rbegin(), sc.rend());
        int restarts = 0;
        while (el() < secs) {
            // start: best seeds with prob 1/2, else random seed
            int pick = (rng() % 2) ? sc[rng() % min((int)sc.size(), 6)].second : sc[rng() % sc.size()].second;
            Prof cur = S[pick]; int cv = objective(cur, r, obj); evals++; restarts++;
            double temp = 3.0; int steps = 300 + rng() % 600;
            for (int st = 0; st < steps && el() < secs; st++) {
                Prof Q = mutate(cur, r, rng); if (!valid(Q, r)) continue;
                if (!connectedH(Q, r)) { if (!repair(Q, r, rng)) continue; }
                minimalize(Q, r, rng); if (!inClassL(Q, r)) continue;
                int v = objective(Q, r, obj); evals++;
                if (v >= cv || exp((v - cv) / temp) > (rng() % 1000000) / 1e6) { cur = Q; cv = v; }
                if (v > gbest - 4) top[profStr(Q, r)] = v;
                if (v > gbest) { gbest = v; gP = Q; }
                temp = max(0.3, temp * 0.995);
            }
        }
        // the other objective at gbest
        int other = objective(gP, r, 1 - obj);
        printf("r=%d obj=%s T-1=%d best %+d (value %d) other-obj %+d at %s  [BCP=%d conn=%d min=%d] evals %lld restarts %d seeds %zu\n", r, obj ? "cover" : "mintop", T1, gbest, gbest + T1, other, profStr(gP, r).c_str(), hasBCP(gP, r), connectedH(gP, r), isMinimal(gP, r), evals, restarts, S.size());
        vector<pair<int,string>> tv; for (auto &x : top) tv.push_back({x.second, x.first}); sort(tv.rbegin(), tv.rend());
        for (int i = 0; i < min(8, (int)tv.size()); i++) printf("   %+d %s\n", tv[i].first, tv[i].second.c_str());
        return 0;
    }
    if (mode == "fam3") {  // 3-difference minimal class-L non-window profiles {n:1, x:bx, y:by}
        int r = atoi(argv[2]); int T1 = Tval(r) - 1; vector<pair<int,string>> res; long long cnt = 0;
        for (int n = (r + 4) / 2; n <= r; n++) if (2 * n > r + 3) for (int x = 1; x <= r; x++) for (int y = x + 1; y <= r; y++) if (x != n && y != n)
          for (int bx = 1; bx <= r + 1 - x; bx++) for (int by = 1; by <= r + 1 - y; by++) {
            Prof P; memset(P.b, 0, sizeof(P.b)); P.b[n] = 1; P.b[x] = bx; P.b[y] = by;
            if (!connectedH(P, r) || !isMinimal(P, r) || !inClassL(P, r)) continue;
            int d1 = 0; for (int d = 1; d <= r; d++) if (P.b[d] == 1) { d1 = d; break; } if (d1 != n) continue;
            cnt++; int c = solve(P, r, 1, T1 + 100); res.push_back({c, profStr(P, r)}); }
        sort(res.rbegin(), res.rend()); printf("r=%d T-1=%d count %lld\n", r, T1, cnt);
        for (int i = 0; i < min(10, (int)res.size()); i++) printf("  W=%d margin %d %s\n", res[i].first, T1 - res[i].first, res[i].second.c_str());
        return 0; }
    if (mode == "censusmin") {  // enumerate minimal; mintop on all, cover on no-BCP
        int r = atoi(argv[2]); int order = argc > 3 ? atoi(argv[3]) : 0; const char *outf = argc > 4 ? argv[4] : nullptr;
        auto L = enumMinimal(r, order); int T1 = Tval(r) - 1;
        int worstM = -1e9, worstC = -1e9, nob = 0, covfail = 0, cxfail = 0, worstNB = -1e9; Prof wm, wc, wnb; map<int,int> hist;
        FILE *f = outf ? fopen(outf, "w") : nullptr;
        for (auto &P : L) {
            int m = solve(P, r, 0, T1 + 60); if (m > T1) cxfail++; if (m > worstM) { worstM = m; wm = P; }
            bool nb = !hasBCP(P, r);
            if (nb && m > worstNB) { worstNB = m; wnb = P; }
            if (nb) { nob++; int c = solve(P, r, 1, T1 + 100); if (c > T1) { covfail++; if (f) fprintf(f, "COVFAIL %s mintop %d cover %d\n", profStr(P, r).c_str(), m, c); }
                hist[c - T1]++; if (c > worstC) { worstC = c; wc = P; }
                if (f) fprintf(f, "%s mintop %d cover %d\n", profStr(P, r).c_str(), m, c); }
        }
        printf("r=%d minimal %zu noBCP %d T-1=%d  CX fails %d  worst mintop %d at %s  COV fails %d  worst cover %d at %s\n", r, L.size(), nob, T1, cxfail, worstM, profStr(wm, r).c_str(), covfail, worstC, profStr(wc, r).c_str());
        printf("worst noBCP mintop %d at %s; job %d/%d\n", worstNB, profStr(wnb, r).c_str(), JOB, NJOBS);
        printf("cover-(T-1) histogram:"); for (auto &x : hist) printf(" %d:%d", x.first, x.second); printf("\n");
        if (f) fclose(f);
        return 0;
    }
    return 0;
}

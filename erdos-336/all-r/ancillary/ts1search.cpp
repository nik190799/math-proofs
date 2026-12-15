// ts1search.cpp -- independent, certificate-free check of TS1(r).
// Written from the definitions; the algorithm is a depth-first search over profile
// prefixes, pruned by (a) "completion by 1's is not 1-bad" (Lemma 7.3(i)) and (b) "generators so far have a run").
// No code from programF.cpp, checker.py or checker_alt.py is used.
//
// usage:  ts1search r dfs   [skip] [jobs J part p]   DFS; prints node count and every run-free 1-bad full profile
//         ts1search r brute                          all (r+1)! profiles: counts 1-bad, run-free, both
// "skip": after a child v >= 1 whose generators have a run, children v' < v are skipped (Lemma 7.3(ii)).
// Without "skip" every child is visited (plain depth-first search over all prefixes).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <unordered_set>
#include <chrono>
using namespace std;
typedef unsigned __int128 u128;

static int r, T;
static u128 TRUNC;            // bits 0..T-1

// ------------------------------------------------------------------ 1-badness
// inP[i] : bitmask of j with (i, j) in P(b), 1 <= i < j <= r+1
static bool one_bad(const int* b) {          // b[1..r], 0 = infinity
    uint32_t inP[40];
    for (int i = 0; i <= r + 1; i++) inP[i] = 0;
    for (int d = 1; d <= r; d++)
        if (b[d]) for (int i = b[d]; i + d <= r + 1; i++) inP[i] |= 1u << (i + d);
    uint32_t succ[40];                         // succ[h] bitmask over [1, r]
    for (int h = 1; h <= r; h++) {
        uint32_t s = 0;
        if (h < r) s |= 1u << (h + 1);
        for (int t = 1; t <= h; t++) if (inP[t] >> (h + 1) & 1) s |= 1u << t;
        succ[h] = s;
    }
    auto core = [&](uint32_t L) {
        for (;;) {
            uint32_t rem = 0;
            for (int v = 1; v <= r; v++) if (L >> v & 1) {
                if (!(succ[v] & L)) { rem |= 1u << v; continue; }
                bool in = false;
                for (int g = 1; g <= r; g++) if ((L >> g & 1) && (succ[g] >> v & 1)) { in = true; break; }
                if (!in) rem |= 1u << v;
            }
            if (!rem) return L;
            L &= ~rem;
        }
    };
    uint32_t all = 0; for (int v = 1; v <= r; v++) all |= 1u << v;
    uint32_t L0 = core(all);
    if (!(L0 & 2u)) return false;
    // adjacency of the compatibility relation, then component of 1
    uint32_t adj[40]; for (int v = 0; v <= r; v++) adj[v] = 0;
    auto inPair = [&](int u, int v) { if (u > v) { int t = u; u = v; v = t; } return (bool)(inP[u] >> v & 1); };
    for (int h = 1; h <= r; h++) if (L0 >> h & 1) {
        uint32_t cand = succ[h] & L0;
        for (int s1 = 1; s1 <= r; s1++) if (cand >> s1 & 1)
            for (int s2 = s1 + 1; s2 <= r; s2++) if (cand >> s2 & 1) {
                int t[3] = {s1 + 1, s2 + 1, h + 2};
                bool ok = true;
                for (int x = 0; x < 3 && ok; x++) for (int y = x + 1; y < 3 && ok; y++) {
                    int u = t[x], v = t[y];
                    if (u == v) continue;
                    if ((u > v ? u : v) > r + 1) continue;
                    if (!inPair(u, v)) ok = false;
                }
                if (ok) { adj[s1] |= 1u << s2; adj[s2] |= 1u << s1; }
            }
    }
    uint32_t C1 = 2u, frontier = 2u;
    while (frontier) {
        uint32_t nf = 0;
        for (int v = 1; v <= r; v++) if (frontier >> v & 1) nf |= adj[v];
        nf &= ~C1; C1 |= nf; frontier = nf;
    }
    return (core(C1) & 2u) != 0;
}

// ------------------------------------------------------------------ runs
static inline bool run_in(u128 X) {   // X subset of [0, T-1]; is there [s, s+r-1] in X with s >= 1 ?
    u128 w = X & ~(u128)1;            // s >= 1 (s = 0 impossible anyway: sums of >= 1 generator are >= 1)
    for (int i = 1; i < r; i++) w &= (X >> i);
    return w != 0;
}
static inline int lowbit(u128 x) {
    uint64_t lo = (uint64_t)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(x >> 64));
}
struct H { size_t operator()(const u128& x) const {
    uint64_t a = (uint64_t)x, b = (uint64_t)(x >> 64);
    a ^= b * 0x9E3779B97F4A7C15ULL; a ^= a >> 31; a *= 0xBF58476D1CE4E5B9ULL; a ^= a >> 29; return a; } };

// family of truncated sum sets (min <= T-r) reachable with >= 1 generator; generator list gens (b, d).
// extend(F, gens_old, g): returns false (run found) or fills F' = closure.
struct Gen { int b, d; };
static inline u128 addg(u128 X, const Gen& g) { return ((X << g.b) | (X << (g.b + g.d))) & TRUNC; }

static bool extend(const vector<u128>& F, const vector<Gen>& gens, vector<u128>& out) {
    // gens includes the new generator as the last element
    const Gen& g = gens.back();
    unordered_set<u128, H> seen(F.begin(), F.end(), F.size() * 2 + 16);
    out = F;
    size_t start = out.size();
    auto consider = [&](u128 Y) -> int {
        if (Y == 0) return 0;
        if (lowbit(Y) > T - r) return 0;
        if (!seen.insert(Y).second) return 0;
        if (run_in(Y)) return -1;
        out.push_back(Y); return 1;
    };
    if (consider(addg((u128)1, g)) < 0) return false;
    for (size_t i = 0; i < F.size(); i++) if (consider(addg(F[i], g)) < 0) return false;
    for (size_t i = start; i < out.size(); i++) {
        u128 X = out[i];
        for (const Gen& h : gens) if (consider(addg(X, h)) < 0) return false;
    }
    return true;
}

static long long nodes = 0, maxfam = 0;
static vector<vector<int>> badlist;
static bool skipmode = false;
static int jobs = 1, part = 0, splitdepth = 3;
static long long splitcounter = 0;

static void rec(int e, int* b, const vector<u128>& F, vector<Gen>& gens) {
    // node = prefix b[1..e]; the caller has already established that its generators have no run (F valid)
    if (e == splitdepth) { long long c = splitcounter++; if (c % jobs != part) return; }
    nodes++;
    int c[40]; for (int i = 1; i <= e; i++) c[i] = b[i]; for (int i = e + 1; i <= r; i++) c[i] = 1;
    if (!one_bad(c)) return;
    if (e == r) { badlist.push_back(vector<int>(b + 1, b + r + 1)); return; }
    int d = e + 1;
    // child 0: no new generator
    b[d] = 0; rec(d, b, F, gens);
    bool skipping = false;
    for (int v = r + 1 - d; v >= 1; v--) {
        b[d] = v;
        if (skipping) { continue; }
        gens.push_back({v, d});
        vector<u128> F2;
        bool norun = extend(F, gens, F2);
        if ((long long)F2.size() > maxfam) maxfam = F2.size();
        if (norun) rec(d, b, F2, gens);
        else {
            if (skipmode) skipping = true;
            else { // count as a visited node pruned by the run test (after the 1-bad test)
                if (d == splitdepth) { long long cc = splitcounter++; if (cc % jobs != part) { gens.pop_back(); continue; } }
                nodes++;
            }
        }
        gens.pop_back();
    }
    b[d] = 0;
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    r = atoi(argv[1]); T = r * (r + 4) / 3;
    if (T > 127 || r > 30) { fprintf(stderr, "r too large\n"); return 2; }
    TRUNC = (((u128)1) << T) - 1;
    string mode = argv[2];
    for (int i = 3; i < argc; i++) {
        string a = argv[i];
        if (a == "skip") skipmode = true;
        else if (a == "jobs") jobs = atoi(argv[++i]);
        else if (a == "part") part = atoi(argv[++i]);
        else if (a == "split") splitdepth = atoi(argv[++i]);
    }
    if (jobs == 1) splitdepth = -1;
    auto t0 = chrono::steady_clock::now();
    if (mode == "dfs") {
        int b[40] = {0}; vector<u128> F; vector<Gen> gens;
        rec(0, b, F, gens);
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("r=%d T=%d dfs%s jobs=%d part=%d nodes %lld maxfamily %lld run-free&1-bad: %zu",
               r, T, skipmode ? "(skip)" : "", jobs, part, nodes, maxfam, badlist.size());
        for (size_t i = 0; i < badlist.size() && i < 10; i++) {
            printf(" ("); for (int j = 0; j < r; j++) printf(j ? ",%d" : "%d", badlist[i][j]); printf(")"); }
        printf("\nTS1(%d) %s   [%.2f s]\n", r, badlist.empty() ? "HOLDS" : "FAILS", sec);
    } else if (mode == "brute") {
        // all profiles; run-freeness by the full closure of all generators of the profile
        long long nb = 0, nrf = 0, total = 0; vector<vector<int>> both;
        int b[40]; for (int d = 1; d <= r; d++) b[d] = 0;
        for (;;) {
            total++;
            bool ob = one_bad(b);
            vector<Gen> gens; vector<u128> F, F2; bool rf = true;
            for (int d = 1; d <= r && rf; d++) if (b[d]) {
                gens.push_back({b[d], d});
                if (!extend(F, gens, F2)) rf = false; else F.swap(F2);
            }
            nb += ob; nrf += rf;
            if (ob && rf) both.push_back(vector<int>(b + 1, b + r + 1));
            int d = r;   // odometer
            while (d >= 1) { if (b[d] < r + 1 - d) { b[d]++; break; } b[d] = 0; d--; }
            if (d == 0) break;
        }
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("r=%d T=%d brute: profiles %lld, 1-bad %lld, run-free %lld, both %zu", r, T, total, nb, nrf, both.size());
        for (auto& v : both) { printf(" ("); for (int j = 0; j < r; j++) printf(j ? ",%d" : "%d", v[j]); printf(")"); }
        printf("   [%.2f s]\n", sec);
    }
    return 0;
}

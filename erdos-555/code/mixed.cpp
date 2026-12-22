// Mixed cases on 19 points. For every pair (i,j) in PAIRS: all placements of graph j disjoint from graph i, up to symmetry,
// with an exact count certificate; for each placement decide whether the uncovered lines R split as R = A + D, where
// D has no 4-cycle and A has no 6-cycle (cyc = 6) or no 4-cycle (cyc = 4), and |A| >= amin.
// need = 2 or 3: only look for A with that many five-point sets that carry at least 9 lines of A and pairwise share at
// most one point (A always has them when it is in the lists). need = 0: no such restriction.
// usage: mixed GRAPHS PAIRS cyc need amin part parts LOG [count seed]
//        mixed test GRAPHS cyc need amin count        planted examples, all must be found
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <random>
#include <numeric>
#include "place.hpp"
using namespace std;
typedef unsigned U;
const int n = 19;
#define EACH(x, m) for (U x##_ = (m); x##_; x##_ &= x##_ - 1) if (int x = __builtin_ctz(x##_); true)

// largest number of lines on k points without a 6-cycle, without a 4-cycle
static const int X6[20] = {0,0,1,3,6,10,11,13,16,20,21,23,26,30,31,33,37,40,41,44};
static const int X4[20] = {0,0,1,3,4,6,7,9,11,13,16,18,21,24,27,30,33,36,39,42};

static int cyc, amin, dmax, cnt[2];
static U R[n], col[2][n];               // lines to split; lines of A = col[0] and D = col[1] so far
static int ord[n];
static U five[3]; static int slack[3], inD[3], nfive;   // chosen five-point sets: at most slack lines of D inside

// points joined to x by a path of 2 lines in g
static U two(const U *g, int x) { U m = 0; EACH(y, g[x]) m |= g[y]; return m & ~(1u << x); }
// points joined to x by a path of 4 lines in g
static U four(const U *g, int x) {
  U m = 0, ex = 1u << x;
  EACH(p, g[x]) { U e1 = ex | 1u << p; EACH(q, g[p] & ~e1) { U e2 = e1 | 1u << q; EACH(r, g[q] & ~e2) m |= g[r] & ~(e2 | 1u << r); } }
  return m;
}
static bool room(int v, int x, U d) {   // may the line vx go to D?
  for (int t = 0; t < nfive; t++)
    if (five[t] >> v & 1 && five[t] >> x & 1 && inD[t] + __builtin_popcount(d & five[t]) + 1 > slack[t]) return false;
  return true;
}
static bool point(int k);
// the lines from v to the points of rest still have to be coloured; a, d = ends of lines already given to A, D
static bool split(int k, int v, U rest, U a, U d, const U (*bad)[n]) {
  if (!rest) {
    EACH(x, a) col[0][x] |= 1u << v;
    EACH(x, d) col[1][x] |= 1u << v;
    col[0][v] = a; col[1][v] = d;
    int c0 = cnt[0], c1 = cnt[1], old[3];
    cnt[0] += __builtin_popcount(a); cnt[1] += __builtin_popcount(d);
    for (int t = 0; t < nfive; t++) { old[t] = inD[t]; if (five[t] >> v & 1) inD[t] += __builtin_popcount(d & five[t]); }
    if (cnt[0] <= (cyc == 6 ? X6 : X4)[k + 1] && cnt[1] <= X4[k + 1] && cnt[1] <= dmax && point(k + 1)) return true;
    cnt[0] = c0; cnt[1] = c1;
    for (int t = 0; t < nfive; t++) inD[t] = old[t];
    EACH(x, a) col[0][x] &= ~(1u << v);
    EACH(x, d) col[1][x] &= ~(1u << v);
    col[0][v] = col[1][v] = 0;
    return false;
  }
  int x = __builtin_ctz(rest); rest &= rest - 1;
  if (!(bad[0][x] & a) && split(k, v, rest, a | 1u << x, d, bad)) return true;
  if (!(bad[1][x] & d) && room(v, x, d) && split(k, v, rest, a, d | 1u << x, bad)) return true;
  return false;
}
// bring in the k-th point; bad[c][x] = points y such that lines vx and vy in colour c close a forbidden cycle
static bool point(int k) {
  if (k == n) return true;
  U placed = 0, bad[2][n];
  for (int i = 0; i < k; i++) placed |= 1u << ord[i];
  EACH(x, placed) { bad[0][x] = cyc == 6 ? four(col[0], x) : two(col[0], x); bad[1][x] = two(col[1], x); }
  return split(k, ord[k], R[ord[k]] & placed, 0, 0, bad);
}
static bool solve() {
  memset(col, 0, sizeof col); memset(inD, 0, sizeof inD); cnt[0] = cnt[1] = 0;
  int e = 0; for (int i = 0; i < n; i++) e += __builtin_popcount(R[i]);
  dmax = e / 2 - amin;
  U used = 0; int k = 0;                // order of the points: chosen five-point sets first, then most lines to earlier points
  for (int t = 0; t <= nfive; t++) {
    U pool = (t < nfive ? five[t] : (1u << n) - 1) & ~used;
    while (pool) {
      int b = -1, bs = -1;
      EACH(v, pool) { int s = __builtin_popcount(R[v] & used) * 32 + __builtin_popcount(R[v]); if (s > bs) { bs = s; b = v; } }
      ord[k++] = b; used |= 1u << b; pool &= ~(1u << b);
    }
  }
  return point(0);
}
static bool search(int need) {
  nfive = 0;
  if (!need) return solve();
  vector<U> S; vector<int> sl;          // five-point sets with at least 9 lines of R
  for (int a = 4; a < n; a++) for (int b = 3; b < a; b++) { int x = !(R[a] >> b & 1);
    for (int c = 2; c < b; c++) { int y = x + !(R[a] >> c & 1) + !(R[b] >> c & 1); if (y > 1) continue;
      for (int d = 1; d < c; d++) { U T = 1u << a | 1u << b | 1u << c; int z = y + 3 - __builtin_popcount(R[d] & T); if (z > 1) continue;
        T |= 1u << d;
        for (int e = 0; e < d; e++) { int w = z + 4 - __builtin_popcount(R[e] & T); if (w <= 1) { S.push_back(T | 1u << e); sl.push_back(1 - w); } } } } }
  auto apart = [](U p, U q) { return __builtin_popcount(p & q) <= 1; };
  nfive = need; int m = S.size();
  for (int i = 0; i < m; i++) for (int j = 0; j < i; j++) if (apart(S[i], S[j])) {
    five[0] = S[i]; five[1] = S[j]; slack[0] = sl[i]; slack[1] = sl[j];
    if (need == 2) { if (solve()) return true; continue; }
    for (int k = 0; k < j; k++) if (apart(S[k], S[i]) && apart(S[k], S[j])) { five[2] = S[k]; slack[2] = sl[k]; if (solve()) return true; }
  }
  return false;
}
static vector<Adj> graphs(const char *p) {
  vector<Adj> L; FILE *f = fopen(p, "r"); if (!f) { perror(p); exit(2); }
  Adj g; for (;;) { int i = 0; for (; i < n && fscanf(f, "%u", &g.a[i]) == 1; i++); if (i < n) break; L.push_back(g); }
  fclose(f); return L;
}
static bool has4(const U *g) { for (int x = 0; x < n; x++) for (int y = 0; y < x; y++) if (__builtin_popcount(g[x] & g[y]) > 1) return true; return false; }
static bool has6(const U *g) { for (int x = 0; x < n; x++) EACH(v, g[x]) { U h[n]; memcpy(h, g, sizeof h); for (int i = 0; i < n; i++) h[i] &= ~(1u << v); h[v] = 0; if (four(h, x) & g[v]) return true; } return false; }

// a random maximal graph without 4-cycles on the lines outside `avoid`
static vector<U> filler(const vector<U> &avoid, mt19937 &r) {
  vector<U> d(n); vector<pair<int,int>> E;
  for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) if (!(avoid[i] >> j & 1)) E.push_back({i, j});
  shuffle(E.begin(), E.end(), r);
  for (auto &e : E) { d[e.first] |= 1u << e.second; d[e.second] |= 1u << e.first; if (has4(&d[0])) { d[e.first] &= ~(1u << e.second); d[e.second] &= ~(1u << e.first); } }
  return d;
}
static int test(char **v) {
  auto L = graphs(v[2]); cyc = atoi(v[3]); int need = atoi(v[4]); amin = atoi(v[5]); int N = atoi(v[6]), found = 0, wrong = 0; mt19937 r(1);
  for (int t = 0; t < N; t++) {
    vector<U> a(n); if (cyc == 6) { const Adj &g = L[r() % L.size()]; a.assign(g.a, g.a + n); } else a = filler(a, r);
    vector<U> d = filler(a, r); int w[n]; iota(w, w + n, 0); shuffle(w, w + n, r); memset(R, 0, sizeof R);
    for (int i = 0; i < n; i++) EACH(b, a[i] | d[i]) R[w[i]] |= 1u << w[b];
    if (!search(need)) continue;
    found++; bool ok = !has4(col[1]) && !(cyc == 6 ? has6(col[0]) : has4(col[0])) && cnt[0] >= amin;
    for (int i = 0; i < n; i++) ok &= (col[0][i] | col[1][i]) == R[i] && !(col[0][i] & col[1][i]);
    wrong += !ok;
  }
  printf("   planted examples found %d of %d, wrong %d\n", found, N, wrong); return !(found == N && !wrong);
}
int main(int c, char **v) {
  if (c == 7 && !strcmp(v[1], "test")) return test(v);
  if (c < 9) { puts("usage: see the first lines of mixed.cpp"); return 2; }
  auto L = graphs(v[1]); vector<pair<int,int>> P; int a, b; FILE *f = fopen(v[2], "r"); if (!f) { perror(v[2]); return 2; }
  while (fscanf(f, "%d %d", &a, &b) == 2) P.push_back({a, b});
  fclose(f);
  cyc = atoi(v[3]); int need = atoi(v[4]); amin = atoi(v[5]); int part = atoi(v[6]), parts = atoi(v[7]);
  if (c > 10) { mt19937 r(atoi(v[10])); shuffle(P.begin(), P.end(), r); P.resize(min<size_t>(P.size(), atoi(v[9]))); }
  FILE *o = fopen(v[8], "w"); Placer pl; long tot = 0, hit = 0, bad = 0, np = 0;
  for (size_t q = part; q < P.size(); q += parts) {
    int i = P[q].first, j = P[q].second; pl.setH(L.at(i)); pl.setG(L.at(j)); pl.enumerate(); dpmax = 0;
    bool same = countDP(pl.H, pl.G) == pl.orbitsum; long h = 0;
    for (auto &z : pl.cls) {
      for (int x = 0; x < n; x++) { if (z.a[x] & pl.H.a[x]) { puts("overlap"); return 4; } R[x] = 0x7ffff & ~(1u << x) & ~z.a[x] & ~pl.H.a[x]; }
      if (search(need)) h++;
    }
    np++; tot += pl.cls.size(); hit += h; bad += !same;
    fprintf(o, "%d %d %zu %ld %s\n", i, j, pl.cls.size(), h, same ? "ok" : "BAD"); fflush(o);
  }
  fprintf(o, "DONE pairs=%ld placements=%ld hits=%ld badcert=%ld\n", np, tot, hit, bad); fclose(o); return 0;
}

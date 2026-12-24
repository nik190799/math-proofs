// Claim C16. Four base points a = (0,0), b = (1,0), m = (1/2,y), c = (cx,cy) of a tame set S with (H1) and largest distance |ab| = 1.
// A box is an interval for y and a square for c. The box is "closed" if 21 further points of S cannot be placed.
//   bisector_point q ...        runs the slabs q (0..55) of [0,.8661] and writes the closed boxes (see README.md for the format)
//   compiled with -DTEST: bisector_point SEED SECONDS sets.txt   follows the points of known tame sets through all steps
//   (with -DPLANT also a wrong rule: control of the test)
// Double precision, no directed rounding; every comparison is padded by PAD.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef unsigned long long u64;
const double PAD = 2e-9, PI = acos(-1.0);
const int FURTHER = 21;                       // points of S besides a, b, m, c

// ---------- enclosures: value at the centre + enclosures of the partial derivatives in 5 variables, each running through [-1,1] ----------
// variables: 0 = y, 1 = cx, 2 = cy, 3 = position on the own cell, 4 = position on the cell of the other point
const int NV = 5;
struct I { double a, b; };
static inline I add(I x, I y) { return {x.a + y.a, x.b + y.b}; }
static inline I sub(I x, I y) { return {x.a - y.b, x.b - y.a}; }
static inline I mul(I x, I y) { double p = x.a*y.a, q = x.a*y.b, r = x.b*y.a, s = x.b*y.b; return {min(min(p, q), min(r, s)), max(max(p, q), max(r, s))}; }
static inline double mag(I x) { return max(fabs(x.a), fabs(x.b)); }
struct D {
  double v; I g[NV];
  double rad() const { double r = 0; for (int i = 0; i < NV; i++) r += mag(g[i]); return r; }
  I rng() const { double r = rad(); return {v - r, v + r}; }
};
static inline D con(double v) { D d; d.v = v; for (auto& x : d.g) x = {0, 0}; return d; }
static inline D operator+(const D& x, const D& y) { D r; r.v = x.v + y.v; for (int i = 0; i < NV; i++) r.g[i] = add(x.g[i], y.g[i]); return r; }
static inline D operator-(const D& x, const D& y) { D r; r.v = x.v - y.v; for (int i = 0; i < NV; i++) r.g[i] = sub(x.g[i], y.g[i]); return r; }
static inline D operator*(const D& x, const D& y) { D r; r.v = x.v*y.v; I X = x.rng(), Y = y.rng(); for (int i = 0; i < NV; i++) r.g[i] = add(mul(X, y.g[i]), mul(Y, x.g[i])); return r; }
static inline D operator*(double k, D x) { x.v *= k; for (auto& g : x.g) g = k >= 0 ? I{k*g.a, k*g.b} : I{k*g.b, k*g.a}; return x; }
static inline D sq(const D& x) { D r; r.v = x.v*x.v; I X = x.rng(); X.a *= 2; X.b *= 2; for (int i = 0; i < NV; i++) r.g[i] = mul(X, x.g[i]); return r; }
static inline bool zero_possible(const D& x) { return fabs(x.v) <= x.rad() + PAD; }
static inline bool same(const D& x, const D& y) { double r = PAD; for (int i = 0; i < NV; i++) r += mag(sub(x.g[i], y.g[i])); return fabs(x.v - y.v) <= r; }   // can x = y hold?
static inline bool above1(const D& x) { return x.v - x.rad() - PAD > 1; }
static I icos(double l, double h) { I r = {min(cos(l), cos(h)), max(cos(l), cos(h))}; for (int k = -6; k <= 6; k++) { double t = k*PI; if (t >= l - 1e-9 && t <= h + 1e-9) { if (k % 2) r.a = -1; else r.b = 1; } } return r; }
static D dcos(double m, double r) { D d = con(cos(m)); I s = icos(m - r - PI/2, m + r - PI/2); d.g[3] = {-s.b*r, -s.a*r}; return d; }
static D dsin(double m, double r) { D d = con(sin(m)); I s = icos(m - r, m + r); d.g[3] = {s.a*r, s.b*r}; return d; }
struct P { D x, y; };
static P operator-(const P& p, const P& q) { return {p.x - q.x, p.y - q.y}; }
static D cross(const P& p, const P& q) { return p.x*q.y - p.y*q.x; }
static D norm2(const P& p) { return sq(p.x) + sq(p.y); }
static void swap34(D& d) { swap(d.g[3], d.g[4]); }
static P swap34(P p) { swap34(p.x); swap34(p.y); return p; }

// ---------- the base ----------
const int NB = 4;                             // 0 = a, 1 = b, 2 = m, 3 = c
P Q[NB];
// Base distances are named by labels 0..nl-1; two have the same label iff they are equal (this partition is fixed for a run of place()). LEN = squares.
int nl, lb[NB][NB]; vector<D> LEN;
typedef array<signed char, NB> Type;          // labels of |pa|,|pb|,|pm|,|pc|: < nl a base distance, >= nl a distance different from all base distances
struct Curve { int X, U, V, l; };             // X >= 0: circle about X with radius |UV| (label l); X < 0: bisector of U, V
Curve CU[12];
static bool on(const Curve& u, const Type& t) { return u.X >= 0 ? t[u.X] == u.l : t[u.U] == t[u.V]; }
static int first_curve(const Type& t) { for (int k = 0; k < 12; k++) if (on(CU[k], t)) return k; return -1; }
static bool isY(const Type& t) { return t[0] != t[1] && t[0] != 0 && t[1] != 0; }

// curves with caps; group 1 is (a,1) and (b,1) together
struct Group { int X, l, U, V, cap; };
vector<Group> GR; int NG;
static u64 groups(const Type& t) {
  u64 g = 0;
  for (int i = 0; i < NG; i++) { const Group& z = GR[i]; bool o = i == 1 ? (t[0] == 0 || t[1] == 0) : z.X >= 0 ? t[z.X] == z.l : t[z.U] == t[z.V]; if (o) g |= 1ull << i; }
  return g;
}

// ---------- the part of the plane known to contain no point of Y: squares of side 1/1024, 0 <= x <= 1, |y| <= 7/8 ----------
const int GN = 1024, GY = 896;
static unsigned char SHUT[GN][2*GY]; bool USE_SHUT = true;
static bool in_shut(const P& p) {
  double rx = p.x.rad() + PAD, ry = p.y.rad() + PAD;
  int i0 = floor((p.x.v - rx)*GN), i1 = floor((p.x.v + rx)*GN), j0 = floor((p.y.v - ry)*GN) + GY, j1 = floor((p.y.v + ry)*GN) + GY;
  for (int i = max(i0, 0); i <= min(i1, GN - 1); i++) for (int j = max(j0, 0); j <= min(j1, 2*GY - 1); j++) if (!SHUT[i][j]) return false;
  return true;
}

// ---------- normal rule ----------
// Points 0..3 base, 4 = p, 5 = q. For a pair e = (A,B): W - (A+B)/2 is perpendicular to AB if |WA| = |WB|; U - V is perpendicular to AB if
// |UA| = |VA| and |UB| = |VB|. All these vectors must be parallel.
const int MP = 6, NE = 15;
static int PN[MP][MP], PA[NE], PB[NE];        // number of a pair of points, and its points
static __m128i SHU, SHV;
struct Geo { const P* pt[MP]; bool used[NE]; signed char memo[NE][21][21]; bool have[NE][21]; P vec[NE][21]; };   // vectors: 0..5 = W, 6.. = pair (U,V)
static void init_tables() {
  int n = 0; for (int j = 1; j < MP; j++) for (int i = 0; i < j; i++) { PN[i][j] = PN[j][i] = n; PA[n] = i; PB[n] = j; n++; }
  signed char u[16], v[16]; for (int e = 0; e < 16; e++) u[e] = e < NE ? PA[e] : 0, v[e] = e < NE ? PB[e] : 0;
  SHU = _mm_loadu_si128((__m128i*)u); SHV = _mm_loadu_si128((__m128i*)v);
}
static void start(Geo& g) { memset(g.used, 0, sizeof g.used); }
static const P& vec(Geo& g, int e, int k) {
  P& r = g.vec[e][k]; if (g.have[e][k]) return r; g.have[e][k] = true;
  if (k < 6) { const P &W = *g.pt[k], &A = *g.pt[PA[e]], &B = *g.pt[PB[e]]; r.x = W.x - .5*(A.x + B.x); r.y = W.y - .5*(A.y + B.y); }
  else r = *g.pt[PA[k - 6]] - *g.pt[PB[k - 6]];
  return r;
}
static bool parallel(Geo& g, int e, int i, int j) { signed char& m = g.memo[e][i][j]; if (m < 0) m = zero_possible(cross(vec(g, e, i), vec(g, e, j))); return m; }
// M[X][W] = label of |XW| for X != W; np points
struct Labels { signed char m[MP][16]; void set(int i, int j, int l) { m[i][j] = m[j][i] = l; } };
static bool normal_rule(Geo& g, const Labels& L, int np) {
  int eq[MP], E = np*(np - 1)/2, full = (1 << E) - 1;   // eq[X]: pairs (U,V) without X with |XU| = |XV|
  static const int with[MP] = {1|2|8|64|1024, 1|4|16|128|2048, 2|4|32|256|4096, 8|16|32|512|8192, 64|128|256|512|16384, 1024|2048|4096|8192|16384};
  for (int X = 0; X < np; X++) { __m128i r = _mm_loadu_si128((const __m128i*)L.m[X]); eq[X] = _mm_movemask_epi8(_mm_cmpeq_epi8(_mm_shuffle_epi8(r, SHU), _mm_shuffle_epi8(r, SHV))) & full & ~with[X]; }
  for (int e = 0; e < E; e++) {
    int A = PA[e], B = PB[e], v[21], n = 0;
    for (int W = 0; W < np; W++) if (eq[W] >> e & 1) v[n++] = W;
    for (int f = eq[A] & eq[B]; f; f &= f - 1) v[n++] = 6 + __builtin_ctz(f);
    if (n < 2) continue;
    if (!g.used[e]) g.used[e] = true, memset(g.memo[e], -1, sizeof g.memo[e]), memset(g.have[e], 0, sizeof g.have[e]);
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!parallel(g, e, v[i], v[j])) return false;
  }
  return true;
}
static void base_labels(Labels& L) { memset(L.m, -1, sizeof L.m); for (int i = 0; i < NB; i++) for (int j = 0; j < i; j++) L.set(i, j, lb[i][j]); }

// ---------- cells ----------
struct Cell { int k; double s0, s1; P p; D d[NB]; vector<Type> ty; };   // part [s0,s1] of curve k, squared distances to the base, possible types
static void position(int k, double s0, double s1, P& p) {
  double m = (s0 + s1)/2, r = (s1 - s0)/2*(1 + 1e-9) + 1e-13; const Curve& u = CU[k];
  if (u.X < 0) { P A = Q[u.U], B = Q[u.V], d = B - A; D s = con(m); s.g[3] = {r, r}; p.x = .5*(A.x + B.x) - s*d.y; p.y = .5*(A.y + B.y) + s*d.x; return; }
  P w = Q[u.V] - Q[u.U]; D C = dcos(m, r), S = dsin(m, r);
  p.x = Q[u.X].x + (C*w.x - S*w.y); p.y = Q[u.X].y + (S*w.x + C*w.y);
}
// every scalene triple of the base must repeat a distance together with p
static bool triples_ok(const Type& t) {
  for (int X = 0; X < NB; X++) for (int Y = 0; Y < X; Y++) for (int Z = 0; Z < Y; Z++) {
    int l1 = lb[X][Y], l2 = lb[X][Z], l3 = lb[Y][Z]; if (l1 == l2 || l1 == l3 || l2 == l3) continue;
    int e[3] = {t[X], t[Y], t[Z]}; bool f = e[0] == e[1] || e[0] == e[2] || e[1] == e[2];
    for (int i = 0; i < 3; i++) if (e[i] == l1 || e[i] == l2 || e[i] == l3) f = true;
    if (!f) return false;
  }
  return true;
}
// computes the cell; false if no point of S can lie on it
static bool make(Cell& z) {
  position(z.k, z.s0, z.s1, z.p);
  for (int X = 0; X < NB; X++) { z.d[X] = norm2(z.p - Q[X]); if (above1(z.d[X])) return false; }
  const Curve& u = CU[z.k]; if (u.X >= 0) z.d[u.X] = LEN[u.l]; else z.d[u.V] = z.d[u.U];
  z.ty.clear(); bool noY = USE_SHUT && in_shut(z.p);
  static Geo g; for (int i = 0; i < NB; i++) g.pt[i] = &Q[i]; g.pt[NB] = &z.p; start(g);
  bool can[NB][16], pair[NB][NB];
  for (int X = 0; X < NB; X++) { for (int l = 0; l < nl; l++) can[X][l] = same(z.d[X], LEN[l]); for (int Y = 0; Y < NB; Y++) pair[X][Y] = X == Y || same(z.d[X], z.d[Y]); }
  Type t; t.fill(-1); Labels L; base_labels(L);
  function<void(int, int)> go = [&](int X, int nx) {
    if (X == NB) {
      if ((noY && isY(t)) || first_curve(t) != z.k || !triples_ok(t)) return;
      for (int i = 0; i < NB; i++) L.set(i, NB, t[i]);
      if (normal_rule(g, L, NB + 1)) z.ty.push_back(t);
      return;
    }
    for (int l = 0; l <= nx; l++) {
      if (l < nl && !can[X][l]) continue;
      bool ok = true; for (int Y = 0; Y < X; Y++) if (t[Y] == l && !pair[X][Y]) ok = false;
      if (ok) t[X] = l, go(X + 1, max(nx, l + 1));
    }
  };
  go(0, nl); return !z.ty.empty();
}

// ---------- two points p, q: each of the six sets {X,Y,p,q}, X, Y base points, must repeat a distance ----------
int SX[6], SY[6], SL[6];                      // the six pairs of base points and their labels
const int ALL = 63;
static int WITH[NB], CROSS[6];                // sets containing a point; mask of the four equalities |Xp| = |X'q|, X, X' in {X,Y}, bit 4X+X'
struct Pair {
  bool dead; Geo g; P q; D qd[NB], pq;
  bool x[NB][NB], wp[NB], wq[NB], wl[16];     // possible: |pX| = |qY|, |pq| = |pX|, |pq| = |qX|, |pq| = base distance l
  int maybe;                                  // sets for which some equality involving both p and q is possible
};
static void make_pair_data(const Cell& v, const Cell& w, Pair& c) {
  c.q = swap34(w.p); c.pq = norm2(v.p - c.q); c.dead = above1(c.pq); if (c.dead) return;
  for (int X = 0; X < NB; X++) { c.qd[X] = w.d[X]; swap34(c.qd[X]); }
  for (int X = 0; X < NB; X++) { for (int Y = 0; Y < NB; Y++) c.x[X][Y] = same(v.d[X], c.qd[Y]); c.wp[X] = same(c.pq, v.d[X]); c.wq[X] = same(c.pq, c.qd[X]); }
  for (int l = 0; l < nl; l++) c.wl[l] = same(c.pq, LEN[l]);
#ifdef PLANT
  c.wl[lb[0][1]] = c.wl[lb[0][2]] = false;     // a wrong rule, to see that the test finds it
#endif
  c.maybe = 0;
  for (int s = 0; s < 6; s++) { int X = SX[s], Y = SY[s]; if (c.wp[X] || c.wp[Y] || c.wq[X] || c.wq[Y] || c.wl[SL[s]] || c.x[X][X] || c.x[Y][Y] || c.x[X][Y] || c.x[Y][X]) c.maybe |= 1 << s; }
  for (int i = 0; i < NB; i++) c.g.pt[i] = &Q[i];
  c.g.pt[NB] = &v.p; c.g.pt[NB + 1] = &c.q; if (c.maybe) start(c.g);
}
static int own_sets(const Type& t) { int r = 0; for (int s = 0; s < 6; s++) { int a = t[SX[s]], b = t[SY[s]]; if (a == b || a == SL[s] || b == SL[s]) r |= 1 << s; } return r; }
struct PairTest {
  Pair& c; const Type &tp, &tq; int own; signed char ql[NB]; Labels L;
  bool finish() {
    int cr = 0; for (int X = 0; X < NB; X++) for (int Y = 0; Y < NB; Y++) if (tp[X] == ql[Y]) cr |= 1 << (4*X + Y);
    int sv = own; for (int s = 0; s < 6; s++) if (cr & CROSS[s]) sv |= 1 << s;
    for (int X = 0; X < NB; X++) L.set(X, NB + 1, ql[X]);
    if (sv == ALL) { L.set(NB, NB + 1, 99); if (normal_rule(c.g, L, 6)) return true; }   // |pq| different from all other distances
    int cand[2*NB + 16], n = 0; u64 seen = 0;
    auto put = [&](int l) { if (!(seen >> l & 1)) seen |= 1ull << l, cand[n++] = l; };
    for (int X = 0; X < NB; X++) put(tp[X]), put(ql[X]);
    for (int l = 0; l < nl; l++) put(l);
    for (int i = 0; i < n; i++) {
      int l = cand[i], s2 = sv; if (l < nl && !c.wl[l]) continue;
      bool ok = true;
      for (int X = 0; X < NB; X++) { if (tp[X] == l) { ok &= c.wp[X]; s2 |= WITH[X]; } if (ql[X] == l) { ok &= c.wq[X]; s2 |= WITH[X]; } }
      if (!ok) continue;
      for (int s = 0; s < 6; s++) if (SL[s] == l) s2 |= 1 << s;
      if (s2 != ALL) continue;
      L.set(NB, NB + 1, l); if (normal_rule(c.g, L, 6)) return true;
    }
    return false;
  }
  // gives the distances of q labels that are consistent with those of p
  bool go(int i) {
    if (i == NB) return finish();
    int t = tq[i];
    if (t < nl) { for (int X = 0; X < NB; X++) if (tp[X] == t && !c.x[X][i]) return false; ql[i] = t; return go(i + 1); }
    for (int j = 0; j < i; j++) if (tq[j] == t) { for (int X = 0; X < NB; X++) if (tp[X] == ql[j] && !c.x[X][i]) return false; ql[i] = ql[j]; return go(i + 1); }
    ql[i] = 40 + i; if (go(i + 1)) return true;
    for (int l = nl; l < nl + NB; l++) {
      bool in = false, ok = true; for (int X = 0; X < NB; X++) if (tp[X] == l) { in = true; if (!c.x[X][i]) ok = false; }
      for (int j = 0; j < i; j++) if (ql[j] == l) ok = false;
      if (in && ok) { ql[i] = l; if (go(i + 1)) return true; }
    }
    return false;
  }
};
static bool together(Pair& c, const Type& tp, const Type& tq) {
  int own = own_sets(tp) | own_sets(tq); if ((c.maybe | own) != ALL) return false;
  if (!c.maybe) start(c.g);
  PairTest z{c, tp, tq, own, {}, {}}; base_labels(z.L); for (int X = 0; X < NB; X++) z.L.set(X, NB, tp[X]); return z.go(0);
}

// ---------- sets of pairwise joined vertices with caps ----------
int n, W; vector<vector<u64>> AD, OWN, ING; vector<u64> inG; int CP[64];   // OWN: vertices by their curve (a partition); ING: all vertices on a curve
static int bound(const vector<u64>& s) {      // greedy colouring inside each curve, at most CP colours counted
  int tot = 0; static vector<u64> r, q;
  for (int g = 0; g < NG; g++) {
    if (CP[g] <= 0) continue;
    r.assign(W, 0); int cnt = 0, c = 0; for (int i = 0; i < W; i++) { r[i] = s[i] & OWN[g][i]; cnt += __builtin_popcountll(r[i]); }
    while (cnt && c < CP[g]) { c++; q = r; for (int i = 0; i < W; i++) while (q[i]) { int b = __builtin_ctzll(q[i]), v = 64*i + b; r[i] &= ~(1ull << b); q[i] &= ~(1ull << b); cnt--; for (int j = i; j < W; j++) q[j] &= ~AD[v][j]; } }
    tot += c;
  }
  return tot;
}
static void take(int v, const vector<u64>& s, vector<u64>& t) { t.resize(W); for (int j = 0; j < W; j++) t[j] = s[j] & AD[v][j]; for (int g = 0; g < NG; g++) if (inG[v] >> g & 1) if (--CP[g] <= 0) for (int j = 0; j < W; j++) t[j] &= ~ING[g][j]; }
static void undo(int v) { for (int g = 0; g < NG; g++) if (inG[v] >> g & 1) CP[g]++; }
long nodes, NODE_LIMIT = 3000; double TEND; static double now() { return clock()/1e6; }
static bool prune(vector<u64>& s, int need, int rounds) {   // true: s contains no set of size need
  vector<u64> t;
  for (int r = 0; r < rounds; r++) {
    if (bound(s) < need) return true;
    bool ch = false;
    for (int v = 0; v < n; v++) if (s[v >> 6] >> (v & 63) & 1) { take(v, s, t); int b = bound(t); undo(v); if (b < need - 1) s[v >> 6] &= ~(1ull << (v & 63)), ch = true; }
    if (!ch || now() > TEND) break;
  }
  return bound(s) < need;
}
static bool search(vector<u64> s, int need) { // false: no set of size need
  if (need <= 0) return true;
  if (++nodes > NODE_LIMIT || now() > TEND) { nodes = NODE_LIMIT + 1; return true; }
  if (prune(s, need, 2)) return false;
  int bg = -1; long bv = LONG_MAX;
  for (int g = 0; g < NG; g++) if (CP[g] > 0) { long c = 0; for (int i = 0; i < W; i++) c += __builtin_popcountll(s[i] & OWN[g][i]); if (c && c < bv) bv = c, bg = g; }
  if (bg < 0) return false;
  vector<u64> t;
  for (int v = 0; v < n; v++) if ((s[v >> 6] & OWN[bg][v >> 6]) >> (v & 63) & 1) { take(v, s, t); bool r = search(t, need - 1); undo(v); if (r) return true; s[v >> 6] &= ~(1ull << (v & 63)); }
  return search(s, need);
}

#ifdef TEST   // the points of a known tame set must survive every step
typedef array<double, 2> V2; vector<V2> TB, TP; long nset = 0, npoint = 0, npair = 0, lost = 0;
static double ds(V2 p, V2 q) { return hypot(p[0] - q[0], p[1] - q[1]); }
static bool true_partition(vector<double>& L) {
  L.assign(nl, -1);
  for (int i = 0; i < NB; i++) for (int j = 0; j < i; j++) { double &x = L[lb[i][j]], z = ds(TB[i], TB[j]); if (x < 0) x = z; else if (fabs(x - z) > 1e-7) return false; }
  for (int i = 0; i < nl; i++) for (int j = 0; j < i; j++) if (fabs(L[i] - L[j]) < 1e-7) return false;
  return true;
}
static void follow(vector<Cell>& C) {
  vector<double> L; if (!true_partition(L)) return;
  nset++; vector<pair<int, Type>> f;
  for (auto& p : TP) {
    Type t; t.fill(-1); int nx = nl;
    for (int X = 0; X < NB; X++) { double z = ds(p, TB[X]); for (int l = 0; l < nl; l++) if (fabs(z - L[l]) < 1e-7) t[X] = l; if (t[X] < 0) { for (int Y = 0; Y < X; Y++) if (t[Y] >= nl && fabs(ds(p, TB[Y]) - z) < 1e-7) t[X] = t[Y]; if (t[X] < 0) t[X] = nx++; } }
    npoint++; int k = first_curve(t); if (k < 0) { lost++; continue; }
    const Curve& u = CU[k]; double s; V2 A = TB[u.U], B = TB[u.V]; double dx = B[0] - A[0], dy = B[1] - A[1];
    if (u.X >= 0) { V2 r = {p[0] - TB[u.X][0], p[1] - TB[u.X][1]}; s = atan2(dx*r[1] - dy*r[0], dx*r[0] + dy*r[1]); }
    else s = (-(p[0] - (A[0] + B[0])/2)*dy + (p[1] - (A[1] + B[1])/2)*dx)/(dx*dx + dy*dy);
    int hit = -1; for (size_t i = 0; i < C.size() && hit < 0; i++) if (C[i].k == k && s >= C[i].s0 - 1e-12 && s <= C[i].s1 + 1e-12 && find(C[i].ty.begin(), C[i].ty.end(), t) != C[i].ty.end()) hit = i;
    if (hit < 0) lost++; else f.push_back({hit, t});
  }
  static Pair c;
  for (size_t i = 0; i < f.size(); i++) for (size_t j = i + 1; j < f.size(); j++) { make_pair_data(C[f[i].first], C[f[j].first], c); npair++; if (c.dead || !together(c, f[i].second, f[j].second)) lost++; }
}
#endif

// 0 = the points cannot be placed, 1 = not excluded, 2 = limit reached. The partition of the base distances is fixed in lb, nl, LEN.
const int VERTEX_LIMIT = 5000;
static int place(int need, double wmin) {
  { int s = 0; for (int j = 1; j < NB; j++) for (int i = 0; i < j; i++) SX[s] = i, SY[s] = j, SL[s++] = lb[i][j]; }
  for (int X = 0; X < NB; X++) { WITH[X] = 0; for (int s = 0; s < 6; s++) if (SX[s] == X || SY[s] == X) WITH[X] |= 1 << s; }
  for (int s = 0; s < 6; s++) { int X = SX[s], Y = SY[s]; CROSS[s] = 1 << 5*X | 1 << 5*Y | 1 << (4*X + Y) | 1 << (4*Y + X); }
  // caps for the points of S on each curve, minus the base points on it
  GR.clear(); GR.push_back({-1, 0, 0, 1, 3}); GR.push_back({-2, 0, 0, 0, 2});
  for (int j = 2; j < NB; j++) for (int i = 0; i < j; i++) GR.push_back({-1, 0, i, j, 3});
  for (int X = 0; X < NB; X++) for (int l = X < 2 ? 1 : 0; l < nl; l++) GR.push_back({X, l, 0, 0, X < 2 || LEN[l].v - LEN[l].rad() > 1/3. + 1e-8 ? 3 : 4});
  NG = GR.size();
  for (int i = 0; i < NG; i++) {
    Group& g = GR[i];
    for (int w = 0; w < NB; w++) {
      if (i == 1) { if (w > 1 && (lb[0][w] == 0 || lb[1][w] == 0)) g.cap--; }
      else if (g.X >= 0) { if (w != g.X && lb[g.X][w] == g.l) g.cap--; }
      else if (w != g.U && w != g.V && lb[g.U][w] == lb[g.V][w]) g.cap--;
    }
    if (g.cap < 0) return 0;
  }
  int c0[64]; for (int i = 0; i < NG; i++) CP[i] = c0[i] = GR[i].cap;
  // cells of length .1 on the 12 curves of the scalene triple that gives the fewest vertices
  vector<Cell> C; double w = .1; long best = -1; Curve BC[12];
  for (int Z = 2; Z < NB; Z++) for (int Y = 1; Y < Z; Y++) for (int X = 0; X < Y; X++) {
    int la = lb[X][Y], l2 = lb[X][Z], l3 = lb[Y][Z]; if (la == l2 || la == l3 || l2 == l3) continue;
    int T[3] = {X, Y, Z}, k = 0;
    for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) CU[k++] = {-1, T[i], T[j], 0};
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) for (int h = j + 1; h < 3; h++) CU[k++] = {T[i], T[j], T[h], lb[T[j]][T[h]]};
    vector<Cell> N; bool bad = false;
    for (k = 0; k < 12 && !bad; k++) {
      double r = PI;                          // circles: angle in [-pi,pi]; bisectors: p = midpoint + s (V-U rotated), |s| |UV| <= 1
      if (CU[k].X < 0) { D z = LEN[lb[CU[k].U][CU[k].V]]; double lo = z.v - z.rad(); if (lo < 1e-5) { bad = true; break; } r = 1.001/sqrt(lo); }
      int m = CU[k].X < 0 && r > .5 ? ceil(2/w*1.001) : ceil(2*r/w);
      for (int i = 0; i < m; i++) { Cell z; z.k = k; z.s0 = -r + 2*r*i/m; z.s1 = -r + 2*r*(i + 1)/m; if (make(z)) N.push_back(z); }
    }
    if (bad) continue;
    long v = 0; for (auto& z : N) v += z.ty.size();
    if (best < 0 || v < best) best = v, C.swap(N), memcpy(BC, CU, sizeof CU);
  }
  if (best < 0) return 1;
  memcpy(CU, BC, sizeof CU); static Pair c;
  while (true) {
#ifdef TEST
    follow(C);
#endif
    int m = C.size(); vector<int> st(m + 1), ci; vector<Type> ct;   // vertices: (cell, type), as often as the caps allow, once if not joined to itself
    for (int i = 0; i < m; i++) {
      st[i] = ci.size(); make_pair_data(C[i], C[i], c);
      for (auto& t : C[i].ty) { u64 g = groups(t); int k = 9; for (int q = 0; q < NG; q++) if (g >> q & 1) k = min(k, c0[q]); if (k > 1 && (c.dead || !together(c, t, t))) k = 1; while (k-- > 0) ci.push_back(i), ct.push_back(t); }
    }
    st[m] = n = ci.size(); W = n/64 + 1; if (n > VERTEX_LIMIT) return 2;
    AD.assign(n, vector<u64>(W)); inG.resize(n); OWN.assign(NG, vector<u64>(W)); ING = OWN;
    for (int i = 0; i < m; i++) {
      if (now() > TEND) return 2;
      for (int j = i; j < m; j++) {
        if (st[i] == st[i + 1] || st[j] == st[j + 1]) continue;
        make_pair_data(C[i], C[j], c); if (c.dead) continue;
        for (int x = st[i]; x < st[i + 1]; x++) for (int y = i == j ? x + 1 : st[j]; y < st[j + 1]; y++) if (together(c, ct[x], ct[y])) AD[x][y >> 6] |= 1ull << (y & 63), AD[y][x >> 6] |= 1ull << (x & 63);
      }
    }
    vector<u64> s(W);
    for (int v = 0; v < n; v++) {
      u64 g = groups(ct[v]); inG[v] = g; int o = -1; const Curve& u = CU[C[ci[v]].k];
      if (g & 1) o = 0; else if (g & 2) o = 1; else for (int q = 2; q < NG && o < 0; q++) if (u.X >= 0 ? (GR[q].X == u.X && GR[q].l == u.l) : (GR[q].X == -1 && GR[q].U == u.U && GR[q].V == u.V)) o = q;
      if (o < 0) { puts("ERROR: vertex without a curve"); exit(1); }
      OWN[o][v >> 6] |= 1ull << (v & 63); for (int q = 0; q < NG; q++) if (g >> q & 1) ING[q][v >> 6] |= 1ull << (v & 63); s[v >> 6] |= 1ull << (v & 63);
    }
    if (prune(s, need, 1000)) return 0;
    if (now() > TEND) return 2;
    if (w <= wmin) { nodes = 0; bool r = search(s, need); return r ? (nodes > NODE_LIMIT ? 2 : 1) : 0; }
    vector<Cell> N;                           // halve the cells that still carry a vertex
    for (int i = 0; i < m; i++) {
      bool k = false; for (int x = st[i]; x < st[i + 1]; x++) k |= s[x >> 6] >> (x & 63) & 1; if (!k) continue;
      double md = (C[i].s0 + C[i].s1)/2; for (int q = 0; q < 2; q++) { Cell z; z.k = C[i].k; z.s0 = q ? md : C[i].s0; z.s1 = q ? C[i].s1 : md; if (make(z)) N.push_back(z); }
    }
    C.swap(N); w /= 2;
  }
}

// ---------- one box: all possible coincidences of the base distances ----------
static D interval(double lo, double hi, int i) { D X = con((lo + hi)/2); double h = (hi - lo)/2 + 1e-13; X.g[i] = {h, h}; return X; }
static int box(double y0, double y1, double x, double y, double h, int need, double seconds, double wf) {
  D Y = interval(y0, y1, 0), cx = interval(x - h, x + h, 1), cy = interval(y - h, y + h, 2);
  Q[0] = {con(0), con(0)}; Q[1] = {con(1), con(0)}; Q[2] = {con(.5), Y}; Q[3] = {cx, cy};
  D SV[5] = {con(1), con(.25) + sq(Y), norm2(Q[3] - Q[0]), norm2(Q[3] - Q[1]), norm2(Q[3] - Q[2])};   // |ab|, |am| = |bm|, |ac|, |bc|, |mc|, squared
  const int cl[NB][NB] = {{-1, 0, 1, 2}, {0, -1, 1, 3}, {1, 1, -1, 4}, {2, 3, 4, -1}};
  for (auto& z : SV) if (above1(z)) return 0;
  TEND = now() + seconds; double wmin = max(max(y1 - y0, 2*h)/2*wf, .0004); int f[5], res = 0;
  function<void(int, int)> go = [&](int i, int k) {
    if (res) return;
    if (i == 5) {
      if (f[2] == f[3] || f[2] == 0 || f[3] == 0) return;     // c is in Y
      nl = k; LEN.clear(); for (int l = 0; l < k; l++) for (int j = 0; j < 5; j++) if (f[j] == l) { LEN.push_back(SV[j]); break; }
      for (int u = 0; u < NB; u++) for (int v = 0; v < NB; v++) lb[u][v] = u == v ? -1 : f[cl[u][v]];
      static Geo g; for (int j = 0; j < NB; j++) g.pt[j] = &Q[j]; start(g); Labels L; base_labels(L);
      if (normal_rule(g, L, NB)) res = place(need, wmin);      // {a,b,m,c} repeats |am| = |bm|
      return;
    }
    for (int l = k; l >= 0; l--) { bool ok = true; for (int j = 0; j < i; j++) if (f[j] == l && !same(SV[i], SV[j])) ok = false; if (ok) f[i] = l, go(i + 1, max(k, l + 1)); }
  };
  go(0, 0); return res;
}

#ifndef TEST
// ---------- the slabs ----------
struct Box { double x, y, h; };
static void outside() {                        // squares with no point at distance <= 1 from a and from b
  for (int i = 0; i < GN; i++) for (int j = 0; j < 2*GY; j++) { long y = j >= GY ? j - GY : GY - 1 - j, X = i, R = GN - 1 - i; SHUT[i][j] = X*X + y*y > (long)GN*GN || R*R + y*y > (long)GN*GN; }
}
template<class F> static void squares(Box b, F f) { for (int i = lround((b.x - b.h)*GN); i < lround((b.x + b.h)*GN); i++) for (int j = lround((b.y - b.h)*GN); j < lround((b.y + b.h)*GN); j++) f(i, GY + j); }
static void shut(Box b) { squares(b, [](int i, int j) { SHUT[i][j] = SHUT[GN - 1 - i][j] = 1; }); }
static bool all_shut(Box b) { bool r = true; squares(b, [&](int i, int j) { if (!SHUT[i][j]) r = false; }); return r; }
static bool in_disc(Box b, double px, double py, double r) { double dx = fabs(b.x - px) + b.h, dy = fabs(b.y - py) + b.h; return dx*dx + dy*dy < r*r; }
// k of N: y runs through [.8661 k/N, .8661 (k+1)/N]
static double Y(long k, long N) { return .8661*k/N; }
static bool by_hand(Box b, long k, long N) {   // discs about b, about m (for all y of the slab), and E1
  if (in_disc(b, 1, 0, .014) || (in_disc(b, .5, Y(k, N), .12) && in_disc(b, .5, Y(k + 1, N), .12))) return true;
  return k*224 >= 73*N && (k + 1)*224 <= 76*N && in_disc(b, .5, -.2887, .01);
}
static bool in_T(Box b) { return in_disc(b, .75, .4330127, .004) || in_disc(b, .75, -.4330127, .004); }
static void write(char c, Box b, long k, long N) { printf("%c %ld %ld %ld %ld %ld\n", c, N, k, lround(b.x*2048), lround(b.y*2048), lround(b.h*2048)); }
static vector<Box> quarter(const vector<Box>& v) { vector<Box> r; for (auto b : v) for (int p = -1; p < 2; p += 2) for (int q = -1; q < 2; q += 2) r.push_back({b.x + p*b.h/2, b.y + q*b.h/2, b.h/2}); return r; }
// split > 0: a box that is not closed at once is cut into four, up to split times
static bool closes(Box b, long k, long N, double seconds, int split) {
  if (!box(Y(k, N), Y(k + 1, N), b.x, b.y, b.h, FURTHER, seconds, 1.6)) return true;
  if (!split) return false;
  for (auto q : quarter({b})) if (!closes(q, k, N, seconds, split - 1)) return false;
  return true;
}
static bool try_box(Box b, long k, long N, double seconds, int split = 0) {
  if (!closes(b, k, N, seconds, split)) return false;
  write('C', b, k, N); shut(b); return true;
}
int main(int argc, char** argv) {
  init_tables();
  for (int arg = 1; arg < argc; arg++) {
    long q = atoi(argv[arg]); double t0 = now(), ym = (Y(q, 56) + Y(q + 1, 56))/2; long tried = 0;
    // step 1: half width 1/128 down to 1/512; boxes far from b and m first
    outside(); vector<Box> cur, closed; NODE_LIMIT = 3000; double h = 1/128.;
    for (double x = .5 + h; x < 1; x += 2*h) for (double y = -.875 + h; y < .875; y += 2*h) cur.push_back({x, y, h});
    for (;; h /= 2) {
      auto far = [&](const Box& b) { return min(hypot(b.x - 1, b.y), hypot(b.x - .5, b.y - ym)); };
      sort(cur.begin(), cur.end(), [&](const Box& u, const Box& v) { return far(u) > far(v); });
      vector<Box> open;
      for (auto b : cur) if (!all_shut(b) && !by_hand(b, q, 56)) { tried++; if (try_box(b, q, 56, .7)) closed.push_back(b); else open.push_back(b); }
      cur = open; if (cur.empty() || h < 1/500.) break;
      cur = quarter(cur);
    }
    printf("STEP1 slab %ld tried %ld open %zu seconds %.0f\n", q, tried, cur.size(), now() - t0); fflush(stdout);
    // step 2: each quarter of the slab, down to half width 1/2048; then step 3: larger limits
    vector<Box> rest = cur; bool ok = true;
    for (long k = 4*q; k < 4*q + 4 && !rest.empty(); k++) {
      outside(); for (auto b : closed) shut(b); tried = 0; double t1 = now(); NODE_LIMIT = 3000; cur = rest;
      for (int round = 0;; round++) {
        vector<Box> open; bool progress = false;
        for (auto b : cur) if (!all_shut(b) && !by_hand(b, k, 224)) { tried++; if (try_box(b, k, 224, 6)) progress = true; else open.push_back(b); }
        cur = open; if (cur.empty()) break;
        if (!progress || round > 3) { if (cur[0].h < 1/2000.) break; cur = quarter(cur); round = -1; }
      }
      if (k == 0) for (auto& b : cur) if (in_T(b)) { write('T', b, k, 224); shut(b); }   // assumed empty, see Claim C16(ii)
      NODE_LIMIT = 1000000; long parts = k ? 1 : 8; vector<Box> last; for (auto b : cur) if (!all_shut(b)) last.push_back(b);
      size_t left = 0;
      auto save = vector<unsigned char>(&SHUT[0][0], &SHUT[0][0] + sizeof SHUT);
      for (long u = 0; u < parts; u++) { memcpy(SHUT, save.data(), sizeof SHUT); for (auto b : last) { tried++; if (!try_box(b, k*parts + u, 224*parts, 600, 2)) { left++; write('O', b, k*parts + u, 224*parts); } } }
      printf("STEP2 part %ld of 224 tried %ld last %zu left %zu seconds %.0f\n", k, tried, last.size(), left, now() - t1); fflush(stdout); ok &= !left;
    }
    printf("%s slab %ld seconds %.0f\n", ok ? "DONE" : "NOT CLOSED", q, now() - t0); fflush(stdout);
  }
}
#else
// Known tame sets, rotated so that a longest distance is ab, thinned to the caps of the claim; random boxes around (y,c).
int main(int argc, char** argv) {
  init_tables(); USE_SHUT = false; ifstream f(argv[3]); mt19937 g(atoi(argv[1])); double limit = atof(argv[2]), T0 = now();
  uniform_real_distribution<double> U(0, 1); long runs = 0, wrong = 0, limits = 0; size_t most = 0; vector<vector<V2>> all; int m;
  while (f >> m) { vector<V2> S(m); for (auto& p : S) f >> p[0] >> p[1]; all.push_back(S); }
  while (now() - T0 < limit) {
    auto& S = all[g() % all.size()]; m = S.size(); double mx = 0; for (auto& p : S) for (auto& q : S) mx = max(mx, ds(p, q));
    int i = g() % m, j = g() % m; if (i == j || ds(S[i], S[j]) < mx - 1e-8) continue;
    double ex = (S[j][0] - S[i][0])/mx, ey = (S[j][1] - S[i][1])/mx; vector<V2> T;
    for (auto& p : S) { double x = (p[0] - S[i][0])/mx, y = (p[1] - S[i][1])/mx; T.push_back({x*ex + y*ey, -x*ey + y*ex}); }
    vector<int> ms, cs;
    for (int q = 0; q < m; q++) if (q != i && q != j) { double A = ds(T[q], {0, 0}), B = ds(T[q], {1, 0}); if (fabs(A - B) < 1e-7) ms.push_back(q); else if (fabs(A - 1) > 1e-7 && fabs(B - 1) > 1e-7) cs.push_back(q); }
    if (ms.empty() || cs.empty()) continue;
    int M = ms[g() % ms.size()], c = cs[g() % cs.size()]; TB = {{0, 0}, {1, 0}, T[M], T[c]};
    double h = pow(10, -1.8 - 1.5*U(g)), hy = h*(.3 + .7*U(g)); auto near = [&](double x, double r) { return x + r*.95*(2*U(g) - 1); };
    double y = near(T[M][1], hy), p = near(T[c][0], h), r0 = near(T[c][1], h);
    vector<V2> cur = TB; TP.clear(); vector<int> o(m); iota(o.begin(), o.end(), 0); shuffle(o.begin(), o.end(), g);
    for (int q : o) {                          // at most 3 points on circles and bisectors of base points, at most 2 at distance 1 from a or b
      if (q == i || q == j || q == M || q == c) continue;
      auto v = cur; v.push_back(T[q]); bool ok = true;
      for (int X = 0; X < NB && ok; X++) {
        vector<double> d; for (auto& z : v) if (ds(z, TB[X]) > 1e-9) d.push_back(ds(z, TB[X])); sort(d.begin(), d.end());
        for (size_t z = 3; z < d.size(); z++) if (d[z] - d[z - 3] < 1e-7) ok = false;
        for (int Y = 0; Y < X; Y++) { int k = 0; for (auto& z : v) k += fabs(ds(z, TB[X]) - ds(z, TB[Y])) < 1e-7; if (k > 3) ok = false; }
      }
      int un = 0; for (size_t z = 2; z < v.size(); z++) un += fabs(ds(v[z], TB[0]) - 1) < 1e-7 || fabs(ds(v[z], TB[1]) - 1) < 1e-7; if (un > 2) ok = false;
      if (ok) cur = v, TP.push_back(T[q]);
    }
    if (TP.size() < 2) continue;
    int r = box(y - hy, y + hy, p, r0, h, TP.size(), 10, 1.6); runs++; most = max(most, TP.size()); if (r == 2) limits++; if (r == 0) wrong++;
  }
  printf("boxes %ld, closed although the points exist %ld, limit reached %ld, most further points %zu\nfollowed: %ld times, %ld points, %ld pairs, LOST %ld\n", runs, wrong, limits, most, nset, npoint, npair, lost);
  return wrong || lost;
}
#endif

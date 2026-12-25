// edge_search.cpp: the search for Claim C15 (Section 10 of the paper): no tame set S with (H1), |S| = 17, largest distance |ab| = 1, has two points
// c, d in F as in case (A') (chart 4: |cd| = |ca|, r = the least value of a coincidence) or case (B') (charts 1, 2: c, d the longest pair of F with a
// common radius), together with 13 further points.  F = points p of S farther than 1/16 from a and b for which |pa|, |pb|, 1 are different.
// a = (0,0), b = (1,0); a, b, c, d are the base points.  A box of positions of (c,d) is closed if 13 further points cannot be placed (env FURTHER=13).
//
//   edge_search CHART K OWN OUT   treats the slab [K/96,(K+1)/96] of r (K = 6..95), chart 4, 1 or 2.  Start it by run_slab.sh (empty environment).
// OUT: a header line "H ...", a line "P <rules in force>", then one line "T i0 i1 j0 j1 k0 k1" for each box (integers, unit 2^-20), where
//   T = C: closed by the search;  D: some distance is > 1;  N: c or d is within 1/16 of a or b;  U: c and d are both in the disc of radius .04 about
//   (1/2,0);  M: |cd| < .08 (charts 1, 2);  X: al < |be| (chart 2; reflection);  O: given up;  and at the end DONE, or NOT_CLOSED if there is an O line.
// cover_check.py checks this output.
// Rules (environment; see Section 10.5): SMALL=1 CLUS=3 DCAP=5 (Lemma 45(d), Lemma 46(a), (b), (c)), NOBAN=1 SPOT=1, and ORDER=6-96u (chart 4) or PAIRF=7
// MINCD=.08 (charts 1, 2).  Other values of SMALL, CLUS, DCAP belong to rules that are not used and, for SMALL=2, not proved for |S| = 17.  Other environment
// variables (ETA, SM25, WNUM, CROWD, BOX, SAMPLE, PROF, DUMP, TBCH, STEPF, KDIV) exist for tests and measurements only; ETA and SM25 are written to the P
// line and checked, the others are not used by run_slab.sh.  Older parts of the code still contain the forbidden radii of an earlier claim; NOBAN=1 switches them off.
//   Compiled with -DTEST: edge_search SEED SECONDS SETS RULE, see follow.h.
//
// Arithmetic: IEEE double, round to nearest, first order Taylor models with a remainder.  All coordinates have absolute value < 4 (checked in
// inside4; a box where this fails counts as not closed), so every number that occurs is < 128 and one rounding error is at most 2^-47; an operation
// makes at most 40 of them, together < 2^-41; EPS = 2^-40 is added to the remainder.  The final comparison adds PAD = 2^-38 for its own roundings.
// sin and cos are computed here, not in the library.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef unsigned long long u64;
typedef double V8 __attribute__((vector_size(64)));
const double EPS = 0x1p-40, PAD = 0x1p-38;
int FURTHER = 18; // default, not used: run_slab.sh always sets FURTHER=13, that is |S| = 17
double PHIW = 0; // chart 3: weight floor for the phi width (env PHIW); 0 = original rule
// Exception W (charts 2, 3 only): discs of radius OMG = WNUM/2^20 about the apexes (1/2, +-sqrt(3)/2).  Pairs that are both in W may share a radius of
// the second kind (|pa| = |qb|).  They are never exempt for the first kind.  CROWD = 0/1 (letter E in the header): the opposite run, for c, d both in W only,
// under the extra assumption that S has 5 points in B(a,1/16) (CROWD = 0) or B(b,1/16) (CROWD = 1), so that all other points are >= 7/8 from this end.
int WNUM = 0, CROWD = -1;
double OMG2 = 0;
int DCAP = 5; // disc cap of Lemma 35 (env DCAP overrides)
bool CHART4 = false; int PAIRF = getenv("PAIRF") ? atoi(getenv("PAIRF")) : 0;
double MINCD = getenv("MINCD") ? atof(getenv("MINCD")) : 0;
int RULE = 0;           // test only: number of the planted wrong rule

// Variables e0, e1, e2: position in the box; e3: position of p on its cell; e4: position of q on its cell.
// ---------------- Taylor models: x[0] + sum x[1+i] e_i + [-x[6], x[6]],  |e_i| <= 1 ----------------
struct A {
  V8 x;
};
static inline V8 absv(V8 x) { return x < 0 ? -x : x; }
static inline double hsum(V8 x) { return ((x[0] + x[4]) + (x[2] + x[6])) + ((x[1] + x[5]) + (x[3] + x[7])); }
static inline double rad(const A &a) { return hsum(absv(a.x)) - fabs(a.x[0]) + EPS; }
static inline A con(double v) {
  A a;
  a.x = V8{v, 0, 0, 0, 0, 0, 0, 0};
  return a;
}
static inline A operator+(const A &a, const A &b) {
  A z;
  z.x = a.x + b.x;
  z.x[6] += EPS;
  return z;
}
static inline A operator-(const A &a, const A &b) {
  const V8 s = {-1, -1, -1, -1, -1, -1, 1, 1};
  A z;
  z.x = a.x + s * b.x;
  z.x[6] += EPS;
  return z;
}
static inline A operator*(double k, const A &a) {
  A z;
  z.x = k * a.x;
  z.x[6] = fabs(k) * a.x[6] + EPS;
  return z;
}
static inline A operator*(const A &a, const A &b) {
  double u = a.x[0], v = b.x[0];
  A z;
  z.x = u * b.x + v * a.x;
  z.x[0] = u * v;
  z.x[6] = fabs(u) * b.x[6] + fabs(v) * a.x[6] + rad(a) * rad(b) + EPS;
  return z;
}
static inline A sq(const A &a) { // the square of the non-constant part is in [0,R^2]
  double v = a.x[0], R = rad(a);
  A z;
  z.x = 2 * v * a.x;
  z.x[0] = v * v + R * R / 2;
  z.x[6] = 2 * fabs(v) * a.x[6] + R * R / 2 + EPS;
  return z;
}
static inline double lo(const A &a) { return a.x[0] - rad(a) - PAD; }
static inline double hi(const A &a) { return a.x[0] + rad(a) + PAD; }
static inline bool same(const A &a, const A &b) { // can a = b hold?
  V8 d = absv(a.x - b.x);
  d[6] = a.x[6] + b.x[6];
  double c = d[0];
  d[0] = 0;
  return c <= hsum(d) + PAD;
}
static inline bool zero(const A &a) { return fabs(a.x[0]) <= rad(a) + PAD; }
static inline A other(A a) {
  a.x[5] = a.x[4];
  a.x[4] = 0;
  return a;
} // a quantity of p as a quantity of q
struct P {
  A x, y;
};
static inline P operator-(const P &p, const P &q) { return {p.x - q.x, p.y - q.y}; }
static inline P mid(const P &p, const P &q) { return {.5 * (p.x + q.x), .5 * (p.y + q.y)}; }
static inline A cross(const P &p, const P &q) { return p.x * q.y - p.y * q.x; }
static inline A dot(const P &p, const P &q) { return p.x * q.x + p.y * q.y; }
static inline A norm2(const P &p) { return sq(p.x) + sq(p.y); }
struct RangeErr {};
static void inside4(const P &p) {
  if (!(fabs(p.x.x[0]) + rad(p.x) < 4 && fabs(p.y.x[0]) + rad(p.y) < 4)) {
    throw RangeErr();
  }
}
static void sincos0(double t, double &s, double &c) { // |t| < 8, error < 2^-44: Taylor polynomial at t/32 (truncation < 2^-70), five doublings
  double y = t / 32, z = y * y;
  s = y;
  c = 1;
  double p = y, q = 1;
  for (int k = 1; k < 9; k++) {
    q *= -z / ((2 * k - 1) * (2 * k));
    c += q;
    p *= -z / ((2 * k) * (2 * k + 1));
    s += p;
  }
  for (int i = 0; i < 5; i++) {
    double u = 2 * s * c;
    c = c * c - s * s;
    s = u;
  }
}
static void sincosA(const A &t, A &S, A &C) { // t = value + linear part + remainder
  double s, c, h = rad(t);
  sincos0(t.x[0], s, c);
  S.x = c * t.x;
  S.x[0] = s;
  C.x = -s * t.x;
  C.x[0] = c;
  S.x[6] = C.x[6] = t.x[6] + h * h / 2 + 8 * EPS;
}

// ---------------- the base: points 0 = a, 1 = b, 2 = c, 3 = d ----------------
// labels 0..NL-1 name the base distances, label 0 is |ab|; equal label = equal distance, different label = different distance.
P B[4], OM;
A OFF;
int bl[4][4], NL;
A LV[6]; // OM = vector perpendicular to bis(c,d), OFF: bis(c,d) is {p : p.OM = OFF}; LV: squares
const int SX[6] = {0, 0, 0, 1, 1, 2}, SY[6] = {1, 2, 3, 2, 3, 3}; // the six pairs of base points

// ---------------- forbidden common radii ----------------
struct Ban {
  double lo, hi;
};                  // squares; a common radius in the open interval is impossible
vector<Ban> BAN[2]; // [0]: |pa| = |qa| or |pb| = |qb|;  [1]: |pa| = |qb|;  for p, q in F, not both in U
static bool banned(int kind, const A &v, bool bothW = false) { // bothW: the two points may both be in W
  if (kind == 1 && bothW && CROWD < 0) return false;
  if (kind == 1 && !bothW && CROWD >= 0) return true;
  double l = lo(v), h = hi(v);
  for (auto &b : BAN[kind])
    if (l > b.lo && h < b.hi) return true;
  return false;
}

// Rule COIN (chart 4, env ORDER, e.g. "60-96d,6-45d,45-60d": blocks (lo,hi] in units 1/96 that partition (1/16,1], d = descending, u = ascending).
// A coincidence is a triple p, q in F, X in {a,b} with |pq| = |pX|; |pq| is its value (> 1/16, <= 1).  Case (A') says that one exists.  (c,d) is chosen
// with its value r in the first block that has a value, and there the largest (d) or smallest (u) one.  So no coincidence has a value in an earlier block,
// nor in (r,hi] (d) or (lo,r) (u) of the block of r.
struct Blk { int lo, hi; bool desc; };
static vector<Blk> parse_order() {
  vector<Blk> v; const char *e = getenv("ORDER"); if (!e) return v;
  int l, h, n; char c;
  while (sscanf(e, "%d-%d%c%n", &l, &h, &c, &n) == 3) { v.push_back({l, h, c == 'd'}); e += n; if (*e == ',') e++; }
  int cov = 0; for (auto &b : v) for (auto &a : v) if (&a != &b && max(a.lo, b.lo) < min(a.hi, b.hi)) { puts("ERROR: ORDER overlaps"); exit(1); }
  for (auto &b : v) { cov += b.hi - b.lo; if (b.lo < 6 || b.hi > 96 || b.lo >= b.hi || b.lo % 3 || b.hi % 3) { puts("ERROR: ORDER"); exit(1); } }
  if (cov != 90 || *e) { puts("ERROR: ORDER does not fill"); exit(1); }
  return v;
}
const vector<Blk> ORD = parse_order();
vector<pair<double, double>> COIN; // open intervals of forbidden values
static void coin_set(double r0, double r1) { // r in [r0,r1]
  COIN.clear();
  for (size_t i = 0; i < ORD.size(); i++) {
    const Blk &b = ORD[i];
    double l = b.lo / 96., h = b.hi / 96.;
    if (r0 < l || r1 > h) { COIN.push_back({l, h}); continue; }
    if (b.desc && r1 < h) COIN.push_back({r1, h});
    if (!b.desc && r0 > l) COIN.push_back({l, r0});
    sort(COIN.begin(), COIN.end());
    vector<pair<double, double>> m;
    for (auto &z : COIN) if (!m.empty() && m.back().second == z.first) m.back().second = z.second; else m.push_back(z);
    COIN = m;
    return;
  }
  COIN.clear(); // the box is not in one block (tests only): no rule
}
static bool nocoin(const A &v) { // v = square of the value: certainly forbidden?
  if (COIN.empty()) return false;
  double l = lo(v), h = hi(v);
  if (RULE == 10) l += .1 * h, h *= .9; // planted: the bans reach 10 % too far
  for (auto &z : COIN) if (l > z.first * z.first * (1 + 1e-14) && h < z.second * z.second * (1 - 1e-14)) return true;
  return false;
}

// ---------------- normal rule ----------------
// Points 0..3 = base, 4 = p, 5 = q.  Vectors perpendicular to XY: W - (X+Y)/2 if |WX| = |WY|;  U - V if |UX| = |VX| and |UY| = |VY|.
// For one pair XY they must all be parallel.
int PX[15], PY[15];
__m128i SHX, SHY;
int NOT[6]; // pairs of points; NOT[X]: the pairs without X
struct Normals {
  const P *pt[6];
  bool used[15];
  signed char par[15][21][21];
  bool have[15][21];
  P nv[15][21];
  void clear() { memset(used, 0, sizeof used); }
  const P &vec(int e, int i) {
    P &r = nv[e][i];
    if (have[e][i]) return r;
    have[e][i] = true;
    r = i < 6 ? *pt[i] - mid(*pt[PX[e]], *pt[PY[e]]) : i == 6 + 5 /* c - d */ ? OM : *pt[PX[i - 6]] - *pt[PY[i - 6]];
    return r;
  }
  bool ok(const signed char d[6][16], int np) { // d: labels of all distances
    int E = np * (np - 1) / 2, eq[6];
    for (int X = 0; X < np; X++) {
      __m128i r = _mm_loadu_si128((const __m128i *)d[X]);
      eq[X] = _mm_movemask_epi8(_mm_cmpeq_epi8(_mm_shuffle_epi8(r, SHX), _mm_shuffle_epi8(r, SHY))) & ((1 << E) - 1) & NOT[X];
    }
    for (int e = 0; e < E; e++) {
      int L[21], n = 0;
      for (int W = 0; W < np; W++)
        if (eq[W] >> e & 1) L[n++] = W;
      for (int f = eq[PX[e]] & eq[PY[e]]; f; f &= f - 1) L[n++] = 6 + __builtin_ctz(f);
      if (n < 2) continue;
      if (!used[e]) {
        used[e] = true;
        memset(par[e], -1, sizeof par[e]);
        memset(have[e], 0, sizeof have[e]);
      }
      for (int i = 1; i < n; i++)
        for (int j = 0; j < i; j++) {
          signed char &s = par[e][L[j]][L[i]];
          if (s < 0) s = zero(cross(vec(e, L[j]), vec(e, L[i])));
          if (!s) return false;
        }
    }
    return true;
  }
};
static void init() {
  int k = 0;
  for (int j = 1; j < 6; j++)
    for (int i = 0; i < j; i++) PX[k] = i, PY[k++] = j;
  signed char u[16] = {}, v[16] = {};
  for (int e = 0; e < 15; e++) u[e] = PX[e], v[e] = PY[e];
  SHX = _mm_loadu_si128((__m128i *)u);
  SHY = _mm_loadu_si128((__m128i *)v);
  for (int X = 0; X < 6; X++) {
    NOT[X] = 0;
    for (int e = 0; e < 15; e++)
      if (PX[e] != X && PY[e] != X) NOT[X] |= 1 << e;
  }
}

// ---------------- small triples (Lemma 46(c)): SMALL=1: a scalene triple with largest side t and vertex u has |xu| <= 5t for all x in S; SMALL=2 (not used): for all x but one ----------------
int SMALL = getenv("SMALL") ? atoi(getenv("SMALL")) : 1; double SM25 = getenv("SM25") ? atof(getenv("SM25")) : 25.0001 /* env: tests only */; double FAR2[4]; // lower bound of max(|Xa|^2,|Xb|^2) for base point X; env SMALL=0 switches the rule off
static bool small3(double t2, double far2) { return SMALL && SM25 * t2 < far2; }
// ---------------- cells ----------------
struct Curve {
  int X, Y, Z, l;
}; // X >= 0: circle about X through the end of X + (Z-Y), radius label l;  X < 0: bis(Y,Z)
Curve CU[12];
struct Type {
  signed char l[4];
  bool Y;
  unsigned char own;
}; // labels of |pa|,|pb|,|pc|,|pd| (>= NL: no base distance); p in Y; sets {X,Y,p,.} already served
struct Cell {
  int k;
  double t, h;
  P p;
  A d[4];
  bool F, U, W;
  vector<Type> ty;
}; // piece [t-h,t+h] of curve k; F: certainly > 1/16 from a, b; U: may meet U
static inline bool longer(const A &x, const A &y) { return !same(x, y) && x.x[0] > y.x[0]; } // x > y certainly
static bool on(const Curve &c, const signed char *l) { return c.X < 0 ? l[c.Y] == l[c.Z] : l[c.X] == c.l; }
const double APEX = 0.8660254037844386; // error < 2^-53, covered by EPS in the Taylor models
static A apex2(const P &p, int s) { return norm2(p - P{con(.5), con(s * APEX)}); }
static bool mayW(const P &p) { return WNUM && (lo(apex2(p, 1)) <= OMG2 || lo(apex2(p, -1)) <= OMG2); }
static bool build(Cell &z) { // false: no point of S lies on the cell
  const Curve &c = CU[z.k];
  A t = con(z.t);
  t.x[4] = z.h;
  P w = B[c.Z] - B[c.Y];
  if (c.X < 0) {
    P m = mid(B[c.Y], B[c.Z]);
    z.p = {m.x - t * w.y, m.y + t * w.x};
  } else {
    A S, C;
    sincosA(t, S, C);
    z.p = {B[c.X].x + (C * w.x - S * w.y), B[c.X].y + (S * w.x + C * w.y)};
  }
  inside4(z.p);
  for (int X = 0; X < 4; X++) {
    z.d[X] = norm2(z.p - B[X]);
    if (lo(z.d[X]) > 1) return false;
  }
  if (c.X < 0)
    z.d[c.Z] = z.d[c.Y];
  else
    z.d[c.X] = LV[c.l];
  z.F = lo(z.d[0]) > 1 / 256. && lo(z.d[1]) > 1 / 256.;
  if (CROWD >= 0 && lo(z.d[CROWD]) > 1 / 256. && hi(z.d[CROWD]) < 49 / 64.) return false;
  z.W = mayW(z.p);
  z.U = lo(norm2(z.p - P{con(.5), con(0)})) <= .0016;
  bool e[4][4], el[4][6];
  for (int X = 0; X < 4; X++) {
    for (int Y = 0; Y < 4; Y++) e[X][Y] = X == Y || same(z.d[X], z.d[Y]);
    for (int l = 0; l < NL; l++) el[X][l] = same(z.d[X], LV[l]);
  }
  e[2][3] = e[3][2] = zero(dot(z.p, OM) - OFF);
  // radii of c, d that a point of F (not in U together with c, d) cannot have
  static bool UU[4], WW[4];
  for (int j = 2; j < 4; j++) UU[j] = lo(norm2(B[j] - P{con(.5), con(0)})) <= .0016, WW[j] = mayW(B[j]);
  unsigned no[2] = {0, 0};
  if (z.F)
    for (int X = 0; X < 2; X++)
      for (int j = 2; j < 4; j++)
        if (!(z.U && UU[j]))
          for (int k = 0; k < 2; k++)
            if (banned(X != k, LV[bl[k][j]], z.W && WW[j])) no[X] |= 1u << bl[k][j];
  static Normals g;
  for (int i = 0; i < 4; i++) g.pt[i] = &B[i];
  g.pt[4] = &z.p;
  g.clear();
  signed char d[6][16];
  memset(d, -1, sizeof d);
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) d[i][j] = bl[i][j];
  z.ty.clear();
  Type y;
  signed char *l = y.l;
  function<void(int, int)> go = [&](int X, int nx) {
    if (X < 4) {
      for (int v = 0; v <= nx; v++) {
        if (v < NL && !el[X][v]) continue;
        bool ok = true;
        for (int Y = 0; Y < X; Y++) ok &= l[Y] != v || e[X][Y];
        if (ok) l[X] = v, go(X + 1, max(nx, v + 1));
      }
      return;
    }
    for (int k = 0; k < z.k; k++)
      if (on(CU[k], l)) return; // p belongs to the first of the twelve curves on which it lies
    if (!on(c, l)) return;
    y.Y = l[0] != l[1] && l[0] && l[1];
    if (y.Y && ((no[0] >> l[0] & 1) || (no[1] >> l[1] & 1))) return;
    if (PAIRF && y.Y && z.F)
      for (int j = 2; j < 4; j++) {
        int r = bl[0][j], t = bl[1][j], v = l[j];
        bool sh = !(l[0] != r && l[0] != t && l[1] != r && l[1] != t);
        if (v == l[0] || v == l[1] || v == r || v == t) return;
        if (!(PAIRF & 4)) {
          if (!sh || v == 0) return;
          if (PAIRF & 2 && longer(z.d[j], LV[bl[2][3]])) return;
        } else { // (B'): share or D-edge; longer than |cd|: D-edge without sharing
          if (!sh && v != 0) return;
          if (PAIRF & 2 && longer(z.d[j], LV[bl[2][3]]) && (sh || v != 0)) return;
        }
      }
    if (!ORD.empty() && y.Y && z.F)
      for (int j = 2; j < 4; j++) {
        if ((l[j] == l[0] || l[j] == l[1]) && nocoin(z.d[j])) return;
        for (int X = 0; X < 2; X++)
          if (l[j] == bl[X][j] && (nocoin(z.d[j]) || nocoin(LV[bl[X][j]]))) return;
      }
    y.own = 0;
    for (int s = 0; s < 6; s++) {
      int u = l[SX[s]], v = l[SY[s]], o = bl[SX[s]][SY[s]];
      if (u == v || u == o || v == o) y.own |= 1 << s;
    }
    for (int s = 0; s < 6; s++) { // small triples {X,Y,p} are isosceles
      int X = SX[s], Y = SY[s], o = bl[X][Y];
      if (l[X] == l[Y] || l[X] == o || l[Y] == o) continue;
      if (small3(max(max(hi(z.d[X]), hi(z.d[Y])), hi(LV[o])), max(FAR2[X], FAR2[Y]))) return;
    }
    for (int o = 0; o < 4; o++) { // every three base points and p repeat a distance
      int q[3], n = 0;
      for (int i = 0; i < 4; i++)
        if (i != o) q[n++] = i;
      int v[6] = {bl[q[0]][q[1]], bl[q[0]][q[2]], bl[q[1]][q[2]], l[q[0]], l[q[1]], l[q[2]]};
      bool r = false;
      for (int i = 0; i < 6; i++)
        for (int j = 0; j < i; j++) r |= v[i] == v[j];
      if (!r) return;
    }
    for (int X2 = 0; X2 < 4; X2++) d[X2][4] = d[4][X2] = l[X2];
    if (g.ok(d, 5)) z.ty.push_back(y);
  };
  go(0, NL);
  return !z.ty.empty();
}

// ---------------- two further points p, q: every set {X,Y,p,q}, X, Y in the base, repeats a distance ----------------
struct Pair {
  bool ff, notF, noc, dead, x[2][4][4], ep[4], eq[4], el[6];
  int maybe;
  int sm; // base points X for which {X,p,q} is small
  P q;
  Normals g; // x[1]: with the forbidden common radii (for p, q in Y)
};
static void prepare(const Cell &u, const Cell &w, Pair &c) {
  c.ff = PAIRF && u.F && w.F;
  c.q = {other(w.p.x), other(w.p.y)};
  A e = norm2(u.p - c.q), qd[4];
  c.dead = lo(e) > 1;
  c.noc = u.F && w.F && nocoin(e);
  if (c.ff && PAIRF & 2 && longer(e, LV[bl[2][3]])) { c.notF = true; if (!(PAIRF & 4)) c.ff = false; } else c.notF = false;
  if (c.dead) return;
  for (int X = 0; X < 4; X++) qd[X] = other(w.d[X]);
  for (int X = 0; X < 4; X++) {
    for (int Y = 0; Y < 4; Y++) c.x[0][X][Y] = c.x[1][X][Y] = same(u.d[X], qd[Y]);
    c.ep[X] = same(e, u.d[X]);
    c.eq[X] = same(e, qd[X]);
  }
  for (int l = 0; l < NL; l++) c.el[l] = same(e, LV[l]);
  c.sm = 0;
  for (int X = 0; X < 4; X++) if (small3(max(hi(e), max(hi(u.d[X]), hi(qd[X]))), FAR2[X])) c.sm |= 1 << X;
  if (RULE == 1)
    for (int X = 0; X < 4; X++) c.ep[X] = c.eq[X] = false;
  if (RULE == 2)
    for (int k = 0; k < 2; k++) c.x[k][2][3] = c.x[k][3][2] = false;
  if (RULE == 3) c.el[0] = false;
  if (u.F && w.F && !(u.U && w.U))
    for (int X = 0; X < 2; X++)
      for (int Y = 0; Y < 2; Y++)
        if (c.x[1][X][Y] && (banned(X != Y, u.d[X], u.W && w.W) || banned(X != Y, qd[Y], u.W && w.W))) c.x[1][X][Y] = false;
  c.maybe = 0;
  for (int s = 0; s < 6; s++) {
    int X = SX[s], Y = SY[s];
    if (c.ep[X] || c.ep[Y] || c.eq[X] || c.eq[Y] || c.el[bl[X][Y]] || c.x[0][X][X] || c.x[0][X][Y] || c.x[0][Y][X] || c.x[0][Y][Y]) c.maybe |= 1 << s;
  }
  if (c.maybe) {
    for (int i = 0; i < 4; i++) c.g.pt[i] = &B[i];
    c.g.pt[4] = &u.p;
    c.g.pt[5] = &c.q;
    c.g.clear();
  }
}
// Is there a partition of the 15 distances of {a,b,c,d,p,q} that extends the types of p and q, repeats a distance in all six sets and obeys the normal rule?
struct Joint {
  Pair &c;
  const Type &p, &q;
  const bool (*x)[4];
  signed char d[6][16];
  int nq, nm[4]; // nm: names of the new labels of q
  bool iso(const int *l, int v) {
    for (int X = 0; X < 4; X++)
      if (c.sm >> X & 1 && p.l[X] != l[X] && p.l[X] != v && l[X] != v) return false;
    return true;
  }
  bool finish() {
    int l[4], miss = 63 & ~(p.own | q.own);
    for (int X = 0; X < 4; X++) l[X] = q.l[X] < NL ? q.l[X] : nm[q.l[X] - NL], d[X][5] = d[5][X] = l[X];
    for (int s = 0; s < 6; s++)
      if (miss >> s & 1) {
        int X = SX[s], Y = SY[s];
        if (p.l[X] == l[X] || p.l[X] == l[Y] || p.l[Y] == l[X] || p.l[Y] == l[Y]) miss ^= 1 << s;
      }
    bool f = c.ff && p.Y && q.Y;
    bool sh = p.l[0] == l[0] || p.l[0] == l[1] || p.l[1] == l[0] || p.l[1] == l[1];
    if (f && !(PAIRF & 4) && !sh) return false;
    bool needD = f && (PAIRF & 4) && (!sh || (c.notF && sh));
    if (f && (PAIRF & 4) && c.notF && sh) return false; // longer than |cd|: no shared radius
    if (!miss && !needD) {
      d[4][5] = d[5][4] = 99;
      if (iso(l, 99) && c.g.ok(d, 6)) return true;
    } // |pq| different from all the others
    u64 seen = 0;
    for (int i = 0; i < 8 + NL; i++) { // |pq| = one of the others
      int v = i < 4 ? p.l[i] : i < 8 ? l[i - 4] : i - 8;
      if (seen >> v & 1) continue;
      if (c.noc && p.Y && q.Y && (v == p.l[0] || v == p.l[1] || v == l[0] || v == l[1])) continue;
      if (f && (v == p.l[0] || v == p.l[1] || v == l[0] || v == l[1])) continue;
      if (f && !(PAIRF & 4) && v == 0) continue;
      if (needD && v != 0) continue;
      seen |= 1ull << v;
      bool ok = v >= NL || c.el[v];
      for (int X = 0; X < 4; X++) {
        if (p.l[X] == v) ok &= c.ep[X];
        if (l[X] == v) ok &= c.eq[X];
      }
      for (int s = 0; s < 6 && ok; s++)
        if (miss >> s & 1) {
          int X = SX[s], Y = SY[s];
          ok = bl[X][Y] == v || p.l[X] == v || p.l[Y] == v || l[X] == v || l[Y] == v;
        }
      if (ok) {
        d[4][5] = d[5][4] = v;
        if (iso(l, v) && c.g.ok(d, 6)) return true;
      }
    }
    return false;
  }
  bool go(int i, unsigned used) {
    if (i == nq) return finish();
    nm[i] = 20 + i;
    if (go(i + 1, used)) return true;
    for (int X = 0; X < 4; X++) { // new label of q = new label of p
      int v = p.l[X];
      if (v < NL || used >> v & 1) continue;
      bool ok = true;
      for (int Y = 0; Y < X; Y++) ok &= p.l[Y] != v;
      for (int Y = 0; Y < 4 && ok; Y++)
        if (p.l[Y] == v)
          for (int Z = 0; Z < 4; Z++)
            if (q.l[Z] == NL + i) ok &= x[Y][Z];
      if (ok) {
        nm[i] = v;
        if (go(i + 1, used | 1u << v)) return true;
      }
    }
    return false;
  }
};
static bool together(Pair &c, const Type &p, const Type &q) {
  if ((c.maybe | p.own | q.own) != 63) return false;
  const bool(*x)[4] = c.x[p.Y && q.Y];
  int nq = 0;
  bool yy = p.Y && q.Y;
  if (!(PAIRF & 4) && yy && c.notF) return false;
  if (!(PAIRF & 4) && yy && c.ff && !(x[0][0] || x[0][1] || x[1][0] || x[1][1])) return false;
  for (int Z = 0; Z < 4; Z++)
    if (q.l[Z] < NL) {
      for (int X = 0; X < 4; X++)
        if (p.l[X] == q.l[Z] && !x[X][Z]) return false;
    } else
      nq = max(nq, q.l[Z] - NL + 1);
  if (!c.maybe) {
    for (int i = 0; i < 4; i++) c.g.pt[i] = &B[i];
    c.g.pt[4] = nullptr;
    return !c.sm;
  } // no common equality is possible, nothing to check
  Joint j{c, p, q, x, {}, nq, {}};
  memset(j.d, -1, sizeof j.d);
  for (int i = 0; i < 4; i++) {
    for (int k = 0; k < 4; k++) j.d[i][k] = bl[i][k];
    j.d[i][4] = j.d[4][i] = p.l[i];
  }
  return j.go(0, 0);
}

// ---------------- caps: at most cap further points of S on a curve or in a disc ----------------
struct Cap {
  int kind, X, Y, cap;
  double u, v, eta;
}; // 0: bis(X,Y); 1: circle about X, radius label Y; 2: (a,1) and (b,1) together; 3: disc with centre (u,v), radius eta
vector<Cap> CG;
static bool member(const Cap &g, const signed char *l, int self) { // self: number of the base point, 9 for a further point
  return g.kind == 0   ? self != g.X && self != g.Y && l[g.X] == l[g.Y]
         : g.kind == 1 ? self != g.X && l[g.X] == g.Y
         : g.kind == 2 ? self > 1 && (!l[0] || !l[1])
                       : false;
}
static bool make_caps() { // false: the base violates a cap
  CG.clear();
  for (int s = 0; s < 6; s++) CG.push_back({0, SX[s], SY[s], 3, 0, 0, 0});
  CG.push_back({2, 0, 0, 2, 0, 0, 0});
  for (int X = 0; X < 4; X++)
    for (int l = X < 2; l < NL; l++) CG.push_back({1, X, l, X < 2 || lo(LV[l]) > .33333334 ? 3 : 4, 0, 0, 0});
  for (auto &g : CG) {
    for (int W = 0; W < 4; W++) {
      signed char l[4];
      for (int X = 0; X < 4; X++) l[X] = bl[W][X];
      g.cap -= member(g, l, W);
    }
    if (g.cap < 0) return false;
  }
  return true;
}
static bool in_disc(const P &p, const Cap &g) { return hi(norm2(p - P{con(g.u), con(g.v)})) < g.eta * g.eta; }

// ---------------- sets of pairwise joined vertices that respect the caps ----------------
const int MAXN = 4096, MW = MAXN / 64;
typedef array<u64, MW> Bits;
int n, W;
static Bits AD[MAXN];
static Bits OW[64], IN[64];
static u64 gm[MAXN];
int cp[64]; // AD: joined; OW: partition of the vertices by curves; IN: all on a curve
double TEND;
long nodes, NODES = 300000;
bool LIMIT; // limits: CPU time, nodes of one search
static double now() { return clock() / (double)CLOCKS_PER_SEC; }
static int bound(const Bits &s, int stop) { // sum over the curves of min(cap, number of colours of a greedy colouring)
  int tot = 0;
  u64 r[MW], q[MW];
  for (size_t g = 0; g < CG.size() && tot < stop; g++) {
    if (cp[g] <= 0) continue;
    if (RULE == 4 && CG[g].kind == 3) continue; // planted wrong rule
    bool any = false;
    for (int i = 0; i < W; i++) any |= (r[i] = s[i] & OW[g][i]) != 0;
    int c = 0;
    while (any && c < cp[g]) {
      c++;
      memcpy(q, r, 8 * W);
      any = false;
      for (int i = 0; i < W; i++) {
        while (q[i]) {
          int b = __builtin_ctzll(q[i]);
          r[i] &= ~(1ull << b);
          q[i] &= q[i] - 1;
          const Bits &a = AD[64 * i + b];
          for (int j = i; j < W; j++) q[j] &= ~a[j];
        }
        any |= r[i] != 0;
      }
    }
    tot += c;
  }
  return tot;
}
static void take(int v, const Bits &s, Bits &t) {
  for (int i = 0; i < W; i++) t[i] = s[i] & AD[v][i];
  for (u64 m = gm[v]; m; m &= m - 1) {
    int g = __builtin_ctzll(m);
    if (--cp[g] <= 0)
      for (int i = 0; i < W; i++) t[i] &= ~IN[g][i];
  }
}
static void give(int v) {
  for (u64 m = gm[v]; m; m &= m - 1) cp[__builtin_ctzll(m)]++;
}
static bool eliminate(Bits &s, int need, int rounds) { // removes vertices that are in no admissible set of size need; true: there is none
  Bits t;
  while (rounds--) {
    if (bound(s, need) < need) return true;
    bool ch = false;
    for (int v = 0; v < n; v++)
      if (s[v >> 6] >> (v & 63) & 1) {
        take(v, s, t);
        if (bound(t, need - 1) < need - 1) s[v >> 6] &= ~(1ull << (v & 63)), ch = true;
        give(v);
        if (!(v & 63) && now() > TEND) return false;
      }
    if (!ch) return false;
  }
  return bound(s, need) < need;
}
int SPOT = getenv("SPOT") ? atoi(getenv("SPOT")) : 0; bool SPON = false; vector<char> INS; // SPON: a, b, c, d are certainly in the spots; INS[v]: vertex v is
static bool in_spots(const P &p, int g) { // certainly in a disc?  g = 0, 1: pentagon and its reflection; 2: rhombus (a, b, the centres of the two equilateral
  static const double Q[2][6][2] = {{{0, 0}, {1, 0}, {.1909830056250526, .5877852522924731}, {.8090169943749475, .5877852522924731}, {.5, -.3632712640026804}, {.5, .1624598481164532}},
    {{0, 0}, {1, 0}, {.5, .2886751345948129}, {.5, -.2886751345948129}, {.5, 0}, {.5, 0}}}; // triangles on ab, the midpoint of ab)
  for (auto &q : Q[g == 2]) if (hi(norm2(p - P{con(q[0]), con(g == 1 ? -q[1] : q[1])})) < .015 * .015 * .9999) return true;
  return false;
}
vector<int> STK; bool DUMP = getenv("DUMP");
static void dump(bool full);
static bool search(Bits s, int need) { // false: no admissible set of size need
  if (need <= 0) { if (DUMP) dump(true); return true; }
  if (++nodes > NODES || now() > TEND) {
    LIMIT = true;
    return true;
  }
  if (eliminate(s, need, 2)) return false;
  int bg = -1, bc = INT_MAX;
  for (size_t g = 0; g < CG.size(); g++)
    if (cp[g] > 0) {
      int c = 0;
      for (int i = 0; i < W; i++) c += __builtin_popcountll(s[i] & OW[g][i]);
      if (c && c < bc) bc = c, bg = g;
    }
  if (bg < 0) return false;
  Bits t;
  for (int v = 0; v < n; v++)
    if ((s[v >> 6] & OW[bg][v >> 6]) >> (v & 63) & 1) {
      take(v, s, t);
      STK.push_back(v);
      bool r = search(t, need - 1);
      STK.pop_back();
      give(v);
      if (r) return true;
      s[v >> 6] &= ~(1ull << (v & 63));
    }
  return search(s, need);
}

static bool searchS(Bits s, int need) { // as search; with SPON only sets with a vertex outside the spots count
  if (!SPON) return search(s, need);
  Bits t;
  for (int v = 0; v < n; v++)
    if (!INS[v] && s[v >> 6] >> (v & 63) & 1) {
      take(v, s, t);
      STK.push_back(v);
      bool r = search(t, need - 1);
      STK.pop_back();
      give(v);
      if (r) return true;
      s[v >> 6] &= ~(1ull << (v & 63));
    }
  return RULE == 12; // planted
}

#ifdef TEST
struct Pt {
  double x, y;
};
vector<Pt> TB, TP;
static void follow(vector<Cell> &C);
#endif
// Every disc of radius < 1/18 contains at most 5 points of S.  First the fixed discs are taken, then up to 12 discs about cells with many vertices.
// Every vertex is owned by one curve or disc; any partition of the vertices gives a valid bound, so the choice affects only the strength.
double ETA = getenv("ETA") ? atof(getenv("ETA")) : .0555; // env: tests only
const double FIXED[13][2] = {{.5, 0},    {.5, .2887}, {.5, -.2887}, {.5, .19},   {.5, -.19}, {.5, .1}, {.5, -.1},
                             {.5, .134}, {.5, -.134}, {.5, .866},   {.5, -.866}, {0, 0},     {1, 0}};
const int NFIXED = 13;
bool OWN = true, DEAD = false;
double BIG = 0; // env BIG: largest disc radius, 0 = always ETA
// ---------------- clusters (Lemma 46(a), (b)), env CLUS = 0 switches the rules off ----------------
// FOUR: if the disc B(M,eta) has >= 4 points of S, z, w in S are outside B(M,3eta) and |zw| > 2eta, then | |zM|-|wM| | <= 2eta or | |zM|-|zw| | <= eta
//       or | |wM|-|zw| | <= eta.   FIVE (Lemma 46(b)): if it has 5 points, then | |zM|-|wM| | <= 2eta for all z, w in S outside B(M,3eta).
int CLUS = 3 /* bit 1: FOUR, bit 2: FIVE */, MAXLEAF = 400, NBR = 3;
struct Iv { double l, h; };
static Iv root(const A &a) { return {sqrt(max(0., lo(a))) - 1e-12, sqrt(max(0., hi(a))) + 1e-12}; }
static double gap(Iv a, Iv b) { return max(a.l - b.h, b.l - a.h); } // certain lower bound of |x - y|
static bool viol4(Iv zM, Iv wM, Iv zw, double e) {
  double k = RULE == 5 ? .5 : 1; // planted wrong rule: half the tolerance
  e *= 1 + 1e-9;
  return zM.l > 3 * e && wM.l > 3 * e && zw.l > 2 * e && gap(zM, wM) > 2 * e * k && gap(zM, zw) > e * k && gap(wM, zw) > e * k;
}
static bool viol5(Iv zM, Iv wM, double e) {
  double k = RULE == 6 ? .5 : 1;
  e *= 1 + 1e-9;
  return zM.l > 3 * e && wM.l > 3 * e && gap(zM, wM) > 2 * e * k;
}
int TM[64], BC[64]; Bits R4[64], R5[64]; // TM: largest number of points of S in disc k; BC: base points in it; R4, R5: vertices that are impossible if it has >= 4, 5 points
static int disc_max(const Cap &g, Iv bM[4]) {
  int t = DCAP;
  P M{con(g.u), con(g.v)};
  for (int X = 0; X < 4; X++) bM[X] = root(norm2(B[X] - M));
  if (!DCAP) {
    int h = 0; for (int X = 0; X < 4; X++) h += bM[X].l > 3 * g.eta * (1 + 1e-9);
    t = h >= 4 ? 7 : h >= 2 ? 8 : h == 1 ? 9 : 99;
    if (RULE == 11) t = 2; // planted
  }
  if (CLUS)
    for (int s = 0; s < 6; s++) {
      int X = SX[s], Y = SY[s];
      if (CLUS & 2 && viol5(bM[X], bM[Y], g.eta)) t = min(t, 4);
      if (CLUS & 1 && viol4(bM[X], bM[Y], root(LV[bl[X][Y]]), g.eta)) t = min(t, RULE == 7 ? 1 : 3); // RULE 7, planted: FOUR claimed for 2 points
    }
  return t;
}
static void add_discs(const vector<Cell> &C, const vector<int> &st, const Bits &all, int need) {
  int cur = bound(all, 99);
  static vector<Bits> save;
  for (int round = 0; round < NFIXED + 12 && cur >= need && CG.size() < 60; round++) {
    int best = 0;
    Cap g{3, 0, 0, DCAP, 0, 0, ETA};
    vector<char> done(C.size());
    bool fixed = round < NFIXED;
    if (fixed) {
      g.u = FIXED[round][0];
      g.v = FIXED[round][1];
    } else {
      for (auto &z : CG)
        if (z.kind == 3)
          for (size_t i = 0; i < C.size(); i++)
            if (hypot(C[i].p.x.x[0] - z.u, C[i].p.y.x[0] - z.v) < z.eta) done[i] = 1;
      for (size_t i = 0; i < C.size(); i++)
        if (st[i + 1] > st[i] && !done[i]) {
          double u = C[i].p.x.x[0], v = C[i].p.y.x[0], e = ETA;
          int w = 0;
          for (size_t j = 0; j < C.size(); j++)
            if (!done[j]) {
              double x = C[j].p.x.x[0] - u, y = C[j].p.y.x[0] - v;
              if (x * x + y * y < e * e * .8) w += st[j + 1] - st[j];
            }
          if (w > best) best = w, g.u = u, g.v = v;
        }
    }
    if (!fixed && best <= 5) return;
    if (BIG) g.eta = min(BIG, max(hypot(g.u, g.v), hypot(g.u - 1, g.v)) / 9 * .9999); // Lemma 35: radius < max(|Ma|,|Mb|)/9
    int k = CG.size();
    Iv bM[4];
    TM[k] = disc_max(g, bM);
    BC[k] = 0;
    for (int X = 0; X < 4; X++) BC[k] += in_disc(B[X], g);
    g.cap = max(0, TM[k] - BC[k]);
    if (TM[k] < BC[k]) { DEAD = true; return; }
    R4[k].fill(0), R5[k].fill(0);
    if (CLUS && TM[k] > 3)
      for (size_t i = 0; i < C.size(); i++)
        if (st[i + 1] > st[i]) {
          Iv pM = root(norm2(C[i].p - P{con(g.u), con(g.v)}));
          bool v4 = false, v5 = false;
          for (int X = 0; X < 4; X++) v4 |= CLUS & 1 && viol4(bM[X], pM, root(C[i].d[X]), g.eta), v5 |= CLUS & 2 && viol5(bM[X], pM, g.eta);
          for (int v = st[i]; v < st[i + 1]; v++) {
            if (v4) R4[k][v >> 6] |= 1ull << (v & 63);
            if (v4 || v5) R5[k][v >> 6] |= 1ull << (v & 63);
          }
        }
    save.assign(OW, OW + k);
    CG.push_back(g);
    cp[k] = g.cap;
    IN[k].fill(0);
    for (size_t i = 0; i < C.size(); i++)
      if (st[i + 1] > st[i] && in_disc(C[i].p, g))
        for (int v = st[i]; v < st[i + 1]; v++) IN[k][v >> 6] |= 1ull << (v & 63);
    OW[k] = IN[k];
    for (int h = 0; h < k; h++)
      for (int i = 0; i < W; i++) OW[h][i] &= ~IN[k][i];
    int b = bound(all, 99);
    if (fixed && OWN ? false : b >= cur) {
      for (int h = 0; h < k; h++) OW[h] = save[h];
      OW[k].fill(0);
    } // the disc owns nothing; its cap is still used in take()
    cur = min(cur, b);
    for (int v = 0; v < n; v++)
      if (IN[k][v >> 6] >> (v & 63) & 1) gm[v] |= 1ull << k;
  }
}

// All combinations of "disc k has 5, 4, <= 3 points" for the discs in D; out = union of the vertices that survive in some combination.
int PRE = getenv("PRE") ? atoi(getenv("PRE")) : 1, BL = getenv("BL") ? atoi(getenv("BL")) : 3; double FR = getenv("FR") ? atof(getenv("FR")) : 0;
static long LEAF; static bool FND;
static void leaves(const vector<int> &D, size_t i, Bits s, int need, bool srch, Bits &out) {
  if (FND || bound(s, need) < need) return;
  if (LEAF > MAXLEAF) i = D.size(); // too many: no more case distinctions
  if (i == D.size()) {
    LEAF++;
    if (eliminate(s, need, 1000)) return;
    if (srch && now() < TEND) { if (searchS(s, need)) FND = true; }
    else if (srch) FND = true;
    for (int j = 0; j < W; j++) out[j] |= s[j];
    return;
  }
  int k = D[i], old = cp[k];
  for (int t = TM[k]; t >= (RULE == 7 ? 1 : 3); t--) {
    if (t < BC[k]) break;
    Bits z = s; bool ch = false;
    cp[k] = t - BC[k];
    for (int j = 0; j < W; j++) {
      if (t >= (RULE == 7 ? 2 : 4)) z[j] &= ~(t >= 5 ? R5[k][j] : R4[k][j]);
      ch |= z[j] != s[j];
      if (cp[k] <= 0) z[j] &= ~IN[k][j];
    }
    leaves(D, i + 1, z, need, srch, out);
    if (!ch) break;
    if (!(CLUS & 2) && t > 4) t = 4; // without FIVE all t >= 4 remove the same vertices // nothing was excluded: the smaller numbers are included
  }
  cp[k] = old;
}
static vector<int> *DCI; static vector<const Type *> *DCT; static vector<Cell> *DC;
static void dump(bool) {
  printf("SET of %zu; base:", STK.size());
  for (int i = 0; i < 4; i++) printf(" (%.6f,%.6f)", B[i].x.x[0], B[i].y.x[0]);
  printf(" labels ab%d ac%d ad%d bc%d bd%d cd%d; NL %d n %d\n", bl[0][1], bl[0][2], bl[0][3], bl[1][2], bl[1][3], bl[2][3], NL, n);
  for (int v : STK) {
    Cell &z = (*DC)[(*DCI)[v]]; const Type *t = (*DCT)[v];
    printf("  (%.5f,%.5f) h %.1e curve %d lab %d %d %d %d  d %.5f %.5f %.5f %.5f own", z.p.x.x[0], z.p.y.x[0], z.h, z.k, t->l[0], t->l[1], t->l[2], t->l[3],
           sqrt(z.d[0].x[0]), sqrt(z.d[1].x[0]), sqrt(z.d[2].x[0]), sqrt(z.d[3].x[0]));
    for (size_t g = 0; g < CG.size(); g++) if (OW[g][v >> 6] >> (v & 63) & 1) printf(" %zu(k%d,%d,%d cap%d)", g, CG[g].kind, CG[g].X, CG[g].Y, CG[g].cap);
    puts("");
  }
  fflush(stdout);
}
int NBIG = getenv("NBIG") ? atoi(getenv("NBIG")) : 1000;
double W0 = .1; // first length of the cells
// true: need further points cannot be placed; the partition of the base distances is in NL, bl, LV
static bool impossible(int need, double wmin) {
  static Pair c;
  vector<Cell> C;
  double w = W0;
  Curve keep[12];
  long best = -1;
  if (!make_caps()) return true;
  for (int z = 2; z < 4; z++) { // cells on the twelve curves of abc or abd, both scalene
    int T[3] = {0, 1, z}, k = 0;
    for (int i = 0; i < 3; i++)
      for (int j = i + 1; j < 3; j++) CU[k++] = {-1, T[i], T[j], 0};
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++)
        for (int h = j + 1; h < 3; h++) CU[k++] = {T[i], T[j], T[h], bl[T[j]][T[h]]};
    vector<Cell> Z;
    long v = 0;
    for (k = 0; k < 12; k++) {
      const Curve &u = CU[k];
      A L = LV[u.X < 0 ? bl[u.Y][u.Z] : u.l];
      double l = lo(L);
      if (l < .001) return false;
      double r = u.X < 0 ? 1.0001 / sqrt(l) : 3.1416, m = ceil(2 * r * sqrt(hi(L)) / w); // bisector: |p - midpoint| <= 1; circle: angle in [-pi,pi]
      for (int i = 0; i < m; i++) {
        Cell y;
        y.k = k;
        y.h = r / m * (1 + 1e-12);
        y.t = -r + (2 * i + 1) * r / m;
        if (build(y)) v += y.ty.size(), Z.push_back(move(y));
      }
    }
    if (best < 0 || v < best) best = v, C.swap(Z), memcpy(keep, CU, sizeof CU);
  }
  memcpy(CU, keep, sizeof CU);
  size_t G0 = CG.size();
  int LEV = 0;
  while (true) {
#ifdef TEST
    follow(C);
#endif
    CG.resize(G0);
    int m = C.size();
    vector<int> st(m + 1), ci;
    vector<const Type *> ct; // vertices: (cell, type), as often as the caps allow, once if not joined to itself
    for (int i = 0; i < m; i++) {
      st[i] = ci.size();
      prepare(C[i], C[i], c);
      for (auto &t : C[i].ty) {
        int k = 9;
        for (auto &g : CG)
          if (member(g, t.l, 9)) k = min(k, g.cap);
        if (k > 1 && (c.dead || !together(c, t, t))) k = 1;
        while (k-- > 0) ci.push_back(i), ct.push_back(&t);
      }
    }
    st[m] = n = ci.size();
    W = n / 64 + 1;
    if (DUMP) printf("w %.2e cells %d n %d\n", w, m, n);
    if (n >= MAXN) { if (DUMP) puts("MAXN"); return false; }
    for (int i = 0; i < n; i++) memset(&AD[i], 0, 8 * W);
    for (int i = 0; i < m; i++) {
      if (now() > TEND) return false;
      if (st[i] < st[i + 1])
        for (int j = i; j < m; j++)
          if (st[j] < st[j + 1]) {
            prepare(C[i], C[j], c);
            if (c.dead) continue;
            for (int x = st[i]; x < st[i + 1]; x++)
              for (int y = i == j ? x + 1 : st[j]; y < st[j + 1]; y++)
                if (together(c, *ct[x], *ct[y])) AD[x][y >> 6] |= 1ull << (y & 63), AD[y][x >> 6] |= 1ull << (x & 63);
          }
    }
    Bits s;
    s.fill(0);
    for (int g = 0; g < 64; g++) OW[g].fill(0), IN[g].fill(0);
    for (int v = 0; v < n; v++) {
      const Curve &u = CU[C[ci[v]].k];
      u64 bit = 1ull << (v & 63);
      int own = -1;
      gm[v] = 0;
      s[v >> 6] |= bit;
      for (size_t g = 0; g < G0; g++)
        if (member(CG[g], ct[v]->l, 9)) {
          const Cap &z = CG[g];
          gm[v] |= 1ull << g;
          IN[g][v >> 6] |= bit;
          if (own < 0 && (z.kind == 2 || (u.X < 0 ? z.kind == 0 && z.X == u.Y && z.Y == u.Z : z.kind == 1 && z.X == u.X && z.Y == u.l))) own = g;
        }
      if (own < 0) {
        puts("ERROR: vertex without a curve");
        exit(1);
      }
      OW[own][v >> 6] |= bit;
    }
    for (size_t g = 0; g < G0; g++) cp[g] = CG[g].cap;
    DEAD = false;
    add_discs(C, st, s, need);
    if (DEAD) return true;
    if (DUMP) printf("  bound %d\n", bound(s, 99));
    vector<int> D;
    LEV++;
    bool skip = false;
    if (CLUS && PRE) { // first without case distinctions
      long n0 = 0, n1 = 0;
      for (int i = 0; i < W; i++) n0 += __builtin_popcountll(s[i]);
      if (eliminate(s, need, 1000)) return true;
      for (int i = 0; i < W; i++) n1 += __builtin_popcountll(s[i]);
      if (now() > TEND) return false;
      if (w > wmin && (LEV < BL || n1 < FR * n0)) skip = true;
    }
    if (CLUS && !skip) {
      vector<pair<int, int>> o;
      for (size_t g = G0; g < CG.size(); g++)
        if (TM[g] > 3) {
          int q = 0;
          for (int i = 0; i < W; i++) q += __builtin_popcountll(IN[g][i] & s[i]);
          if (q) o.push_back({-q, (int)g});
        }
      sort(o.begin(), o.end());
      for (auto &z : o) if ((int)D.size() < NBR) D.push_back(z.second);
    }
    Bits out; out.fill(0);
    LEAF = 0, FND = false;
    if (skip) out = s; else leaves(D, 0, s, need, false, out);
    if (DUMP) printf("  leaves %ld of %zu discs\n", LEAF, D.size());
    bool some = false;
    for (int i = 0; i < W; i++) some |= out[i] != 0;
    if (!some && now() <= TEND) return true;
    s = out;
    if (now() > TEND) return false;
    if (w <= wmin || n > NBIG) { // with many vertices the search is tried at once; if it finds a set, the cells are halved further
      nodes = 0;
      LIMIT = false;
      DCI = &ci; DCT = &ct; DC = &C;
      SPON = false;
      if (SPOT)
        for (int sg = 0; sg < 3 && !SPON; sg++) {
          SPON = true;
          for (int X = 0; X < 4; X++) SPON = SPON && in_spots(B[X], sg);
          if (SPON) { INS.assign(n, 0); for (int v = 0; v < n; v++) INS[v] = in_spots(C[ci[v]].p, sg); }
        }
      if (DUMP) { // where are the vertices?
        map<pair<int, int>, int> q; for (int v = 0; v < n; v++) if (s[v >> 6] >> (v & 63) & 1) q[{(int)lround(C[ci[v]].p.x.x[0] * 100), (int)lround(C[ci[v]].p.y.x[0] * 100)}]++;
        for (auto &z : q) printf("  at %.2f %.2f: %d\n", z.first.first / 100., z.first.second / 100., z.second);
      }
      LEAF = 0, FND = false; out.fill(0);
      leaves(D, 0, s, need, true, out);
      bool fnd = FND;
      if (DUMP) printf("search: %s nodes %ld n %d cells %d bound %d\n", LIMIT ? "LIMIT" : fnd ? "FOUND" : "none", nodes, n, m, bound(s, 99)), fflush(stdout);
      if (!fnd) return true;
      if (w <= wmin || now() > TEND) return false;
    }
    vector<Cell> Z; // halve the cells that still carry a vertex
    for (int i = 0; i < m; i++) {
      bool k = false;
      for (int v = st[i]; v < st[i + 1]; v++) k |= s[v >> 6] >> (v & 63) & 1;
      if (k)
        for (int q = -1; q < 2; q += 2) {
          Cell z;
          z.k = C[i].k;
          z.h = C[i].h / 2 * (1 + 1e-12);
          z.t = C[i].t + q * C[i].h / 2;
          if (build(z)) Z.push_back(move(z));
        }
    }
    C.swap(Z);
    w /= 2;
  }
}

// ---------------- charts: positions of (c,d); all parameters are integers times 2^-20 ----------------
// chart 1:  r, mu, del:  c = r(cos,sin)(mu+del), d = r(cos,sin)(mu-del);  bis(c,d) is the line at the angle mu through a.
//     r in [1/16,1], mu in [0,51/32] (reflection in ab), del in [0,51/32] (exchange of c and d);  51/32 > pi/2.
// chart 2:  r, al, be:  c = r(cos al, sin al), d = (1 - r cos be, r sin be);  al >= |be| (reflections, exchange of c and d).
// chart 3 (|cd| <= 1/32):  y, ph, del:  c = (1/2+u,y), d = c + del(cos ph, sin ph), u = del(del - cos ph + 2y sin ph)/(2 - 2 del cos ph) from |ca| = |db|;
//     y in [-1/32,.875], ph in [0,101/32], del in [0,1/32];  101/32 > pi.
const double ONE = 1048576, TOP = 15 / 16.;
const int U20 = 1 << 20;
struct Box {
  long a[6];
};
const long KD = getenv("KDIV") ? atol(getenv("KDIV")) : 96; int CHART = 1; int NOBAN = getenv("NOBAN") ? atoi(getenv("NOBAN")) : 0;
bool ABOVE = false; // ABOVE: chart 1, r >= 15/16
A VAL[6];           // squares of |ab|, |ac|, |ad|, |bc|, |bd|, |cd|
double RHI2;
char WHY;                                      // upper bound of the square of the common radius in the box; letter for the output line
static bool set_base(const Box &b, bool mu0) { // false: outside the region
  A v[3];
  for (int i = 0; i < 3; i++) {
    double p = b.a[2 * i] / ONE, q = b.a[2 * i + 1] / ONE;
    v[i] = con((p + q) / 2);
    v[i].x[1 + i] = (q - p) / 2;
  }
  if (mu0) v[1] = con(0);
  B[0] = {con(0), con(0)};
  B[1] = {con(1), con(0)};
  A S, C, S2, C2;
  VAL[0] = con(1);
  if (CHART == 1) {
    sincosA(v[1] + v[2], S, C);
    sincosA(v[1] - v[2], S2, C2);
    B[2] = {v[0] * C, v[0] * S};
    B[3] = {v[0] * C2, v[0] * S2};
    VAL[1] = VAL[2] = sq(v[0]);
    A s, c;
    sincosA(v[2], s, c);
    VAL[5] = 4 * sq(v[0] * s);
    sincosA(v[1], S, C);
    OM = {con(0) - S, C};
    OFF = con(0);
    OFF.x[6] = 0;
  } else if (CHART == 2) {
    sincosA(v[1], S, C);
    sincosA(v[2], S2, C2);
    B[2] = {v[0] * C, v[0] * S};
    B[3] = {con(1) - v[0] * C2, v[0] * S2};
    VAL[1] = sq(v[0]);
    VAL[2] = norm2(B[3]);
    VAL[5] = norm2(B[2] - B[3]);
    OM = B[2] - B[3];
    OFF = .5 * (VAL[1] - VAL[2]);
  } else if (CHART == 4 || CHART == 5) {
    A rr = CHART == 4 ? v[0] : con(1);
    sincosA(v[1], S, C);
    sincosA(v[2], S2, C2);
    B[2] = {v[0] * C, v[0] * S};
    B[3] = {v[0] * C + rr * C2, v[0] * S + rr * S2};
    VAL[1] = sq(v[0]), VAL[5] = sq(rr);
    A s, c;
    sincosA(.5 * (v[1] - v[2]), s, c);
    VAL[2] = CHART == 4 ? 4 * sq(v[0] * c) : norm2(B[3]);
    OM = {C2, S2};
    OFF = dot(mid(B[2], B[3]), OM);
  } else {
    sincosA(v[1], S, C);
    A D = con(1) - v[2] * C, z = v[2] - C + 2 * (v[0] * S);
    double dv = 1 / D.x[0], dr = rad(D), m = D.x[0] - dr; // 1/D = dv - dv^2 (D - D0) + rest
    A I = con(dv);
    I.x -= dv * dv * (D.x - V8{D.x[0], 0, 0, 0, 0, 0, 0, 0});
    I.x[6] = dv * dv * D.x[6] + dr * dr * dv * dv / m + 8 * EPS;
    A u = .5 * (v[2] * (z * I));
    B[2] = {con(.5) + u, v[0]};
    B[3] = {B[2].x + v[2] * C, B[2].y + v[2] * S};
    VAL[1] = norm2(B[2]);
    VAL[2] = norm2(B[3]);
    VAL[5] = sq(v[2]);
    OM = {C, S};
    OFF = dot(mid(B[2], B[3]), OM);
  }
  inside4(B[2]);
  inside4(B[3]);
  VAL[3] = norm2(B[2] - B[1]);
  VAL[4] = CHART == 1 || CHART >= 4 ? norm2(B[3] - B[1]) : VAL[1];
  for (int i = 1; i < 6; i++)
    if (lo(VAL[i]) > 1) {
      WHY = 'D';
      return false;
    } // a distance > 1
  for (int i = 1; i < 5; i++)
    if (hi(VAL[i]) < 1 / 256.) {
      WHY = 'N';
      return false;
    } // c or d within 1/16 of a or b
  P u{con(.5), con(0)};
  if (hi(norm2(B[2] - u)) < .0016 && hi(norm2(B[3] - u)) < .0016) {
    WHY = 'U';
    return false;
  } // both in U
  if (WNUM && CHART > 1) {
    bool in = hi(apex2(B[2], 1)) < OMG2 && hi(apex2(B[3], 1)) < OMG2;
    if (CROWD < 0 && in) {
      WHY = 'W';
      return false;
    } // both in W
    if (CROWD >= 0 && (lo(apex2(B[2], 1)) > OMG2 || lo(apex2(B[3], 1)) > OMG2)) {
      WHY = 'V';
      return false;
    } // not both in W
  }
  if (PAIRF && hi(VAL[5]) < MINCD * MINCD) {
    WHY = 'M';
    return false;
  } // |cd| < MINCD: by hand
  if (CHART == 2 && hi(VAL[5]) < 1 / 1024.) {
    WHY = 'S';
    return false;
  } // |cd| < 1/32: chart 3
  RHI2 = CHART == 3 ? hi(VAL[1]) : b.a[1] / ONE * (b.a[1] / ONE) * (1 + 1e-15);
  return true;
}
// Forbidden common radii.  Chart 1: if some pair in question has a common radius <= 15/16, (c,d) is one with the largest such radius r, and no common
// radius is in (r,15/16) (top = 0.9375 in the output); otherwise all are > 15/16, (c,d) is a pair with the largest one, and no common radius is < 15/16
// or > r (top = -0.9375).  Charts 2, 3: no common radius |pa| = |qa| or |pb| = |qb| at all, and none |pa| = |qb| above the largest one, which is |ca|.
static void set_bans() {
  BAN[0].clear();
  BAN[1].clear();
  if (CHART >= 4 || NOBAN) {
    if (!NOBAN) BAN[0].push_back({-9, 9}), BAN[1].push_back({-9, 9});
  } else if (CHART > 1) {
    BAN[0].push_back({-9, 9});
    BAN[1].push_back({RHI2, 9});
  } else if (ABOVE) {
    BAN[0].push_back({RHI2, 9});
    BAN[0].push_back({-9, TOP * TOP});
  } else
    BAN[0].push_back({RHI2, TOP * TOP});
}
static bool closed0(const Box &b, int need, double seconds) {
  WHY = 'C';
  CHART4 = CHART == 4;
  if (!set_base(b, false)) return true;
  COIN.clear();
  if (CHART4) coin_set(b.a[0] / ONE, b.a[1] / ONE);
  set_bans();
  TEND = now() + seconds;
  double wmin = getenv("WMIN") ? atof(getenv("WMIN")) : 0;
  for (int i = 0; i < 3; i++) wmin = max(wmin, (b.a[2 * i + 1] - b.a[2 * i]) / ONE * .5); // cell width at which the search starts
  const int same1 = CHART == 1 ? 2 : CHART >= 4 ? 5 : 4, own1 = CHART == 5 ? 0 : 1;
  int f[6] = {0}; // forced: |ad| = |ac| (chart 1), |bd| = |ac| (charts 2, 3)
  for (f[1] = 1; f[1] < 2; f[1]++)
    for (f[2] = 1; f[2] < 5; f[2]++)
      for (f[3] = 2; f[3] < 5; f[3]++)
        for (f[4] = 1; f[4] < 5; f[4]++)
          for (f[5] = 0; f[5] < 6; f[5]++) {
            if (f[same1] != f[own1] || f[2] == f[4] || f[1] == f[3]) continue;
            if (PAIRF && ((f[5] == 0 && !(PAIRF & 4)) || (f[5] >= 1 && f[5] <= 4 && (f[5] == f[1] || f[5] == f[2] || f[5] == f[3] || f[5] == f[4])))) continue;
            if (CHART >= 4 && !NOBAN && (f[2] == f[1] || f[2] == f[3] || f[4] == f[1] || f[4] == f[3])) continue; // c and d are in Y
            set_base(b, false);
            bool ok = true, mu0 = CHART == 1 && f[3] == f[4];
            int mx = 0;
            if (mu0) {
              if (b.a[2] > 0) continue;
              if (!set_base(b, true)) continue;
            } // |bc| = |bd| only for mu = 0
            for (int i = 1; i < 6 && ok; i++) {
              if (f[i] > mx + 1) ok = false;
              mx = max(mx, f[i]);
              for (int j = 0; j < i && ok; j++)
                if (f[i] == f[j] && i != same1 && !(mu0 && i == 4 && j == 3)) ok = same(VAL[i], VAL[j]);
            }
            if (!ok) continue;
            if (f[3] == f[4] && banned(0, VAL[3])) continue; // c, d themselves have a forbidden common radius
            if (CHART > 1 && f[2] == f[3] && banned(1, VAL[2], CROWD >= 0)) continue;
            NL = mx + 1;
            for (int l = 0; l < NL; l++)
              for (int i = 5; i >= 0; i--)
                if (f[i] == l) LV[l] = VAL[i];
            FAR2[0] = FAR2[1] = 1; FAR2[2] = max(lo(VAL[1]), lo(VAL[3])); FAR2[3] = max(lo(VAL[2]), lo(VAL[4]));
            if (SMALL == 2) { // second largest distance from X to a base point
              const int Q[4][3] = {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}};
              for (int X = 0; X < 4; X++) {
                double u[3]; for (int i = 0; i < 3; i++) u[i] = lo(VAL[Q[X][i]]);
                sort(u, u + 3); FAR2[X] = u[1];
              }
            }
            for (int i = 0; i < 4; i++) bl[i][i] = -1;
            for (int s = 0; s < 6; s++) bl[SX[s]][SY[s]] = bl[SY[s]][SX[s]] = f[s];
            static Normals g;
            for (int i = 0; i < 4; i++) g.pt[i] = &B[i];
            g.clear();
            signed char d[6][16];
            memset(d, -1, sizeof d);
            for (int i = 0; i < 4; i++)
              for (int j = 0; j < 4; j++) d[i][j] = bl[i][j];
            if (DUMP) printf("BASE %d %d %d %d %d %d\n", f[0], f[1], f[2], f[3], f[4], f[5]);
            if (g.ok(d, 4) && !impossible(need, wmin)) return false;
          }
  WHY = 'C';
  return true;
}

static bool closed(const Box &b, int need, double seconds) { try { return closed0(b, need, seconds); } catch (RangeErr &) { return false; } } // out of range: not closed
#ifdef TESTC // stdin: lines  k eta zx zy wx wy  : cluster of k points in B(0,eta); counts the instances that viol4, viol5 exclude (must be 0 for the true rules)
int main(int c, char **v) {
  RULE = atoi(v[1]); int k; double e, a, b, x, y; long n4 = 0, n5 = 0, b4 = 0, b5 = 0;
  while (cin >> k >> e >> a >> b >> x >> y) {
    Iv z = root(norm2(P{con(a), con(b)})), w = root(norm2(P{con(x), con(y)})), zw = root(norm2(P{con(a) - con(x), con(b) - con(y)}));
    n4++, b4 += viol4(z, w, zw, e);
    if (k == 5) n5++, b5 += viol5(z, w, e);
  }
  printf("rule %d: clusters >= 4: %ld, excluded %ld;  clusters of 5: %ld, excluded %ld\n", RULE, n4, b4, n5, b5);
  return b4 || b5;
}
#elif defined(TB)
// tb SEED N HW LO HI SECS : random positions of chart TBCH, box half width HW (units 2^-20); smallest need in [LO,HI] that is closed
int main(int, char **v) {
  mt19937_64 g(atoi(v[1])); int N = atoi(v[2]); long hw = atol(v[3]); int L = atoi(v[4]), H = atoi(v[5]); double secs = atof(v[6]);
  init(); CHART = getenv("TBCH") ? atoi(getenv("TBCH")) : 4; map<int,int> hist;
  double rl = getenv("RL") ? atof(getenv("RL")) : .0625, rh = getenv("RH") ? atof(getenv("RH")) : 1;
  uniform_real_distribution<double> u(0, 1);
  while (N > 0) {
    double x[3] = {rl + (rh - rl) * u(g), 1.59 * u(g), 3.15 * (2 * u(g) - 1)};
    if (CHART == 1) x[2] = 1.59 * u(g);
    ABOVE = CHART == 1 && x[0] > .9375;
    Box b; for (int i = 0; i < 3; i++) { long m = lround(x[i] * ONE); b.a[2*i] = m - hw, b.a[2*i+1] = m + hw; }
    WHY = 'C'; if (!set_base(b, false)) continue;
    bool out = false; for (int i = 1; i < (CHART == 5 ? 5 : 6); i++) out |= hi(VAL[i]) > 1; for (int i = 1; i < 5; i++) out |= lo(VAL[i]) < 1/256.;
    if (out) continue;
    N--; int k = H + 1; double t0 = now(), tl = 0;
    for (int n = H; n >= L; n--) { double t1 = now(); if (!closed(b, n, secs)) { tl = now() - t1; break; } k = n; }
    hist[k]++; printf("%.5f %.5f %.5f  k %d  lastfail %.2f total %.2f\n", x[0], x[1], x[2], k, tl, now() - t0); fflush(stdout);
  }
  for (auto &h : hist) printf("need %d closed: %d positions\n", h.first, h.second);
}
#elif defined(POS)
// pos HW SECS < lines "r al psi [name]" : tiny box of half width HW/2^20 about the position, target FURTHER; prints closed or not, with OWN = 1 then 0
int main(int, char **v) {
  long hw = atol(v[1]); double secs = atof(v[2]); init(); CHART = getenv("TBCH") ? atoi(getenv("TBCH")) : 4;
  if (getenv("FURTHER")) FURTHER = atoi(getenv("FURTHER"));
  if (getenv("DCAP")) DCAP = atoi(getenv("DCAP"));
  if (getenv("CLUS")) CLUS = atoi(getenv("CLUS"));
  if (getenv("NODES")) NODES = atol(getenv("NODES"));
  string line; int no = 0;
  while (getline(cin, line)) {
    istringstream is(line); double x[3]; string nm; is >> x[0] >> x[1] >> x[2]; getline(is, nm);
    Box b; for (int i = 0; i < 3; i++) { long m = lround(x[i] * ONE); b.a[2*i] = m - hw, b.a[2*i+1] = m + hw; }
    double t0 = now(); OWN = true; bool cl = closed(b, FURTHER, secs); char w = WHY; double t1 = now();
    if (!cl) { OWN = false; cl = closed(b, FURTHER, secs); w = WHY; }
    no += !cl; printf("%s %c %.6f %.6f %.6f hw %ld t %.2f %.2f %s\n", cl ? "closed" : "OPEN", cl ? w : 'O', x[0], x[1], x[2], hw, t1 - t0, now() - t1, nm.c_str()); fflush(stdout);
  }
  printf("open %d\n", no); return no > 0;
}
#elif !defined(TEST)
int main(int argc, char **argv) {
  if (argc != 5) {
    puts("usage: shared_radius CHART K OWN OUT");
    return 2;
  }
  if (getenv("FURTHER")) FURTHER = atoi(getenv("FURTHER"));
  if (getenv("DCAP")) DCAP = atoi(getenv("DCAP"));
  if (getenv("PHIW")) PHIW = atof(getenv("PHIW"));
  if (getenv("WNUM")) WNUM = atoi(getenv("WNUM"));
  if (getenv("CROWD")) CROWD = atoi(getenv("CROWD"));
  OMG2 = (WNUM / 1048576.) * (WNUM / 1048576.);
  if (getenv("CLUS")) CLUS = atoi(getenv("CLUS"));
  if (getenv("NBR")) NBR = atoi(getenv("NBR"));
  if (getenv("W0")) W0 = atof(getenv("W0"));
  init();
  if (getenv("BIG")) BIG = atof(getenv("BIG"));
  if (getenv("SMALL")) SMALL = atoi(getenv("SMALL"));
  CHART = atoi(argv[1]);
  long K = atol(argv[2]), L0 = U20 * K / KD, L1 = U20 * (K + 1) / KD;
  OWN = atoi(argv[3]);
  ABOVE = false;
  FILE *out = fopen(argv[4], "w");
  if (!out) return 2;
  setvbuf(out, NULL, _IOLBF, 0);
  double SECONDS = getenv("SECS") ? atof(getenv("SECS")) : 2; const double MINW = getenv("MINW") ? atof(getenv("MINW")) : 1e-4;
  if (getenv("NODES")) NODES = atol(getenv("NODES")); // limits for one box: CPU seconds, width
  // ranges of the second and third parameter: chart 1: mu, del in [0,51/32]; chart 2: al in [0,51/32], be in [-101/64,101/64]; chart 3: ph in [0,101/32], del in [0,1/32]
  const long SM = getenv("STEPF") ? atoi(getenv("STEPF")) : 1, STEP = SM * U20 / 32, J1 = CHART == 3 ? U20 / 32 * 101 : U20 / 32 * 51, K0 = CHART >= 4 ? -U20 / 32 * 101 : CHART == 2 ? -U20 / 64 * 101 : 0,
             K1 = CHART >= 4 ? U20 / 32 * 101 : CHART == 3   ? U20 / 32
                  : CHART == 2 ? U20 / 64 * 101
                               : U20 / 32 * 51;
  long nc = 0, no = 0;
  double t0 = now();
  vector<Box> st;
  fprintf(out, "H %d %s %ld %ld %d\n", CHART, CHART > 1 ? "0" : ABOVE ? "-0.9375" : "0.9375", L0, L1, FURTHER);
  { long p = ftell(out); fseek(out, p - 1, SEEK_SET); fprintf(out, " %d %d\n", CHART > 1 ? WNUM : 0, CROWD); }
  fprintf(out, "P SMALL=%d CLUS=%d DCAP=%d ETA=%g SM25=%.10g NOBAN=%d PAIRF=%d MINCD=%g WNUM=%d SPOT=%d ORDER=%s\n", SMALL, CLUS, DCAP, ETA, SM25, NOBAN, PAIRF, MINCD, WNUM, SPOT,
          getenv("ORDER") ? getenv("ORDER") : "-"); // the rules in force; the checker compares this line
  auto line = [&](char t, const Box &b) { fprintf(out, "%c %ld %ld %ld %ld %ld %ld\n", t, b.a[0], b.a[1], b.a[2], b.a[3], b.a[4], b.a[5]); };
  if (getenv("BOX")) { Box b; sscanf(getenv("BOX"), "%ld %ld %ld %ld %ld %ld", &b.a[0], &b.a[1], &b.a[2], &b.a[3], &b.a[4], &b.a[5]); st.push_back(b); } else
  for (long j = 0; j < J1; j += STEP)
    for (long k = K0; k < K1; k += STEP) st.push_back({{L0, L1, j, min(J1, j + STEP), k, min(K1, k + STEP)}});
  if (getenv("SAMPLE")) { // measurement only: one initial box in m; the output is no cover
    int m = atoi(getenv("SAMPLE")); mt19937 g(K * 7 + CHART); shuffle(st.begin(), st.end(), g); st.resize((st.size() + m - 1) / m);
    fputs("SAMPLE\n", out);
  }
  while (!st.empty()) {
    Box b = st.back();
    st.pop_back();
    if (CHART == 2 && (b.a[4] >= b.a[3] || -b.a[5] >= b.a[3])) {
      line('X', b);
      continue;
    }
    double tb = now(); bool cl = closed(b, FURTHER, SECONDS);
    if (!cl) { OWN = !OWN; cl = closed(b, FURTHER, SECONDS); OWN = !OWN; } // both ownership rules are valid; often only the second one closes
    if (getenv("PROF")) fprintf(stderr, "%.3f %d %ld %ld %ld %ld %ld %ld %c\n", now() - tb, cl, b.a[0], b.a[1], b.a[2], b.a[3], b.a[4], b.a[5], WHY);
    if (cl) {
      nc++;
      line(WHY, b);
      continue;
    }
    double r = CHART == 3 ? 1 : b.a[1] / ONE,
           w[3] = {(b.a[1] - b.a[0]) / ONE, (b.a[3] - b.a[2]) / ONE * (CHART == 3 ? max(b.a[5] / ONE, b.a[5] / ONE < 0.004 ? PHIW : 0.0) : r), (b.a[5] - b.a[4]) / ONE * r};
    int i = max_element(w, w + 3) - w; // halve the widest side
    if (w[i] < MINW || b.a[2 * i + 1] - b.a[2 * i] < 2) {
      OWN = !OWN; // both values are valid; second try before giving up
      bool again = closed(b, FURTHER, 20);
      OWN = !OWN;
      if (!again) again = closed(b, FURTHER, 20);
      if (again) { nc++; line(WHY, b); continue; }
      no++;
      line('O', b);
      if (getenv("MAXO") && no >= atol(getenv("MAXO"))) break; // hopeless: stop, the file ends with NOT_CLOSED
      continue;
    }
    long m = (b.a[2 * i] + b.a[2 * i + 1]) / 2;
    Box c = b;
    c.a[2 * i + 1] = m;
    b.a[2 * i] = m;
    st.push_back(b);
    st.push_back(c);
  }
  fprintf(out, "%s %ld %ld boxes %ld open %ld seconds %.0f\n", no ? "NOT_CLOSED" : "DONE", L0, L1, nc, no, now() - t0);
  fclose(out);
  printf("chart %d slab %ld: closed %ld open %ld seconds %.1f\n", CHART, K, nc, no, now() - t0);
  return no > 0;
}
#else
#include "follow.h"
#endif

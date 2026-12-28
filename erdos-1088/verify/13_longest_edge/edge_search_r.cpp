// edge_search_r.cpp: the variant of the search with boxes for each partition, for Claim C15: no tame set S with (H1), |S| = 15, largest distance |ab| = 1,
// ab an edge with at most two extras, has two points c, d in F as in case (A') (chart 4) or case (B') (charts 1, 2), with 11 further points.
// F = points p of S farther than 1/46 from a and b for which |pa|, |pb|, 1 are different.
//   edge_search_r CHART K PART PARTS OUT : slab [K/96,(K+1)/96] of r (K = 2..95; ends rounded down to 2^-20), columns PART of PARTS of the second parameter.
// OUT: "H chart L0 L1 J0 J1 11", "P <rules in force>", lines "T i0 i1 j0 j1 k0 k1" (unit 2^-20), then DONE or NOT_CLOSED.
//   T = C closed;  D a distance > 1;  N c or d within 1/46 of a or b;  M |cd| < .0217 (charts 1, 2);  X al <= |be| (chart 2);  O given up.
// run_slab.sh sets the constants by the environment (target TGT, RHO, SM, DC, UR, KLO, ORDER / PAIRF, MINCD); the values built in are weaker ones and are not used.
// Rules: Lemma 58; Lemma 59(a) (CLUS=1; not FIVE); Lemma 59(b) for small triples with factor 23 (SM = 529.001); UNION (Lemma 60); VECTOR (Lemma 61); PLACES (Lemma 62);
// with R15=1 the cap of Lemma 63, and with PSUB=12 (chart 4) boxes of their own for each partition of the base distances;
// (R1) / (R2); normal rule.  The rules in force are written to the P line.  Not used: FIVE, SMALL=2, L39, letter U, SPOT.
// Discs about the midpoints of close base pairs (MIDD, on by default) and the last try with a limit of time for each partition of the base distances (SEC4)
// influence only the strength of the search, so they are not in the P line.
// Arithmetic as in Section 10.4 of the paper (Taylor models in double precision, EPS and PAD for the roundings).
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef unsigned long long u64;
typedef double V8 __attribute__((vector_size(64)));
const double EPS = 0x1p-40, PAD = 0x1p-38;
int FURTHER = getenv("TGT")?atoi(getenv("TGT")):12; // number of further points
double PHIW = 0; // chart 3: weight floor for the phi width (env PHIW); 0 = original rule
// Exception W (charts 2, 3 only): discs of radius OMG = WNUM/2^20 about the apexes (1/2, +-sqrt(3)/2).  Pairs that are both in W may share a radius of
// the second kind (|pa| = |qb|).  They are never exempt for the first kind.  CROWD = 0/1 (letter E in the header): the opposite run, for c, d both in W only,
// under the extra assumption that S has 5 points in B(a,1/16) (CROWD = 0) or B(b,1/16) (CROWD = 1), so that all other points are >= 7/8 from this end.
const int WNUM = 0, CROWD = -1;
double OMG2 = 0;
const int DCAP = getenv("DC") ? atoi(getenv("DC")) : 5; const double RHO = getenv("RHO") ? atof(getenv("RHO")) : 1 / 24.; const int KLO = getenv("KLO") ? atoi(getenv("KLO")) : 4; const double UCAPR = getenv("UR") ? atof(getenv("UR")) : 1; const double DSM = getenv("DSM") ? atof(getenv("DSM")) : 0;
bool CHART4 = false; int PAIRF = getenv("PAIRF") ? atoi(getenv("PAIRF")) : 0;
double MINCD = getenv("MINCD") ? atof(getenv("MINCD")) : 0;
#ifdef PLANT
int RULE = PLANT;
#else
const int RULE = 0; // number of the planted wrong rule (tests only, compile with -DPLANT=number)
#endif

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

// Rule COIN (chart 4, env ORDER, e.g. "60-96d,6-45d,45-60d": blocks (lo,hi] in units 1/96 that partition (1/46,1], d = descending, u = ascending).
// A coincidence is a triple p, q in F, X in {a,b} with |pq| = |pX|; |pq| is its value (> 1/46, <= 1).  Case (A') says that one exists.  (c,d) is chosen
// with its value r in the first block that has a value, and there the largest (d) or smallest (u) one.  So no coincidence has a value in an earlier block,
// nor in (r,hi] (d) or (lo,r) (u) of the block of r.
struct Blk { int lo, hi; bool desc; };
static vector<Blk> parse_order() {
  vector<Blk> v; const char *e = getenv("ORDER"); if (!e) return v;
  int l, h, n; char c;
  while (sscanf(e, "%d-%d%c%n", &l, &h, &c, &n) == 3) { v.push_back({l, h, c == 'd'}); e += n; if (*e == ',') e++; }
  int cov = 0; for (auto &b : v) for (auto &a : v) if (&a != &b && max(a.lo, b.lo) < min(a.hi, b.hi)) { puts("ERROR: ORDER overlaps"); exit(1); }
  for (auto &b : v) { cov += b.hi - b.lo; if (b.lo < KLO || b.hi > 96 || b.lo >= b.hi) { puts("ERROR: ORDER"); exit(1); } }
  if (cov != 96 - KLO || *e) { puts("ERROR: ORDER does not fill"); exit(1); }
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

// ---------------- small triples (Lemma 59(b)): SMALL=1: a scalene triple with largest side t and vertex X has |Xa|, |Xb| <= 11t (23t with SM = 529.001); SMALL=2 (not used): for all x but one ----------------
const int SMALL = 1; const double SM25 = getenv("SM")?atof(getenv("SM")):121.0001; /* square of the factor */ double FAR2[4]; // lower bound of max(|Xa|^2,|Xb|^2) for base point X; env SMALL=0 switches the rule off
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
}; // piece [t-h,t+h] of curve k; F: certainly > 1/16 from a, b (more than would be enough); U: may meet U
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
// UNION: at most SPM[k] points of S in the union of the discs of radius SPR about the points of pattern k (Lemma 60)
static bool in_union(const P &p, int k);
static bool in_disc(const P &p, const Cap &g) {
  if (g.kind == 4) return in_union(p, (int)g.u); return hi(norm2(p - P{con(g.u), con(g.v)})) < g.eta * g.eta; }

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
// Lemma 64 holds for every assignment of the vertices to groups that contain them.  optown: hill climbing over the order in which the groups take their vertices.
static const int OPT = getenv("OPT") ? atoi(getenv("OPT")) : 120, OPTD = getenv("OPTD") ? atoi(getenv("OPTD")) : 2, OPTS = getenv("OPTS") ? atoi(getenv("OPTS")) : 40; static unsigned long long RNG = 88172645463325252ull;
static int rnd(int k) { RNG ^= RNG << 13; RNG ^= RNG >> 7; RNG ^= RNG << 17; return RNG % k; }
static double TOPT = 0;
static void own_by(const vector<int> &o, const Bits &s) { Bits r; for (int i = 0; i < W; i++) r[i] = s[i]; for (int g : o) for (int i = 0; i < W; i++) OW[g][i] = IN[g][i] & r[i], r[i] &= ~IN[g][i]; }
static int optown(const Bits &s, int iters, int stop) { // OW is changed only if the bound for s gets smaller; afterwards OW is a partition of s
  int G = CG.size(), cur = bound(s, 99); if (cur < stop || !iters) return cur; double t0 = now();
  static thread_local vector<Bits> sv; vector<Bits> best(OW, OW + G); vector<pair<int, int>> w; int curb = cur;
  for (int g = 0; g < G; g++) { int c = 0; for (int i = 0; i < W; i++) c += __builtin_popcountll(s[i] & IN[g][i]); if (c) w.push_back({-(c * 10 / max(1, cp[g])), g}); }
  sort(w.begin(), w.end()); vector<int> o; for (auto &z : w) o.push_back(z.second); if (o.size() < 2) return cur;
  own_by(o, s); int b = bound(s, 99); if (b < curb) curb = b, best.assign(OW, OW + G);
  for (int it = 0; it < iters && curb >= stop; it++) { vector<int> p = o; int i = rnd(p.size()), j = rnd(3) ? rnd(min<int>(p.size(), 8)) : rnd(p.size()), g = p[i]; p.erase(p.begin() + i); p.insert(p.begin() + j, g);
    own_by(p, s); int c = bound(s, 99); if (c <= b) { b = c; o = p; if (c < curb) curb = c, best.assign(OW, OW + G); } }
  for (int g = 0; g < G; g++) OW[g] = best[g]; TOPT += now() - t0; return curb;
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
const int SPOT = 0; bool SPON = false; vector<char> INS; // SPON: a, b, c, d are certainly in the spots; INS[v]: vertex v is
// spot patterns: 0,1 pentagon and reflection; 2 (R); 3 T2a, 4,5 T2b and reflection, 6 L5, 7 L3, 8 Q, 9, 10 PG and reflection, 11-14 H and its images (Lemma 60)
const double H3 = .8660254037844386;
const double QA = .3169872981077807, QB = .18301270189221932; // (3 - sqrt 3)/4, (sqrt 3 - 1)/4
const vector<vector<array<double, 2>>> SPQ = {
  {{0, 0}, {1, 0}, {.1909830056250526, .5877852522924731}, {.8090169943749475, .5877852522924731}, {.5, -.3632712640026804}, {.5, .1624598481164532}},
  {{0, 0}, {1, 0}, {.1909830056250526, -.5877852522924731}, {.8090169943749475, -.5877852522924731}, {.5, .3632712640026804}, {.5, -.1624598481164532}},
  {{0, 0}, {1, 0}, {.5, .2886751345948129}, {.5, -.2886751345948129}, {.5, 0}},
  {{0, 0}, {1, 0}, {.5, 0}, {.25, H3 / 2}, {.75, H3 / 2}, {.25, -H3 / 2}, {.75, -H3 / 2}},
  {{0, 0}, {1, 0}, {.5, 0}, {.25, H3 / 2}, {.75, H3 / 2}, {.5, H3}},
  {{0, 0}, {1, 0}, {.5, 0}, {.25, -H3 / 2}, {.75, -H3 / 2}, {.5, -H3}},
  {{0, 0}, {1, 0}, {.2, 0}, {.4, 0}, {.6, 0}, {.8, 0}},
  {{0, 0}, {1, 0}, {1 / 3., 0}, {2 / 3., 0}},
  {{0, 0}, {1, 0}, {.5, 0}, {.5, .5}, {.5, -.5}, {QA, QB}, {1 - QA, QB}, {QA, -QB}, {1 - QA, -QB}},
  // 9, 10: pentagram (vertices, crossings of the diagonals, centre) and its reflection, radius .01
  {{0, 0}, {1, 0}, {0.5, -0.3632712640026804}, {0.8090169943749475, 0.5877852522924731}, {0.1909830056250527, 0.5877852522924731}, {0.6909830056250525, 0.2245139882897927}, {0.5, 0.3632712640026804}, {0.3090169943749475, 0.2245139882897927}, {0.3819660112501052, 0}, {0.6180339887498948, 0}, {0.5, 0.1624598481164531}},
  {{0, 0}, {1, 0}, {0.5, 0.3632712640026804}, {0.8090169943749475, -0.5877852522924731}, {0.1909830056250527, -0.5877852522924731}, {0.6909830056250525, -0.2245139882897927}, {0.5, -0.3632712640026804}, {0.3090169943749475, -0.2245139882897927}, {0.3819660112501052, 0}, {0.6180339887498948, 0}, {0.5, -0.1624598481164531}},
  // 11-14: 30-degree pattern H, its reflections in ab and in x = 1/2, and their product, radius .01
  {{0, 0}, {1, 0}, {0.5, 0.1339745962155614}, {0.1339745962155614, 0.5}, {0.1339745962155614, -0.5}, {0.5, -0.1339745962155614}, {0.5, 0.8660254037844386}, {0.8660254037844386, 0.5}, {0.6339745962155614, 0.3660254037844386}, {0.6339745962155614, -0.3660254037844386}},
  {{0, 0}, {1, 0}, {0.5, -0.1339745962155614}, {0.1339745962155614, -0.5}, {0.1339745962155614, 0.5}, {0.5, 0.1339745962155614}, {0.5, -0.8660254037844386}, {0.8660254037844386, -0.5}, {0.6339745962155614, -0.3660254037844386}, {0.6339745962155614, 0.3660254037844386}},
  {{1.0, 0}, {0.0, 0}, {0.5, 0.1339745962155614}, {0.8660254037844386, 0.5}, {0.8660254037844386, -0.5}, {0.5, -0.1339745962155614}, {0.5, 0.8660254037844386}, {0.1339745962155614, 0.5}, {0.3660254037844386, 0.3660254037844386}, {0.3660254037844386, -0.3660254037844386}},
  {{1.0, 0}, {0.0, 0}, {0.5, -0.1339745962155614}, {0.8660254037844386, -0.5}, {0.8660254037844386, 0.5}, {0.5, 0.1339745962155614}, {0.5, -0.8660254037844386}, {0.1339745962155614, -0.5}, {0.3660254037844386, -0.3660254037844386}, {0.3660254037844386, 0.3660254037844386}},
};
const int NSPQ = 99;
static bool in_spots(const P &p, int g) { // certainly in a disc of radius .015?
  for (auto &q : SPQ[g]) if (hi(norm2(p - P{con(q[0]), con(q[1])})) < .015 * .015 * .9999) return true;
  return false;
}
const double SPR = .0235; const int UNI = 1;
const int NUN = 15, SPM[NUN] = {10, 10, 12, 13, 13, 13, 10, 10, 12, 11, 11, 12, 12, 12, 12}; // same order as SPQ
struct UCap { double R; int K; vector<array<double, 2>> M; vector<double> RR; }; static vector<UCap> UP; // caps of unions found by the vector check: |S in the union| <= K
static bool in_union(const P &p, int k) {
  if (k >= NUN) { const UCap &u = UP[k - NUN]; for (size_t i = 0; i < u.M.size(); i++) { double R = u.RR.empty() ? u.R : u.RR[i]; if (R > 0 && hi(norm2(p - P{con(u.M[i][0]), con(u.M[i][1])})) < R * R * .9999) return true; } return false; }
  const double R = min(UCAPR, k < 2 ? .015 : k > 8 ? .01 : SPR); // pentagon: radius .015; PG and H .01
  for (auto &q : SPQ[k]) if (hi(norm2(p - P{con(q[0]), con(q[1])})) < R * R * .9999) return true;
  return false;
}
// Lemma 63.  Rows (K; Ra, Rc, Rm): at most K points of S in the union of the discs about a, b (radius Ra), (1/2, +-1/(2 sqrt 3)) (Rc), (1/2, 0) (Rm; 0 = no disc).
// R15 = number of rows used (0 = rule off), R15K added to all caps (controls only); both are in the P line.
struct RRow { int K; double Ra, Rc, Rm; };
const RRow RROWS[] = {{12, .0222, .0128, .0111}};
const int R15 = getenv("R15") ? atoi(getenv("R15")) : 0, R15K = getenv("R15K") ? atoi(getenv("R15K")) : 0;
static void init_r15() { if (R15 && FURTHER != 11) { puts("R15: only for |S| = 15"); exit(2); } const double h = .28867513459481287; for (int i = 0; i < R15 && i < (int)(sizeof RROWS / sizeof RROWS[0]); i++) { const RRow &r = RROWS[i]; UCap u; u.R = 0; u.K = r.K + R15K; u.M = {{0, 0}, {1, 0}, {.5, h}, {.5, -h}, {.5, 0}}; u.RR = {r.Ra, r.Ra, r.Rc, r.Rc, r.Rm}; UP.push_back(u); } }
vector<int> STK; const bool DUMP = getenv("DUMP") != 0; const int VC = getenv("VC") ? atoi(getenv("VC")) : 1;
static void dump(bool full);
static bool ng_prop(Bits &s); static bool ask(); 
// elimS: as eliminate, but the assignment of Lemma 64 is chosen anew for each vertex (its steps of optown); deep = 1: with an elimination inside.
static const int ST1 = getenv("ST1") ? atoi(getenv("ST1")) : 6, ST2N = getenv("ST2N") ? atoi(getenv("ST2N")) : 0, STL = getenv("STL") ? atoi(getenv("STL")) : 3; static double TST = 0;
static bool elimS(Bits &s, int need, int its, bool deep, int rounds) { // true: there is no admissible set of size need in s
  double t0 = now(); struct Z { double t0; ~Z() { TST += now() - t0; } } zz{t0}; size_t G = CG.size(); vector<Bits> sv(OW, OW + G); Bits t;
  while (rounds--) { int rem = 0, tot = 0;
    for (int v = 0; v < n; v++) if (s[v >> 6] >> (v & 63) & 1) { tot++;
      take(v, s, t); bool dead = bound(t, need - 1) < need - 1 || optown(t, its, need - 1) < need - 1; if (!dead && deep) dead = eliminate(t, need - 1, 1) && now() <= TEND;
      for (size_t g = 0; g < G; g++) OW[g] = sv[g];
      give(v); if (dead) s[v >> 6] &= ~(1ull << (v & 63)), rem++;
      if (!(v & 7) && now() > TEND) return false; }
    if (rem == tot) return true;
    if (optown(s, 60, need) < need) return true;
    for (size_t g = 0; g < G; g++) sv[g] = OW[g];
    if (eliminate(s, need, 1000)) return true;
    if (rem * 20 < tot) break; }
  return false;
}
static vector<int> *DCI; static vector<const Type *> *DCT; static vector<Cell> *DC;
static bool search2(Bits s, int need);
static bool search(Bits s, int need) { // false: no admissible set of size need
  if (VC && ng_prop(s)) return false;
  if (need <= 0) { if (VC && ask()) return false; if (DUMP) dump(true); return true; }
  if (++nodes > NODES || now() > TEND) {
    LIMIT = true;
    return true;
  }
  if (eliminate(s, need, 2)) return false;
  if (OPTS && (int)STK.size() <= OPTD) { vector<Bits> sv(OW, OW + CG.size()); optown(s, OPTS, need); bool r = search2(s, need); for (size_t g = 0; g < sv.size(); g++) OW[g] = sv[g]; return r; }
  return search2(s, need);
}
static bool search2(Bits s, int need) {
  if ((int)STK.size() <= OPTD && eliminate(s, need, 2)) return false;
  static const long SMP = getenv("SMP") ? atol(getenv("SMP")) : 0; if (SMP && nodes % SMP == 0) { // sample of the partial sets that stay alive
    printf("ALIVE need %d bound %d chosen", need, bound(s, 99)); for (int v : STK) { const P &p = (*DC)[(*DCI)[v]].p; printf(" (%.3f,%.3f)", p.x.x[0], p.y.x[0]); }
    map<pair<int, int>, pair<int, Bits>> q; for (int v = 0; v < n; v++) if (s[v >> 6] >> (v & 63) & 1) { const P &p = (*DC)[(*DCI)[v]].p; auto &z = q[{(int)lround(p.x.x[0] * 40), (int)lround(p.y.x[0] * 40)}]; if (!z.first) z.second.fill(0); z.first++; z.second[v >> 6] |= 1ull << (v & 63); }
    printf(" | left"); for (auto &z : q) printf(" (%.3f,%.3f):%d/%d", z.first.first / 40., z.first.second / 40., z.second.first, bound(z.second.second, 99)); puts(""); }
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

// Caps of discs: Lemma 58(d).  First the fixed discs are taken, then up to 12 discs about cells with many vertices.
// Every vertex is owned by one curve or disc; any partition of the vertices gives a valid bound, so the choice affects only the strength.
const double ETA = .0555;
const double FIXED[13][2] = {{.5, 0},    {.5, .2887}, {.5, -.2887}, {.5, .19},   {.5, -.19}, {.5, .1}, {.5, -.1},
                             {.5, .134}, {.5, -.134}, {.5, .866},   {.5, -.866}, {0, 0},     {1, 0}};
const int NFIXED = 13;
// MIDD: discs of radius ETA about the midpoints of the base pairs X, Y with |XY| < 2 ETA (centre values of the box); cap 5 as for every disc (Lemma 58(d)).
int MIDD = getenv("MIDD") ? atoi(getenv("MIDD")) : 1; vector<pair<double,double>> MIDC;
bool OWN = true, DEAD = false;
const double BIG = 0;
// ---------------- clusters (Lemma 59(a)), env CLUS = 0 switches the rules off ----------------
// FOUR: if the disc B(M,eta) has >= 4 points of S, z, w in S are outside B(M,3eta) and |zw| > 2eta, then | |zM|-|wM| | <= 2eta or | |zM|-|zw| | <= eta
//       or | |wM|-|zw| | <= eta.   FIVE (not used): if it has 5 points, then | |zM|-|wM| | <= 2eta for all z, w in S outside B(M,3eta).
const int CLUS = 1 /* bit 1: FOUR, bit 2: FIVE (not proved at 16 for this radius) */; int MAXLEAF = 400, NBR = 3;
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
  int t = g.cap;
  P M{con(g.u), con(g.v)};
  for (int X = 0; X < 4; X++) bM[X] = root(norm2(B[X] - M));
  if (!g.cap) {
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
static const int TIER = getenv("TIER") ? atoi(getenv("TIER")) : 1; static const double TQ[3] = {17, 9, 3};
struct TD { double u, v; int t; }; // centre, tier (cap 5 + t)
static double dfar(double u, double v) { double m = 0; for (int X = 0; X < 4; X++) m = max(m, sqrt(max(0., lo(norm2(B[X] - P{con(u), con(v)}))))); return m; }
static void add_discs(const vector<Cell> &C, const vector<int> &st, const Bits &all, int need) {
  int cur = bound(all, 99);
  static vector<Bits> save;
  MIDC.clear();
  if (MIDD) for (int s = 0; s < 6; s++) { double x = B[SX[s]].x.x[0] - B[SY[s]].x.x[0], y = B[SX[s]].y.x[0] - B[SY[s]].y.x[0]; if (x * x + y * y < 4 * ETA * ETA) MIDC.push_back({(B[SX[s]].x.x[0] + B[SY[s]].x.x[0]) / 2, (B[SX[s]].y.x[0] + B[SY[s]].y.x[0]) / 2}); }
  vector<TD> TL; if (TIER) { for (int t = 0; t < 3; t++) { for (int X = 0; X < 4; X++) TL.push_back({B[X].x.x[0], B[X].y.x[0], t}); TL.push_back({.5, 0, t}); } for (auto &m : MIDC) for (int t = 0; t < 2; t++) TL.push_back({m.first, m.second, t}); }
  const int NT = TL.size(), NF = NFIXED + (int)MIDC.size() + NT; double lu = 0, lv = 0; bool again = false;
  for (int round = 0; round < NF + 12 && cur >= need && CG.size() < 60; round++) {
    int best = 0;
    Cap g{3, 0, 0, DCAP, 0, 0, ETA};
    vector<char> done(C.size());
    bool fixed = round < NF;
    if (fixed && round >= NF - NT) { const TD &t = TL[round - NF + NT]; g.u = t.u, g.v = t.v, g.cap = 5 + t.t, g.eta = min(.34, dfar(t.u, t.v) / TQ[t.t]) * .9999; }
    else if (again) g.u = lu, g.v = lv, g.cap = 5, g.eta = dfar(lu, lv) / 17 * .9999, again = false, best = 99;
    else if (fixed && round >= NFIXED) {
      g.u = MIDC[round - NFIXED].first;
      g.v = MIDC[round - NFIXED].second;
    } else if (fixed) {
      g.u = FIXED[round][0];
      g.v = FIXED[round][1];
    } else {
      for (auto &z : CG)
        if (z.kind == 3 && z.eta < .12)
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
    if (!fixed && best != 99 && TIER && DCAP > 5) again = true, lu = g.u, lv = g.v, g.eta = max(ETA, dfar(lu, lv) / 9 * .9999);
    if (fixed) { int cnt = 0, bs = 0; for (int X = 0; X < 4; X++) bs += in_disc(B[X], g); if (bs <= 3) { for (size_t i = 0; i < C.size() && cnt <= g.cap - bs; i++) if (st[i + 1] > st[i] && in_disc(C[i].p, g)) cnt += st[i + 1] - st[i]; if (cnt <= g.cap - bs && cnt <= max(0, 3 - bs)) continue; } }
    if (BIG) g.eta = min(BIG, max(hypot(g.u, g.v), hypot(g.u - 1, g.v)) / 9 * .9999); // radius < max(|Ma|,|Mb|)/9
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
    if (fixed && OWN && !(round >= NF - NT && TL[round - NF + NT].t) ? false : b >= cur) {
      for (int h = 0; h < k; h++) OW[h] = save[h];
      OW[k].fill(0);
    } // the disc owns nothing; its cap is still used in take()
    cur = min(cur, b);
    for (int v = 0; v < n; v++)
      if (IN[k][v >> 6] >> (v & 63) & 1) gm[v] |= 1ull << k;
  }
}

static void add_unions(const vector<Cell> &C, const vector<int> &st, const Bits &all) {
  if (!UNI) return;
  int cur = bound(all, 99);
  for (int q = NUN + (int)UP.size() - 1; q >= 0 && CG.size() < 63; q--) { const int SP = q < NUN ? SPM[q] : UP[q - NUN].K; // new ones first
    int k = CG.size(), cnt = 0; Cap g{4, 0, 0, 0, (double)q, 0, 0};
    BC[k] = 0; TM[k] = 0; for (int X = 0; X < 4; X++) BC[k] += in_union(B[X], q);
    g.cap = max(0, SP - (RULE == 13 ? 7 : 0) - BC[k]);
    if (SP < BC[k]) { DEAD = q >= NUN; if (DEAD) return; continue; }
    IN[k].fill(0); R4[k].fill(0); R5[k].fill(0);
    for (size_t i = 0; i < C.size(); i++) if (st[i + 1] > st[i] && in_union(C[i].p, q)) for (int v = st[i]; v < st[i + 1]; v++) IN[k][v >> 6] |= 1ull << (v & 63), cnt++;
    if (cnt <= g.cap) continue;
    vector<Bits> save(OW, OW + k); CG.push_back(g); cp[k] = g.cap; OW[k] = IN[k];
    for (int h = 0; h < k; h++) for (int i = 0; i < W; i++) OW[h][i] &= ~IN[k][i];
    int b = bound(all, 99);
    if (b >= cur) { for (int h = 0; h < k; h++) OW[h] = save[h]; OW[k].fill(0); } else cur = b;
    for (int v = 0; v < n; v++) if (IN[k][v >> 6] >> (v & 63) & 1) gm[v] |= 1ull << k;
  }
}

// All combinations of "disc k has 5, 4, <= 3 points" for the discs in D; out = union of the vertices that survive in some combination.
int PRE = getenv("PRE") ? atoi(getenv("PRE")) : 1, BL = getenv("BL") ? atoi(getenv("BL")) : 3; double FR = getenv("FR") ? atof(getenv("FR")) : 0;
static long LEAF; static bool FND; const int L39 = 0; static int TT[64]; // number of points assumed in the discs treated so far, 0 = open
static bool two54(const vector<int> &D, size_t i, int t) { // Lemma 39: 5 points and >= 4 points in two discs at distance >= 2 ETA / sin 17.8
  if (!L39 || t < 4) return false;
  for (size_t j = 0; j < i; j++) { const Cap &g = CG[D[j]], &h = CG[D[i]]; if (TT[j] >= 4 && TT[j] + t >= 9 && hypot(g.u - h.u, g.v - h.v) * .3056 > 2 * ETA) return true; }
  return false;
}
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
    if (two54(D, i, t)) continue;
    TT[i] = t;
    Bits z = s; bool ch = false;
    cp[k] = t - BC[k];
    for (int j = 0; j < W; j++) {
      if (t >= (RULE == 7 ? 2 : 4)) z[j] &= ~(t >= 5 ? R5[k][j] : R4[k][j]);
      ch |= z[j] != s[j];
      if (cp[k] <= 0) z[j] &= ~IN[k][j];
    }
    leaves(D, i + 1, z, need, srch, out);
    if (!ch && !L39) break;
    if (!(CLUS & 2) && t > 4) t = 4; // without FIVE all t >= 4 remove the same vertices // nothing was excluded: the smaller numbers are included
  }
  cp[k] = old;
}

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
// ---------------- vector check (Lemma 61) ----------------
struct Nogood { double R; vector<array<double, 2>> M; vector<int> v; long hits = 0; vector<int> id; };
struct DInfo { array<double, 2> M; double R; long lev = -1; int base = 0, cnt = 0; Bits b; }; static vector<DInfo> DT; static map<array<double, 3>, int> DID; static long LEVNO = 0; // the discs of the pool, each looked at once for one set of cells

static vector<Nogood> NGP; static set<vector<double>> NGS; static FILE *NGF = 0;
static bool add_ng(const Nogood &g, bool save) { // no doubles; also the images under y -> -y, x -> 1-x (the statement is about any S)
  bool nw = false; static const int IMN = getenv("NOIM") ? 1 : 4; for (int im = 0; im < IMN; im++) { Nogood h = g; for (auto &m : h.M) { if (im & 1) m[1] = m[1] == 0 ? 0 : -m[1]; if (im & 2) m[0] = 1 - m[0]; }
    vector<array<double, 3>> z; for (size_t i = 0; i < h.v.size(); i++) z.push_back({round(h.M[i][0] * 1e6), round(h.M[i][1] * 1e6), (double)h.v[i]}); sort(z.begin(), z.end());
    vector<double> k{h.R}; for (auto &q : z) k.insert(k.end(), q.begin(), q.end()); if (!NGS.insert(k).second) continue;
    h.id.clear(); for (auto &m : h.M) { array<double, 3> k{h.R, m[0], m[1]}; auto it = DID.find(k); if (it == DID.end()) { it = DID.insert({k, (int)DT.size()}).first; DT.emplace_back(); DT.back().M = m; DT.back().R = h.R; } h.id.push_back(it->second); }
    NGP.push_back(h); if (im == 0) nw = true; }
  if (nw && save && NGF) { fprintf(NGF, "%g %zu", g.R, g.v.size()); for (size_t i = 0; i < g.v.size(); i++) fprintf(NGF, " %.9f %.9f %d", g.M[i][0], g.M[i][1], g.v[i]); fputc('\n', NGF); fflush(NGF); }
  return nw; }
struct Act { int k; vector<int> need; vector<Bits> in; }; // need = v - base points; in = vertices certainly in the disc
static vector<Act> ACT; static FILE *TO = 0, *FROM = 0; static long NASK = 0, NREF = 0, NOPEN = 0; static double TASK = 0;
static bool in_d(const P &p, const array<double, 2> &M, double R) { return hi(norm2(p - P{con(M[0]), con(M[1])})) < R * R * .9999; }
static map<pair<int, int>, vector<int>> VG; // vertices by squares of side .0111
static void new_level() { LEVNO++; VG.clear(); for (int v = 0; v < n; v++) { const P &p = (*DC)[(*DCI)[v]].p; VG[{(int)floor(p.x.x[0] / .0111), (int)floor(p.y.x[0] / .0111)}].push_back(v); } }
static const DInfo &dinfo(int d) { DInfo &z = DT[d]; if (z.lev == LEVNO) return z; z.lev = LEVNO; z.base = z.cnt = 0; z.b.fill(0); for (int X = 0; X < 4; X++) z.base += in_d(B[X], z.M, z.R);
  if (z.R > .0111) { for (int v = 0; v < n; v++) if (in_d((*DC)[(*DCI)[v]].p, z.M, z.R)) z.b[v >> 6] |= 1ull << (v & 63), z.cnt++; return z; }
  int a = floor(z.M[0] / .0111), c = floor(z.M[1] / .0111); // R < .0111: a centre in the disc is in one of nine squares
  for (int i = -1; i < 2; i++) for (int j = -1; j < 2; j++) { auto it = VG.find({a + i, c + j}); if (it != VG.end()) for (int v : it->second) if (in_d((*DC)[(*DCI)[v]].p, z.M, z.R)) z.b[v >> 6] |= 1ull << (v & 63), z.cnt++; }
  return z; }
static void activate(int k) { // the refuted vector k in the present box, for the present cells
  const Nogood &g = NGP[k]; for (size_t i = 0; i < g.v.size(); i++) { const DInfo &d = dinfo(g.id[i]); if (d.cnt < g.v[i] - d.base) return; }
  Act a; a.k = k; for (size_t i = 0; i < g.v.size(); i++) { const DInfo &d = dinfo(g.id[i]); int need = g.v[i] - d.base; if (need > 0) a.need.push_back(need), a.in.push_back(d.b); }
  ACT.push_back(a);
}
static bool ng_prop(Bits &s) { // true: the chosen vertices fill a refuted vector; else leaves out the vertices that would
  for (auto &a : ACT) {
    int def = 0, at = -1;
    for (size_t i = 0; i < a.need.size() && def < 2; i++) {
      int c = a.need[i]; for (int v : STK) c -= a.in[i][v >> 6] >> (v & 63) & 1;
      if (c > 0) def += c, at = i;
    }
    if (def == 0) { NGP[a.k].hits++; return true; }
    if (def == 1) for (int j = 0; j < W; j++) s[j] &= ~a.in[at][j];
  }
  return false;
}
static double spread(const P &p) { return hypot(rad(p.x), rad(p.y)); }
static double wall() { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static void start_server() {
  int p[2], q[2]; if (pipe(p) || pipe(q)) exit(3);
  if (!fork()) { dup2(p[0], 0); dup2(q[1], 1); close(p[1]); close(q[0]); execlp("python3", "python3", getenv("VSRV") ? getenv("VSRV") : "vsrv.py", (char *)0); _exit(1); }
  close(p[0]); close(q[1]); TO = fdopen(p[1], "w"); FROM = fdopen(q[0], "r");
}

static bool ask() { // true: the set in STK is refuted, the refuted vector is in the pool
  static const bool NOASK = getenv("NOASK") != 0; if (NOASK) return false; if (!TO) start_server();
  double t = wall(); NASK++;
  fprintf(TO, "%zu", STK.size() + 4);
  for (int X = 0; X < 4; X++) fprintf(TO, " %.9f %.9f %.3e", B[X].x.x[0], B[X].y.x[0], spread(B[X]));
  for (int v : STK) { const P &p = (*DC)[(*DCI)[v]].p; fprintf(TO, " %.9f %.9f %.3e", p.x.x[0], p.y.x[0], spread(p)); }
  fprintf(TO, "\n"); fflush(TO);
  int m = 0; if (fscanf(FROM, "%d", &m) != 1) { fprintf(stderr, "server died\n"); exit(3); }
  size_t old = ACT.size(); bool good = false;
  for (int z = 0; z < m; z++) {
    Nogood g; int k; if (fscanf(FROM, "%lf %d", &g.R, &k) != 2) exit(3);
    for (int i = 0; i < k; i++) { double x, y; int c; if (fscanf(FROM, "%lf %lf %d", &x, &y, &c) != 3) exit(3); g.M.push_back({x, y}); g.v.push_back(c); }
    { size_t o = NGP.size(); add_ng(g, true); while (o < NGP.size()) activate(o++); }
  }
  int nu = 0; if (fscanf(FROM, "%d", &nu) != 1) exit(3);
  while (nu--) { UCap u; int k; if (fscanf(FROM, "%lf %d %d", &u.R, &u.K, &k) != 3) exit(3); while (k--) { double x, y; if (fscanf(FROM, "%lf %lf", &x, &y) != 2) exit(3); u.M.push_back({x, y}); } UP.push_back(u); }
  TASK += wall() - t;
  for (size_t j = old; j < ACT.size(); j++) { // does one of them really forbid STK?
    bool f = true; for (size_t i = 0; i < ACT[j].need.size(); i++) { int c = ACT[j].need[i]; for (int v : STK) c -= ACT[j].in[i][v >> 6] >> (v & 63) & 1; if (c > 0) f = false; }
    good |= f;
  }
  (good ? NREF : NOPEN)++;
  return good;
}
static long NCAPASK = 0;
static void read_caps() { int nu = 0; if (fscanf(FROM, "%d", &nu) != 1) exit(3);
  while (nu--) { UCap u; int k; if (fscanf(FROM, "%lf %d %d", &u.R, &u.K, &k) != 3) exit(3); while (k--) { double x, y; if (fscanf(FROM, "%lf %lf", &x, &y) != 2) exit(3); u.M.push_back({x, y}); } UP.push_back(u); } }
static void ask_cap(const Bits &s) { // after a time limit: base points + the place with the most vertices (strength only; the answer is a refuted union)
  if (!VC || !getenv("VLIM")) return;
  double bx = 0, by = 0; int best = 0; map<pair<int, int>, vector<int>> q;
  for (int v = 0; v < n; v++) if (s[v >> 6] >> (v & 63) & 1) { const P &p = (*DC)[(*DCI)[v]].p; q[{(int)lround(p.x.x[0] * 100), (int)lround(p.y.x[0] * 100)}].push_back(v); }
  for (auto &z : q) { const P &p = (*DC)[(*DCI)[z.second[z.second.size() / 2]]].p; bool nb = false;
    for (int X = 0; X < 4; X++) nb |= hypot(p.x.x[0] - B[X].x.x[0], p.y.x[0] - B[X].y.x[0]) < .02;
    if (!nb && (int)z.second.size() > best) best = z.second.size(), bx = p.x.x[0], by = p.y.x[0]; }
  if (best < 4) return;
  P c{con(bx), con(by)};
  for (size_t u = 0; u < UP.size(); u++) { bool in = in_union(c, NUN + u); for (int X = 0; X < 4; X++) in = in && in_union(B[X], NUN + u); if (in) return; }
  if (!TO) start_server();
  double t = wall(); NCAPASK++; fprintf(TO, "-5");
  for (int X = 0; X < 4; X++) fprintf(TO, " %.9f %.9f %.3e", B[X].x.x[0], B[X].y.x[0], spread(B[X]));
  fprintf(TO, " %.9f %.9f 1e-4\n", bx, by); fflush(TO); read_caps(); TASK += wall() - t;
}
// ---------------- place rule (Lemma 62) ----------------
static const int PL = getenv("PL") ? atoi(getenv("PL")) : 1, PLK = getenv("PLK") ? atoi(getenv("PLK")) : 22; static const double PLW = getenv("PLW") ? atof(getenv("PLW")) : .004;
static const long PLN = getenv("PLN") ? atol(getenv("PLN")) : 2000000; static const int PLA = getenv("PLA") ? atoi(getenv("PLA")) : 150; static const double PBX = getenv("PBX") ? atof(getenv("PBX")) : 9; static long PTRY = 0, PCL = 0, POPEN = 0, PNOG = 0, PBIG = 0, PASK = 0; static double PCPU = 0;
struct Places { double R; vector<array<double, 2>> M; vector<vector<int>> cell; vector<int> beta; };
static bool group(const vector<const P *> &q, double R, Places &pl) { // q: centres of the cells that carry vertices; 4 base points come first
  int N = q.size(); vector<int> f(N); iota(f.begin(), f.end(), 0); function<int(int)> F = [&](int i) { return f[i] == i ? i : f[i] = F(f[i]); };
  for (int i = 0; i < N; i++) for (int j = 0; j < i; j++) if (F(i) != F(j) && hypot(q[i]->x.x[0] - q[j]->x.x[0], q[i]->y.x[0] - q[j]->y.x[0]) < .7 * R) f[F(i)] = F(j);
  while (true) {
    map<int, vector<int>> C; for (int i = 0; i < N; i++) C[F(i)].push_back(i);
    pl = Places(); pl.R = R; vector<int> rep;
    for (auto &z : C) {
      double a = 9, b = -9, c = 9, d = -9; for (int i : z.second) { double e = spread(*q[i]), x = q[i]->x.x[0], y = q[i]->y.x[0]; a = min(a, x - e), b = max(b, x + e), c = min(c, y - e), d = max(d, y + e); }
      array<double, 2> m{(a + b) / 2, (c + d) / 2}, m0 = m; for (int t = 0; t < 2; t++) m[t] = round(m[t] / (R / 5)) * (R / 5);
      for (int X = 0; X < 2; X++) for (int i : z.second) if (i == X) m = {(double)X, 0};
      bool ok = false; for (int t = 0; t < 2 && !ok; t++) { if (t) m = m0; ok = true; for (int i : z.second) if (!in_d(*q[i], m, R)) { ok = false; break; } }
      if (!ok) return false;
      if (m[1] == 0) m[1] = 0; pl.M.push_back(m); pl.cell.push_back(z.second); int bt = 0; for (int i : z.second) bt += i < 4; pl.beta.push_back(bt); rep.push_back(z.first);
    }
    bool mg = false; int K = pl.M.size(); if (K > PLK) return false;
    for (int i = 0; i < K && !mg; i++) for (int j = 0; j < i && !mg; j++) if (hypot(pl.M[i][0] - pl.M[j][0], pl.M[i][1] - pl.M[j][1]) < 2.05 * R) f[F(rep[i])] = F(rep[j]), mg = true;
    if (!mg) return true;
  }
}
static bool ASKOK2();
static bool place_rule(const Bits &s, int need, const vector<Cell> &C, const vector<int> &st) { // true: no admissible set of size need inside s
  double c0 = now(); struct Tm { double c0; ~Tm() { PCPU += now() - c0; } } tm{c0}; PTRY++;
  vector<const P *> q; vector<int> id; for (int X = 0; X < 4; X++) q.push_back(&B[X]), id.push_back(-1);
  for (size_t i = 0; i < C.size(); i++) { bool k = false; for (int v = st[i]; v < st[i + 1]; v++) k |= s[v >> 6] >> (v & 63) & 1; if (k) q.push_back(&C[i].p), id.push_back(i); }
  static const double RS[4] = {.0108, .005, .0025, .001};
  for (double R : RS) {
    Places pl; if (!group(q, R, pl)) continue;
    int K = pl.M.size(); vector<Bits> b(K); vector<int> ka(K); vector<vector<int>> kk(K, vector<int>(K, 99));
    for (int i = 0; i < K; i++) { b[i].fill(0); for (int c : pl.cell[i]) if (c >= 4) for (int v = st[id[c]]; v < st[id[c] + 1]; v++) if (s[v >> 6] >> (v & 63) & 1) b[i][v >> 6] |= 1ull << (v & 63);
      ka[i] = min(5 - pl.beta[i], bound(b[i], 99)); if (ka[i] < 0) return true; }
    for (int i = 0; i < K; i++) for (int j = 0; j < i; j++) { Bits t; for (int z = 0; z < W; z++) t[z] = b[i][z] | b[j][z]; kk[i][j] = kk[j][i] = bound(t, 99); }
    vector<int> od; for (int i = 0; i < K; i++) if (ka[i] > 0) od.push_back(i); sort(od.begin(), od.end(), [&](int x, int y) { return ka[x] > ka[y]; });
    vector<int> suf(od.size() + 1, 0); for (int i = (int)od.size() - 1; i >= 0; i--) suf[i] = suf[i + 1] + ka[od[i]];
    if (suf[0] < need) return true;
    struct L { vector<int> need; vector<vector<int>> in; }; vector<L> ng; vector<vector<int>> by(K); // the pool, as conditions on the numbers of the places
    size_t seen = 0; bool alw = false;
    auto load = [&]() { for (; seen < NGP.size(); seen++) { const Nogood &g = NGP[seen]; L l; bool ok = true; for (size_t j = 0; j < g.v.size() && ok; j++) { const DInfo &d = dinfo(g.id[j]); ok = d.cnt >= g.v[j] - d.base; } if (!ok) continue;
        for (size_t j = 0; j < g.v.size() && ok; j++) { int nd = g.v[j]; vector<int> in; int mx = 0;
          for (int i = 0; i < K; i++) { double e = hypot(pl.M[i][0] - g.M[j][0], pl.M[i][1] - g.M[j][1]); if (e > g.R + R) continue;
            bool all = true; for (int c : pl.cell[i]) { bool y = in_d(*q[c], g.M[j], g.R); if (c < 4) nd -= y; else all &= y; } if (all && ka[i]) in.push_back(i), mx += ka[i]; }
          if (nd <= 0) continue; if (mx < nd) ok = false; else l.need.push_back(nd), l.in.push_back(in); }
        if (ok) { set<int> z; for (auto &x : l.in) z.insert(x.begin(), x.end()); for (int i : z) by[i].push_back(ng.size()); if (z.empty()) alw = true; ng.push_back(l); } } };
    load(); vector<int> nv(K, 0), fd; long cnt = 0; bool big = false;
    auto cov = [&](int at) { if (alw) return true; for (int li : by[at]) { auto &l = ng[li]; bool f = true; for (size_t j = 0; j < l.need.size() && f; j++) { int c = 0; for (int i : l.in[j]) c += nv[i]; f = c >= l.need[j]; } if (f) return true; } return false; };
    function<bool(size_t, int)> rec = [&](size_t i, int left) { // true: a vector that is not covered (or the limit)
      if (++cnt > PLN || (!(cnt & 1023) && now() > TEND + 1)) { big = true; return true; }
      if (alw || (i && nv[od[i - 1]] && cov(od[i - 1]))) return false; if (!left) { fd = nv; return true; } if (i == od.size() || suf[i] < left) return false;
      for (int k = min(left, ka[od[i]]); k >= 0; k--) { bool ok = true; for (size_t h = 0; h < i && ok; h++) if (nv[od[h]] && k) ok = nv[od[h]] + k <= kk[od[h]][od[i]];
        if (!ok) continue; nv[od[i]] = k; if (rec(i + 1, left - k)) return true; nv[od[i]] = 0; }
      return false; };
    bool open = false; int asks = 0; 
    while (true) {
      fill(nv.begin(), nv.end(), 0); if (!rec(0, need)) break; if (big) { PBIG++; open = true; break; }
      if (++asks > PLA || !ASKOK2()) { open = true; break; }
      if (!TO) start_server(); double t = wall(); PASK++; int kp = 0; for (int i = 0; i < K; i++) kp += fd[i] + pl.beta[i] > 0;
      fprintf(TO, "v %g %d", R, kp); for (int i = 0; i < K; i++) if (fd[i] + pl.beta[i] > 0) fprintf(TO, " %.9f %.9f %d", pl.M[i][0], pl.M[i][1], fd[i] + pl.beta[i]); fputc('\n', TO); fflush(TO);
      int m = 0; if (fscanf(FROM, "%d", &m) != 1) exit(3);
      for (int z = 0; z < m; z++) { Nogood g; int k; if (fscanf(FROM, "%lf %d", &g.R, &k) != 2) exit(3); for (int i = 0; i < k; i++) { double x, y; int c; if (fscanf(FROM, "%lf %lf %d", &x, &y, &c) != 3) exit(3); g.M.push_back({x, y}); g.v.push_back(c); } PNOG += add_ng(g, true); }
      TASK += wall() - t; if (!m) { open = true; if (getenv("TRACE")) { printf("OPENV R %g need %d:", R, need); for (int i = 0; i < K; i++) printf(" (%.4f,%.4f)%d+%d/%d", pl.M[i][0], pl.M[i][1], fd[i], pl.beta[i], ka[i]); puts(""); } break; }
      load(); nv = fd; bool cv = false; for (int i : od) cv = cv || cov(i); if (!cv) { open = true; break; } // cannot happen; safe
    }
    if (getenv("TRACE")) { int nn = 0; for (int i = 0; i < W; i++) nn += __builtin_popcountll(s[i]); printf("  place R %g K %d ka", R, K); for (int i : od) printf(" (%.3f,%.3f)%d", pl.M[i][0], pl.M[i][1], ka[i]); printf(" n %d ng %zu asks %d nodes %ld big %d open %d cpu %.2f\n", nn, ng.size(), asks, cnt, big, open, now() - c0); }
    if (!open) { PCL++; return true; }
    POPEN++; 
  }
  return false;
}
// ---------------- cap of the union of places (Lemma 62): the vertices of a few small discs, at most N of them together ----------------
static const int PC = getenv("PC") ? atoi(getenv("PC")) : 1, PCK = getenv("PCK") ? atoi(getenv("PCK")) : 14, PCA = getenv("PCA") ? atoi(getenv("PCA")) : 60; static long CCL = 0, CTRY = 0, CGOOD = 0, CASK = 0; static set<string> KSAT; static map<string, vector<Nogood>> KREF;
static bool ASKOK = true, PLON = true; static const double PBP = getenv("PBP") ? atof(getenv("PBP")) : .003; // place rules only for boxes with sides <= PBP
 static long QLEFT = 0; static const long PBQ = getenv("PBQ") ? atol(getenv("PBQ")) : 60; // questions for one box 
static const double ASKR = getenv("ASKR") ? atof(getenv("ASKR")) : .0111; static double SIDE; static const double BQF = getenv("BQF") ? atof(getenv("BQF")) : .75;
static bool ask_vec(double R, const vector<array<double, 2>> &M, const vector<int> &v) { // true: refuted; clauses go to the pool
  string q; char z[90]; int kp = 0; for (int c : v) kp += c > 0; snprintf(z, 90, "v %g %d", R, kp); q = z; for (size_t i = 0; i < v.size(); i++) if (v[i] > 0) snprintf(z, 90, " %.9f %.9f %d", M[i][0], M[i][1], v[i]), q += z;
  if (KSAT.count(q) || !ASKOK || R > ASKR || SIDE > R * BQF || --QLEFT < 0) return false; if (!TO) start_server(); double t = wall(); fprintf(TO, "%s\n", q.c_str()); fflush(TO); CASK++;
  int m = 0; if (fscanf(FROM, "%d", &m) != 1) exit(3);
  for (int y = 0; y < m; y++) { Nogood g; int k; if (fscanf(FROM, "%lf %d", &g.R, &k) != 2) exit(3); for (int i = 0; i < k; i++) { double a, b; int c; if (fscanf(FROM, "%lf %lf %d", &a, &b, &c) != 3) exit(3); g.M.push_back({a, b}); g.v.push_back(c); } PNOG += add_ng(g, true); }
  TASK += wall() - t; if (!m) KSAT.insert(q); return m > 0;
}
// SIDE: longest side of the box
static int capR(const array<double, 2> &m, double R) { double D = max(hypot(m[0], m[1]), hypot(m[0] - 1, m[1])) - 1e-7; return R < 1 / 90. || 17 * R < D ? 5 : 9 * R < D ? 6 : 3 * R < D ? 7 : 99; } // Lemma 58(d)
static bool place_cap(const Bits &s, int need, const vector<Cell> &C, const vector<int> &st, double R, int mode, bool &full) { // mode 1: questions allowed; full: the discs hold at least 9/10 of the vertices // adds a group to CG if a useful cap is found; true: added
  if (CG.size() >= 63) return false; double c0 = now(); CTRY++;
  struct V { double x, y; int c, w; }; vector<V> z; for (size_t i = 0; i < C.size(); i++) { int k = 0; for (int v = st[i]; v < st[i + 1]; v++) k += s[v >> 6] >> (v & 63) & 1; if (k) z.push_back({C[i].p.x.x[0], C[i].p.y.x[0], (int)i, k}); }
  vector<array<double, 2>> M; vector<int> beta; vector<vector<int>> cl; vector<char> used(z.size());
  auto place = [&](array<double, 2> m) { for (auto &o : M) if (hypot(o[0] - m[0], o[1] - m[1]) < 2.05 * R) return false;
    int bt = 0; for (int X = 0; X < 4; X++) bt += in_d(B[X], m, R); vector<int> c; for (size_t j = 0; j < z.size(); j++) if (!used[j] && fabs(z[j].x - m[0]) < R && fabs(z[j].y - m[1]) < R && in_d(C[z[j].c].p, m, R)) c.push_back(j);
    if (c.empty() && !bt) return false; for (int j : c) used[j] = 1; M.push_back(m); beta.push_back(bt); cl.push_back(c); return true; };
  auto snap = [&](double x, double y) { array<double, 2> m{round(x / (R / 5)) * (R / 5), round(y / (R / 5)) * (R / 5)}; if (m[1] == 0) m[1] = 0; return m; };
  place({0, 0}); place({1, 0}); for (int X = 2; X < 4; X++) place(snap(B[X].x.x[0], B[X].y.x[0]));
  while ((int)M.size() < PCK) { double b = 0; array<double, 2> bm{0, 0}; 
    for (size_t i = 0; i < z.size(); i++) if (!used[i]) { array<double, 2> m = snap(z[i].x, z[i].y); bool ok = true; for (auto &o : M) ok = ok && hypot(o[0] - m[0], o[1] - m[1]) >= 2.05 * R; if (!ok) continue;
      double w = 0; for (size_t j = 0; j < z.size(); j++) if (!used[j]) { double e = hypot(z[j].x - m[0], z[j].y - m[1]); if (e < .9 * R) w += z[j].w * (1 - .3 * e / R); } if (w > b) b = w, bm = m; }
    if (b < 2.5 || !place(bm)) break; }
  int K = M.size(); vector<Bits> b(K); vector<int> ka(K), id; Bits un; un.fill(0); int cnt = 0;
  for (int i = 0; i < K; i++) { b[i].fill(0); for (int j : cl[i]) for (int v = st[z[j].c]; v < st[z[j].c + 1]; v++) if (s[v >> 6] >> (v & 63) & 1) b[i][v >> 6] |= 1ull << (v & 63), cnt++; for (int j = 0; j < W; j++) un[j] |= b[i][j]; ka[i] = max(0, min(capR(M[i], R) - beta[i], bound(b[i], 99))); }
  { int al = 0; for (auto &q : z) al += q.w; static const double FQ = getenv("FQ") ? atof(getenv("FQ")) : .9; full = cnt >= FQ * al; } int tot = min(need, bound(un, 99)); if (tot < 3) return false; struct QS { bool old; ~QS() { ASKOK = old; } } qs{ASKOK}; ASKOK = ASKOK && mode && full;
  vector<vector<int>> kk(K, vector<int>(K)); for (int i = 0; i < K; i++) for (int j = 0; j < i; j++) { Bits t; for (int y = 0; y < W; y++) t[y] = b[i][y] | b[j][y]; kk[i][j] = kk[j][i] = bound(t, 99); }
  vector<int> od; for (int i = 0; i < K; i++) if (ka[i] > 0) od.push_back(i); sort(od.begin(), od.end(), [&](int x, int y) { return ka[x] > ka[y]; });
  vector<int> suf(od.size() + 1, 0); for (int i = (int)od.size() - 1; i >= 0; i--) suf[i] = suf[i + 1] + ka[od[i]];
  struct L { vector<int> need; vector<vector<int>> in; }; vector<L> ng; vector<vector<int>> by(K); bool alw = false; size_t seen = 0;
  auto load = [&]() { for (; seen < NGP.size(); seen++) { const Nogood &g = NGP[seen]; L l; bool ok = true; for (size_t j = 0; j < g.v.size() && ok; j++) { const DInfo &d = dinfo(g.id[j]); ok = d.cnt >= g.v[j] - d.base; } if (!ok) continue;
      for (size_t j = 0; j < g.v.size() && ok; j++) { int nd = g.v[j], mx = 0; vector<int> in; for (int X = 0; X < 4; X++) nd -= in_d(B[X], g.M[j], g.R);
        if (nd > 0) for (int i = 0; i < K; i++) if (ka[i] && hypot(M[i][0] - g.M[j][0], M[i][1] - g.M[j][1]) < g.R + R) { bool all = true; for (int c : cl[i]) if (!in_d(C[z[c].c].p, g.M[j], g.R)) { all = false; break; } if (all) in.push_back(i), mx += ka[i]; }
        if (nd <= 0) continue; if (mx < nd) ok = false; else l.need.push_back(nd), l.in.push_back(in); }
      if (ok) { set<int> y; for (auto &x : l.in) y.insert(x.begin(), x.end()); for (int i : y) by[i].push_back(ng.size()); if (y.empty()) alw = true; ng.push_back(l); } } };
  load(); vector<int> nv(K, 0); long nn = 0; int N = min(tot, suf[0]), asks = 0; bool stop = false;
  auto cov = [&](int at) { if (alw) return true; for (int li : by[at]) { auto &l = ng[li]; bool f = true; for (size_t j = 0; j < l.need.size() && f; j++) { int c = 0; for (int i : l.in[j]) c += nv[i]; f = c >= l.need[j]; } if (f) return true; } return false; };
  function<bool(size_t, int)> rec = [&](size_t i, int left) { if (++nn > PLN / 4) return true; if (alw || (i && nv[od[i - 1]] && cov(od[i - 1]))) return false; if (!left) return true; if (i == od.size() || suf[i] < left) return false;
    for (int k = min(left, ka[od[i]]); k >= 0; k--) { bool ok = true; for (size_t h = 0; h < i && ok; h++) if (nv[od[h]] && k) ok = nv[od[h]] + k <= kk[od[h]][od[i]]; if (!ok) continue; nv[od[i]] = k; if (rec(i + 1, left - k)) return true; nv[od[i]] = 0; } return false; };
  const int N0 = N;
  while (N > 0 && !stop) { fill(nv.begin(), nv.end(), 0); nn = 0; if (!rec(0, N)) { N--; continue; } if (nn > PLN / 4 || ++asks > PCA) { stop = true; break; }
    vector<int> v(K); for (int i = 0; i < K; i++) v[i] = nv[i] + beta[i]; if (!ask_vec(R, M, v)) stop = true; else { load(); bool c = false; for (int i : od) c = c || cov(i); if (!c) stop = true; } }
  if (getenv("TRACE")) printf("  pcap R %g K %d verts %d cap %d of %d (kappa %d) asks %d cpu %.2f\n", R, K, cnt, N, N0, suf[0], asks, now() - c0);
  if (N >= N0) return false;
  int k = CG.size(); int cur = bound(s, 99); vector<Bits> save(OW, OW + k); Cap g{5, 0, 0, N, 0, 0, 0}; CG.push_back(g); cp[k] = N; TM[k] = BC[k] = 0; R4[k].fill(0); R5[k].fill(0); IN[k] = OW[k] = un; CGOOD++;
  for (int h = 0; h < k; h++) for (int i = 0; i < W; i++) OW[h][i] &= ~un[i];
  if (bound(s, 99) >= cur) { for (int h = 0; h < k; h++) OW[h] = save[h]; OW[k].fill(0); }
  for (int v = 0; v < n; v++) if (un[v >> 6] >> (v & 63) & 1) gm[v] |= 1ull << k;
  return true;
}
static bool ASKOK2() { return ASKOK && SIDE <= PBX && --QLEFT >= 0; }
char FAIL='?'; bool PERLAB = false; // PERLAB: the limit of time TEND is set again for each partition of the base distances (last try; strength only)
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
      if (l < .0004) return false;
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
    if (n >= MAXN) { if (DUMP) puts("MAXN"); FAIL='M'; return false; }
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
    DCI = &ci; DCT = &ct; DC = &C; ACT.clear(); STK.clear();
    if (VC) { new_level(); for (size_t k = 0; k < NGP.size(); k++) activate(k); if (ng_prop(s)) return true; }
    DEAD = false;
    add_discs(C, st, s, need);
    if (DEAD) return true;
    add_unions(C, st, s);
    if (DEAD) return true;
    if (DUMP) printf("  bound %d", bound(s, 99)); if (OPT) optown(s, OPT, need); if (DUMP) printf("  opt %d t %.3f\n", bound(s, 99), TOPT);
    vector<int> D;
    LEV++;
    bool skip = false;
    if (CLUS && PRE) { // first without case distinctions
      long n0 = 0, n1 = 0;
      for (int i = 0; i < W; i++) n0 += __builtin_popcountll(s[i]);
      if (eliminate(s, need, 1000)) return true;
      if (OPT) while (true) { int c = 0, d = 0, b0 = bound(s, 99); for (int i = 0; i < W; i++) c += __builtin_popcountll(s[i]); if (optown(s, OPT, need) >= b0) break; if (eliminate(s, need, 1000)) return true; for (int i = 0; i < W; i++) d += __builtin_popcountll(s[i]); if (d > .98 * c) break; }
      for (int i = 0; i < W; i++) n1 += __builtin_popcountll(s[i]);
      if (now() > TEND) return false;
      if (w > wmin && (LEV < BL || n1 < FR * n0)) skip = true;
    }
    if (ST1 && LEV >= STL) { int c = 0; for (int i = 0; i < W; i++) c += __builtin_popcountll(s[i]); if (elimS(s, need, ST1, c < ST2N, 3)) return true; if (DUMP) { int d = 0; for (int i = 0; i < W; i++) d += __builtin_popcountll(s[i]); printf("  elimS %d -> %d bound %d t %.2f\n", c, d, bound(s, 99), TST); } if (now() > TEND) return false; }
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
    if (PL && PLON && (w <= PLW || w <= wmin) && place_rule(s, need, C, st)) return true;
    if (PC) { bool ch = false; static const vector<double> RL = [] { vector<double> v; const char *e = getenv("RL"); string z = e ? e : ".0555,.028,.0108,.005"; stringstream q(z); double x; char c; while (q >> x) { v.push_back(x); q >> c; } return v; }(); bool asked = false; double rs = 9; for (double r : RL) if (r > 1.3 * SIDE) rs = min(rs, max(r, .0108)); // questions with the radius rs that fits the box, larger ones only at the last length
      for (int i = (int)RL.size() - 1; i >= 0; i--) { double r = RL[i]; if (!(r > .0111 ? SIDE <= r && w < .9 * r : SIDE <= r && w < 1.5 * r)) continue; bool full = false; int md = !asked && r >= rs * .999 && (r < rs * 1.001 || w <= wmin); ch |= place_cap(s, need, C, st, r, md, full); if (md && full) asked = true; } if (ch && eliminate(s, need, 1000)) { CCL++; return true; } if (ch && getenv("TRACE")) printf("  after caps bound %d\n", bound(s, 99)); }
    if (now() > TEND) return false;
    if (w <= wmin || n > NBIG) { // with many vertices the search is tried at once; if it finds a set, the cells are halved further
      nodes = 0;
      LIMIT = false;
      DCI = &ci; DCT = &ct; DC = &C;
      SPON = false;
      if (SPOT)
        for (int sg = 0; sg < min(NSPQ, (int)SPQ.size()) && !SPON; sg++) {
          SPON = true;
          for (int X = 0; X < 4; X++) SPON = SPON && in_spots(B[X], sg);
          if (SPON) { INS.assign(n, 0); for (int v = 0; v < n; v++) INS[v] = in_spots(C[ci[v]].p, sg); }
        }
      if (DUMP) { for (size_t g = 0; g < CG.size(); g++) { Bits o; int c = 0, c2 = 0; for (int i = 0; i < W; i++) c += __builtin_popcountll(o[i] = s[i] & OW[g][i]), c2 += __builtin_popcountll(s[i] & IN[g][i]); vector<Bits> sv; if (c) { Bits t = s; for (int i = 0; i < W; i++) t[i] = o[i]; int b = bound(t, 99); printf("  G%zu kind %d X%d Y%d u %.4f %.4f eta %.4f cap %d own %d in %d contributes %d\n", g, CG[g].kind, CG[g].X, CG[g].Y, CG[g].u, CG[g].v, CG[g].eta, cp[g], c, c2, b); } }

        map<pair<int, int>, int> q; for (int v = 0; v < n; v++) if (s[v >> 6] >> (v & 63) & 1) q[{(int)lround(C[ci[v]].p.x.x[0] * 100), (int)lround(C[ci[v]].p.y.x[0] * 100)}]++;
        for (auto &z : q) printf("  at %.2f %.2f: %d\n", z.first.first / 100., z.first.second / 100., z.second);
      }
      LEAF = 0, FND = false; out.fill(0);
      leaves(D, 0, s, need, true, out);
      bool fnd = FND;
      if (DUMP) printf("search: %s nodes %ld n %d cells %d bound %d\n", LIMIT ? "LIMIT" : fnd ? "FOUND" : "none", nodes, n, m, bound(s, 99)), fflush(stdout);
      if (!fnd) return true;
      if (w <= wmin || now() > TEND) { FAIL = LIMIT ? 'L' : 'F'; if (LIMIT) ask_cap(s); return false; }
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
//     r in [1/46,1], mu in [0,51/32] (reflection in ab), del in [0,51/32] (exchange of c and d);  51/32 > pi/2.
// chart 2:  r, al, be:  c = r(cos al, sin al), d = (1 - r cos be, r sin be);  al >= |be| (reflections, exchange of c and d).
// chart 3 (|cd| <= 1/32):  y, ph, del:  c = (1/2+u,y), d = c + del(cos ph, sin ph), u = del(del - cos ph + 2y sin ph)/(2 - 2 del cos ph) from |ca| = |db|;
//     y in [-1/32,.875], ph in [0,101/32], del in [0,1/32];  101/32 > pi.
const double ONE = 1048576, TOP = 15 / 16.;
const int U20 = 1 << 20;
struct Box {
  long a[6];
};
const long KD = 96; int CHART = 1; const int NOBAN = 1;
bool ABOVE = false; // ABOVE: chart 1, r >= 15/16
A VAL[6];           // squares of |ab|, |ac|, |ad|, |bc|, |bd|, |cd|
double RHI2;
char WHY;                                      // upper bound of the square of the common radius in the box; letter for the output line
// XF.on (only inside part(), chart 4): b is a box in coordinates y, the parameters are x = x0 + T y.  XV: the parameters as Taylor models.
struct Shear { bool on; double x0[3], T[3][3]; Box orig; }; static Shear XF{}; static A XV[3];
static bool set_base(const Box &b, bool mu0) { // false: outside the region
  A v[3];
  for (int i = 0; i < 3; i++) {
    double p = b.a[2 * i] / ONE, q = b.a[2 * i + 1] / ONE;
    v[i] = con((p + q) / 2);
    v[i].x[1 + i] = (q - p) / 2;
  }
  if (XF.on) { A y[3] = {v[0], v[1], v[2]}; for (int i = 0; i < 3; i++) { v[i] = con(XF.x0[i] / ONE) + y[i]; for (int j = 0; j < 3; j++) if (j != i && XF.T[i][j] != 0) v[i] = v[i] + XF.T[i][j] * y[j]; } }
  for (int i = 0; i < 3; i++) XV[i] = v[i];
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
    if (hi(VAL[i]) < RHO * RHO) {
      WHY = 'N';
      return false;
    } // c or d within RHO of a or b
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
  if (false) {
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
// part: the partition f of the base distances in the box b0.  With PSUB > 0 (chart 4) the box is first made smaller: a slice in which an equality of f is certainly false, or that is
// outside the region, contains no position in question with this partition.  If the search fails, the box is halved for this partition only.  Each position with this partition stays in one of the boxes.
const int PSUB = getenv("PSUB") ? atoi(getenv("PSUB")) : 0; static double LS1 = 0, LS2 = 0, LS3 = 0;
static int eqs(const int *f, A *D) { int n = 0; for (int i = 1; i < 6; i++) for (int j = 0; j < i; j++) if (f[i] == f[j] && !(i == 5 && j == 1)) { bool first = true; for (int h = j + 1; h < i; h++) first &= f[h] != f[i]; if (first && n < 5) D[n++] = VAL[i] - VAL[j]; } return n; } // the equalities of f as differences that are 0
// shear: coordinates y for the partition f in the box b (after contraction), in which the solved parameters do not depend on the free ones to first order.  Any T is correct: the y-box covers b.
static const int SHR = getenv("SHR") ? atoi(getenv("SHR")) : 1;
static bool shear(Box &b, const int *f) { if (!SHR || !set_base(b, false)) return false; A D[5]; int n = eqs(f, D), np = 0, pv[3], pr[3]; double g[5][3], h[3]; bool us[3] = {}, ur[5] = {}; if (!n) return false;
  for (int i = 0; i < 3; i++) h[i] = (b.a[2 * i + 1] - b.a[2 * i]) / ONE / 2; for (int e = 0; e < n; e++) for (int i = 0; i < 3; i++) g[e][i] = D[e].x[1 + i] / h[i];
  while (np < 2) { double m = .1; int e0 = -1, i0 = 0; for (int e = 0; e < n; e++) if (!ur[e]) for (int i = 0; i < 3; i++) if (!us[i] && fabs(g[e][i]) > m) m = fabs(g[e][i]), e0 = e, i0 = i; if (e0 < 0) break;
    double q = g[e0][i0]; for (int i = 0; i < 3; i++) g[e0][i] /= q; for (int e = 0; e < n; e++) if (e != e0) { double z = g[e][i0]; for (int i = 0; i < 3; i++) g[e][i] -= z * g[e0][i]; } us[i0] = ur[e0] = true; pv[np] = i0; pr[np++] = e0; }
  if (!np) return false; XF.orig = b; Box y; for (int i = 0; i < 3; i++) { XF.x0[i] = (b.a[2 * i] + b.a[2 * i + 1]) / 2; for (int j = 0; j < 3; j++) XF.T[i][j] = i == j; y.a[2 * i] = b.a[2 * i] - (long)XF.x0[i]; y.a[2 * i + 1] = b.a[2 * i + 1] - (long)XF.x0[i]; }
  for (int p = 0; p < np; p++) { double w = 0; for (int j = 0; j < 3; j++) if (!us[j]) { double t = -g[pr[p]][j]; XF.T[pv[p]][j] = t; w += fabs(t) * max(labs(y.a[2 * j]), labs(y.a[2 * j + 1])); } long z = (long)ceil(w * (1 + 1e-9)) + 1; y.a[2 * pv[p]] -= z; y.a[2 * pv[p] + 1] += z; }
  b = y; XF.on = true; return true; }
static bool nopos(const Box &b, const int *f, bool &why) { try { if (!set_base(b, false)) return true; } catch (RangeErr &) { return false; } why = true;
  if (XF.on) for (int i = 0; i < 3; i++) if (lo(XV[i]) > XF.orig.a[2 * i + 1] / ONE || hi(XV[i]) < XF.orig.a[2 * i] / ONE) return true; // no point of the box in question
  A D[5]; int nd = eqs(f, D); // linear combinations of the equalities, one box variable eliminated
  for (int i = 0; i < nd; i++) for (int j = 0; j < i; j++) for (int k = 1; k < 4; k++) { const A &p = fabs(D[i].x[k]) < fabs(D[j].x[k]) ? D[i] : D[j], &q = &p == &D[i] ? D[j] : D[i]; if (q.x[k] == 0) continue; if (!zero(p - (p.x[k] / q.x[k]) * q)) return true; }
  for (int i = 1; i < 6; i++) for (int j = 0; j < i; j++) if (f[i] == f[j] && !(i == 5 && j == 1) && !same(VAL[i], VAL[j])) return true; return false; }
static bool contract(Box &b, const int *f) { bool w; if (nopos(b, f, w)) return false; bool ch = true; for (int it = 0; it < 40 && ch; it++) { ch = false;
    for (int i = 0; i < 3; i++) for (int e = 0; e < 2; e++) for (int k = 7; k > 0; k--) { long L = b.a[2 * i + 1] - b.a[2 * i], c = L * k / 8; if (c < 1 || L - c < 2) continue; Box o = b, r = b;
      if (e) o.a[2 * i] = r.a[2 * i + 1] = b.a[2 * i + 1] - c; else o.a[2 * i + 1] = r.a[2 * i] = b.a[2 * i] + c;
      if (nopos(o, f, w)) { b = r; ch = true; break; } } }
  return true; }
#ifdef GEOT
static double GX[3]; static long GHIT, GLEAF, GBAD; static int GDEP;
static bool impossible_g(const Box &b, int dep, double r0, double r1) { GLEAF++; double y[3]; for (int i = 0; i < 3; i++) y[i] = GX[i] * ONE;
  if (XF.on) { for (int i = 0; i < 3; i++) y[i] -= XF.x0[i]; double z[3] = {y[0], y[1], y[2]}; for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (j != i) z[i] -= XF.T[i][j] * y[j]; for (int i = 0; i < 3; i++) y[i] = z[i]; }
  bool in = true; for (int i = 0; i < 3; i++) in &= y[i] >= b.a[2 * i] && y[i] <= b.a[2 * i + 1];
  if (in) { GHIT++; if (GX[0] < r0 || GX[0] > r1) GBAD++; double e[3]; for (int i = 0; i < 3; i++) e[i] = (y[i] - (b.a[2 * i] + b.a[2 * i + 1]) / 2.) / ((b.a[2 * i + 1] - b.a[2 * i]) / 2.);
    auto ok = [&](const A &a, double v) { double z = a.x[0]; for (int i = 0; i < 3; i++) z += a.x[1 + i] * e[i]; if (fabs(z - v) > a.x[6] + 1e-13) GBAD++; };
    double r = GX[0], cx = r * cos(GX[1]), cy = r * sin(GX[1]), dx = cx + r * cos(GX[2]), dy = cy + r * sin(GX[2]); ok(B[2].x, cx); ok(B[2].y, cy); ok(B[3].x, dx); ok(B[3].y, dy); ok(VAL[2], dx * dx + dy * dy); ok(VAL[3], (cx - 1) * (cx - 1) + cy * cy); ok(VAL[4], (dx - 1) * (dx - 1) + dy * dy); ok(VAL[5], r * r); ok(VAL[1], r * r); }
  return dep >= GDEP || rnd(3) == 0; }
#define impossible(n, w) impossible_g(b, dep, CR[0], CR[1])
#endif
static bool part(const Box &b0, const int *f, int need, double seconds, int dep) {
            Box b = b0; double wmin = getenv("WMIN") ? atof(getenv("WMIN")) : 0; const int same1 = CHART == 1 ? 2 : CHART >= 4 ? 5 : 4;
            struct SV { double s; bool a, p; int d; SV(int d) : s(SIDE), a(ASKOK), p(PLON), d(d) {} ~SV() { SIDE = s; ASKOK = a; PLON = p; if (!d) XF.on = false; } } sv(dep); static double CR[2]; // CR: range of r of the whole box for this partition
            if (PSUB) { if (CHART != 4) throw RangeErr(); if (!contract(b, f)) return true; if (!dep) { CR[0] = b.a[0] / ONE, CR[1] = b.a[1] / ONE; if (shear(b, f) && !contract(b, f)) return true; } double g = 0; for (int i = 0; i < 6; i += 2) g = max(g, (b.a[i + 1] - b.a[i]) / ONE); SIDE = g; PLON = g <= PBP; if (!PERLAB) seconds = g < .0005 ? LS3 : g < .004 ? LS2 : LS1; }
            for (int i = 0; i < 3; i++) wmin = max(wmin, (b.a[2 * i + 1] - b.a[2 * i]) / ONE * .5);
            if (PSUB) { if (!set_base(b, false)) return true; COIN.clear(); coin_set(CR[0], CR[1]); set_bans(); }
            set_base(b, false);
            bool ok = true, mu0 = CHART == 1 && f[3] == f[4];
            int mx = 0;
            if (mu0) {
              if (b.a[2] > 0) return true;
              if (!set_base(b, true)) return true;
            } // |bc| = |bd| only for mu = 0
            for (int i = 1; i < 6 && ok; i++) {
              if (f[i] > mx + 1) ok = false;
              mx = max(mx, f[i]);
              for (int j = 0; j < i && ok; j++)
                if (f[i] == f[j] && i != same1 && !(mu0 && i == 4 && j == 3)) ok = same(VAL[i], VAL[j]);
            }
            if (!ok) return true;
            if (f[3] == f[4] && banned(0, VAL[3])) return true; // c, d themselves have a forbidden common radius
            if (CHART > 1 && f[2] == f[3] && banned(1, VAL[2], CROWD >= 0)) return true;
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
            if (!g.ok(d, 4)) return true;
            if (!PSUB) { if (PERLAB) TEND = now() + seconds; return impossible(need, wmin); }
            double t1 = now(); bool cl = false; const bool q2 = SIDE <= ASKR * BQF && !getenv("NOASK"); 
            for (int ps = 0; ps < (q2 ? 2 : 1) && !cl; ps++) { ASKOK = ps; QLEFT = PBQ; TEND = now() + seconds; cl = impossible(need, wmin); }
            if (getenv("PTRACE")) printf("PART %d%d%d%d%d%d dep %d box %ld %ld %ld %ld %ld %ld sides %ld %ld %ld %s %c %.2f\n", f[0], f[1], f[2], f[3], f[4], f[5], dep, b.a[0], b.a[1], b.a[2], b.a[3], b.a[4], b.a[5], b.a[1] - b.a[0], b.a[3] - b.a[2], b.a[5] - b.a[4], cl ? "closed" : "open", FAIL, now() - t1);
            if (cl) return true; if (dep >= PSUB) return false;
            { double r = CR[1], w[3] = {(b.a[1] - b.a[0]) / ONE, (b.a[3] - b.a[2]) / ONE * r, (b.a[5] - b.a[4]) / ONE * r}; int i = max_element(w, w + 3) - w; if (w[i] < 3e-6 || b.a[2 * i + 1] - b.a[2 * i] < 2) return false;
              long m = (b.a[2 * i] + b.a[2 * i + 1]) / 2; Box c = b, e = b; c.a[2 * i + 1] = m; e.a[2 * i] = m; return part(c, f, need, seconds, dep + 1) && part(e, f, need, seconds, dep + 1); }
}
#undef impossible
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
            if (!part(b, f, need, seconds, 0)) return false;
          }
  WHY = 'C';
  return true;
}

static bool closed(const Box &b, int need, double seconds) { try { return closed0(b, need, seconds); } catch (RangeErr &) { return false; } } // out of range: not closed

// edge_search CHART K PART PARTS OUT.  Environment: ORDER or PAIRF, MINCD (rules, written to the P line); WMIN, SECS, SEC2, SEC3, SEC4, NODES, MINW, MAXO, MIDD, NBR, PRE, BL, FR,
// NBIG (strength and limits only, no influence on correctness).  -DBOXES: reads boxes from stdin instead, see below.
static const bool ASK1 = getenv("ASK1") != 0, NOASK2 = getenv("NOASK") != 0;
static bool outside(const Box &b) { try { return !set_base(b, false); } catch (RangeErr &) { return false; } }
static const int SHAVE = getenv("SHAVE") ? atoi(getenv("SHAVE")) : 1;
static bool shave(const Box &b, Box &off, Box &rest) { // the largest slice (k/8 of a side, integer cut) that is outside the region
  if (!SHAVE || outside(b)) return false; double bs = 0;
  for (int i = 0; i < 3; i++) for (int e = 0; e < 2; e++) for (int k = 7; k > bs * 8 && k > 0; k--) {
    long L = b.a[2 * i + 1] - b.a[2 * i], c = L * k / 8; if (c < 1 || c >= L) continue; Box o = b, r = b;
    if (e) o.a[2 * i] = r.a[2 * i + 1] = b.a[2 * i + 1] - c; else o.a[2 * i + 1] = r.a[2 * i] = b.a[2 * i] + c;
    if (outside(o)) { bs = k / 8.; off = o; rest = r; break; } }
  return bs > 0;
}
static bool try_box(const Box &b, double sec, double &used) { // both ownership rules are valid; questions to the SAT server only if both fail (small boxes)
  double t0 = now(), g = 0; for (int i = 0; i < 6; i += 2) g = max(g, (b.a[i + 1] - b.a[i]) / ONE);
  SIDE = g; PLON = g <= PBP; QLEFT = PBQ; bool cl = false; for (int ps = 0; ps < (PC && !PSUB && !NOASK2 && g <= ASKR * BQF ? 2 : 1) && !cl; ps++) { ASKOK = ps || ASK1; OWN = true; cl = closed(b, FURTHER, sec); if (!cl && !OPT) { OWN = false; cl = closed(b, FURTHER, sec); OWN = true; } }
  used = now() - t0; return cl;
}
static double env(const char *n, double d) { return getenv(n) ? atof(getenv(n)) : d; }
#ifdef GEOT
int main() { init(); CHART = 4; if (!PSUB) return 2; const int FS[7][6] = {{0,1,2,2,1,1},{0,1,2,2,3,1},{0,1,2,3,3,1},{0,1,1,2,2,1},{0,1,1,2,3,1},{0,1,2,3,1,1},{0,1,2,3,4,1}}; long T = 0, miss = 0, per[7] = {}; mt19937_64 g(5); auto U = [&]() { return (g() >> 11) * 0x1p-53; };
  auto val = [](const double *x, double *V) { double r = x[0], cx = r * cos(x[1]), cy = r * sin(x[1]), dx = cx + r * cos(x[2]), dy = cy + r * sin(x[2]); V[0] = 1; V[1] = V[5] = r * r; V[2] = dx * dx + dy * dy; V[3] = (cx - 1) * (cx - 1) + cy * cy; V[4] = (dx - 1) * (dx - 1) + dy * dy; };
  for (int it = 0; it < 400000; it++) { const int *f = FS[it % 7]; double x[3] = {.03 + .97 * U(), 1.59 * U(), 6.3 * (U() - .5)}; if (it % 3 == 0) x[0] = .57735 + .02 * (U() - .5), x[1] = .5236 + .02 * (U() - .5), x[2] = -1.5708 + .04 * (U() - .5);
    vector<pair<int, int>> E; for (int i = 1; i < 5; i++) for (int j = i - 1; j > 0; j--) if (f[i] == f[j]) { E.push_back({i, j}); break; }
    double V[6]; for (int k = 0; k < 60; k++) { double Vn[6]; val(x, V); for (auto &e : E) { val(x, V); double d = V[e.first] - V[e.second], gr[3], n2 = 0; for (int i = 0; i < 3; i++) { double y[3] = {x[0], x[1], x[2]}; y[i] += 1e-7; val(y, Vn); gr[i] = (Vn[e.first] - Vn[e.second] - d) / 1e-7; n2 += gr[i] * gr[i]; } if (n2 < 1e-9) break; for (int i = 0; i < 3; i++) x[i] -= d * gr[i] / n2; } }
    val(x, V); bool ok = x[0] > 2 / 96. && x[0] < 1 && x[1] >= 0 && x[1] < 1.59 && fabs(x[2]) < 3.15; for (auto &e : E) ok &= fabs(V[e.first] - V[e.second]) < 1e-14; for (int i = 1; i < 6; i++) ok &= V[i] < 1 && (i == 5 || V[i] > RHO * RHO); if (!ok) continue;
    Box b; for (int i = 0; i < 3; i++) { double w = 32768 / pow(2, (it / 7) % 13); long l = floor(x[i] * ONE - w * U()); b.a[2 * i] = l; b.a[2 * i + 1] = max<long>(l + 2, ceil(l + w)); if (x[i] * ONE > b.a[2 * i + 1] || x[i] * ONE < l) ok = false; } if (!ok) continue;
    for (int i = 0; i < 3; i++) GX[i] = x[i]; GHIT = 0; GDEP = 4; T++; per[it % 7]++; int mx = 0; for (int i = 0; i < 6; i++) mx = max(mx, f[i]); part(b, f, 11, 1, 0); if (!GHIT) miss++; }
  printf("geot: positions %ld (", T); for (int i = 0; i < 7; i++) printf("%ld ", per[i]); printf(") boxes %ld lost %ld wrong enclosures %ld\n", GLEAF, miss, GBAD); return miss || GBAD; }
#define main main0
#elif defined UNIT // random graphs with random groups and caps: elimS, optown, search against brute force
static int UG, uc[64]; static bool umem[64][64], uad[64][64];
static bool ubr(int v, int need, vector<int> &ch, int forced, u64 al) { if (need <= 0) return forced < 0 || find(ch.begin(), ch.end(), forced) != ch.end(); if (n - v < need) return false;
  if (al >> v & 1) { bool ok = true; for (int x : ch) ok = ok && uad[x][v]; for (int g = 0; g < UG && ok; g++) if (umem[g][v]) { int c = 1; for (int x : ch) c += umem[g][x]; ok = c <= uc[g]; }
    if (ok) { ch.push_back(v); bool r = ubr(v + 1, need - 1, ch, forced, al); ch.pop_back(); if (r) return true; } }
  return v != forced && ubr(v + 1, need, ch, forced, al); }
static bool uex(int need, int forced, u64 al) { vector<int> ch; return ubr(0, need, ch, forced, al); }
int main() { init(); long bad = 0, T = 0, yes = 0, rm = 0, cl = 0; for (int it = 0; it < 6000; it++) { n = 6 + rnd(13); W = n / 64 + 1; UG = 2 + rnd(6); int need = 2 + rnd(5), den = 30 + rnd(65); CG.assign(UG, Cap{0, 0, 0, 0, 0, 0, 0}); Bits s; s.fill(0); STK.clear(); ACT.clear(); TEND = now() + 100; NODES = 1000000000; nodes = 0; LIMIT = false;
    for (int g = 0; g < 64; g++) OW[g].fill(0), IN[g].fill(0); for (int v = 0; v < n; v++) AD[v].fill(0), gm[v] = 0, s[0] |= 1ull << v;
    for (int v = 0; v < n; v++) for (int w = 0; w < v; w++) if ((uad[v][w] = uad[w][v] = rnd(100) < den)) AD[v][0] |= 1ull << w, AD[w][0] |= 1ull << v;
    for (int g = 0; g < UG; g++) { cp[g] = CG[g].cap = uc[g] = 1 + rnd(4); for (int v = 0; v < n; v++) umem[g][v] = rnd(100) < 35; }
    for (int v = 0; v < n; v++) { bool a = false; for (int g = 0; g < UG; g++) a |= umem[g][v]; if (!a) umem[rnd(UG)][v] = true; int first = -1; for (int g = 0; g < UG; g++) if (umem[g][v]) { IN[g][0] |= 1ull << v; gm[v] |= 1ull << g; if (first < 0) first = g; } OW[first][0] |= 1ull << v; }
    bool ex = uex(need, -1, s[0]); yes += ex; T++; optown(s, 30, need); if (bound(s, 99) < need && ex) bad++, puts("optown");
    Bits z = s; bool c = elimS(z, need, 6, it & 1, 3); cl += c; if (c && ex) bad++, puts("elimS"); if (!c) for (int v = 0; v < n; v++) if (!(z[0] >> v & 1)) { rm++; if (uex(need, v, s[0])) bad++, puts("elimS vertex"); }
    bool f = search(s, need); if (f != ex) bad++, printf("search %d %d\n", f, ex); for (int g = 0; g < UG; g++) if (cp[g] != uc[g]) bad++, puts("cp"); }
  printf("unit: %ld cases, %ld with a set, %ld closed by elimS, %ld vertices removed and checked, wrong %ld\n", T, yes, cl, rm, bad); return bad > 0; }
#define main main0
#endif
int main(int argc, char **argv) {
#ifndef BOXES
  if (argc != 6) { puts("usage: edge_search CHART K PART PARTS OUT"); return 2; }
#endif
  if (const char *fn = getenv("POOL")) { if (FILE *f = fopen(fn, "r")) { Nogood g; int k; while (fscanf(f, "%lf %d", &g.R, &k) == 2) { g.M.clear(); g.v.clear(); bool ok = true; while (k-- && ok) { double x, y; int c; ok = fscanf(f, "%lf %lf %d", &x, &y, &c) == 3; g.M.push_back({x, y}); g.v.push_back(c); } if (!ok) break; add_ng(g, false); } fclose(f); } NGF = fopen(fn, "a"); }
  setvbuf(stdout, NULL, _IOLBF, 0); init(); init_r15(); CHART = atoi(argv[1]); if (CHART != 1 && CHART != 2 && CHART != 4) { puts("chart 4, 1 or 2"); return 2; }
  if ((CHART == 4) != (getenv("ORDER") != 0) || (CHART == 4) == (PAIRF == 7)) { puts("ORDER belongs to chart 4, PAIRF=7 to charts 1 and 2"); return 2; }
  const double S1 = env("SECS", .25), S2 = env("SEC2", 1), S3 = env("SEC3", 10), MINW = env("MINW", 6e-6); NODES = (long)env("NODES", 1e8); LS1 = S1, LS2 = S2, LS3 = S3; const double S4 = env("SEC4", 300); const long MAXO = (long)env("MAXO", 8);
  const long H = U20 / 32, NJ = 51, K0 = CHART == 4 ? -101 * H : CHART == 2 ? -101 * H / 2 : 0, K1 = CHART == 4 ? 101 * H : CHART == 2 ? 101 * H / 2 : 51 * H;
  vector<Box> st; long nc = 0, no = 0; double t0 = now(), used;
#ifdef BOXES // edge_search CHART CAP < lines "i0 i1 j0 j1 k0 k1": each box is subdivided for at most CAP seconds; prints cpu, closed share of the volume, leaves (measurement)
  double cap = atof(argv[2]); Box q;
  while (scanf("%ld %ld %ld %ld %ld %ld", q.a, q.a + 1, q.a + 2, q.a + 3, q.a + 4, q.a + 5) == 6) {
    double t1 = now(), done = 0; long lv = 0, tries = 0, gu = 0; char first = 0; st.assign(1, q); bool li = getenv("LIST");
    auto leaf = [&](char t, const Box &b) { if (li) printf("%c %ld %ld %ld %ld %ld %ld\n", t, b.a[0], b.a[1], b.a[2], b.a[3], b.a[4], b.a[5]); };
    auto vol = [&](const Box &b) { double z = 1; for (int i = 0; i < 6; i += 2) z *= double(b.a[i + 1] - b.a[i]) / (q.a[i + 1] - q.a[i]); return z; };
    while (!st.empty() && now() - t1 < cap) {
      Box b = st.back(); st.pop_back(); { Box o, r; if (shave(b, o, r)) { outside(o); leaf(WHY, o); done += vol(o); st.push_back(r); continue; } } tries++; double big = 0; for (int i = 0; i < 6; i += 2) big = max(big, (b.a[i + 1] - b.a[i]) / ONE);
      bool x = CHART == 2 && (b.a[4] >= b.a[3] || -b.a[5] >= b.a[3]);
      if (x || try_box(b, big < .0005 ? S3 : big < .004 ? S2 : S1, used)) { if (!first) first = x ? 'X' : WHY; leaf(x ? 'X' : WHY, b); done += vol(b); lv++; continue; }
      if (!first) first = '-';
      if (getenv("TRACE")) printf("FAILED %c used %.2f sides %ld %ld %ld at %ld %ld %ld asks %ld open %ld\n", FAIL, used, b.a[1]-b.a[0], b.a[3]-b.a[2], b.a[5]-b.a[4], b.a[0], b.a[2], b.a[4], NASK, NOPEN);
      double r = b.a[1] / ONE, w[3] = {(b.a[1] - b.a[0]) / ONE, (b.a[3] - b.a[2]) / ONE * r, (b.a[5] - b.a[4]) / ONE * r}; int i = max_element(w, w + 3) - w;
      if (w[i] < MINW) { PERLAB = true; bool ok4 = try_box(b, S4, used); PERLAB = false; if (ok4) { leaf(WHY, b); done += vol(b); lv++; } else gu++; continue; } // last try as in the slab mode
      long m = (b.a[2 * i] + b.a[2 * i + 1]) / 2; Box c = b; c.a[2 * i + 1] = m; b.a[2 * i] = m; st.push_back(b); st.push_back(c);
    }
    printf("cap try %ld good %ld closed %ld ask %ld ; ", CTRY, CGOOD, CCL, CASK); CTRY = CGOOD = CCL = CASK = 0; printf("place try %ld closed %ld opn %ld big %ld ask %ld new %ld cpu %.1f ; ", PTRY, PCL, POPEN, PBIG, PASK, PNOG, PCPU); PTRY = PCL = POPEN = PBIG = PASK = PNOG = 0; PCPU = 0; printf("asks %ld refuted %ld open %ld pool %zu caps %zu capasks %ld wait %.1f | ", NASK, NREF, NOPEN, NGP.size(), UP.size(), NCAPASK, TASK); NASK = NREF = NOPEN = 0; TASK = 0;
    printf("%.3f %.5f leaves %ld tries %ld giveup %ld first %c box %ld %ld %ld %ld %ld %ld\n", now() - t1, done, lv, tries, gu, first, q.a[0], q.a[1], q.a[2], q.a[3], q.a[4], q.a[5]); fflush(stdout);
  }
  return 0;
#else
  long K = atol(argv[2]), PA = atol(argv[3]), NP = atol(argv[4]), L0 = U20 * K / KD, L1 = U20 * (K + 1) / KD; // rounded down: 2/96 -> 21845/2^20 < 1/46
  if (K < KLO || K > 95 || NP < 1 || PA < 0 || PA >= NP) { puts("K = 4..95, 0 <= PART < PARTS"); return 2; }
  long JA = NJ * PA / NP * H, JB = NJ * (PA + 1) / NP * H;
  FILE *out = fopen(argv[5], "w"); if (!out) return 2;
  setvbuf(out, NULL, _IOLBF, 0);
  fprintf(out, "H %d %ld %ld %ld %ld %d\n", CHART, L0, L1, JA, JB, FURTHER);
  fprintf(out, "P SMALL=%d CLUS=%d DCAP=%d ETA=%g SM25=%.10g L39=%d SPOT=%d UNION=%g:.015:.01", SMALL, CLUS, DCAP, ETA, SM25, L39, SPOT, SPR);
  for (int i = 0; i < NUN; i++) fprintf(out, ",%d", SPM[i]);
  fprintf(out, " RHO=%.10g UR=%.10g TIER=%d VC=%d", RHO, UCAPR, TIER, VC); if (R15) fprintf(out, " R15=%d:%d", R15, R15K); fprintf(out, " RULE=%d PAIRF=%d MINCD=%.10g ORDER=%s\n", RULE, PAIRF, MINCD, getenv("ORDER") ? getenv("ORDER") : "-"); // the rules in force; the checker compares this line
  auto line = [&](char t, const Box &b) { fprintf(out, "%c %ld %ld %ld %ld %ld %ld\n", t, b.a[0], b.a[1], b.a[2], b.a[3], b.a[4], b.a[5]); };
  for (long j = JA; j < JB; j += H) for (long k = K0; k < K1; k += H) st.push_back({{L0, L1, j, j + H, k, min(K1, k + H)}});
  // RESUME=FILE: an unfinished list of the same job.  Its first two lines must be the ones just written.  The boxes of the list come in the order of this loop, so they are taken over one by one;
  // a box that contains the next listed box was not closed before and is halved without another try.  A last line without its end is dropped.
  vector<pair<char, Box>> old; size_t no1 = 0;
  if (const char *fn = getenv("RESUME")) {
    fflush(out); FILE *f = fopen(fn, "r"), *g = fopen(argv[5], "r"); char x[600], y[600]; if (!f || !g) { puts("RESUME: no file"); return 2; }
    for (int i = 0; i < 2; i++) if (!fgets(x, 600, f) || !fgets(y, 600, g) || strcmp(x, y)) { puts("RESUME: other job or rules"); return 2; }
    while (fgets(x, 600, f)) { Box q; char t; int n = 0; if (!strchr(x, '\n') || sscanf(x, "%c %ld %ld %ld %ld %ld %ld%n", &t, q.a, q.a + 1, q.a + 2, q.a + 3, q.a + 4, q.a + 5, &n) != 7 || x[n] != '\n' || t == 'O') break; old.push_back({t, q}); }
    fclose(f); fclose(g);
  }
  while (!st.empty()) {
    Box b = st.back(); st.pop_back(); bool known = false;
    if (no1 < old.size()) {
      const Box &q = old[no1].second; bool in = true, same = true; for (int i = 0; i < 6; i++) same &= q.a[i] == b.a[i], in &= i % 2 ? q.a[i] <= b.a[i] : q.a[i] >= b.a[i];
      if (same) { if (old[no1].first != 'X') nc++; line(old[no1].first, b); no1++; continue; }
      if (!in) { puts("RESUME: the list does not fit"); return 2; }
      known = true;
    }
    if (CHART == 2 && (b.a[4] >= b.a[3] || -b.a[5] >= b.a[3])) { line('X', b); continue; }
    { Box o, r; if (shave(b, o, r)) { // the slice is written at once; in a resumed run it is the next box of the list
      if (known) { bool eq = true; for (int i = 0; i < 6; i++) eq &= old[no1].second.a[i] == o.a[i]; if (!eq) { puts("RESUME: the list does not fit (slice)"); return 2; } no1++; }
      outside(o); nc++; line(WHY, o); st.push_back(r); continue; } }
    double big = 0; for (int i = 0; i < 6; i += 2) big = max(big, (b.a[i + 1] - b.a[i]) / ONE);
    if (!known && try_box(b, big < .0005 ? S3 : big < .004 ? S2 : S1, used)) { nc++; line(WHY, b); continue; }
    double r = b.a[1] / ONE, w[3] = {(b.a[1] - b.a[0]) / ONE, (b.a[3] - b.a[2]) / ONE * r, (b.a[5] - b.a[4]) / ONE * r};
    int i = max_element(w, w + 3) - w; // halve the widest side
    if (w[i] < MINW || b.a[2 * i + 1] - b.a[2 * i] < 2) {
      if (try_box(b, 20, used)) { nc++; line(WHY, b); continue; }
      PERLAB = true; bool ok4 = try_box(b, S4, used); PERLAB = false; // last try, S4 seconds for each partition of the base distances
      if (ok4) { nc++; line(WHY, b); continue; }
      no++; line('O', b); if (no >= MAXO) break; // hopeless: the file ends with NOT_CLOSED
      continue;
    }
    long m = (b.a[2 * i] + b.a[2 * i + 1]) / 2; Box c = b; c.a[2 * i + 1] = m; b.a[2 * i] = m; st.push_back(b); st.push_back(c);
  }
  if (no1 < old.size()) { puts("RESUME: boxes left over"); return 2; }
  fprintf(out, "%s boxes %ld open %ld seconds %.0f\n", no ? "NOT_CLOSED" : "DONE", nc, no, now() - t0);
  bool bad = ferror(out); bad |= fclose(out) != 0; if (bad) { puts("write error"); return 3; }
  printf("chart %d slab %ld part %ld/%ld: closed %ld open %ld seconds %.1f\n", CHART, K, PA, NP, nc, no, now() - t0);
  return no > 0;
#endif
}

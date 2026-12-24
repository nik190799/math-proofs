// Claim C19: no two points of S share a radius, except in the disc U.
//
// S is a tame set with (H1) and |S| >= 22; |ab| = 1 is its largest distance, a = (0,0), b = (1,0).
// F = points p of S farther than 1/16 from a and from b for which |pa|, |pb|, 1 are different;  U = closed disc of radius 0.04 about (1/2,0).
//   chart 1:       no two points c, d of F, not both in U, have |ca| = |da| (by reflection: nor |cb| = |db|);
//   charts 2, 3:   ... nor |ca| = |db|  (these two use the result of chart 1).
// a, b, c, d are the base points.  A box of positions of (c,d) is closed if 18 further points of S cannot be placed.
//
//   shared_radius CHART K OWN OUT    treats the slab [K/96,(K+1)/96] of the first parameter (chart 1, 2: K = 6..95; chart 3: K = -3..83).
//                                    OWN = 1: the fixed discs always own the vertices in them; OWN = 0: only if this lowers the first bound.
// OUT: a line "H chart top L0 L1 18", then one line "T i0 i1 j0 j1 k0 k1" for each box (integers, unit 2^-20; for the parameters see set_base), where
//   T = C: closed by the search;  D: some distance is > 1;  N: c or d is within 1/16 of a or b;  U: c and d are both in U;
//   T = S: |cd| < 1/32 (chart 2; these positions belong to chart 3);  X: al < |be| (chart 2; reflection);  O: given up;
// and at the end DONE, or NOT_CLOSED if there is an O line.  cover_check.py checks this output.
// "top" names the forbidden common radii: see set_bans.
//   Compiled with -DTEST: shared_radius SEED SECONDS SETS RULE, see follow.h.
//
// Arithmetic: IEEE double, round to nearest, first order Taylor models with a remainder.  All coordinates have absolute value < 4 (checked in
// inside4), so every number that occurs is < 128 and one rounding error is at most 2^-47; an operation makes at most 40 of them, together < 2^-41;
// EPS = 2^-40 is added to the remainder.  The final comparison adds PAD = 2^-38 for its own roundings.  sin and cos are computed here, not in the library.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef unsigned long long u64;
typedef double V8 __attribute__((vector_size(64)));
const double EPS = 0x1p-40, PAD = 0x1p-38;
const int FURTHER = 18; // |S| >= 22, four of the points are a, b, c, d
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
static void inside4(const P &p) {
  if (!(fabs(p.x.x[0]) + rad(p.x) < 4 && fabs(p.y.x[0]) + rad(p.y) < 4)) {
    puts("ERROR: range");
    exit(1);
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
static bool banned(int kind, const A &v) {
  double l = lo(v), h = hi(v);
  for (auto &b : BAN[kind])
    if (l > b.lo && h < b.hi) return true;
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
  bool F, U;
  vector<Type> ty;
}; // piece [t-h,t+h] of curve k; F: certainly > 1/16 from a, b; U: may meet U
static bool on(const Curve &c, const signed char *l) { return c.X < 0 ? l[c.Y] == l[c.Z] : l[c.X] == c.l; }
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
  z.U = lo(norm2(z.p - P{con(.5), con(0)})) <= .0016;
  bool e[4][4], el[4][6];
  for (int X = 0; X < 4; X++) {
    for (int Y = 0; Y < 4; Y++) e[X][Y] = X == Y || same(z.d[X], z.d[Y]);
    for (int l = 0; l < NL; l++) el[X][l] = same(z.d[X], LV[l]);
  }
  e[2][3] = e[3][2] = zero(dot(z.p, OM) - OFF);
  // radii of c, d that a point of F (not in U together with c, d) cannot have
  static bool UU[4];
  for (int j = 2; j < 4; j++) UU[j] = lo(norm2(B[j] - P{con(.5), con(0)})) <= .0016;
  unsigned no[2] = {0, 0};
  if (z.F)
    for (int X = 0; X < 2; X++)
      for (int j = 2; j < 4; j++)
        if (!(z.U && UU[j]))
          for (int k = 0; k < 2; k++)
            if (banned(X != k, LV[bl[k][j]])) no[X] |= 1u << bl[k][j];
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
    y.own = 0;
    for (int s = 0; s < 6; s++) {
      int u = l[SX[s]], v = l[SY[s]], o = bl[SX[s]][SY[s]];
      if (u == v || u == o || v == o) y.own |= 1 << s;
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
  bool dead, x[2][4][4], ep[4], eq[4], el[6];
  int maybe;
  P q;
  Normals g; // x[1]: with the forbidden common radii (for p, q in Y)
};
static void prepare(const Cell &u, const Cell &w, Pair &c) {
  c.q = {other(w.p.x), other(w.p.y)};
  A e = norm2(u.p - c.q), qd[4];
  c.dead = lo(e) > 1;
  if (c.dead) return;
  for (int X = 0; X < 4; X++) qd[X] = other(w.d[X]);
  for (int X = 0; X < 4; X++) {
    for (int Y = 0; Y < 4; Y++) c.x[0][X][Y] = c.x[1][X][Y] = same(u.d[X], qd[Y]);
    c.ep[X] = same(e, u.d[X]);
    c.eq[X] = same(e, qd[X]);
  }
  for (int l = 0; l < NL; l++) c.el[l] = same(e, LV[l]);
  if (RULE == 1)
    for (int X = 0; X < 4; X++) c.ep[X] = c.eq[X] = false;
  if (RULE == 2)
    for (int k = 0; k < 2; k++) c.x[k][2][3] = c.x[k][3][2] = false;
  if (RULE == 3) c.el[0] = false;
  if (u.F && w.F && !(u.U && w.U))
    for (int X = 0; X < 2; X++)
      for (int Y = 0; Y < 2; Y++)
        if (c.x[1][X][Y] && (banned(X != Y, u.d[X]) || banned(X != Y, qd[Y]))) c.x[1][X][Y] = false;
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
  bool finish() {
    int l[4], miss = 63 & ~(p.own | q.own);
    for (int X = 0; X < 4; X++) l[X] = q.l[X] < NL ? q.l[X] : nm[q.l[X] - NL], d[X][5] = d[5][X] = l[X];
    for (int s = 0; s < 6; s++)
      if (miss >> s & 1) {
        int X = SX[s], Y = SY[s];
        if (p.l[X] == l[X] || p.l[X] == l[Y] || p.l[Y] == l[X] || p.l[Y] == l[Y]) miss ^= 1 << s;
      }
    if (!miss) {
      d[4][5] = d[5][4] = 99;
      if (c.g.ok(d, 6)) return true;
    } // |pq| different from all the others
    u64 seen = 0;
    for (int i = 0; i < 8 + NL; i++) { // |pq| = one of the others
      int v = i < 4 ? p.l[i] : i < 8 ? l[i - 4] : i - 8;
      if (seen >> v & 1) continue;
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
        if (c.g.ok(d, 6)) return true;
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
  for (int Z = 0; Z < 4; Z++)
    if (q.l[Z] < NL) {
      for (int X = 0; X < 4; X++)
        if (p.l[X] == q.l[Z] && !x[X][Z]) return false;
    } else
      nq = max(nq, q.l[Z] - NL + 1);
  if (!c.maybe) {
    for (int i = 0; i < 4; i++) c.g.pt[i] = &B[i];
    c.g.pt[4] = nullptr;
    return true;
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
static bool search(Bits s, int need) { // false: no admissible set of size need
  if (need <= 0) return true;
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
      bool r = search(t, need - 1);
      give(v);
      if (r) return true;
      s[v >> 6] &= ~(1ull << (v & 63));
    }
  return search(s, need);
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
const double ETA = .0555;
const double FIXED[13][2] = {{.5, 0},    {.5, .2887}, {.5, -.2887}, {.5, .19},   {.5, -.19}, {.5, .1}, {.5, -.1},
                             {.5, .134}, {.5, -.134}, {.5, .866},   {.5, -.866}, {0, 0},     {1, 0}};
const int NFIXED = 13;
bool OWN = true;
static void add_discs(const vector<Cell> &C, const vector<int> &st, const Bits &all, int need) {
  int cur = bound(all, 99);
  static vector<Bits> save;
  for (int round = 0; round < NFIXED + 12 && cur >= need && CG.size() < 60; round++) {
    int best = 0;
    Cap g{3, 0, 0, 5, 0, 0, ETA};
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
    for (int X = 0; X < 4; X++) g.cap -= in_disc(B[X], g);
    int k = CG.size();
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

const double W0 = .1; // first length of the cells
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
    if (n >= MAXN) return false;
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
    add_discs(C, st, s, need);
    if (eliminate(s, need, 1000)) return true;
    if (now() > TEND) return false;
    if (w <= wmin) {
      nodes = 0;
      LIMIT = false;
      return !search(s, need);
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
int CHART = 1;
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
  VAL[4] = CHART == 1 ? norm2(B[3] - B[1]) : VAL[1];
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
  if (CHART > 1) {
    BAN[0].push_back({-9, 9});
    BAN[1].push_back({RHI2, 9});
  } else if (ABOVE) {
    BAN[0].push_back({RHI2, 9});
    BAN[0].push_back({-9, TOP * TOP});
  } else
    BAN[0].push_back({RHI2, TOP * TOP});
}
static bool closed(const Box &b, int need, double seconds) {
  WHY = 'C';
  if (!set_base(b, false)) return true;
  set_bans();
  TEND = now() + seconds;
  double wmin = 0;
  for (int i = 0; i < 3; i++) wmin = max(wmin, (b.a[2 * i + 1] - b.a[2 * i]) / ONE * .5); // cell width at which the search starts
  const int same1 = CHART == 1 ? 2 : 4;
  int f[6] = {0}; // forced: |ad| = |ac| (chart 1), |bd| = |ac| (charts 2, 3)
  for (f[1] = 1; f[1] < 2; f[1]++)
    for (f[2] = 1; f[2] < 5; f[2]++)
      for (f[3] = 2; f[3] < 5; f[3]++)
        for (f[4] = 1; f[4] < 5; f[4]++)
          for (f[5] = 0; f[5] < 6; f[5]++) {
            if (f[same1] != f[1] || f[2] == f[4] || f[1] == f[3]) continue; // c and d are in Y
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
            if (CHART > 1 && f[2] == f[3] && banned(1, VAL[2])) continue;
            NL = mx + 1;
            for (int l = 0; l < NL; l++)
              for (int i = 5; i >= 0; i--)
                if (f[i] == l) LV[l] = VAL[i];
            for (int i = 0; i < 4; i++) bl[i][i] = -1;
            for (int s = 0; s < 6; s++) bl[SX[s]][SY[s]] = bl[SY[s]][SX[s]] = f[s];
            static Normals g;
            for (int i = 0; i < 4; i++) g.pt[i] = &B[i];
            g.clear();
            signed char d[6][16];
            memset(d, -1, sizeof d);
            for (int i = 0; i < 4; i++)
              for (int j = 0; j < 4; j++) d[i][j] = bl[i][j];
            if (g.ok(d, 4) && !impossible(need, wmin)) return false;
          }
  WHY = 'C';
  return true;
}

#ifndef TEST
int main(int argc, char **argv) {
  if (argc != 5) {
    puts("usage: shared_radius CHART K OWN OUT");
    return 2;
  }
  init();
  CHART = atoi(argv[1]);
  long K = atol(argv[2]), L0 = U20 * K / 96, L1 = U20 * (K + 1) / 96;
  OWN = atoi(argv[3]);
  ABOVE = CHART == 1 && K >= 90;
  FILE *out = fopen(argv[4], "w");
  if (!out) return 2;
  setvbuf(out, NULL, _IOLBF, 0);
  const double SECONDS = 10, MINW = 1e-4; // limits for one box: CPU seconds, width
  // ranges of the second and third parameter: chart 1: mu, del in [0,51/32]; chart 2: al in [0,51/32], be in [-101/64,101/64]; chart 3: ph in [0,101/32], del in [0,1/32]
  const long STEP = U20 / 32, J1 = CHART == 3 ? U20 / 32 * 101 : U20 / 32 * 51, K0 = CHART == 2 ? -U20 / 64 * 101 : 0,
             K1 = CHART == 3   ? U20 / 32
                  : CHART == 2 ? U20 / 64 * 101
                               : U20 / 32 * 51;
  long nc = 0, no = 0;
  double t0 = now();
  vector<Box> st;
  fprintf(out, "H %d %s %ld %ld %d\n", CHART, CHART > 1 ? "0" : ABOVE ? "-0.9375" : "0.9375", L0, L1, FURTHER);
  auto line = [&](char t, const Box &b) { fprintf(out, "%c %ld %ld %ld %ld %ld %ld\n", t, b.a[0], b.a[1], b.a[2], b.a[3], b.a[4], b.a[5]); };
  for (long j = 0; j < J1; j += STEP)
    for (long k = K0; k < K1; k += STEP) st.push_back({{L0, L1, j, j + STEP, k, k + STEP}});
  while (!st.empty()) {
    Box b = st.back();
    st.pop_back();
    if (CHART == 2 && (b.a[4] >= b.a[3] || -b.a[5] >= b.a[3])) {
      line('X', b);
      continue;
    }
    if (closed(b, FURTHER, SECONDS)) {
      nc++;
      line(WHY, b);
      continue;
    }
    double r = CHART == 3 ? 1 : b.a[1] / ONE,
           w[3] = {(b.a[1] - b.a[0]) / ONE, (b.a[3] - b.a[2]) / ONE * (CHART == 3 ? b.a[5] / ONE : r), (b.a[5] - b.a[4]) / ONE * r};
    int i = max_element(w, w + 3) - w; // halve the widest side
    if (w[i] < MINW || b.a[2 * i + 1] - b.a[2 * i] < 2) {
      no++;
      line('O', b);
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

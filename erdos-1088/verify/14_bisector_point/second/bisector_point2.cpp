// Claim C16, second program. Base points a = (0,0), b = (1,0), m = (1/2,y), c = (cx,cy) with c in Y; S is tame, satisfies (H1), and |ab| = 1 is the
// largest distance. A box is an interval for y and a square for c. It is closed if 21 further points of S cannot be placed.
//   bisector_point2 q ...      runs the slabs q (0..54) of [0,.8661] and writes the closed boxes (format: see main)
//   compiled with -DTEST: bisector_point2 SEED SECONDS sets.txt RULE     follows known tame sets; RULE = 0, or 1, 2, 3 for a wrong rule planted as a control
// Differences from the first program: first order Taylor models with a remainder instead of derivative enclosures; the cells always lie on the
// twelve curves of the triple a, b, c (which is scalene for c in Y); other subdivision, other numbering, other bookkeeping.
// Double precision, no directed rounding; EPS is added to the remainder in every operation and PAD to every comparison.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef vector<u64> Bits;
const double PAD = 1e-10, EPS = 1e-14;
const int FURTHER = 21;                       // points of S besides a, b, m, c

// ---------- Taylor models: v + sum c[i] e[i] + [-r,r], |e[i]| <= 1; e0: y, e1: cx, e2: cy, e3: position of p on its cell, e4: position of q ----------
struct A {
  double v = 0, r = 0, c[5] = {0, 0, 0, 0, 0};
  double lin() const { double s = 0; for (double x : c) s += fabs(x); return s; }
  double rad() const { return lin() + r; }
};
static inline A con(double v) { A a; a.v = v; return a; }
static inline A operator+(const A& x, const A& y) { A z; z.v = x.v + y.v; z.r = x.r + y.r + EPS; for (int i = 0; i < 5; i++) z.c[i] = x.c[i] + y.c[i]; return z; }
static inline A operator-(const A& x, const A& y) { A z; z.v = x.v - y.v; z.r = x.r + y.r + EPS; for (int i = 0; i < 5; i++) z.c[i] = x.c[i] - y.c[i]; return z; }
static inline A operator*(double k, const A& x) { A z; z.v = k*x.v; z.r = fabs(k)*x.r + EPS; for (int i = 0; i < 5; i++) z.c[i] = k*x.c[i]; return z; }
static inline A operator*(const A& x, const A& y) {
  A z; z.v = x.v*y.v; for (int i = 0; i < 5; i++) z.c[i] = x.v*y.c[i] + y.v*x.c[i];
  z.r = fabs(x.v)*y.r + fabs(y.v)*x.r + x.rad()*y.rad() + EPS; return z;
}
static inline A sq(const A& x) {              // the square of the non-constant part lies in [0,X^2], X = rad
  A z; double X = x.rad(); z.v = x.v*x.v + X*X/2; for (int i = 0; i < 5; i++) z.c[i] = 2*x.v*x.c[i];
  z.r = 2*fabs(x.v)*x.r + X*X/2 + EPS; return z;
}
static inline bool same(const A& x, const A& y) { double s = x.r + y.r + PAD; for (int i = 0; i < 5; i++) s += fabs(x.c[i] - y.c[i]); return fabs(x.v - y.v) <= s; }   // can x = y hold?
static inline bool above1(const A& x) { return x.v - x.rad() - PAD > 1; }
static inline bool zero_possible(const A& x) { return fabs(x.v) <= x.rad() + PAD; }
struct P { A x, y; };
static inline P operator-(const P& p, const P& q) { return {p.x - q.x, p.y - q.y}; }
static inline A norm2(const P& p) { return sq(p.x) + sq(p.y); }
static inline A cross(const P& p, const P& q) { return p.x*q.y - p.y*q.x; }
static inline P middle(const P& p, const P& q) { return {.5*(p.x + q.x), .5*(p.y + q.y)}; }
static inline void other(A& a) { swap(a.c[3], a.c[4]); }   // turns a quantity of p into one of q

// ---------- the base ----------
// The base distances have labels 0..NL-1, label 0 is |ab|; equal labels mean equal distances, different labels different distances. LV: squares.
P B[4]; int bl[4][4], NL; A LV[5];
const int BX[6] = {0, 0, 0, 1, 1, 2}, BY[6] = {1, 2, 3, 2, 3, 3};        // the six pairs of base points
int RULE = 0;

// ---------- normal rule for np points 0..3 = base, 4 = p, 5 = q ----------
// Vectors perpendicular to the pair e = {X,Y}: W - (X+Y)/2 if |WX| = |WY|; U - V if |UX| = |VX| and |UY| = |VY|. They must all be parallel.
int P1[15], P2[15];                           // the points of pair number e
struct Normals {
  const P* pt[6]; signed char st[15][21][21]; P nv[15][21]; bool have[15][21];
  void clear() { memset(st, -1, sizeof st); memset(have, 0, sizeof have); }
  const P& normal(int e, int i) {             // i < 6: point W; otherwise pair number i-6
    P& r = nv[e][i];
    if (!have[e][i]) { have[e][i] = true; r = i < 6 ? *pt[i] - middle(*pt[P1[e]], *pt[P2[e]]) : *pt[P1[i - 6]] - *pt[P2[i - 6]]; }
    return r;
  }
  bool parallel(int e, int i, int j) { signed char& s = st[e][i][j]; if (s < 0) s = zero_possible(cross(normal(e, i), normal(e, j))); return s; }
  bool ok(const int d[6][6], int np) {        // d: labels of all distances
    int E = np*(np - 1)/2;
    for (int e = 0; e < E; e++) {
      int X = P1[e], Y = P2[e], L[21], n = 0;
      for (int W = 0; W < np; W++) if (W != X && W != Y && d[W][X] == d[W][Y]) L[n++] = W;
      for (int f = 0; f < E; f++) { int U = P1[f], V = P2[f]; if (U != X && U != Y && V != X && V != Y && d[U][X] == d[V][X] && d[U][Y] == d[V][Y]) L[n++] = 6 + f; }
      for (int i = 1; i < n; i++) for (int j = 0; j < i; j++) if (!parallel(e, L[j], L[i])) return false;
    }
    return true;
  }
};

// ---------- squares that contain no point of Y: side 1/N, 0 <= x <= 1, |y| <= 7/8 ----------
struct Grid {
  int N, M; vector<char> z;                   // z[i*2M+j]: square [i,i+1] x [j-M,j-M+1], in units 1/N
  Grid(int n) : N(n), M(n*7/8), z((size_t)n*2*(n*7/8)) {   // at first the squares whose points have distance >= 1 from a or from b
    for (long i = 0; i < N; i++) for (long j = 0; j < 2*M; j++) { long y = j >= M ? j - M : M - 1 - j, x = i, x2 = N - 1 - i; z[i*2*M + j] = x*x + y*y >= (long)N*N || x2*x2 + y*y >= (long)N*N; }
  }
  bool contains(const P& p) const {           // the whole enclosure of p
    double a = p.x.rad() + PAD, b = p.y.rad() + PAD;
    int i0 = max(0., floor((p.x.v - a)*N)), i1 = min(N - 1., floor((p.x.v + a)*N)), j0 = max(0., floor((p.y.v - b)*N) + M), j1 = min(2*M - 1., floor((p.y.v + b)*N) + M);
    if (i0 > i1 || j0 > j1) return false;
    for (int i = i0; i <= i1; i++) for (int j = j0; j <= j1; j++) if (!z[(size_t)i*2*M + j]) return false;
    return true;
  }
};
const Grid* EMPTY = nullptr;                  // nullptr: not used

// ---------- cells ----------
// Curves of the triple a, b, c: 0..2 = bisectors of ab, ac, bc; 3+3X+s = circle about the X-th point of (a,b,c) with radius number s of |ab|, |ac|, |bc|.
const int TRI[3] = {0, 1, 3}, S1[3] = {0, 0, 1}, S2[3] = {1, 3, 3};
struct Type { signed char l[4]; };            // labels of |pa|, |pb|, |pm|, |pc|: < NL a base distance, >= NL different from all base distances
struct Cell { int k; double t, h; P p; A d[4]; vector<Type> ty; };   // part [t-h,t+h] of curve k
static bool on_curve(int k, const Type& t) { if (k < 3) return t.l[S1[k]] == t.l[S2[k]]; int s = (k - 3)%3; return t.l[TRI[(k - 3)/3]] == bl[S1[s]][S2[s]]; }
static bool build(Cell& z) {                  // false if no point of S can lie on the cell
  int k = z.k;
  if (k < 3) { P &U = B[S1[k]], &V = B[S2[k]]; P d = V - U, o = middle(U, V); A s = con(z.t); s.c[3] = z.h; z.p.x = o.x - s*d.y; z.p.y = o.y + s*d.x; }
  else {
    P& X = B[TRI[(k - 3)/3]]; int s = (k - 3)%3; P w = B[S2[s]] - B[S1[s]]; double h = z.h;
    A C = con(cos(z.t)), D = con(sin(z.t)); C.c[3] = -sin(z.t)*h; D.c[3] = cos(z.t)*h; C.r = D.r = h*h/2 + EPS;
    z.p.x = X.x + (C*w.x - D*w.y); z.p.y = X.y + (D*w.x + C*w.y);
  }
  for (int X = 0; X < 4; X++) { z.d[X] = norm2(z.p - B[X]); if (above1(z.d[X])) return false; }
  if (k < 3) z.d[S2[k]] = z.d[S1[k]]; else { int s = (k - 3)%3; z.d[TRI[(k - 3)/3]] = LV[bl[S1[s]][S2[s]]]; }
  z.ty.clear(); bool noY = EMPTY && EMPTY->contains(z.p);
  static Normals g; for (int i = 0; i < 4; i++) g.pt[i] = &B[i]; g.pt[4] = &z.p; g.clear();
  bool el[4][5], ee[4][4]; for (int X = 0; X < 4; X++) { for (int l = 0; l < NL; l++) el[X][l] = same(z.d[X], LV[l]); for (int Y = 0; Y < 4; Y++) ee[X][Y] = X == Y || same(z.d[X], z.d[Y]); }
  int d[6][6]; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) d[i][j] = bl[i][j];
  int c[4];
  for (c[0] = 0; c[0] <= NL; c[0]++) for (c[1] = 0; c[1] <= NL + 1; c[1]++) for (c[2] = 0; c[2] <= NL + 2; c[2]++) for (c[3] = 0; c[3] <= NL + 3; c[3]++) {
    int mx = NL - 1; bool ok = true;          // new labels are used in their natural order
    for (int X = 0; X < 4 && ok; X++) {
      if (c[X] >= NL && c[X] > mx + 1) ok = false;
      mx = max(mx, c[X]); if (c[X] < NL && !el[X][c[X]]) ok = false;
      for (int Y = 0; Y < X && ok; Y++) if (c[X] == c[Y] && !ee[X][Y]) ok = false;
    }
    if (!ok) continue;
    Type t; for (int X = 0; X < 4; X++) t.l[X] = c[X];
    int first = -1; for (int q = 0; q < 12 && first < 0; q++) if (on_curve(q, t)) first = q;
    if (first != k) continue;                 // p is assigned to the first curve on which it lies
    if (noY && c[0] && c[1] && c[0] != c[1]) continue;
    for (int o = 0; o < 4 && ok; o++) {       // every three base points and p repeat a distance
      int q[3], n = 0; for (int i = 0; i < 4; i++) if (i != o) q[n++] = i;
      int e[6] = {bl[q[0]][q[1]], bl[q[0]][q[2]], bl[q[1]][q[2]], c[q[0]], c[q[1]], c[q[2]]}; bool r = false;
      for (int i = 0; i < 6; i++) for (int j = 0; j < i; j++) r |= e[i] == e[j];
      ok = r;
    }
    if (!ok) continue;
    for (int X = 0; X < 4; X++) d[X][4] = d[4][X] = c[X]; d[4][4] = -1;
    if (g.ok(d, 5)) z.ty.push_back(t);
  }
  return !z.ty.empty();
}

// ---------- two points p, q ----------
struct Pair {                                 // which equalities are possible for two cells
  bool dead; P q; A qd[4], e;                 // e = |pq|^2
  bool x[4][4], ep[4], eq[4], el[5];          // |pX| = |qY|, |pq| = |pX|, |pq| = |qX|, |pq| = base distance l
  int maybe; Normals g; bool ready; const Cell* u;   // maybe: sets {X,Y,p,q} that can repeat a distance by an equality involving both p and q
};
static void make_pair_data(const Cell& u, const Cell& w, Pair& c) {
  c.q = w.p; other(c.q.x); other(c.q.y); c.e = norm2(u.p - c.q); c.dead = above1(c.e); if (c.dead) return;
  for (int X = 0; X < 4; X++) { c.qd[X] = w.d[X]; other(c.qd[X]); }
  for (int X = 0; X < 4; X++) { for (int Y = 0; Y < 4; Y++) c.x[X][Y] = same(u.d[X], c.qd[Y]); c.ep[X] = same(c.e, u.d[X]); c.eq[X] = same(c.e, c.qd[X]); }
  for (int l = 0; l < NL; l++) c.el[l] = same(c.e, LV[l]);
  if (RULE == 1) for (int X = 0; X < 4; X++) c.ep[X] = c.eq[X] = false;     // wrong rules, to see that the test finds them
  if (RULE == 2) for (int X = 0; X < 4; X++) c.x[X][X] = false;
  if (RULE == 3) for (int l = 0; l < NL; l++) c.el[l] = false;
  c.maybe = 0;
  for (int s = 0; s < 6; s++) { int X = BX[s], Y = BY[s]; if (c.x[X][X] || c.x[X][Y] || c.x[Y][X] || c.x[Y][Y] || c.ep[X] || c.ep[Y] || c.eq[X] || c.eq[Y] || c.el[bl[X][Y]]) c.maybe |= 1 << s; }
  c.ready = false; c.u = &u;
}
static int own_sets(const Type& t) { int r = 0; for (int s = 0; s < 6; s++) { int x = t.l[BX[s]], y = t.l[BY[s]], o = bl[BX[s]][BY[s]]; if (x == y || x == o || y == o) r |= 1 << s; } return r; }
// Looks for a partition of the 15 distances of {a,b,m,c,p,q} that extends the types of p and q, in which all six sets {X,Y,p,q} repeat a
// distance and which obeys the normal rule. New labels of q: 20, 21, ... or a new label of p.
struct Joint {
  Pair& c; const Type &p, &q; int np, nq, own, d[6][6], f[4];
  bool go(int i, int used) {
    if (i < nq) {
      for (int o = -1; o < np; o++) {
        if (o >= 0) {
          if (used >> o & 1) continue;
          bool ok = true; for (int X = 0; X < 4; X++) if (q.l[X] == NL + i) for (int Y = 0; Y < 4; Y++) if (p.l[Y] == NL + o && !c.x[Y][X]) ok = false;
          if (!ok) continue;
        }
        f[i] = o < 0 ? 20 + i : NL + o; if (go(i + 1, o < 0 ? used : used | 1 << o)) return true;
      }
      return false;
    }
    int ql[4]; for (int X = 0; X < 4; X++) ql[X] = q.l[X] < NL ? q.l[X] : f[q.l[X] - NL];
    int need = 0;                             // sets that repeat a distance only with the help of |pq|
    for (int s = 0; s < 6; s++) if (!(own >> s & 1)) { int X = BX[s], Y = BY[s]; if (p.l[X] != ql[X] && p.l[X] != ql[Y] && p.l[Y] != ql[X] && p.l[Y] != ql[Y]) need |= 1 << s; }
    for (int X = 0; X < 4; X++) d[X][5] = d[5][X] = ql[X];
    unsigned done = 0;
    for (int z = need ? 0 : -1; z < 8 + NL; z++) {   // label of |pq|; z = -1: different from all other distances
      int L = z < 0 ? 99 : z < 4 ? p.l[z] : z < 8 ? ql[z - 4] : z - 8;
      if (z >= 0) {
        if (done >> L & 1) continue;
        done |= 1u << L; if (L < NL && !c.el[L]) continue;
        bool ok = true; for (int X = 0; X < 4; X++) { if (p.l[X] == L) ok &= c.ep[X]; if (ql[X] == L) ok &= c.eq[X]; }
        for (int s = 0; s < 6 && ok; s++) if (need >> s & 1) { int X = BX[s], Y = BY[s]; ok = bl[X][Y] == L || p.l[X] == L || p.l[Y] == L || ql[X] == L || ql[Y] == L; }
        if (!ok) continue;
      }
      d[4][5] = d[5][4] = L;
      if (!c.ready) { c.ready = true; c.g.clear(); for (int i2 = 0; i2 < 4; i2++) c.g.pt[i2] = &B[i2]; c.g.pt[4] = &c.u->p; c.g.pt[5] = &c.q; }
      if (c.g.ok(d, 6)) return true;
    }
    return false;
  }
};
static bool together(Pair& c, const Type& p, const Type& q) {
  int own = own_sets(p) | own_sets(q); if ((c.maybe | own) != 63) return false;
  for (int X = 0; X < 4; X++) if (q.l[X] < NL) for (int Y = 0; Y < 4; Y++) if (p.l[Y] == q.l[X] && !c.x[Y][X]) return false;
  Joint j{c, p, q, 0, 0, own, {}, {}};
  for (int X = 0; X < 4; X++) j.np = max(j.np, p.l[X] - NL + 1), j.nq = max(j.nq, q.l[X] - NL + 1);
  for (int i = 0; i < 4; i++) for (int k = 0; k < 4; k++) j.d[i][k] = bl[i][k];
  for (int X = 0; X < 4; X++) j.d[X][4] = j.d[4][X] = p.l[X];
  j.d[4][4] = j.d[5][5] = -1; return j.go(0, 0);
}

// ---------- caps for the number of points of S on a curve ----------
struct Cap { int type, X, Y, cap; };          // type 0: bisector of X, Y; 1: circle about X with radius label Y; 2: (a,1) and (b,1) together
vector<Cap> CG;
static bool member(const Cap& g, const signed char* l, int self) {   // self: number of the base point, 9 for a further point
  if (g.type == 0) return self != g.X && self != g.Y && l[g.X] == l[g.Y];
  if (g.type == 1) return self != g.X && l[g.X] == g.Y;
  return self > 1 && (l[0] == 0 || l[1] == 0);
}
static bool make_caps() {                     // false if the base points alone violate a cap
  CG.clear(); for (int s = 0; s < 6; s++) CG.push_back({0, BX[s], BY[s], 3});
  CG.push_back({2, 0, 0, 2});
  for (int X = 0; X < 4; X++) for (int l = X < 2; l < NL; l++) CG.push_back({1, X, l, X < 2 || LV[l].v - LV[l].rad() > 1/3. + 1e-8 ? 3 : 4});
  for (auto& g : CG) for (int W = 0; W < 4; W++) { signed char l[4]; for (int X = 0; X < 4; X++) l[X] = bl[W][X]; if (member(g, l, W)) g.cap--; }
  for (auto& g : CG) if (g.cap < 0) return false;
  return true;
}

// ---------- sets of pairwise joined vertices that respect the caps ----------
int n, W; vector<Bits> AD, OW, IN; vector<u64> gm; int cp[40];   // AD: joined; OW: vertices by the curve of their cell (a partition); IN: all vertices on a curve
double TEND; long nodes, NODE_LIMIT; int VERTEX_LIMIT;
static double now() { return clock()/1e6; }
static int bound(const Bits& s, int stop) {   // sum over the curves of min(cap, number of colours); not continued beyond stop
  int tot = 0; static Bits r, q;
  for (size_t g = 0; g < CG.size(); g++) {
    if (cp[g] <= 0) continue;
    r.resize(W); bool any = false; for (int i = 0; i < W; i++) any |= (r[i] = s[i] & OW[g][i]) != 0;
    int c = 0;
    while (any && c < cp[g]) {
      c++; q = r; any = false;
      for (int i = 0; i < W; i++) {
        while (q[i]) { int b = __builtin_ctzll(q[i]); r[i] &= ~(1ull << b); q[i] &= q[i] - 1; const Bits& a = AD[64*i + b]; for (int j = i; j < W; j++) q[j] &= ~a[j]; }
        any |= r[i] != 0;
      }
    }
    tot += c; if (tot >= stop) return tot;
  }
  return tot;
}
static void take(int v, const Bits& s, Bits& t) { t.resize(W); for (int i = 0; i < W; i++) t[i] = s[i] & AD[v][i]; for (size_t g = 0; g < CG.size(); g++) if (gm[v] >> g & 1) if (--cp[g] <= 0) for (int i = 0; i < W; i++) t[i] &= ~IN[g][i]; }
static void give(int v) { for (size_t g = 0; g < CG.size(); g++) if (gm[v] >> g & 1) cp[g]++; }
static bool eliminate(Bits& s, int need, int rounds) {   // removes vertices that are in no set of size need; true: there is no such set
  Bits t;
  while (rounds--) {
    if (bound(s, need) < need) return true;
    bool ch = false;
    for (int v = 0; v < n; v++) if (s[v >> 6] >> (v & 63) & 1) { take(v, s, t); bool keep = bound(t, need - 1) >= need - 1; give(v); if (!keep) s[v >> 6] &= ~(1ull << (v & 63)), ch = true; }
    if (!ch || now() > TEND) break;
  }
  return bound(s, need) < need;
}
static bool search(Bits s, int need) {        // false: there is no set of size need. Branches over the curve with the fewest vertices, then without it
  if (need <= 0) return true;
  if (++nodes > NODE_LIMIT || now() > TEND) return true;
  if (eliminate(s, need, 2)) return false;
  int bg = -1, bc = INT_MAX; for (size_t g = 0; g < CG.size(); g++) if (cp[g] > 0) { int c = 0; for (int i = 0; i < W; i++) c += __builtin_popcountll(s[i] & OW[g][i]); if (c && c < bc) bc = c, bg = g; }
  if (bg < 0) return false;
  Bits t;
  for (int v = 0; v < n; v++) if ((s[v >> 6] & OW[bg][v >> 6]) >> (v & 63) & 1) { take(v, s, t); bool r = search(t, need - 1); give(v); if (r) return true; s[v >> 6] &= ~(1ull << (v & 63)); }
  return search(s, need);
}

#ifdef TEST
struct Pt { double x, y; }; vector<Pt> TB, TP; static void follow(vector<Cell>& C);
#endif
// true = "need" further points cannot be placed; the partition of the base distances is given by NL, bl, LV
static bool impossible(int need, double wmin) {
  if (!make_caps()) return true;
  vector<Cell> C; double w = .1; static Pair c;
  for (int k = 0; k < 12; k++) {              // bisector: p = midpoint + t (V-U) turned by 90 degrees, |t| |UV| <= 1; circle: angle t
    double r = M_PI, m;
    if (k < 3) { A z = LV[bl[S1[k]][S2[k]]]; double lo = z.v - z.rad(); if (lo < 1e-6) return false; r = 1.001/sqrt(lo); m = ceil(2.002/w); } else m = ceil(2*r/w);
    for (int i = 0; i < m; i++) { Cell z; z.k = k; z.h = r/m*(1 + 1e-12); z.t = -r + (2*i + 1)*r/m; if (build(z)) C.push_back(move(z)); }
  }
  while (true) {
#ifdef TEST
    follow(C);
#endif
    int m = C.size(); vector<int> st(m + 1), ci; vector<Type> ct;   // vertices: (cell, type), as often as the caps allow, once if not joined to itself
    for (int i = 0; i < m; i++) {
      st[i] = ci.size(); make_pair_data(C[i], C[i], c);
      for (auto& t : C[i].ty) { int k = 9; for (auto& g : CG) if (member(g, t.l, 9)) k = min(k, g.cap); if (k > 1 && (c.dead || !together(c, t, t))) k = 1; while (k-- > 0) ci.push_back(i), ct.push_back(t); }
    }
    st[m] = n = ci.size(); W = n/64 + 1; if (n > VERTEX_LIMIT) return false;
    AD.assign(n, Bits(W)); gm.assign(n, 0); OW.assign(CG.size(), Bits(W)); IN = OW;
    for (int i = 0; i < m; i++) {
      if (now() > TEND) return false;
      for (int j = i; j < m; j++) {
        if (st[i] == st[i + 1] || st[j] == st[j + 1]) continue;
        make_pair_data(C[i], C[j], c); if (c.dead) continue;
        for (int x = st[i]; x < st[i + 1]; x++) for (int y = i == j ? x + 1 : st[j]; y < st[j + 1]; y++) if (together(c, ct[x], ct[y])) AD[x][y >> 6] |= 1ull << (y & 63), AD[y][x >> 6] |= 1ull << (x & 63);
      }
    }
    Bits s(W);
    for (int v = 0; v < n; v++) {
      int o = -1, k = C[ci[v]].k, u = k < 3 ? k : (k - 3)%3; u64 bit = 1ull << (v & 63);
      for (size_t g = 0; g < CG.size(); g++) if (member(CG[g], ct[v].l, 9)) {
        const Cap& z = CG[g]; gm[v] |= 1ull << g; IN[g][v >> 6] |= bit;
        bool own = z.type == 2 || (k < 3 ? z.type == 0 && z.X == S1[u] && z.Y == S2[u] : z.type == 1 && z.X == TRI[(k - 3)/3] && z.Y == bl[S1[u]][S2[u]]);
        if (own && o < 0) o = g;
      }
      if (o < 0) { puts("ERROR: vertex without a curve"); exit(1); }
      OW[o][v >> 6] |= bit; s[v >> 6] |= bit;
    }
    for (size_t g = 0; g < CG.size(); g++) cp[g] = CG[g].cap;
    if (eliminate(s, need, 1000)) return true;
    if (now() > TEND) return false;
    if (w <= wmin) { nodes = 0; return !search(s, need); }
    vector<Cell> Z;                           // halve the cells that still carry a vertex
    for (int i = 0; i < m; i++) {
      bool k = false; for (int x = st[i]; x < st[i + 1]; x++) k |= s[x >> 6] >> (x & 63) & 1;
      if (k) for (int q = -1; q < 2; q += 2) { Cell z; z.k = C[i].k; z.h = C[i].h/2*(1 + 1e-12); z.t = C[i].t + q*C[i].h/2; if (build(z)) Z.push_back(move(z)); }
    }
    C.swap(Z); w /= 2;
  }
}

// ---------- one box: y in [y0,y1], c in [x0,x1] x [z0,z1]; all partitions of the base distances ----------
static bool closed(double y0, double y1, double x0, double x1, double z0, double z1, int need, double seconds) {
  auto var = [&](double lo, double hi, int i) { A x = con((lo + hi)/2); x.c[i] = (hi - lo)/2 + 1e-13; return x; };
  A y = var(y0, y1, 0); B[0] = {con(0), con(0)}; B[1] = {con(1), con(0)}; B[2] = {con(.5), y}; B[3] = {var(x0, x1, 1), var(z0, z1, 2)};
  A V[5] = {con(1), con(.25) + sq(y), norm2(B[3] - B[0]), norm2(B[3] - B[1]), norm2(B[3] - B[2])};   // |ab|, |am| = |bm|, |ac|, |bc|, |mc|, squared
  for (auto& v : V) if (above1(v)) return true;
  bool e[5][5]; for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) e[i][j] = i == j || same(V[i], V[j]);
  TEND = now() + seconds; double wmin = max(max(x1 - x0, y1 - y0)*.8, .00001);
  int f[5] = {0};
  for (f[1] = 0; f[1] < 2; f[1]++) for (f[2] = 1; f[2] < 3; f[2]++) for (f[3] = 1; f[3] < 4; f[3]++) for (f[4] = 0; f[4] < 5; f[4]++) {
    int mx = 0; bool ok = f[2] != f[3];       // c in Y: |ab|, |ac|, |bc| are different
    for (int i = 1; i < 5 && ok; i++) { if (f[i] > mx + 1) ok = false; mx = max(mx, f[i]); for (int j = 0; j < i; j++) if (f[i] == f[j] && !e[i][j]) ok = false; }
    if (!ok) continue;
    NL = mx + 1; for (int l = 0; l < NL; l++) for (int i = 0; i < 5; i++) if (f[i] == l) { LV[l] = V[i]; break; }
    int z[4][4] = {{-1, f[0], f[1], f[2]}, {f[0], -1, f[1], f[3]}, {f[1], f[1], -1, f[4]}, {f[2], f[3], f[4], -1}}; memcpy(bl, z, sizeof bl);
    static Normals g; for (int i = 0; i < 4; i++) g.pt[i] = &B[i]; g.clear();
    int d[6][6]; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) d[i][j] = bl[i][j];
    if (g.ok(d, 4) && !impossible(need, wmin)) return false;
  }
  return true;
}
static void init() { int k = 0; for (int j = 1; j < 6; j++) for (int i = 0; i < j; i++) P1[k] = i, P2[k++] = j; }

#ifndef TEST
// ---------- the slabs ----------
// A piece [k,k+1] of N stands for .8661 k/N <= y <= .8661 (k+1)/N, where N = 55 2^d; squares are given in units 1/U.
// Output: "C N k I J S": closed for the piece k of N and the square [I,I+S] x [J,J+S]/U, relative to the squares closed before for the same y.
//         "O N k I J S": not closed, treated again in the next pass (an O line of pass 3 is a failure). "DONE q" if nothing is left.
const long U = 32768, E6 = 1000000;
struct Sq { long i, j, s; }; struct Piece { long N, k; vector<Sq> open; }; struct Closed { long N, k; Sq b; };
vector<Closed> LIST; vector<Piece> LEFT;
static bool in_disc(const Sq& b, long px, long py, long r) {   // disc with centre (px,py) and radius r in units 1/E6, compared in integers
  __int128 dx = max(labs(b.i*E6 - px*U), labs((b.i + b.s)*E6 - px*U)), dy = max(labs(b.j*E6 - py*U), labs((b.j + b.s)*E6 - py*U)), R = (__int128)r*U;
  return dx*dx + dy*dy < R*R;
}
static bool exempt(const Sq& b, long N, long k) {   // the exceptional discs of the claim
  long lo = 866100*k/N, hi = (866100*(k + 1) + N - 1)/N;
  if (in_disc(b, E6, 0, 14000) || (in_disc(b, E6/2, lo, 120000) && in_disc(b, E6/2, hi, 120000))) return true;
  if (k*224 >= 73*N && (k + 1)*224 <= 76*N && in_disc(b, E6/2, -288700, 10000)) return true;
  return (k + 1)*224 <= N && (in_disc(b, 750000, 433013, 4000) || in_disc(b, 750000, -433013, 4000));
}
static void quarter(const Sq& b, vector<Sq>& v) { long h = b.s/2; for (int p = 0; p < 2; p++) for (int q = 0; q < 2; q++) v.push_back({b.i + p*h, b.j + q*h, h}); }
static bool open_square(const Grid& G, const Sq& b) {
  long g = U/G.N; for (long i = b.i/g; i*g < b.i + b.s && i < G.N; i++) for (long j = b.j + G.M*g >= 0 ? (b.j + G.M*g)/g : 0; j*g < b.j + G.M*g + b.s; j++) if (!G.z[i*2*G.M + j]) return true;
  return false;
}
static void mark(Grid& G, const Sq& b) {      // the square and its image under x -> 1-x; squares smaller than the grid are not marked
  long g = U/G.N; if (b.s < g) return;
  for (long i = b.i/g; i < (b.i + b.s)/g; i++) for (long j = b.j/g + G.M; j < (b.j + b.s)/g + G.M; j++) G.z[i*2*G.M + j] = G.z[(G.N - 1 - i)*2*G.M + j] = 1;
}
// Tries the squares cur for one piece and cuts them down to the side smin; then halves the piece, at most depth times.
// smin = 0: the squares are cut only together with the piece (passes 2 and 3).
static void run(long N, long k, vector<Sq> cur, Grid G, int depth, long smin, double seconds, double grow) {
  EMPTY = &G; double y0 = .8661*k/N, y1 = .8661*(k + 1)/N;
  auto far = [&](const Sq& b) { double x = (b.i + b.s/2.)/U, y = (b.j + b.s/2.)/U; return min(hypot(x - 1, y), hypot(x - .5, y - (y0 + y1)/2)); };
  while (true) {
    sort(cur.begin(), cur.end(), [&](const Sq& u, const Sq& v) { return u.s != v.s ? u.s > v.s : far(u) > far(v); });   // near b and m last
    vector<Sq> left; bool progress = false;
    for (auto& b : cur) {
      if (!open_square(G, b) || exempt(b, N, k)) continue;
      if (closed(y0 - 1e-12, y1 + 1e-12, b.i/(double)U, (b.i + b.s)/(double)U, b.j/(double)U, (b.j + b.s)/(double)U, FURTHER, seconds)) {
        progress = true; mark(G, b); LIST.push_back({N, k, b}); printf("C %ld %ld %ld %ld %ld\n", N, k, b.i, b.j, b.s);
      } else left.push_back(b);
    }
    cur.clear(); bool cut = false;
    for (auto& b : left) if (smin && b.s > smin) cut = true, quarter(b, cur); else cur.push_back(b);
    if (cur.empty() || (!cut && !progress)) break;
  }
  vector<Sq> r; for (auto& b : cur) if (open_square(G, b) && !exempt(b, N, k)) r.push_back(b);
  fflush(stdout); if (r.empty()) return;
  if (!depth) { for (auto& b : r) printf("O %ld %ld %ld %ld %ld\n", N, k, b.i, b.j, b.s); LEFT.push_back({N, k, r}); fflush(stdout); return; }
  if (!smin) { cur.clear(); for (auto& b : r) if (b.s > 1) quarter(b, cur); else cur.push_back(b); r = cur; }
  for (long u = 2*k; u < 2*k + 2; u++) run(2*N, u, r, G, depth - 1, smin ? max(smin/2, U/2048) : 0, seconds*grow, grow);
}
int main(int argc, char** argv) {
  init(); bool all = true;
  for (int a = 1; a < argc; a++) {
    long q = atol(argv[a]); double t0 = now(); LIST.clear(); LEFT.clear();
    // pass 1: squares of side 1/32, cut down to 1/256; the piece is halved up to 6 times, the smallest side at last 1/2048; time limit .15 s, tripled each time
    NODE_LIMIT = 4000; VERTEX_LIMIT = 6000; vector<Sq> v; for (long i = U/2; i < U; i += U/32) for (long j = -U/8*7; j < U/8*7; j += U/32) v.push_back({i, j, U/32});
    run(55, q, v, Grid(1024), 6, U/256, .15, 3);
    printf("PASS 1 slab %ld closed %zu pieces left %zu seconds %.0f\n", q, LIST.size(), LEFT.size(), now() - t0); fflush(stdout);
    // passes 2 and 3: only what is left, with a finer grid and larger limits
    for (int pass = 2; pass < 4 && !LEFT.empty(); pass++) {
      NODE_LIMIT = pass == 2 ? 200000 : 3000000; VERTEX_LIMIT = 20000; vector<Piece> todo; todo.swap(LEFT);
      for (auto& z : todo) {
        Grid G(4096); for (auto& c : LIST) if (z.N % c.N == 0 && z.k/(z.N/c.N) == c.k) mark(G, c.b);
        run(z.N, z.k, z.open, G, pass == 2 ? 2 : 3, 0, pass == 2 ? 20 : 250, 1);
      }
      printf("PASS %d slab %ld closed %zu pieces left %zu seconds %.0f\n", pass, q, LIST.size(), LEFT.size(), now() - t0); fflush(stdout);
    }
    printf("%s %ld seconds %.0f\n", LEFT.empty() ? "DONE" : "NOT CLOSED", q, now() - t0); fflush(stdout); all &= LEFT.empty();
  }
  return !all;
}
#else
// ---------- test: the points of a known tame set must survive every step ----------
long levels = 0, npoint = 0, npair = 0, lost = 0;
static double dist(Pt a, Pt b) { return hypot(a.x - b.x, a.y - b.y); }
static void follow(vector<Cell>& C) {
  double L[5]; fill(L, L + 5, -1.); static Pair c;   // only if the partition of the base distances is the true one
  for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { double z = dist(TB[i], TB[j]), &x = L[bl[i][j]]; if (x < 0) x = z; else if (fabs(x - z) > 1e-7) return; }
  for (int i = 0; i < NL; i++) for (int j = 0; j < i; j++) if (fabs(L[i] - L[j]) < 1e-7) return;
  levels++; vector<pair<int, Type>> f;
  for (auto& p : TP) {
    Type t; int nx = NL, k = -1, hit = -1; npoint++;
    for (int X = 0; X < 4; X++) { double z = dist(p, TB[X]); int g = -1; for (int l = 0; l < NL; l++) if (fabs(z - L[l]) < 1e-7) g = l; for (int Y = 0; Y < X; Y++) if (g < 0 && fabs(dist(p, TB[Y]) - z) < 1e-7) g = t.l[Y]; t.l[X] = g < 0 ? nx++ : g; }
    for (int q = 0; q < 12 && k < 0; q++) if (on_curve(q, t)) k = q;
    if (k < 0) { lost++; continue; }
    double s; int u = k < 3 ? k : (k - 3)%3; Pt A1 = TB[S1[u]], A2 = TB[S2[u]]; double dx = A2.x - A1.x, dy = A2.y - A1.y;
    if (k < 3) s = (-(p.x - (A1.x + A2.x)/2)*dy + (p.y - (A1.y + A2.y)/2)*dx)/(dx*dx + dy*dy);
    else { Pt X = TB[TRI[(k - 3)/3]]; s = remainder(atan2(p.y - X.y, p.x - X.x) - atan2(dy, dx), 2*M_PI); }
    for (size_t i = 0; i < C.size() && hit < 0; i++) if (C[i].k == k && fabs(s - C[i].t) <= C[i].h + 1e-9) for (auto& z : C[i].ty) if (!memcmp(z.l, t.l, 4)) hit = i;
    if (hit < 0) lost++; else f.push_back({hit, t});
  }
  for (size_t i = 0; i < f.size(); i++) for (size_t j = 0; j < f.size(); j++) if (i != j) { make_pair_data(C[f[i].first], C[f[j].first], c); npair++; if (c.dead || !together(c, f[i].second, f[j].second)) lost++; }
}
static bool caps_hold(const vector<Pt>& V) {  // at most 3 points on circles about base points and on their bisectors, at most 2 at distance 1 from a or b
  for (int X = 0; X < 4; X++) {
    vector<double> d; for (auto& z : V) if (dist(z, TB[X]) > 1e-9) d.push_back(dist(z, TB[X]));
    sort(d.begin(), d.end()); for (size_t i = 3; i < d.size(); i++) if (d[i] - d[i - 3] < 1e-7) return false;
    for (int Y = 0; Y < X; Y++) { int k = 0; for (auto& z : V) k += fabs(dist(z, TB[X]) - dist(z, TB[Y])) < 1e-7; if (k > 3) return false; }
  }
  int u = 0; for (size_t i = 2; i < V.size(); i++) u += fabs(dist(V[i], TB[0]) - 1) < 1e-7 || fabs(dist(V[i], TB[1]) - 1) < 1e-7;
  return u <= 2;
}
int main(int argc, char** argv) {
  init(); NODE_LIMIT = 4000; VERTEX_LIMIT = 6000; mt19937 g(atoi(argv[1])); double limit = atof(argv[2]), t0 = now(); RULE = argc > 4 ? atoi(argv[4]) : 0;
  uniform_real_distribution<double> R(0, 1); ifstream in(argv[3]); int m; vector<vector<Pt>> all; long runs = 0, wrong = 0; size_t most = 0;
  while (in >> m) { vector<Pt> S(m); for (auto& p : S) in >> p.x >> p.y; all.push_back(S); }
  while (now() - t0 < limit) {
    auto& S = all[g()%all.size()]; m = S.size(); double D = 0; for (auto& p : S) for (auto& q : S) D = max(D, dist(p, q));
    int a = g()%m, b = g()%m; if (a == b || dist(S[a], S[b]) < D - 1e-8) continue;
    double ex = (S[b].x - S[a].x)/D, ey = (S[b].y - S[a].y)/D; vector<Pt> T; for (auto& p : S) { double x = (p.x - S[a].x)/D, y = (p.y - S[a].y)/D; T.push_back({x*ex + y*ey, y*ex - x*ey}); }
    vector<int> ms, cs; for (int q = 0; q < m; q++) if (q != a && q != b) { double A1 = dist(T[q], {0, 0}), A2 = dist(T[q], {1, 0}); if (fabs(A1 - A2) < 1e-7) ms.push_back(q); else if (fabs(A1 - 1) > 1e-7 && fabs(A2 - 1) > 1e-7) cs.push_back(q); }
    if (ms.empty() || cs.empty()) continue;
    int M = ms[g()%ms.size()], c = cs[g()%cs.size()]; TB = {{0, 0}, {1, 0}, T[M], T[c]}; TP.clear();
    vector<int> o(m); iota(o.begin(), o.end(), 0); shuffle(o.begin(), o.end(), g); auto V = TB; if (!caps_hold(V)) continue;
    for (int q : o) if (q != a && q != b && q != M && q != c) { auto Z = V; Z.push_back(T[q]); if (caps_hold(Z)) V = Z, TP.push_back(T[q]); }
    if (TP.size() < 2) continue;
    double h = pow(10, -1.8 - 1.6*R(g)), hy = h*(.3 + .9*R(g)); auto near = [&](double x, double r) { return x + r*.95*(2*R(g) - 1); };
    double y = near(TB[2].y, hy), x = near(TB[3].x, h), z = near(TB[3].y, h);
    runs++; most = max(most, TP.size()); wrong += closed(y - hy, y + hy, x - h, x + h, z - h, z + h, TP.size(), 6);
  }
  printf("wrong rule %d: boxes %ld, closed although the points exist %ld, most further points %zu\nfollowed: %ld times, %ld points, %ld ordered pairs, LOST %ld\n", RULE, runs, wrong, most, levels, npoint, npair, lost);
  return wrong || lost;
}
#endif

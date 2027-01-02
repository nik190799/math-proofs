// box test: base B(params) in interval arithmetic, places + classes.
#include <bits/stdc++.h>
using namespace std;

static const double RE = 2e-15; // relative margin per operation: at least 9 roundings of 1.1e-16 each
struct I {
  double c, g[3], r, l, h; // value = c + sum g_i e_i + r e', and in [l,h]
  I(double a = 0) : c(a), g{0, 0, 0}, r(0), l(a), h(a) {}
  I(double a, double b) : c((a + b) / 2), g{0, 0, 0}, r((b - a) / 2 * (1 + RE)), l(a), h(b) {}
  void fin() {
    double w = fabs(g[0]) + fabs(g[1]) + fabs(g[2]) + r;
    w *= 1 + RE;
    l = c - w - fabs(c) * RE;
    h = c + w + fabs(c) * RE;
  }
  void cut(double a, double b) {
    if (a > l) l = a;
    if (b < h) h = b;
  }
};
static inline bool isz(const I &a) { return a.l == 0 && a.h == 0; }
static inline double dn(double x) { return x - fabs(x) * RE - 1e-300; }
static inline double up(double x) { return x + fabs(x) * RE + 1e-300; }
static inline double wg(const I &a) { return fabs(a.g[0]) + fabs(a.g[1]) + fabs(a.g[2]); }
static inline I operator+(const I &a, const I &b) {
  I o;
  if (isz(a)) return b;
  if (isz(b)) return a;
  o.c = a.c + b.c;
  for (int i = 0; i < 3; i++) o.g[i] = a.g[i] + b.g[i];
  o.r = a.r + b.r;
  o.r += RE * (fabs(a.c) + fabs(b.c) + wg(a) + wg(b) + o.r);
  o.fin();
  o.cut(dn(a.l + b.l), up(a.h + b.h));
  return o;
}
static inline I operator-(const I &a) {
  I o = a;
  o.c = -a.c;
  for (int i = 0; i < 3; i++) o.g[i] = -a.g[i];
  o.l = -a.h;
  o.h = -a.l;
  return o;
}
static inline I operator-(const I &a, const I &b) { return a + (-b); }
static inline bool isc(const I &a) { return a.l == a.h && a.c == a.l && a.r == 0 && a.g[0] == 0 && a.g[1] == 0 && a.g[2] == 0; }
static inline I operator*(const I &a, const I &b) {
  if (isc(a) && a.c == 0) return I(0);
  if (isc(b) && b.c == 0) return I(0);
  I o;
  o.c = a.c * b.c;
  double wa = 0, wb = 0;
  for (int i = 0; i < 3; i++) {
    o.g[i] = a.c * b.g[i] + b.c * a.g[i];
    wa += fabs(a.g[i]);
    wb += fabs(b.g[i]);
  }
  o.r = fabs(a.c) * b.r + fabs(b.c) * a.r + (wa + a.r) * (wb + b.r);
  o.r += 4 * RE * (fabs(o.c) + fabs(a.c) * wb + fabs(b.c) * wa + o.r);
  o.fin();
  double p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, s = a.h * b.h;
  o.cut(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s))));
  return o;
}
static inline I sq(const I &a) {
  I o;
  o.c = a.c * a.c;
  double w = 0;
  for (int i = 0; i < 3; i++) {
    o.g[i] = 2 * a.c * a.g[i];
    w += fabs(a.g[i]);
  }
  if (isc(a)) {
    I z(o.c);
    if (o.c != 0) {
      z.r = RE * o.c;
      z.l = dn(o.c);
      z.h = up(o.c);
    }
    return z;
  }
  double t = w + a.r;
  o.c += t * t / 2;
  o.r = 2 * fabs(a.c) * a.r + t * t / 2;
  o.r += 3 * RE * (o.c + 2 * fabs(a.c) * w + o.r);
  o.fin();
  double p = a.l * a.l, q = a.h * a.h;
  o.cut((a.l <= 0 && a.h >= 0) ? 0 : dn(min(p, q)), up(max(p, q)));
  return o;
}
static inline I lin(const I &a, double al, double be, double de, double lo, double hi) { // al*a+be +- de
  I o;
  o.c = al * a.c + be;
  for (int i = 0; i < 3; i++) o.g[i] = al * a.g[i];
  o.r = fabs(al) * a.r + de + 3 * RE * (fabs(al * a.c) + fabs(be) + fabs(al) * (fabs(a.g[0]) + fabs(a.g[1]) + fabs(a.g[2])));
  o.fin();
  o.cut(lo, hi);
  return o;
}
static inline I inv(const I &a) {
  double lo = dn(1 / a.h), hi = up(1 / a.l);
  if (isc(a)) return I(lo, hi); // Chebyshev, sign definite
  double s = a.l > 0 ? 1 : -1, L = a.l > 0 ? a.l : -a.h, H = a.l > 0 ? a.h : -a.l;
  double al = -1 / (L * H);
  double top = 1 / L + 1 / H, bot = 2 / sqrt(L * H); // f - al*x between bot and top
  double be = (top + bot) / 2, de = (top - bot) / 2 * (1 + 1e-12) + 4 * RE * top;
  return lin(a, al, s * be, de, lo, hi);
}
static inline bool z0(const I &a) { return a.l <= 0 && a.h >= 0; }
static inline I sqr(const I &a) {
  double L = a.l <= 0 ? 0 : a.l, H = a.h <= 0 ? 0 : a.h, lo = L == 0 ? 0 : dn(sqrt(L)), hi = up(sqrt(H));
  if (H == 0) return I(0);
  if (isc(a)) return I(lo, hi);
  double sl = sqrt(L), sh = sqrt(H), al = 1 / (sl + sh); // f-al*x : at ends sl*sh/(sl+sh), max at x=1/(4al^2): 1/(4al)
  double bot = sl * sh / (sl + sh), top = (sl + sh) / 4;
  if (top < bot) top = bot;
  return lin(a, al, (top + bot) / 2, (top - bot) / 2 * (1 + 1e-12) + 4 * RE * sh, lo, hi);
}
static inline bool ov(const I &a, const I &b) {
  if (a.l > b.h || b.l > a.h) return false;
  double d = fabs(a.c - b.c), w = fabs(a.g[0] - b.g[0]) + fabs(a.g[1] - b.g[1]) + fabs(a.g[2] - b.g[2]) + a.r + b.r;
  return d <= w * (1 + RE) + 4 * RE * (fabs(a.c) + fabs(b.c));
}
static inline I meet(const I &a, const I &b) {
  I o = (a.h - a.l <= b.h - b.l) ? a : b;
  o.cut(max(a.l, b.l), min(a.h, b.h));
  if (o.l > o.h) o.h = o.l;
  return o;
}
static inline I par(double lo, double hi, int i) {
  I o;
  o.c = (lo + hi) / 2;
  o.g[i] = (hi - lo) / 2 * (1 + RE);
  o.r = RE * fabs(o.c);
  o.fin();
  return o;
}
struct P {
  I x, y;
};
struct Crv {
  int t, i, j, k;
}; // t=0 bisector ij ; t=1 circle centre i radius |jk|
int NB;
P B[12];
I L2[12][12];
int LF[12][3];
int NAx; // linear forms of axis points
struct It {
  int k[12]; /* GEN: class gc of |y-B_i| if known exactly from the two curves that define y, else -1 */
  P y;
  I d[12];
  unsigned long long eq; /*pair i<j possibly equal*/
  unsigned long long eqL[12];
};
static int pid[12][12];
long statItems = 0, statBox = 0;
int CAP = 139;
// GEN: equalities between distances of B are read off at one generic point of the stratum (gx,gy); distances that differ there are different on the whole stratum by its definition.
static bool GEN = false;
static int gc[12][12];
static double gx[12], gy[12];
static bool MULTI = false;
static int gcE[12][12]; /* MULTI (elim.cpp, several extra points): gc merges distances that MAY be equal, gcE only those that ARE equal */
static void gensample() {
  vector<double> v;
  for (int i = 0; i < NB; i++)
    for (int j = 0; j < NB; j++) {
      double q = (gx[i] - gx[j]) * (gx[i] - gx[j]) + (gy[i] - gy[j]) * (gy[i] - gy[j]);
      int f = -1;
      for (size_t k = 0; k < v.size(); k++)
        if (fabs(v[k] - q) < 1e-9 * (1 + q)) f = k;
      if (f < 0) {
        f = v.size();
        v.push_back(q);
      }
      gc[i][j] = f;
    }
}
struct Four {
  int v[4];
};
vector<Four> F;
static int NR = 2; // number of first fours tried
static bool goodset(int *v) {
  if (GEN) {
    int L[6], c = 0;
    for (int a = 0; a < 4; a++)
      for (int b = a + 1; b < 4; b++) L[c++] = gc[v[a]][v[b]];
    for (int a = 0; a < 6; a++)
      for (int b = 0; b < a; b++)
        if (L[a] == L[b]) return false;
    return true;
  }
  I L[6];
  int c = 0;
  for (int a = 0; a < 4; a++)
    for (int b = a + 1; b < 4; b++) L[c++] = L2[v[a]][v[b]];
  for (int a = 0; a < 6; a++) {
    if (L[a].l <= 0) return false;
    for (int b = a + 1; b < 6; b++)
      if (ov(L[a], L[b])) return false;
  }
  return true;
}
static int crvof(const Four &f, Crv *o) {
  int c = 0;
  for (int a = 0; a < 4; a++)
    for (int b = a + 1; b < 4; b++) o[c++] = {0, f.v[a], f.v[b], 0};
  for (int i = 0; i < 4; i++)
    for (int a = 0; a < 4; a++)
      for (int b = a + 1; b < 4; b++) o[c++] = {1, f.v[i], f.v[a], f.v[b]};
  return c;
}
struct Ln {
  I a, b, c;
}; // a x+b y=c
static Ln bis(int i, int j) {
  I dx = B[j].x - B[i].x, dy = B[j].y - B[i].y;
  I c = (sq(B[j].x) - sq(B[i].x) + sq(B[j].y) - sq(B[i].y)) * I(.5);
  // c via product for less width
  I c2 = (dx * (B[j].x + B[i].x) + dy * (B[j].y + B[i].y)) * I(.5);
  return {dx, dy, meet(c, c2)};
}
static bool possSame(const Crv &c, const Crv &d) {
  if (MULTI) {
    if (c.t != d.t) return false;
    if (c.t == 1) return c.i == d.i && gc[c.j][c.k] == gc[d.j][d.k];
    if (c.i == d.i && c.j == d.j) return true;
    if (c.j < 5 && d.j < 5 && c.i < 5 && d.i < 5) return gx[c.i] + gx[c.j] == gx[d.i] + gx[d.j];
    Ln p = bis(c.i, c.j), q = bis(d.i, d.j);
    return z0(p.a * q.b - p.b * q.a) && z0(p.a * q.c - p.c * q.a) && z0(p.b * q.c - p.c * q.b);
  }
  if (GEN) {
    if (c.t != d.t) return false;
    if (c.t == 1) return c.i == d.i && gc[c.j][c.k] == gc[d.j][d.k];
    double a = gx[c.j] - gx[c.i], b = gy[c.j] - gy[c.i], e = gx[d.j] - gx[d.i], f = gy[d.j] - gy[d.i];
    if (fabs(a * f - b * e) > 1e-9 * (hypot(a, b) * hypot(e, f))) return false;
    double mx = (gx[d.i] + gx[d.j] - gx[c.i] - gx[c.j]) / 2, my = (gy[d.i] + gy[d.j] - gy[c.i] - gy[c.j]) / 2;
    return fabs(mx * a + my * b) <= 1e-9 * (1 + hypot(mx, my)) * hypot(a, b);
  }
  if (c.t != d.t) return false;
  if (c.t == 1) {
    if (c.i == d.i) return ov(L2[c.j][c.k], L2[d.j][d.k]);
    return ov(B[c.i].x, B[d.i].x) && ov(B[c.i].y, B[d.i].y) && ov(L2[c.j][c.k], L2[d.j][d.k]);
  }
  if (c.i == d.i && c.j == d.j) return true;
  Ln p = bis(c.i, c.j), q = bis(d.i, d.j);
  return z0(p.a * q.b - p.b * q.a) && z0(p.a * q.c - p.c * q.a) && z0(p.b * q.c - p.c * q.b);
}
// intersection; returns number of boxes, -1 if unlocalised
static bool axisTangent(const Crv &c, const Crv &d) { // both symmetric about l and identically through a common axis point
  auto sym = [&](const Crv &u) { return u.i < NAx && u.j < NAx && (u.t == 0 || u.k < NAx); };
  if (!sym(c) || !sym(d)) return false;
  int X[2][2][3];
  int n[2];
  const Crv *w[2] = {&c, &d};
  for (int e = 0; e < 2; e++) {
    const Crv &u = *w[e];
    if (u.t == 0) {
      n[e] = 1;
      for (int z = 0; z < 3; z++) X[e][0][z] = LF[u.i][z] + LF[u.j][z];
    } else {
      n[e] = 2;
      for (int z = 0; z < 3; z++) {
        int r = LF[u.j][z] - LF[u.k][z];
        X[e][0][z] = 2 * (LF[u.i][z] + r);
        X[e][1][z] = 2 * (LF[u.i][z] - r);
      }
    }
  }
  for (int a = 0; a < n[0]; a++)
    for (int b = 0; b < n[1]; b++)
      if (!memcmp(X[0][a], X[1][b], sizeof X[0][a])) return true;
  return false;
}
static bool onC(const Crv &c, int b) {
  if (MULTI) return c.t == 1 ? c.i != b && gcE[c.i][b] == gcE[c.j][c.k] : gcE[c.i][b] == gcE[c.j][b];
  return c.t == 1 ? c.i != b && gc[c.i][b] == gc[c.j][c.k] : gc[c.i][b] == gc[c.j][b];
}
static bool BASEPT = !getenv("NOBP");
static int isect(const Crv &c, const Crv &d, P *o) {
  if (axisTangent(c, d)) return 0;
  if (GEN && BASEPT) {
    int bp = -1, nb = 0;
    for (int b = 0; b < NB; b++)
      if (onC(c, b) && onC(d, b)) bp = b, nb++; // common points that are points of B, known from exact classes
    if (nb >= 2 || (nb == 1 && c.t == 0 && d.t == 0)) return 0;
    if (nb == 1) {
      const Crv &k = c.t ? c : d, &e = c.t ? d : c;
      P m = B[k.i], n;
      if (e.t) {
        if (c.i == d.i) return 0;
        n.x = B[e.i].x - m.x;
        n.y = B[e.i].y - m.y;
      } else {
        n.x = B[e.j].x - B[e.i].x;
        n.y = B[e.j].y - B[e.i].y;
      }
      I n2 = sq(n.x) + sq(n.y);
      if (n2.l <= 0) return -2;
      I wx = B[bp].x - m.x, wy = B[bp].y - m.y;
      I in = inv(n2);
      I cr = (n.x * wy - n.y * wx) * in * I(2);
      o[0] = {B[bp].x + n.y * cr, B[bp].y - n.x * cr};
      return 1;
    }
  }
  if (c.t == 0 && d.t == 0) {
    Ln p = bis(c.i, c.j), q = bis(d.i, d.j);
    I D = p.a * q.b - p.b * q.a;
    if (D.l == 0 && D.h == 0) return 0;
    if (z0(D)) return -1;
    I r = inv(D);
    o[0] = {(p.c * q.b - p.b * q.c) * r, (p.a * q.c - p.c * q.a) * r};
    return 1;
  }
  Ln l;
  Crv k = c;
  if (c.t == 0) {
    l = bis(c.i, c.j);
    k = d;
  } else if (d.t == 0)
    l = bis(d.i, d.j);
  else {
    if (c.i == d.i) return 0;
    const P &u = B[c.i], &v = B[d.i]; // |y-u|^2=r, |y-v|^2=s : 2(v-u).y = r-s+|v|^2-|u|^2
    l.a = (v.x - u.x);
    l.b = (v.y - u.y);
    l.c = (L2[c.j][c.k] - L2[d.j][d.k] + (v.x - u.x) * (v.x + u.x) + (v.y - u.y) * (v.y + u.y)) * I(.5);
  }
  I n2 = sq(l.a) + sq(l.b);
  const P &m = B[k.i];
  I r2 = L2[k.j][k.k];
  I tt = (l.c - l.a * m.x - l.b * m.y);
  if ((sq(tt) - r2 * n2).l > 0) return 0; /* line surely misses the circle, no division */
  if (n2.l <= 0) return -1;
  I in = inv(n2); // foot = m + (tt/n2) n
  if (c.t == 1 && d.t == 1) {
    const P &u = B[c.i], &v = B[d.i];
    tt = meet(tt, (L2[c.j][c.k] - L2[d.j][d.k] + n2) * I(.5));
  }
  I h2 = r2 * in - sq(tt * in);
  if (h2.h < 0) return 0;
  I h = sqr(h2);
  I t = tt * in;
  I bx = m.x + t * l.a, by = m.y + t * l.b;
  o[0] = {bx - h * l.b, by + h * l.a};
  o[1] = {bx + h * l.b, by - h * l.a};
  return 2;
}
static void setk(It &q, const Crv &c, const Crv &d) {
  for (int i = 0; i < 12; i++) q.k[i] = -1;
  if (!GEN) return;
  const Crv *w[2] = {&c, &d};
  for (auto u : w)
    if (u->t == 1) q.k[u->i] = gc[u->j][u->k];
  for (int r = 0; r < 2; r++)
    for (auto u : w)
      if (u->t == 0) {
        if (q.k[u->i] >= 0)
          q.k[u->j] = q.k[u->i];
        else if (q.k[u->j] >= 0)
          q.k[u->i] = q.k[u->j];
      }
}
static void nok(It &q) {
  for (int i = 0; i < 12; i++) q.k[i] = -1;
}
static bool fill(It &q) {
  for (int i = 0; i < NB; i++) {
    q.d[i] = sq(q.y.x - B[i].x) + sq(q.y.y - B[i].y);
    if (q.d[i].h < 1e-300) return false;
  }
  q.eq = 0;
  for (int i = 0; i < NB; i++)
    for (int j = i + 1; j < NB; j++)
      if (q.k[i] >= 0 && q.k[j] >= 0) {
        if (q.k[i] == q.k[j]) q.eq |= 1ull << pid[i][j];
      } else if (ov(q.d[i], q.d[j])) {
        Ln p = bis(i, j);
        if (ov(p.a * q.y.x + p.b * q.y.y, p.c)) q.eq |= 1ull << pid[i][j];
      }
  for (int i = 0; i < NB; i++) {
    q.eqL[i] = 0;
    for (int a = 0; a < NB; a++)
      for (int b = a + 1; b < NB; b++)
        if (q.k[i] >= 0 ? q.k[i] == gc[a][b] : ov(q.d[i], L2[a][b])) q.eqL[i] |= 1ull << pid[a][b];
  }
  return true;
}
vector<unsigned long long> Fm;
static bool alive(const It &q) {
  for (size_t f = 0; f < F.size(); f++) {
    if (q.eq & Fm[f]) continue;
    bool ok = false;
    for (int a = 0; a < 4 && !ok; a++)
      if (q.eqL[F[f].v[a]] & Fm[f]) ok = true;
    if (!ok) return false;
  }
  return true;
}
// lazy version of fill+alive: distances first, then four by four with early exit; the full tables only for survivors
// plain interval prefilter (true = may be alive). dn/up margins as everywhere
static double L2l[66], L2h[66]; // set in boundBox, index pid
static bool quick0(const P &y) {
  double l[12], h[12];
  for (int i = 0; i < NB; i++) {
    double a = y.x.l - B[i].x.h, b = y.x.h - B[i].x.l, c = y.y.l - B[i].y.h, d = y.y.h - B[i].y.l;
    double mx = max(fabs(a), fabs(b)), my = max(fabs(c), fabs(d));
    double nx = a > 0 ? a : b < 0 ? -b : 0, ny = c > 0 ? c : d < 0 ? -d : 0;
    l[i] = (nx * nx + ny * ny) * (1 - 1e-13) -
           1e-13 * (mx * (fabs(y.x.h) + fabs(y.x.l) + fabs(B[i].x.h) + fabs(B[i].x.l)) +
                    my * (fabs(y.y.h) + fabs(y.y.l) + fabs(B[i].y.h) + fabs(B[i].y.l))) -
           1e-300;
    h[i] = (mx * mx + my * my) * (1 + 1e-13) +
           1e-13 * (mx * (fabs(y.x.h) + fabs(y.x.l) + fabs(B[i].x.h) + fabs(B[i].x.l)) +
                    my * (fabs(y.y.h) + fabs(y.y.l) + fabs(B[i].y.h) + fabs(B[i].y.l))) +
           1e-300;
  }
  int np = NB * (NB - 1) / 2;
  unsigned long long el[12], eq = 0;
  for (int i = 0; i < NB; i++) {
    unsigned long long m = 0;
    double a = l[i], b = h[i];
    for (int k = 0; k < np; k++) m |= (unsigned long long)((a <= L2h[k]) & (b >= L2l[k])) << k;
    el[i] = m;
    for (int j = i + 1; j < NB; j++)
      if (a <= h[j] && l[j] <= b) eq |= 1ull << pid[i][j];
  }
  for (size_t f = 0; f < F.size(); f++) {
    const int *v = F[f].v;
    if (!((eq | el[v[0]] | el[v[1]] | el[v[2]] | el[v[3]]) & Fm[f])) return false;
  }
  return true;
}
static bool quick(It &q) {
  if (!quick0(q.y)) return false;
  for (int i = 0; i < NB; i++) {
    q.d[i] = sq(q.y.x - B[i].x) + sq(q.y.y - B[i].y);
    if (q.d[i].h < 1e-300) return false;
  }
  unsigned long long ke = 0, ve = 0, kl[12] = {0}, vl[12] = {0};
  for (size_t f = 0; f < F.size(); f++) {
    const int *v = F[f].v;
    bool ok = false;
    for (int a = 0; a < 4 && !ok; a++)
      for (int b = 0; b < 4 && !ok; b++)
        for (int c = b + 1; c < 4; c++) {
          unsigned long long m = 1ull << pid[v[b]][v[c]];
          if (!(kl[v[a]] & m)) {
            kl[v[a]] |= m;
            if (ov(q.d[v[a]], L2[v[b]][v[c]])) vl[v[a]] |= m;
          }
          if (vl[v[a]] & m) {
            ok = true;
            break;
          }
        }
    for (int a = 0; a < 4 && !ok; a++)
      for (int b = a + 1; b < 4; b++) {
        unsigned long long m = 1ull << pid[v[a]][v[b]];
        if (!(ke & m)) {
          ke |= m;
          if (ov(q.d[v[a]], q.d[v[b]])) {
            Ln p = bis(v[a], v[b]);
            if (ov(p.a * q.y.x + p.b * q.y.y, p.c)) ve |= m;
          }
        }
        if (ve & m) {
          ok = true;
          break;
        }
      }
    if (!ok) return false;
  }
  return true;
}
struct Tr {
  int v[3];
  unsigned long long m;
};
vector<Tr> TR;
static int TRM[64];
static bool tgood(const It &q, const Tr &t) {
  if (q.eq & t.m) return false;
  for (int a = 0; a < 3; a++)
    if (q.eqL[t.v[a]] & t.m) return false;
  return true;
}

vector<unsigned> LM;
unsigned AXM = 0;
static void lines(int NA) {
  set<unsigned> S;
  if (NA == 5 && NB == 6 && GEN) {
    LM.clear();
    for (int i = 0; i < 5; i++) LM.push_back((1u << i) | 32u);
    AXM = 31;
    return;
  } /* y is off l, so the line y B_i holds no other point of B */
  for (int i = 0; i < NB; i++)
    for (int j = i + 1; j < NB; j++) {
      if (j < NA) continue;
      unsigned m = (1u << i) | (1u << j);
      for (int k = 0; k < NB; k++)
        if (k != i && k != j && z0((B[j].x - B[i].x) * (B[k].y - B[i].y) - (B[j].y - B[i].y) * (B[k].x - B[i].x))) m |= 1u << k;
      S.insert(m);
    }
  for (int i = 0; i < NA; i++) S.insert(1u << i);
  LM.assign(S.begin(), S.end());
  AXM = (1u << NA) - 1;
}
// true: S cannot contain two different points, one in y and one in z
static bool incomp(const It &y, const It &z, unsigned long long gy, unsigned long long gz) {
  unsigned long long g = gy & gz;
  if (!g) return false;
  {
    double a = y.y.x.l - z.y.x.h, b = y.y.x.h - z.y.x.l, c = y.y.y.l - z.y.y.h, d = y.y.y.h - z.y.y.l;
    double mx = max(fabs(a), fabs(b)), my = max(fabs(c), fabs(d)), nx = a > 0 ? a : b < 0 ? -b : 0, ny = c > 0 ? c : d < 0 ? -d : 0;
    double er = 1e-13 * (mx * (fabs(y.y.x.l) + fabs(y.y.x.h) + fabs(z.y.x.l) + fabs(z.y.x.h)) +
                         my * (fabs(y.y.y.l) + fabs(y.y.y.h) + fabs(z.y.y.l) + fabs(z.y.y.h))) +
                1e-300,
           l = (nx * nx + ny * ny) * (1 - 1e-13) - er, h = (mx * mx + my * my) * (1 + 1e-13) + er;
    unsigned bd = 0;
    for (int i = 0; i < NB; i++)
      if ((l <= y.d[i].h && y.d[i].l <= h) || (l <= z.d[i].h && z.d[i].l <= h)) bd |= 1u << i;
    unsigned M[12];
    for (int i = 0; i < NB; i++) {
      M[i] = 0;
      for (int j = 0; j < NB; j++)
        if (y.k[i] >= 0 && z.k[j] >= 0 ? y.k[i] == z.k[j] : (y.d[i].l <= z.d[j].h && z.d[j].l <= y.d[i].h)) M[i] |= 1u << j;
    }
    int np = NB * (NB - 1) / 2;
    unsigned long long bl = 0;
    for (int k = 0; k < np; k++)
      if (l <= L2h[k] && L2l[k] <= h) bl |= 1ull << k;
    for (unsigned long long q = g; q; q &= q - 1) {
      const Tr &t = TR[__builtin_ctzll(q)];
      unsigned v = 1u << t.v[0] | 1u << t.v[1] | 1u << t.v[2];
      if ((bd & v) || (bl & t.m) || ((M[t.v[0]] | M[t.v[1]] | M[t.v[2]]) & v)) continue;
      return true;
    }
  }
  I e = sq(y.y.x - z.y.x) + sq(y.y.y - z.y.y);
  unsigned E[64];
  int ne = 0;
  while (g) {
    int k = __builtin_ctzll(g);
    g &= g - 1;
    const Tr &t = TR[k];
    bool ok = true;
    unsigned m = 0;
    for (int a = 0; a < 3 && ok; a++) {
      if (ov(e, y.d[t.v[a]]) || ov(e, z.d[t.v[a]]) || ov(e, L2[t.v[a]][t.v[(a + 1) % 3]])) ok = false;
      for (int b = 0; b < 3 && ok; b++)
        if (y.k[t.v[a]] >= 0 && z.k[t.v[b]] >= 0 ? y.k[t.v[a]] == z.k[t.v[b]] : ov(y.d[t.v[a]], z.d[t.v[b]])) {
          if (a == b)
            m |= 1u << t.v[a];
          else
            ok = false;
        }
    }
    if (!ok) continue;
    if (!m) return true;
    E[ne++] = m;
  }
  if (!ne) return false;
  auto hit = [&](unsigned M) {
    for (int i = 0; i < ne; i++)
      if (!(E[i] & M)) return false;
    return true;
  };
  for (unsigned M : LM)
    if (hit(M)) return false;
  if (!(y.y.y.l > 0 && z.y.y.l > 0) && !(y.y.y.h < 0 && z.y.y.h < 0) && hit(AXM)) return false;
  return true;
}
// returns upper bound for |S|, 999 if fails. axisline: bisector of (NA,NA+1) is l itself -> contributes nothing
int NA;
int dbg[6];
// HALF and SG belong to a variant for bases that are symmetric about l; it is switched off in all programs of this folder
bool HALF = false;
int SG = 1; // the base is symmetric about l, so the set of possible points is: only those above l are treated and counted twice
vector<It> lastAll;
vector<Crv> lastFull;
bool KEEP = false;
static int boundBox() {
  statBox++;
  int c = 0;
  for (int i = 0; i < NB; i++)
    for (int j = i + 1; j < NB; j++) {
      pid[i][j] = pid[j][i] = c++;
      L2[i][j] = L2[j][i] = sq(B[i].x - B[j].x) + sq(B[i].y - B[j].y);
    }
  for (int i = 0; i < NB; i++)
    for (int j = i + 1; j < NB; j++) {
      L2l[pid[i][j]] = L2[i][j].l;
      L2h[pid[i][j]] = L2[i][j].h;
    }
  F.clear();
  Fm.clear();
  TR.clear();
  for (int a = 0; a < NB; a++)
    for (int b = a + 1; b < NB; b++)
      for (int c = b + 1; c < NB; c++) {
        Tr t = {{a, b, c}, (1ull << pid[a][b]) | (1ull << pid[a][c]) | (1ull << pid[b][c])};
        if ((GEN ? gc[a][b] != gc[a][c] && gc[a][b] != gc[b][c] && gc[a][c] != gc[b][c]
                 : !ov(L2[a][b], L2[a][c]) && !ov(L2[a][b], L2[b][c]) && !ov(L2[a][c], L2[b][c]) && L2[a][b].l > 0 && L2[a][c].l > 0 &&
                       L2[b][c].l > 0) &&
            TR.size() < 64)
          TR.push_back(t);
        for (int d = c + 1; d < NB; d++) {
          Four f = {{a, b, c, d}};
          if (goodset(f.v)) {
            F.push_back(f);
            unsigned long long m = 0;
            for (int x = 0; x < 4; x++)
              for (int y = x + 1; y < 4; y++) m |= 1ull << pid[f.v[x]][f.v[y]];
            Fm.push_back(m);
          }
        }
      }
  if (F.empty()) return 999;
  lines(NA);
  auto mir = [](int i) { return i < NA ? i : NA + ((i - NA) ^ 1); };
  for (size_t k = 0; k < TR.size(); k++) {
    int w[3] = {mir(TR[k].v[0]), mir(TR[k].v[1]), mir(TR[k].v[2])};
    sort(w, w + 3);
    TRM[k] = 63;
    bool f = false;
    for (size_t j = 0; j < TR.size(); j++)
      if (TR[j].v[0] == w[0] && TR[j].v[1] == w[1] && TR[j].v[2] == w[2]) {
        TRM[k] = j;
        f = true;
      }
    if (!f) HALF = false;
  }
  int nf = F.size();
  static vector<It> best;
  int bestTot = 999;
  for (int r1 = 0; r1 < min(nf, NR); r1++) { // two choices of first four
    int R = r1 < 2 ? r1 * (nf - 1) : (r1 - 1) * (nf - 1) / (NR - 1);
    SG = 1;
    for (int z = 0; z < 4; z++)
      if (F[R].v[z] >= NA && (F[R].v[z] - NA) % 2 == 0) SG = -1;
    Crv cs[30];
    int nc = crvof(F[R], cs);
    int full = 0, wild = 0;
    vector<Crv> fullC;
    vector<It> all;
    // dedupe curves inside
    for (int a = 0; a < nc && full <= CAP; a++) {
      if (HALF && cs[a].t == 0 && cs[a].i >= NA && cs[a].j == cs[a].i + 1 && (cs[a].i - NA) % 2 == 0) continue; // l itself
      vector<It> bv;
      int bw = -1;
      int tries = 0;
      for (int s = 1; s <= nf && tries < 2; s++) {
        int f = (R + s * (nf > 5 ? 5 : 1)) % nf;
        if (f == R) continue;
        Crv ds[30];
        crvof(F[f], ds);
        bool sm = false;
        for (int b = 0; b < 30 && !sm; b++) sm = possSame(cs[a], ds[b]);
        if (sm) continue;
        tries++;
        vector<It> v;
        int w = 0;
        for (int b = 0; b < 30; b++) {
          P o[2];
          int n = isect(cs[a], ds[b], o);
          if (n == -2) {
            w += 1;
            continue;
          }
          if (n < 0) {
            w += (cs[a].t || ds[b].t) ? 2 : 1;
            continue;
          }
          for (int e = 0; e < n; e++) {
            It q;
            q.y = o[e];
            if (HALF && (SG > 0 ? q.y.y.h <= 0 : q.y.y.l >= 0)) continue;
            if (!quick(q)) continue;
            setk(q, cs[a], ds[b]);
            if (!fill(q)) continue;
            if (GEN && !alive(q)) continue;
            v.push_back(q);
          }
        }
        if (bw < 0 || (int)v.size() + w < (int)bv.size() + bw) {
          bv.swap(v);
          bw = w;
        }
        if (bv.size() + bw <= 10) break;
      }
      if (bw < 0) {
        fullC.push_back(cs[a]);
        if (!cs[a].t) {
          int in = 0;
          if (GEN)
            for (int t = 0; t < NB; t++)
              if (t != cs[a].i && t != cs[a].j && gc[t][cs[a].i] == gc[t][cs[a].j]) in++;
          full += 6 - in;
          continue;
        }
        int in = 0;
        for (int e : {cs[a].j, cs[a].k}) {
          int o = e == cs[a].j ? cs[a].k : cs[a].j;
          if (o == cs[a].i) in += 1; /* only points of B may be taken off: the mirror image of a point of B is not in B */
        }
        if (GEN) {
          int i2 = 0;
          for (int t = 0; t < NB; t++)
            if (t != cs[a].i && gc[cs[a].i][t] == gc[cs[a].j][cs[a].k]) i2++;
          in = max(in, i2);
        }
        full += 20 - in;
        continue;
      }
      wild += bw;
      for (auto &q : bv) all.push_back(q);
    }
    int U = HALF ? 2 : 1;
    int tot = NB + full + U * wild;
    if (tot > CAP) continue;
    {
      vector<unsigned long long> gb(NB, 0);
      vector<It> bt(NB);
      for (int t = 0; t < NB; t++) {
        It &q = bt[t];
        q.y = B[t];
        nok(q);
        if (GEN)
          for (int i = 0; i < NB; i++)
            if (i != t) q.k[i] = gc[i][t];
        for (int i = 0; i < NB; i++) q.d[i] = i == t ? I(0) : L2[i][t];
        for (size_t k = 0; k < TR.size(); k++) {
          const Tr &T = TR[k];
          const int *v = T.v;
          if (v[0] == t || v[1] == t || v[2] == t) continue;
          int f[4] = {v[0], v[1], v[2], t};
          if (goodset(f)) gb[t] |= 1ull << k;
        }
      }
      vector<It> k2;
      for (auto &q : all) {
        unsigned long long gq = 0;
        for (size_t k = 0; k < TR.size(); k++)
          if (tgood(q, TR[k])) gq |= 1ull << k;
        bool bad = false;
        for (int t = 0; t < NB && !bad; t++) bad = incomp(q, bt[t], gq, gb[t]);
        if (!bad) k2.push_back(q);
      }
      all.swap(k2);
    }
    lastAll = all;
    lastFull = fullC; // greedy classes, sorted by x to put clusters together last
    statItems += all.size();
    if (all.size() > 4000) continue;
    vector<unsigned long long> g(all.size(), 0);
    for (size_t i = 0; i < all.size(); i++)
      for (size_t k = 0; k < TR.size(); k++)
        if (tgood(all[i], TR[k])) g[i] |= 1ull << k;
    // HALF: a joint class contains the points and their mirror images (weight 1), a single class only points above l (weight 2, as its mirror image is another class)
    vector<It> mi;
    vector<unsigned long long> gm;
    if (HALF) {
      mi = all;
      gm = g;
      for (size_t i = 0; i < all.size(); i++) {
        It &q = mi[i];
        q.y.y = -q.y.y;
        for (int e = NA; e + 1 < NB; e += 2) swap(q.d[e], q.d[e + 1]);
        gm[i] = 0;
        for (size_t k = 0; k < TR.size(); k++)
          if (g[i] >> TRM[k] & 1) gm[i] |= 1ull << k;
      }
    }
    vector<vector<int>> cl, cj;
    bool fail = false;
    int wt = 0;
    for (size_t i = 0; i < all.size() && !fail; i++) {
      bool put = false;
      bool self = HALF && incomp(all[i], mi[i], g[i], gm[i]);
      if (self)
        for (auto &K : cj) {
          bool ok = true;
          for (int j : K)
            if (!incomp(all[i], all[j], g[i], g[j]) || !incomp(all[i], mi[j], g[i], gm[j])) {
              ok = false;
              break;
            }
          if (ok) {
            K.push_back(i);
            put = true;
            break;
          }
        }
      if (!put)
        for (auto &K : cl) {
          bool ok = true;
          for (int j : K)
            if (!incomp(all[i], all[j], g[i], g[j])) {
              ok = false;
              break;
            }
          if (ok) {
            K.push_back(i);
            put = true;
            break;
          }
        }
      if (!put) {
        if (self) {
          cj.push_back({(int)i});
          wt++;
        } else {
          cl.push_back({(int)i});
          wt += U;
        }
        if (tot + wt > CAP) fail = true;
      }
    }
    if (!fail && tot + wt < bestTot) {
      bestTot = tot + wt;
      dbg[0] = nf;
      dbg[1] = full;
      dbg[2] = wild;
      dbg[3] = all.size();
      dbg[4] = cl.size();
    }
    if (bestTot <= CAP) return bestTot;
  }
  return bestTot;
}

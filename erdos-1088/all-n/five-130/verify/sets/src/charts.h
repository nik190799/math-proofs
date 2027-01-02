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
// ---- charts with the limit included: base points B_i = p0 + s p1 with p0,p1 linear in (1,C,S), C^2+S^2=1. All base quantities are exact polynomials in s with coefficients in Z[C,S], basis 1,C,S,C^2,CS
struct ZP {
  long c[5][5] = {};
  bool zero() const {
    for (auto &r : c)
      for (long x : r)
        if (x) return false;
    return true;
  }
  int ord() const {
    for (int k = 0; k < 5; k++)
      for (long x : c[k])
        if (x) return k;
    return 9;
  }
  bool operator==(const ZP &o) const { return !memcmp(c, o.c, sizeof c); }
};
static ZP operator+(ZP a, const ZP &b) {
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) a.c[i][j] += b.c[i][j];
  return a;
}
static ZP operator*(long m, ZP a) {
  for (auto &r : a.c)
    for (long &x : r) x *= m;
  return a;
}
static ZP operator-(const ZP &a, const ZP &b) { return a + (-1L) * b; }
static ZP operator*(const ZP &a, const ZP &b) {
  ZP o;
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++)
      if (a.c[i][k])
        for (int j = 0; j < 5; j++)
          for (int l = 0; l < 5; l++) {
            long m = a.c[i][k] * b.c[j][l];
            if (!m) continue;
            int d = i + j;
            if (d > 4 || k > 2 && l > 0 || l > 2 && k > 0) {
              puts("ZPDEG");
              exit(1);
            }
            if (k == 0)
              o.c[d][l] += m;
            else if (l == 0)
              o.c[d][k] += m;
            else if (k == 1 && l == 1)
              o.c[d][3] += m;
            else if (k == 2 && l == 2)
              o.c[d][0] += m, o.c[d][3] -= m;
            else
              o.c[d][4] += m;
          }
  return o;
}
static bool CH = false;
static ZP ZX[12], ZY[12], ZN[12], ZL[12][12];
static I SS, CC_, SN_, BSV[5];
static ZP ZREP[150];
static I evz(const ZP &p, int k) {
  I o(0), pw(1);
  for (int i = k; i < 5; i++) {
    I v(0);
    bool nz = false;
    for (int j = 0; j < 5; j++)
      if (p.c[i][j]) v = v + I((double)p.c[i][j]) * BSV[j], nz = true;
    if (i == k)
      o = v;
    else {
      pw = i == k + 1 ? SS : i == k + 2 ? sq(SS) : pw * SS;
      if (nz) o = o + v * pw;
    }
  }
  return o;
}
// larger ring for the discriminant (degree in s <=8, in C <=4, S to the power 0/1), computed once per pair of curves and chart
struct BP {
  long c[9][5][2] = {};
  int o = -1;
};
static const int EC[5] = {0, 1, 0, 2, 1}, ES[5] = {0, 0, 1, 0, 1};
static BP toB(const ZP &p, int k) {
  BP o;
  for (int i = k; i < 5; i++)
    for (int j = 0; j < 5; j++) o.c[i - k][EC[j]][ES[j]] += p.c[i][j];
  return o;
}
static BP mulB(const BP &a, const BP &b, long f, BP o) {
  for (int i = 0; i < 9; i++)
    for (int j = 0; j < 5; j++)
      for (int e = 0; e < 2; e++)
        if (a.c[i][j][e])
          for (int k = 0; k < 9; k++)
            for (int l = 0; l < 5; l++)
              for (int g = 0; g < 2; g++)
                if (b.c[k][l][g]) {
                  if (i + k > 8) {
                    puts("BPDEG");
                    exit(1);
                  }
                  long m = f * a.c[i][j][e] * b.c[k][l][g];
                  auto add = [&](int J, int G, long v) {
                    if (J > 4) {
                      puts("DEG");
                      exit(1);
                    }
                    o.c[i + k][J][G] += v;
                  };
                  if (e + g < 2)
                    add(j + l, e + g, m);
                  else {
                    add(j + l, 0, m);
                    add(j + l + 2, 0, -m);
                  }
                }
  return o;
}
static void ordB(BP &p) {
  p.o = 99;
  for (int i = 8; i >= 0; i--)
    for (int j = 0; j < 5; j++)
      for (int e = 0; e < 2; e++)
        if (p.c[i][j][e]) p.o = i;
}
static I evB(const BP &p) {
  I o(0), pw(1);
  for (int i = p.o; i < 9; i++) {
    I v(0), cp(1);
    bool nz = false;
    for (int j = 0; j < 5; j++) {
      for (int e = 0; e < 2; e++)
        if (p.c[i][j][e]) {
          I t = cp * I((double)p.c[i][j][e]);
          if (e) t = t * SN_;
          v = v + t;
          nz = true;
        }
      cp = j == 1 ? BSV[3] : cp * CC_;
    }
    if (nz) o = o + (i == p.o ? v : v * pw);
    pw = pw * SS;
  }
  return o;
}
struct PC {
  ZP a, b, g;
  BP N;
  int o;
  bool ax;
  BP XN, XW;
  int id;
};
static int npc = 0;
static vector<PC *> PCH;
static void clearPC() {
  for (auto p : PCH) delete p;
  PCH.assign(512 * 512, nullptr);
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
  const PC *pc = nullptr;
  int cl = -1;
  I zx, zy;  /* cluster: position = e + s*(zx,zy) */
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
static void clearME();
static void gensampleZ() {
  clearPC();
  clearME();
  vector<ZP> v;
  for (int i = 0; i < NB; i++) ZN[i] = ZX[i] * ZX[i] + ZY[i] * ZY[i];
  for (int i = 0; i < NB; i++)
    for (int j = 0; j < NB; j++) {
      ZP x = ZX[i] - ZX[j], y = ZY[i] - ZY[j];
      ZL[i][j] = x * x + y * y;
      int f = -1;
      for (size_t k = 0; k < v.size(); k++)
        if (v[k] == ZL[i][j]) f = k;
      if (f < 0) {
        f = v.size();
        v.push_back(ZL[i][j]);
        ZREP[f] = ZL[i][j];
      }
      gc[i][j] = f;
    }
}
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
static int NR = 2;
static int TRIES = 2; // number of first fours tried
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
static Ln bisG(int i, int j) {
  if (!CH) return bis(i, j);
  ZP a = 2 * (ZX[j] - ZX[i]), b = 2 * (ZY[j] - ZY[i]), g = ZN[j] - ZN[i];
  int o = min(min(a.ord(), b.ord()), g.ord());
  if (o == 9) o = 0;
  return {evz(a, o), evz(b, o), evz(g, o)};
}
// |q B_i|^2 - |q B_i0|^2 + W, graded (W exact polynomial) ; possible zero?
static bool gz(const P &q, int i, int i0, const ZP &W) {
  ZP a = 2 * (ZX[i0] - ZX[i]), b = 2 * (ZY[i0] - ZY[i]), g = ZN[i] - ZN[i0] + W;
  int o = min(min(a.ord(), b.ord()), g.ord());
  if (o == 9) return true;
  I v = evz(a, o) * q.x + evz(b, o) * q.y + evz(g, o);
  return z0(v);
}
static bool gz2(const P &q, int i, int i0, const P &r, int j, int j0, const ZP &W) {
  ZP a = 2 * (ZX[i0] - ZX[i]), b = 2 * (ZY[i0] - ZY[i]), c = 2 * (ZX[j0] - ZX[j]), d = 2 * (ZY[j0] - ZY[j]), g = ZN[i] - ZN[i0] - ZN[j] + ZN[j0] + W;
  int o = min(min(min(a.ord(), b.ord()), min(c.ord(), d.ord())), g.ord());
  if (o == 9) return true;
  I v = evz(a, o) * q.x + evz(b, o) * q.y - (evz(c, o) * r.x + evz(d, o) * r.y) + evz(g, o);
  return z0(v);
}
static bool DIRECT = !getenv("NODIR");
static bool GX2 = !getenv("NOX");
struct K3 {
  unsigned long long a, b;
  bool operator==(const K3 &o) const { return a == o.a && b == o.b; }
};
struct HK {
  size_t operator()(const K3 &k) const { return k.a * 0x9E3779B97F4A7C15ull ^ (k.b * 0xC2B2AE3D27D4EB4Full + (k.b >> 31)); }
};
static unordered_map<K3, BP, HK> ME;
static void clearME() { ME.clear(); }
static bool gzE(const PC *p, int i, int i0, int wc, int wa, int wb) { // exact version for a place with rational x
  K3 k = {(unsigned long long)p->id << 32 | i << 16 | i0 << 8 | (wc + 1), (unsigned long long)wa << 8 | wb};
  auto f = ME.find(k);
  if (f == ME.end()) {
    ZP W = wc >= 0 ? ZREP[wc] - ZL[wa][wb] : ZP();
    ZP a = 2 * (ZX[i0] - ZX[i]), g = ZN[i] - ZN[i0] + W;
    BP v = mulB(toB(g, 0), p->XW, 1, mulB(toB(a, 0), p->XN, 1, BP()));
    ordB(v);
    f = ME.emplace(k, v).first;
  }
  if (f->second.o == 99) return true;
  return z0(evB(f->second));
}
static bool gz2E(const PC *p, int i, int i0, const PC *q, int j, int j0, int ca, int cb) {
  K3 k = {(unsigned long long)p->id << 32 | (unsigned)q->id, 1ull << 60 | (unsigned long long)i << 48 | (unsigned long long)i0 << 40 |
                                                                 (unsigned long long)j << 32 | (unsigned long long)j0 << 24 | ca << 8 | cb};
  auto f = ME.find(k);
  if (f == ME.end()) {
    ZP a = 2 * (ZX[i0] - ZX[i]), c = 2 * (ZX[j0] - ZX[j]), g = ZN[i] - ZN[i0] - ZN[j] + ZN[j0] + ZREP[ca] - ZREP[cb];
    BP u = mulB(toB(a, 0), p->XN, 1, mulB(toB(g, 0), p->XW, 1, BP()));
    BP v = mulB(u, q->XW, 1, mulB(mulB(toB(c, 0), q->XN, 1, BP()), p->XW, -1, BP()));
    ordB(v);
    f = ME.emplace(k, v).first;
  }
  if (f->second.o == 99) return true;
  return z0(evB(f->second));
}
static bool possSame(const Crv &c, const Crv &d) {
  if (CH) {
    if (c.t != d.t) return false;
    if (c.t == 1) return c.i == d.i && gc[c.j][c.k] == gc[d.j][d.k];
    return (c.i == d.i && c.j == d.j) || (c.i == d.j && c.j == d.i) ||
           (c.i < 5 && c.j < 5 && d.i < 5 && d.j < 5 && ZX[c.i] + ZX[c.j] == ZX[d.i] + ZX[d.j]);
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
static bool onC(const Crv &c, int b) { return c.t == 1 ? c.i != b && gc[c.i][b] == gc[c.j][c.k] : gc[c.i][b] == gc[c.j][b]; }
static bool BASEPT = !getenv("NOBP");
static int isect(const Crv &c, const Crv &d, P *o_) {
  P *o = o_;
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
      if (CH) {
        ZP a = e.t ? ZX[e.i] - ZX[k.i] : ZX[e.j] - ZX[e.i], b = e.t ? ZY[e.i] - ZY[k.i] : ZY[e.j] - ZY[e.i];
        int o = min(a.ord(), b.ord());
        n.x = evz(a, o);
        n.y = evz(b, o);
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
    Ln p = bisG(c.i, c.j), q = bisG(d.i, d.j);
    I D = p.a * q.b - p.b * q.a;
    if (D.l == 0 && D.h == 0) return 0;
    if (z0(D)) return -1;
    I r = inv(D);
    o[0] = {(p.c * q.b - p.b * q.c) * r, (p.a * q.c - p.c * q.a) * r};
    return 1;
  }
  if (CH && c.t == 0 && d.t == 0) goto old;
  if (CH) {
    if (c.t == 1 && d.t == 1 && c.i == d.i) return 0;
    const Crv &k = c.t ? c : d;
    auto cd = [](const Crv &u) { return u.t * 216 + u.i * 36 + u.j * 6 + u.k; };
    if (PCH.empty()) clearPC();
    PC *&q = PCH[cd(c) * 512 + cd(d)];
    if (!q) {
      q = new PC;
      ZP a, b, g;
      auto bi = [&](const Crv &e) {
        a = 2 * (ZX[e.j] - ZX[e.i]);
        b = 2 * (ZY[e.j] - ZY[e.i]);
        g = ZN[e.j] - ZN[e.i];
      };
      if (c.t == 0)
        bi(c);
      else if (d.t == 0)
        bi(d);
      else {
        a = 2 * (ZX[d.i] - ZX[c.i]);
        b = 2 * (ZY[d.i] - ZY[c.i]);
        g = ZL[c.j][c.k] - ZL[d.j][d.k] + ZN[d.i] - ZN[c.i];
      }
      q->g = g - a * ZX[k.i] - b * ZY[k.i];
      q->a = a;
      q->b = b;
      q->o = min(min(a.ord(), b.ord()), q->g.ord());
      BP A = toB(a, q->o), Bb = toB(b, q->o), G = toB(q->g, q->o), R = toB(ZL[k.j][k.k], 0), n = mulB(A, A, 1, BP());
      n = mulB(Bb, Bb, 1, n);
      q->N = mulB(G, G, -1, mulB(R, n, 1, BP()));
      ordB(q->N);
      q->ax = ZY[k.i].zero() && b.zero();
      q->id = npc++;
      if (q->ax && q->o < 9) {
        q->XW = A;
        q->XN = mulB(A, toB(ZX[k.i], 0), 1, G);
      }
    } // x = XN/XW
    if (q->o == 9) return -1;
    if (q->N.o == 99 && q->ax) return 0; // identically tangent on l
    const P &m = B[k.i];
    I N(0);
    if (q->N.o < 99) {
      N = evB(q->N);
      if (N.h < 0) return 0;
    }
    Ln l;
    l.a = evz(q->a, q->o);
    l.b = evz(q->b, q->o);
    I tt = evz(q->g, q->o), n2 = sq(l.a) + sq(l.b);
    if ((sq(tt) - L2[k.j][k.k] * n2).l > 0) return 0;
    if (n2.l <= 0) return -1;
    I in = inv(n2), h(0), t = tt * in;
    if (q->N.o < 99) {
      I h2 = L2[k.j][k.k] * in - sq(t);
      h = sqr(N);
      for (int e = 0; e < q->N.o / 2; e++) h = h * SS;
      if (q->N.o & 1) h = h * sqr(SS);
      h = h * in;
      if (h2.h < 0) return 0;
      I h1 = sqr(h2);
      if (h1.h - h1.l < h.h - h.l && q->N.o == 0)
        h = h1;
      else if (h.l < 0)
        h.cut(0, h.h);
    }
    I bx = m.x + t * l.a, by = m.y + t * l.b;
    o[0] = {bx - h * l.b, by + h * l.a};
    if (q->N.o == 99) return 1;
    o[1] = {bx + h * l.b, by - h * l.a};
    return 2;
  }
old:;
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
  if (CH && !(c.t == 0 && d.t == 0) && PCH.size()) {
    auto cd = [](const Crv &u) { return u.t * 216 + u.i * 36 + u.j * 6 + u.k; };
    PC *p = PCH[cd(c) * 512 + cd(d)];
    if (p && p->ax && p->o < 9) q.pc = p;
  }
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
// ---- clusters: places z = e + s Z, e an exact point (far chart: 0,y,y',(-C,+-S),(0,+-1), y turned by +-60 degrees; near chart: 0). Z solves the two defining equations divided by s.
static bool CLU = !getenv("NOCL");
static bool FAR_ = false;
static const int NE = 11;
static I EX[11], EY[11];
static inline bool pE(int e) { return e < 7 || e == 9; }
static ZP DUM() {
  ZP z;
  z.c[0][0] = 777777;
  z.c[0][2] = 1;
  return z;
};
static int nE = 0;
static double MB = 0; // MB >= |p1| of all base points
static ZP cz(long a, long b, long c) {
  ZP z;
  z.c[0][0] = a;
  z.c[0][1] = b;
  z.c[0][2] = c;
  return z;
}
static bool VERT = false; // y=(0,1) exactly (line through y perpendicular to l)
static ZP e0x(int e) {
  if (VERT) return cz(0, 0, 0);
  return e == 1 || e == 2 ? cz(0, 1, 0) : e == 3 || e == 4 ? cz(0, -1, 0) : cz(0, 0, 0);
}
static ZP e0y(int e) {
  if (VERT) return e == 1 ? cz(1, 0, 0) : e == 2 ? cz(-1, 0, 0) : e == 9 ? cz(2, 0, 0) : cz(0, 0, 0);
  return e == 1 || e == 3   ? cz(0, 0, 1)
         : e == 2 || e == 4 ? cz(0, 0, -1)
         : e == 5           ? cz(1, 0, 0)
         : e == 6           ? cz(-1, 0, 0)
         : e == 9           ? cz(0, 0, 2)
                            : cz(0, 0, 0);
}
static ZP lev(const ZP &p, int k) {
  ZP o;
  for (int j = 0; j < 5; j++) o.c[0][j] = p.c[k][j];
  return o;
}
static ZP sh1(const ZP &p) {
  ZP o;
  for (int k = 0; k < 4; k++)
    for (int j = 0; j < 5; j++) o.c[k][j] = p.c[k + 1][j];
  return o;
} // (p-p0)/s
static void setClu(bool far) {
  FAR_ = far;
  nE = far ? 11 : 1;
  I r3 = sqr(I(3)) * I(.5);
  for (int e = 0; e < nE; e++) {
    if (e == 10) {
      EX[e] = I(0);
      if (SN_.l <= 0) {
        nE = 10;
        break;
      }
      EY[e] = inv(SN_ * I(2));
    } else if (pE(e)) {
      EX[e] = evz(e0x(e), 0);
      EY[e] = evz(e0y(e), 0);
    } else {
      I sg = e == 7 ? r3 : -r3;
      EX[e] = CC_ * I(.5) - sg * SN_;
      EY[e] = SN_ * I(.5) + sg * CC_;
    }
  }
  MB = 0;
  for (int i = 0; i < NB; i++) {
    I x = evz(sh1(ZX[i]), 0), y = evz(sh1(ZY[i]), 0);
    MB = max(MB, hypot(max(fabs(x.l), fabs(x.h)), max(fabs(y.l), fabs(y.h))) * (1 + 1e-12));
  }
}
static inline double mg(const I &a) { return max(fabs(a.l), fabs(a.h)); }
struct EqZ {
  bool ok = false, circ = false;
  I ax, ay, b, cx, cy, r2;
  double ec = 0;
}; // line ax X+ay Y=b +- s*ec*(|Z|+MB)^2, or circle
static EqZ eqz(const Crv &c, int e) {
  EqZ q;
  auto w2 = [&](int i) {
    if (e == 10) return DUM();
    if (pE(e)) {
      ZP x = e0x(e) - lev(ZX[i], 0), y = e0y(e) - lev(ZY[i], 0);
      return x * x + y * y;
    }
    return cz(1, 0, 0);
  }; // |e-p0_i|^2 exactly (turned points: 1 from 0 and from y)
  auto wz = [&](int i) {
    if (!pE(e)) return false;
    return (e0x(e) - lev(ZX[i], 0)).zero() && (e0y(e) - lev(ZY[i], 0)).zero();
  };
  auto wx = [&](int i) { return EX[e] - evz(lev(ZX[i], 0), 0); };
  auto wy = [&](int i) { return EY[e] - evz(lev(ZY[i], 0), 0); };
  auto px = [&](int i) { return evz(sh1(ZX[i]), 0); };
  auto py = [&](int i) { return evz(sh1(ZY[i]), 0); };
  if (c.t == 1) {
    const ZP &L = ZL[c.j][c.k];
    int i = c.i;
    if (!(lev(L, 0) == w2(i))) return q;
    if (wz(i)) {
      if (!lev(L, 1).zero()) return q;
      q.ok = q.circ = true;
      q.cx = px(i);
      q.cy = py(i);
      q.r2 = evz(L, 2);
      return q;
    }
    q.ok = true;
    q.ax = I(2) * wx(i);
    q.ay = I(2) * wy(i);
    q.b = evz(L, 1) + q.ax * px(i) + q.ay * py(i);
    q.ec = 1;
    return q;
  }
  int i = c.i, j = c.j;
  bool sb = lev(ZX[i], 0) == lev(ZX[j], 0) && lev(ZY[i], 0) == lev(ZY[j], 0);
  if (sb) {
    ZP dx = sh1(ZX[j]) - sh1(ZX[i]), dy = sh1(ZY[j]) - sh1(ZY[i]);
    if (e == 10) {
      if (!dy.zero()) return q;
    } else if (pE(e)) {
      ZP t = (e0x(e) - lev(ZX[i], 0)) * dx + (e0y(e) - lev(ZY[i], 0)) * dy;
      if (!t.zero()) return q;
    } else
      return q;
    q.ok = true;
    q.ax = I(2) * evz(dx, 0);
    q.ay = I(2) * evz(dy, 0);
    q.b = sq(px(j)) + sq(py(j)) - sq(px(i)) - sq(py(i));
    return q;
  }
  if (!(w2(i) == w2(j)) || wz(i) || wz(j)) return q;
  q.ok = true;
  I xi = wx(i), yi = wy(i), xj = wx(j), yj = wy(j);
  q.ax = I(2) * (xi - xj);
  q.ay = I(2) * (yi - yj);
  q.b = I(2) * (xi * px(i) + yi * py(i) - xj * px(j) - yj * py(j));
  q.ec = 1;
  return q;
}
static void refine(const Crv &c, const Crv &d, P *o, int n, int *cl, I (*Z)[2]) {
  cl[0] = cl[1] = -1;
  if (!CH || !CLU) return;
  for (int e = 0; e < nE; e++) {
    if (VERT && e >= 3 && e <= 6) continue;
    bool in[2] = {false, false};
    double dl = 0;
    int m = 0;
    for (int r = 0; r < n; r++) {
      double u = mg(o[r].x - EX[e]), v = mg(o[r].y - EY[e]);
      if (u < .03 && v < .03) {
        in[r] = true;
        m++;
        dl = max(dl, hypot(u, v));
      }
    }
    if (!m) continue;
    EqZ p = eqz(c, e), q = eqz(d, e);
    if (!p.ok || !q.ok) continue;
    double s0 = SS.h;
    if (p.circ && q.circ) {
      if (m != 2) continue;
      EqZ l;
      l.ok = true;
      l.ax = I(2) * (q.cx - p.cx);
      l.ay = I(2) * (q.cy - p.cy);
      l.b = p.r2 - q.r2 + sq(q.cx) + sq(q.cy) - sq(p.cx) - sq(p.cy);
      q = l;
    }
    if (!p.circ && !q.circ) {
      if (m != 1) continue;
      I D = p.ax * q.ay - p.ay * q.ax;
      if (z0(D)) continue;
      double dt = min(fabs(D.l), fabs(D.h)), K = (hypot(mg(p.ax), mg(p.ay)) + hypot(mg(q.ax), mg(q.ay))) / dt * (1 + 1e-12),
             b = max(mg(p.b), mg(q.b)), ec = 2 * max(p.ec, q.ec);
      double dd = (dl + s0 * MB) * (1 + 1e-12);
      if (ec * K * dd > .5) continue;
      double Zb = 2 * (K * b + ec * K * dd * MB) * (1 + 1e-9);
      double er = ec * s0 * (Zb + MB) * (Zb + MB) * (1 + 1e-9);
      I E;
      E.r = er;
      E.l = -er * (1 + 1e-12);
      E.h = er * (1 + 1e-12);
      I b1 = p.ec > 0 ? p.b + E : p.b, b2 = q.ec > 0 ? q.b + E : q.b, in1 = inv(D);
      int r = in[0] ? 0 : 1;
      Z[r][0] = (b1 * q.ay - p.ay * b2) * in1;
      Z[r][1] = (p.ax * b2 - b1 * q.ax) * in1;
      cl[r] = e;
      continue;
    }
    if (m != 2) continue;
    if (!p.circ) swap(p, q);
    double Zb = (hypot(mg(p.cx), mg(p.cy)) + sqrt(mg(p.r2))) * (1 + 1e-12);
    double er = 2 * q.ec * s0 * (Zb + MB) * (Zb + MB) * (1 + 1e-9);
    I E;
    E.r = er;
    E.l = -er * (1 + 1e-12);
    E.h = er * (1 + 1e-12);
    I b = q.ec > 0 ? q.b + E : q.b;
    I n2 = sq(q.ax) + sq(q.ay);
    if (n2.l <= 0) continue;
    I in1 = inv(n2), t = (b - q.ax * p.cx - q.ay * p.cy) * in1, h2 = p.r2 * in1 - sq(t);
    if (h2.h < 0) {
      cl[0] = cl[1] = -2;
      return;
    }
    I h = sqr(h2);
    I bx = p.cx + t * q.ax, by = p.cy + t * q.ay;
    Z[0][0] = bx - h * q.ay;
    Z[0][1] = by + h * q.ax;
    Z[1][0] = bx + h * q.ay;
    Z[1][1] = by - h * q.ax;
    cl[0] = cl[1] = e;
    return;
  }
}
static inline bool b0eq(int e, int i) { return pE(e) && (e0x(e) - lev(ZX[i], 0)).zero() && (e0y(e) - lev(ZY[i], 0)).zero(); }
static bool BQ[11][12];
// first-order parts: |z-B_i|^2 = W2[e][i] + s*F1, |z-z'|^2 = E2[e][e'] + s*..., W2,E2 exact polynomials (KW,KE: known)
static ZP W2[11][12], E2[11][11];
static bool KW[11][12], KE[11][11];
static I WX_[11][12], WY_[11][12], PX_[12], PY_[12];
static void setW() {
  for (int i = 0; i < NB; i++) PX_[i] = evz(sh1(ZX[i]), 0), PY_[i] = evz(sh1(ZY[i]), 0);
  for (int e = 0; e < nE; e++) {
    for (int i = 0; i < NB; i++) {
      bool z0_ = lev(ZX[i], 0).zero() && lev(ZY[i], 0).zero();
      KW[e][i] = true;
      if (e == 10)
        W2[e][i] = DUM();
      else if (pE(e)) {
        ZP x = e0x(e) - lev(ZX[i], 0), y = e0y(e) - lev(ZY[i], 0);
        W2[e][i] = x * x + y * y;
      } else {
        W2[e][i] = cz(1, 0, 0);
        if (!z0_ && i != 5) KW[e][i] = false;
      }
      WX_[e][i] = EX[e] - evz(lev(ZX[i], 0), 0);
      WY_[e][i] = EY[e] - evz(lev(ZY[i], 0), 0);
    }
    for (int f = 0; f < nE; f++) {
      KE[e][f] = true;
      if (pE(e) && pE(f)) {
        ZP x = e0x(e) - e0x(f), y = e0y(e) - e0y(f);
        E2[e][f] = x * x + y * y;
      } else if (e == f)
        E2[e][f] = ZP();
      else if (e > 8 || f > 8)
        KE[e][f] = false;
      else {
        int a = max(e, f), b = min(e, f);
        if (b == 0 || b == 1)
          E2[e][f] = cz(1, 0, 0);
        else if (b == 7 && a == 8)
          E2[e][f] = cz(3, 0, 0);
        else
          KE[e][f] = false;
      }
    }
  }
}
// second order: two points i,j of B with the same limit whose difference is orthogonal to e-p0 (exactly): |z-B_i|^2-|z-B_j|^2 = s^2(|Z-p_i|^2-|Z-p_j|^2)
static bool S2[11][12][12];
static void setS2() {
  for (int e = 0; e < nE; e++)
    for (int i = 0; i < NB; i++)
      for (int j = 0; j < NB; j++) {
        S2[e][i][j] = false;
        if (!(lev(ZX[i], 0) == lev(ZX[j], 0) && lev(ZY[i], 0) == lev(ZY[j], 0))) continue;
        ZP dx = sh1(ZX[j]) - sh1(ZX[i]), dy = sh1(ZY[j]) - sh1(ZY[i]);
        if (e == 10)
          S2[e][i][j] = lev(ZX[i], 0).zero() && lev(ZY[i], 0).zero() && dy.zero();
        else if (pE(e))
          S2[e][i][j] = ((e0x(e) - lev(ZX[i], 0)) * dx + (e0y(e) - lev(ZY[i], 0)) * dy).zero();
      }
}
static bool sepEQ(const It &q, int i, int j) {
  if (q.cl < 0 || !S2[q.cl][i][j]) return false;
  return !ov(sq(q.zx - PX_[i]) + sq(q.zy - PY_[i]), sq(q.zx - PX_[j]) + sq(q.zy - PY_[j]));
}
static I F1(const It &q, int i) {
  I u = q.zx - PX_[i], v = q.zy - PY_[i];
  return I(2) * (WX_[q.cl][i] * u + WY_[q.cl][i] * v) + SS * (sq(u) + sq(v));
}
static bool sepDL(const It &q, int i, int a, int b) {
  if (q.cl < 0 || !KW[q.cl][i] || !(W2[q.cl][i] == lev(ZL[a][b], 0))) return false;
  return !ov(F1(q, i), evz(ZL[a][b], 1));
}
static bool sepDD(const It &q, int i, const It &r, int j) {
  if (q.cl < 0 || r.cl < 0 || !KW[q.cl][i] || !KW[r.cl][j] || !(W2[q.cl][i] == W2[r.cl][j])) return false;
  return z0(F1(q, i) - F1(r, j)) ? false : true;
}
static I G1(const It &y, const It &z) {
  I u = y.zx - z.zx, v = y.zy - z.zy;
  return I(2) * ((EX[y.cl] - EX[z.cl]) * u + (EY[y.cl] - EY[z.cl]) * v) + SS * (sq(u) + sq(v));
}
static inline int refk(const It &q) {
  for (int i = 0; i < NB; i++)
    if (q.k[i] >= 0) return i;
  return -1;
}
static inline bool ovDL(const It &q, int i, int a, int b) {
  if (q.k[i] >= 0) return q.k[i] == gc[a][b];
  if (!ov(q.d[i], L2[a][b])) return false;
  if (!CH) return true;
  if (sepDL(q, i, a, b)) return false;
  if (q.cl >= 0 && BQ[q.cl][i] && lev(ZL[a][b], 0).zero() && lev(ZL[a][b], 1).zero()) {
    if (!ov(sq(q.zx - evz(sh1(ZX[i]), 0)) + sq(q.zy - evz(sh1(ZY[i]), 0)), evz(ZL[a][b], 2))) return false;
  }
  for (int r = 0; r < NB; r++)
    if (q.k[r] >= 0) {
      if (!gz(q.y, i, r, ZREP[q.k[r]] - ZL[a][b])) return false;
      if (GX2 && q.pc && i < 5 && r < 5 && !gzE(q.pc, i, r, q.k[r], a, b)) return false;
    }
  return true;
}
static inline bool ovDD(const It &y, int i, const It &z, int j) {
  if (y.k[i] >= 0 && z.k[j] >= 0) return y.k[i] == z.k[j];
  if (!ov(y.d[i], z.d[j])) return false;
  if (!CH) return true;
  if (sepDD(y, i, z, j)) return false;
  if (y.cl >= 0 && z.cl >= 0 && BQ[y.cl][i] && BQ[z.cl][j]) {
    if (!ov(sq(y.zx - evz(sh1(ZX[i]), 0)) + sq(y.zy - evz(sh1(ZY[i]), 0)), sq(z.zx - evz(sh1(ZX[j]), 0)) + sq(z.zy - evz(sh1(ZY[j]), 0))))
      return false;
  }
  for (int r = 0; r < NB; r++)
    if (y.k[r] >= 0)
      for (int t = 0; t < NB; t++)
        if (z.k[t] >= 0) {
          if (!gz2(y.y, i, r, z.y, j, t, ZREP[y.k[r]] - ZREP[z.k[t]])) return false;
          if (GX2 && y.pc && z.pc && i < 5 && r < 5 && j < 5 && t < 5 && !gz2E(y.pc, i, r, z.pc, j, t, y.k[r], z.k[t])) return false;
        }
  return true;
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
        if (ov(p.a * q.y.x + p.b * q.y.y, p.c) &&
            (!CH || (!sepDD(q, i, q, j) && !sepEQ(q, i, j) && gz(q.y, i, j, ZP()) && (!GX2 || !q.pc || i > 4 || j > 4 || gzE(q.pc, i, j, -1, 0, 0)))))
          q.eq |= 1ull << pid[i][j];
      }
  for (int i = 0; i < NB; i++) {
    q.eqL[i] = 0;
    for (int a = 0; a < NB; a++)
      for (int b = a + 1; b < NB; b++)
        if (ovDL(q, i, a, b)) q.eqL[i] |= 1ull << pid[a][b];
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
static int lastWild = 0, VB = 0;
static int AV[5];
static map<int, int> CAPL;
// far flat box (chart 5, angle <= .02): an unresolved crossing of two bisectors lies on a line x=c (2c=lc), height >= 25 |y| >= 400 w; at most CAPL[2c] points of S there (lines.py)
static int farLine(const Crv &c, const Crv &d) {
  if (c.i < 5 && c.j < 5) return (d.i < 5 && d.j < 5) ? -9999 : AV[c.i] + AV[c.j];
  if (d.i < 5 && d.j < 5) return AV[d.i] + AV[d.j];
  int p = min(c.i, c.j), q = min(d.i, d.j);
  return p == q ? -9999 : AV[p] + AV[q];
}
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
  bool sc = CH && y.cl >= 0 && y.cl == z.cl;
  I e2;
  if (sc) e2 = sq(y.zx - z.zx) + sq(y.zy - z.zy);
  auto eD = [&](const It &q, int i) {
    if (!ov(e, q.d[i])) return true;
    if (CH && y.cl >= 0 && z.cl >= 0 && KE[y.cl][z.cl] && KW[q.cl][i] && E2[y.cl][z.cl] == W2[q.cl][i] && z0(G1(y, z) - F1(q, i)) == false)
      return true;
    if (sc && BQ[q.cl][i]) return !ov(e2, sq(q.zx - evz(sh1(ZX[i]), 0)) + sq(q.zy - evz(sh1(ZY[i]), 0)));
    return false;
  };
  auto eL = [&](int a, int b) {
    if (!ov(e, L2[a][b])) return true;
    if (CH && y.cl >= 0 && z.cl >= 0 && KE[y.cl][z.cl] && E2[y.cl][z.cl] == lev(ZL[a][b], 0) && !ov(G1(y, z), evz(ZL[a][b], 1))) return true;
    if (sc && lev(ZL[a][b], 0).zero() && lev(ZL[a][b], 1).zero()) return !ov(e2, evz(ZL[a][b], 2));
    return false;
  };
  unsigned E[64];
  int ne = 0;
  while (g) {
    int k = __builtin_ctzll(g);
    g &= g - 1;
    const Tr &t = TR[k];
    bool ok = true;
    unsigned m = 0;
    for (int a = 0; a < 3 && ok; a++) {
      if (!eD(y, t.v[a]) || !eD(z, t.v[a]) || !eL(t.v[a], t.v[(a + 1) % 3])) ok = false;
      for (int b = 0; b < 3 && ok; b++)
        if (ovDD(y, t.v[a], z, t.v[b])) {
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
  if (CH) {
    setClu(!lev(ZX[5], 0).zero() || !lev(ZY[5], 0).zero());
    for (int e = 0; e < nE; e++)
      for (int i = 0; i < NB; i++) BQ[e][i] = b0eq(e, i);
    setW();
    setS2();
  }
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
    map<int, int> vmap;
    vector<Crv> fullC;
    vector<It> all;
    // dedupe curves inside
    for (int a = 0; a < nc && full <= CAP; a++) {
      if (HALF && cs[a].t == 0 && cs[a].i >= NA && cs[a].j == cs[a].i + 1 && (cs[a].i - NA) % 2 == 0) continue; // l itself
      vector<It> bv;
      int bw = -1;
      vector<int> bvs;
      int tries = 0;
      for (int s = 1; s <= nf && tries < TRIES; s++) {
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
        vector<int> vs;
        for (int b = 0; b < 30; b++) {
          P o[2];
          int n = isect(cs[a], ds[b], o);
          if (n == -2) {
            w += 1;
            continue;
          }
          if (n < 0 && VB > 0 && cs[a].t == 0 && ds[b].t == 0) {
            int lc = farLine(cs[a], ds[b]);
            if (lc > -9999) {
              vs.push_back(lc);
              continue;
            }
          }
          if (n < 0) {
            w += (cs[a].t || ds[b].t) ? 2 : 1;
            continue;
          }
          int CLq[2];
          I Zq[2][2];
          refine(cs[a], ds[b], o, n, CLq, Zq);
          // direct box o[e], scaled: used when smaller than the cluster box. The two solutions of refine need not come in the order of o: decide for both together
          bool dirU[2] = {false, false};
          I dZ[2][2];
          if (DIRECT && SS.l > 0) {
            I is = inv(SS);
            double wd[2] = {0, 0}, wc[2] = {0, 0};
            for (int e = 0; e < n; e++)
              if (CLq[e] >= 0) {
                dZ[e][0] = (o[e].x - EX[CLq[e]]) * is;
                dZ[e][1] = (o[e].y - EY[CLq[e]]) * is;
                for (int k = 0; k < 2; k++) wd[e] += dZ[e][k].h - dZ[e][k].l, wc[e] += Zq[e][k].h - Zq[e][k].l;
              }
            if (n == 2 && CLq[0] >= 0 && CLq[1] >= 0) {
              if (wd[0] + wd[1] < wc[0] + wc[1]) dirU[0] = dirU[1] = true;
            } else
              for (int e = 0; e < n; e++)
                if (CLq[e] >= 0 && wd[e] < wc[e]) dirU[e] = true;
          }

          for (int e = 0; e < n; e++) {
            It q;
            q.y = o[e];
            if (CLq[e] == -2) continue;
            if (CLq[e] >= 0) {
              q.cl = CLq[e];
              q.zx = Zq[e][0];
              q.zy = Zq[e][1];
              q.y = {EX[q.cl] + SS * q.zx, EY[q.cl] + SS * q.zy};
              if (dirU[e]) {
                q.zx = dZ[e][0];
                q.zy = dZ[e][1];
                q.y = o[e];
              }
            }
            if (HALF && (SG > 0 ? q.y.y.h <= 0 : q.y.y.l >= 0)) continue;
            if (!quick(q)) continue;
            setk(q, cs[a], ds[b]);
            if (!fill(q)) continue;
            if (GEN && !alive(q)) continue;
            v.push_back(q);
          }
        }
        if (bw < 0 || (int)v.size() + w + (int)vs.size() < (int)bv.size() + bw + (int)bvs.size()) {
          bv.swap(v);
          bw = w;
          bvs = vs;
        }
        if (TRIES == 2 && bv.size() + bw <= 10) break;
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
      for (int x : bvs) vmap[x]++;
      for (auto &q : bv) all.push_back(q);
    }
    int U = HALF ? 2 : 1;
    for (auto &x : vmap) wild += min(x.second, CAPL.count(x.first) ? CAPL[x.first] : 6);
    int tot = NB + full + U * wild;
    if (tot > CAP) continue;
    {
      vector<unsigned long long> gb(NB, 0);
      vector<It> bt(NB);
      for (int t = 0; t < NB; t++) {
        It &q = bt[t];
        q.y = B[t];
        nok(q);
        if (CH) {
          for (int e = 0; e < nE; e++)
            if (BQ[e][t] && !(VERT && e >= 3 && e <= 6)) {
              q.cl = e;
              q.zx = evz(sh1(ZX[t]), 0);
              q.zy = evz(sh1(ZY[t]), 0);
              break;
            }
        }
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
    lastFull = fullC;
    lastWild = wild; // greedy classes, sorted by x to put clusters together last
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

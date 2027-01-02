// common part of the tests: exact points in long double, good sets, crossings of curves, random points of a live place
#define CHK
#include "elim.cpp"
typedef long double LD;
struct PL {
  LD x, y;
};
static LD d2(PL p, PL q) { return (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y); }
static bool gd(const vector<PL> &w, LD mg) {
  vector<LD> d;
  for (size_t i = 0; i < w.size(); i++)
    for (size_t j = 0; j < i; j++) d.push_back(d2(w[i], w[j]));
  sort(d.begin(), d.end());
  if (d[0] <= 1e-28L) return false;
  for (size_t i = 1; i < d.size(); i++)
    if (d[i] - d[i - 1] <= mg * d[i]) return false;
  return true;
}
struct CL {
  int t;
  LD a, b, c;
};
static int XX(CL p, CL q, PL *o) {
  if (p.t == 0 && q.t == 0) {
    LD d = p.a * q.b - p.b * q.a;
    if (fabsl(d) < 1e-14L * hypotl(p.a, p.b) * hypotl(q.a, q.b)) return 0;
    o[0] = {(p.c * q.b - p.b * q.c) / d, (p.a * q.c - p.c * q.a) / d};
    return 1;
  }
  if (p.t == 0) swap(p, q);
  LD a, bb, c;
  if (q.t == 0)
    a = q.a, bb = q.b, c = q.c - a * p.a - bb * p.b;
  else {
    a = q.a - p.a;
    bb = q.b - p.b;
    if (hypotl(a, bb) < 1e-14L) return 0;
    c = (p.c - q.c + a * a + bb * bb) / 2;
  }
  LD n2 = a * a + bb * bb, w = p.c * n2 - c * c;
  if (w <= 1e-14L * c * c) return 0;
  w = sqrtl(w);
  o[0] = {p.a + (c * a - w * bb) / n2, p.b + (c * bb + w * a) / n2};
  o[1] = {p.a + (c * a + w * bb) / n2, p.b + (c * bb - w * a) / n2};
  return 2;
}
static vector<int> onSp(PL z) {
  vector<int> o;
  for (size_t s = 0; s < SCV.size(); s++) {
    LD f = SCV[s].t ? d2(z, {SCV[s].c2 / 2.L, 0}) / ((LD)SCV[s].r * SCV[s].r) - 1 : z.x - SCV[s].c2 / 2.L;
    if (fabsl(f) < 1e-11L) o.push_back(s);
  }
  return o;
}
struct PT {
  PL p;
  LD e;
};
static LD hiU(const Item &t) {
  return SCV[t.cu].t && t.u0 < 1 && t.u1 > 1 ? 1 / (2 - (LD)t.u1) : (LD)t.u1;
} /* cells across the top of a circle: parameter = tangent */
static bool rndPt(const Item &t, mt19937_64 &g, PL &y, LD &e0, LD &e1) {
  auto U = [&] { return (LD)(g() >> 11) / (LD)(1ull << 53); };
  e0 = e1 = 0;
  if (t.kind == 1)
    y = {(LD)t.X.n / t.X.d, sqrtl((LD)t.H.n / t.H.d)};
  else if (t.kind == 2) {
    e0 = 2 * U() - 1;
    e1 = 2 * U() - 1;
    y = {(t.u0 + (LD)t.u1) / 2 + (t.u1 - (LD)t.u0) / 2 * e0, (t.v0 + (LD)t.v1) / 2 + (t.v1 - (LD)t.v0) / 2 * e1};
  } else {
    e0 = 2 * U() - 1;
    LD hi = hiU(t);
    LD u = (t.u0 + hi) / 2 + (hi - (LD)t.u0) / 2 * e0;
    if (!SCV[t.cu].t)
      y = {SCV[t.cu].c2 / 2.L, u};
    else {
      LD z = u, sg = 1;
      if (t.u0 >= 1) z = 2 - z, sg = -1;
      y = {SCV[t.cu].c2 / 2.L + sg * SCV[t.cu].r * (1 - z * z) / (1 + z * z), SCV[t.cu].r * 2 * z / (1 + z * z)};
    }
  }
  size_t sz = onSp(y).size();
  return !((t.kind == 0 && sz != 1) || (t.kind == 2 && sz));
}
static LD U01(mt19937_64 &g) { return (LD)(g() >> 11) / (LD)(1ull << 53); }
static bool gd5(const PL *w) {
  LD d[10];
  int k = 0;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++) d[k++] = d2(w[i], w[j]);
  sort(d, d + 10);
  for (int i = 1; i < 10; i++)
    if (d[i] - d[i - 1] <= 1e-12L * d[i]) return false;
  return true;
}

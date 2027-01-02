// brute-force test of boundBox (core.h, used by plane.cpp and special.cpp) and of the class rules of special.cpp (exactEq, incS, greedy cover).
// places n a0..a4. For random boxes of the three kinds (nonspecial y; y on one special curve; y a crossing) take a random exact y in the box (long double):
//  (1) every place z (A+y+z has a defect in every four of F) found by brute force must lie in an item, on a curve that is paid in full, or be excused by an unresolved crossing (at most lastWild of them);
//  (4) a curve that is paid in full must cost 20 or 6 less the number of points of A+y on it.
//  (2) two places that are compatible must not be called incompatible. (3) for random pairs of cells of curves: points y,z that are compatible must not be called incompatible by incS.
#define main spec_main
#include "special.cpp"
#undef main
typedef long double LD;
struct PL {
  LD x, y;
};
static LD d2(PL p, PL q) { return (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y); }
static bool okT(const vector<PL> &w, LD mg) {
  vector<LD> d;
  for (size_t i = 0; i < w.size(); i++)
    for (size_t j = 0; j < i; j++) d.push_back(d2(w[i], w[j]));
  sort(d.begin(), d.end());
  if (d[0] <= 1e-30L) return false;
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
int main(int c, char **v) {
  int n = atoi(v[1]);
  for (int i = 0; i < 5; i++) A[i] = atoi(v[2 + i]);
  D w = A[4] - A[0];
  mt19937_64 g(getenv("SEED") ? atoi(getenv("SEED")) : 5);
  auto U = [&] { return (LD)(g() >> 11) / (LD)(1ull << 53); };
  {
    set<array<L, 3>> s;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < i; j++)
        if (s.insert({0, A[i] + A[j], 0}).second) SCV.push_back({0, A[i] + A[j], 0});
    for (int k = 0; k < 5; k++)
      for (int i = 0; i < 5; i++)
        for (int j = 0; j < i; j++)
          if (s.insert({1, 2 * A[k], A[i] - A[j]}).second) SCV.push_back({1, 2 * A[k], A[i] - A[j]});
  }
  vector<Item> XC;
  for (size_t a = 0; a < SCV.size(); a++)
    for (size_t b = 0; b < a; b++) {
      SC_ p = SCV[a], q = SCV[b];
      if (!p.t && !q.t) continue;
      if (!p.t) swap(p, q);
      Q_ X;
      if (!q.t)
        X = mkq(q.c2, 2);
      else {
        if (p.c2 == q.c2) continue;
        X = mkq(4 * (ZZ)(p.r * p.r - q.r * q.r) + q.c2 * q.c2 - p.c2 * p.c2, 4 * (q.c2 - p.c2));
      }
      Q_ e = sub(X, mkq(p.c2, 2)), h = sub({p.r * p.r, 1}, mul(e, e));
      if (h.n <= 0) continue;
      Item t;
      t.X = X;
      t.H = h;
      XC.push_back(t);
    }
  long nfull = 0, low = 0, pl = 0, mis = 0, exc = 0, cp = 0, wr = 0, bx = 0;
  int kinds[3] = {};
  for (int it = 0; it < n; it++) {
    int kd = it % 3;
    PL y;
    LD e0 = 0, e1 = 0;
    if (kd == 0) {
      genC(-1);
      LD h = .004L * powl(10, -2 * U()), x0 = A[0] - w / 2 + 2 * w * U(), y0 = .3L + 1.5L * w * U();
      e0 = 2 * U() - 1;
      e1 = 2 * U() - 1;
      y = {x0 + h * e0, y0 + h * e1};
      B[5] = {par(x0 - h, x0 + h, 0), par(y0 - h, y0 + h, 1)};
    } else if (kd == 1) {
      int s = g() % SCV.size();
      genC(s);
      LD top = SCV[s].t ? 2 : 2 * w, u = top * (.05L + .9L * U()), h = .003L * powl(10, -2 * U()), t = u + h * (e0 = 2 * U() - 1);
      B[5] = ptC(s, u - h, u + h);
      if (SCV[s].t) {
        LD z = t, sg = 1;
        if (z > 1) z = 2 - z, sg = -1;
        y = {SCV[s].c2 / 2.L + sg * SCV[s].r * (1 - z * z) / (1 + z * z), SCV[s].r * 2 * z / (1 + z * z)};
      } else
        y = {SCV[s].c2 / 2.L, t};
    } else {
      Item &t = XC[g() % XC.size()];
      genX(t);
      B[5] = {qI(t.X), sqr(qI(t.H))};
      y = {(LD)t.X.n / t.X.d, sqrtl((LD)t.H.n / t.H.d)};
    }
    CAP = 5000;
    NR = 2;
    int b = boundBox();
    if (b >= 999 && F.empty()) continue;
    bx++;
    kinds[kd]++;
    int wild = dbg[2];
    PL P[6];
    for (int i = 0; i < 5; i++) P[i] = {(LD)A[i], 0};
    P[5] = y;
    { // (4) the curves paid in full: 20 or 6 points each, less the points of A+y that lie on them
      int need = 0;
      for (auto &u : lastFull) {
        int on = 0;
        for (int k = 0; k < 6; k++) {
          LD l = d2(P[k], P[u.i]), r = u.t ? d2(P[u.j], P[u.k]) : d2(P[k], P[u.j]);
          if (!(u.t && k == u.i) && fabsl(l - r) < 1e-12L * (l + r)) on++;
        }
        need += (u.t ? 20 : 6) - on;
      }
      nfull += lastFull.size();
      if (b < 999 && dbg[1] < need) {
        low++;
        if (low < 4) printf("COST %d of the curves paid in full is below %d, kind %d y (%.9Lg,%.9Lg)\n", dbg[1], need, kd, y.x, y.y);
      }
    }
    vector<vector<CL>> CC;
    for (auto &f : F) {
      vector<CL> o;
      for (int a = 0; a < 4; a++)
        for (int e = 0; e < a; e++) {
          PL p = P[f.v[a]], q = P[f.v[e]];
          LD A_ = q.x - p.x, B_ = q.y - p.y;
          o.push_back({0, A_, B_, (A_ * (q.x + p.x) + B_ * (q.y + p.y)) / 2});
          for (int z = 0; z < 4; z++) o.push_back({1, P[f.v[z]].x, P[f.v[z]].y, d2(p, q)});
        }
      CC.push_back(o);
    }
    vector<PL> P0;
    for (size_t f = 1; f < CC.size(); f++)
      for (auto &p : CC[0])
        for (auto &q : CC[f]) {
          PL o[2];
          int k = XX(p, q, o);
          for (int e = 0; e < k; e++) {
            PL z = o[e];
            if (fabsl(z.y) < 1e-7L) continue;
            bool nr = false;
            for (auto &r : P)
              if (d2(r, z) < 1e-14L) nr = true;
            if (nr) continue;
            bool al = true;
            for (auto &h : F) {
              if (okT({P[h.v[0]], P[h.v[1]], P[h.v[2]], P[h.v[3]], z}, 1e-13L)) {
                al = false;
                break;
              }
            }
            if (!al) continue;
            bool dup = false;
            for (auto &r : P0)
              if (d2(r, z) < 1e-20L) dup = true;
            if (!dup) P0.push_back(z);
          }
        }
    int unc = 0;
    vector<vector<int>> W(P0.size());
    for (size_t i = 0; i < P0.size(); i++) {
      PL z = P0[i];
      pl++;
      bool in = false;
      for (size_t j = 0; j < lastAll.size(); j++) {
        auto &q = lastAll[j];
        auto J = [&](LD x, const I &a) {
          LD m = 1e-13L * (1 + fabsl(x));
          return x >= a.l - m && x <= a.h + m && fabsl(x - (a.c + a.g[0] * e0 + a.g[1] * e1)) <= a.r + m;
        }; /* affine form at this y too */
        bool ok = J(z.x, q.y.x) && J(z.y, q.y.y);
        for (int k = 0; k < 6 && ok; k++) ok = J(d2(z, P[k]), q.d[k]);
        for (int k = 0; k < 6 && ok; k++)
          if (q.k[k] >= 0)
            for (int a = 0; a < 6; a++)
              for (int b = 0; b < a; b++)
                if (gc[a][b] == q.k[k] && fabsl(d2(P[a], P[b]) - d2(z, P[k])) > 1e-12L * d2(P[a], P[b])) ok = false;
        if (ok) in = true, W[i].push_back(j);
      }
      if (!in)
        for (auto &u : lastFull) {
          LD l = u.t ? d2(z, P[u.i]) : d2(z, P[u.i]), r = u.t ? d2(P[u.j], P[u.k]) : d2(z, P[u.j]);
          if (fabsl(l - r) < 1e-11L * (l + r)) in = true;
        }
      if (!in) {
        bool k_ = false;
        for (int t = 0; t < (int)1 && !k_; t++) { /* thrown out because it cannot live with a point of the base (that point lies in S) */
          for (auto &T : TR) {
            for (int e = 0; e < 6 && !k_; e++) {
              if (e == T.v[0] || e == T.v[1] || e == T.v[2]) continue;
              if (okT({P[T.v[0]], P[T.v[1]], P[T.v[2]], P[e], z}, 0)) k_ = true;
            }
            if (k_) break;
          }
        }
        if (!k_) unc++;
      }
    }
    if (unc > wild) {
      mis += unc - wild;
      if (mis < 5) printf("MISSING %d places (wild %d) kind %d y (%.9Lg,%.9Lg)\n", unc, wild, kd, y.x, y.y);
    } else
      exc += unc;
    vector<unsigned long long> G(lastAll.size(), 0);
    for (size_t i = 0; i < lastAll.size(); i++)
      for (size_t k = 0; k < TR.size(); k++)
        if (tgood(lastAll[i], TR[k])) G[i] |= 1ull << k;
    for (size_t i = 0; i < P0.size(); i++)
      for (size_t j = 0; j < i; j++) {
        if (W[i].empty() || W[j].empty()) continue;
        bool co = true;
        for (auto &T : TR)
          if (okT({P[T.v[0]], P[T.v[1]], P[T.v[2]], P0[i], P0[j]}, 1e-13L)) {
            co = false;
            break;
          }
        if (!co) continue;
        cp++;
        bool bad = false;
        for (int x : W[i])
          for (int q : W[j])
            if (incomp(lastAll[x], lastAll[q], G[x], G[q])) bad = true;
        if (bad) {
          wr++;
          if (wr < 4 && getenv("VV"))
            for (auto &T : TR) {
              vector<PL> w = {P[T.v[0]], P[T.v[1]], P[T.v[2]], P0[i], P0[j]};
              string h;
              for (int a = 0; a < 5; a++)
                for (int b = 0; b < a; b++)
                  for (int c = 0; c < 5; c++)
                    for (int e = 0; e < c; e++)
                      if (c * 9 + e < a * 9 + b) {
                        LD r = d2(w[a], w[b]), s = d2(w[c], w[e]);
                        if (fabsl(r - s) < 1e-9L * r)
                          h += " " + to_string(a) + to_string(b) + "=" + to_string(c) + to_string(e) + ":" +
                               to_string((double)(fabsl(r - s) / r * 1e15));
                      }
              printf("  T%d%d%d%s\n", T.v[0], T.v[1], T.v[2], h.c_str());
            }
          if (wr < 4 && getenv("VV"))
            for (int x : W[i])
              for (int q : W[j])
                if (incomp(lastAll[x], lastAll[q], G[x], G[q])) {
                  for (int e : {x, q}) {
                    It &r = lastAll[e];
                    printf("   item x %.17g..%.17g y %.17g..%.17g k", r.y.x.l, r.y.x.h, r.y.y.l, r.y.y.h);
                    for (int k = 0; k < 6; k++) printf(" %d[%.17g,%.17g]", r.k[k], r.d[k].l, r.d[k].h);
                    puts("");
                  }
                }
          if (wr < 4) printf("WRONG kind %d y (%.6Lg,%.6Lg) z (%.6Lg,%.6Lg) w (%.6Lg,%.6Lg)\n", kd, y.x, y.y, P0[i].x, P0[i].y, P0[j].x, P0[j].y);
        }
      }
  }
  // (3) class rule for cells of special curves / nonspecial cells / crossings with T in A
  setA();
  GEN = true;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
  NB = 5;
  baseTR();
  long pr = 0, cc = 0, w3 = 0, said = 0;
  auto rnd = [&](Item &t, PL &p, const PL *near_, LD kk) { // random item + exact point; near_: solve |p t'|=|near_ t| with a point of the curve
    int s = g() % SCV.size();
    t.kind = 0;
    t.cu = s;
    t.dead = false;
    LD x, h;
    if (near_) {
      int i = g() % 5, j = g() % 5;
      LD R = d2(*near_, {(LD)A[i], 0});
      if (g() % 4 == 0) R = kk;
      if (SCV[s].t) {
        LD c = SCV[s].c2 / 2.L, r = SCV[s].r;
        if (2 * A[j] == SCV[s].c2) return false;
        x = (R - r * r - (LD)A[j] * A[j] + c * c) / (2 * (c - A[j]));
        h = r * r - (x - c) * (x - c);
      } else {
        x = SCV[s].c2 / 2.L;
        h = R - (x - A[j]) * (x - A[j]);
      }
      if (h < 1e-4L || h > 4 * w * w) return false;
      h = sqrtl(h);
    } else {
      if (SCV[s].t) {
        LD a = 3.0L * U() + .07L;
        x = SCV[s].c2 / 2.L + SCV[s].r * cosl(a);
        h = SCV[s].r * sinl(a);
        if (h < .01L) return false;
      } else
        x = SCV[s].c2 / 2.L, h = .05L + 2 * w * U();
    }
    p = {x, h};
    LD u;
    if (SCV[s].t) {
      LD z = h / (SCV[s].r + fabsl(x - SCV[s].c2 / 2.L));
      u = x >= SCV[s].c2 / 2.L ? z : 2 - z;
    } else
      u = h;
    LD e = 2e-3L * powl(10, -3 * U()), o = e * (2 * U() - 1);
    t.u0 = max((LD)0, u - e + o);
    t.u1 = u + e + o;
    if (SCV[s].t && t.u1 > 2) t.u1 = 2;
    if (SCV[s].t && t.u0 < 1 && t.u1 > 1) return false;
    P q = ptC(s, t.u0, t.u1);
    t.x = q.x;
    t.y = q.y;
    for (int i = 0; i < 5; i++) t.k[i] = SCV[s].t && 2 * A[i] == SCV[s].c2 ? (int)SCV[s].r : -1;
    return true;
  };
  auto one = [&](const PL &p) {
    int k = 0;
    for (auto &s : SCV) {
      LD f = s.t ? d2(p, {s.c2 / 2.L, 0}) - (LD)s.r * s.r : p.x - s.c2 / 2.L;
      if (fabsl(f) < 1e-9L) k++;
    }
    return k == 1;
  };
  for (int it = 0; it < n * 400; it++) {
    Item a, b;
    PL p, q;
    if (!rnd(a, p, nullptr, 0)) continue;
    LD kk = (A[g() % 5] - A[g() % 5]);
    if (!rnd(b, q, &p, kk * kk)) continue;
    if (!one(p) || !one(q)) continue;
    int sa = 1, sb = g() & 1 ? 1 : -1;
    PL qq = {q.x, sb * q.y};
    if (d2(p, qq) < 1e-12L) continue;
    It x, y;
    mkIt(a, sa, x);
    mkIt(b, sb, y);
    if (!fill(x) || !fill(y)) continue;
    exactEq(a, x);
    exactEq(b, y);
    if (!getenv("NODECO")) deco(x), deco(y);
    unsigned long long gx_ = 0, gy_ = 0;
    for (size_t k = 0; k < TR.size(); k++) {
      if (tgood(x, TR[k])) gx_ |= 1ull << k;
      if (tgood(y, TR[k])) gy_ |= 1ull << k;
    }
    pr++;
    bool co = true;
    for (auto &T : TR)
      if (okT({{(LD)A[T.v[0]], 0}, {(LD)A[T.v[1]], 0}, {(LD)A[T.v[2]], 0}, p, qq}, 1e-12L)) {
        co = false;
        break;
      }
    bool sd = incS(x, y, gx_, gy_, a.cu * 2 + 1, b.cu * 2 + (sb > 0));
    said += sd;
    if (co) {
      cc++;
      if (sd) {
        w3++;
        if (w3 < 4) printf("WRONG CLASS (%.8Lg,%.8Lg) (%.8Lg,%.8Lg)\n", p.x, p.y, qq.x, qq.y);
      }
    }
  }
  printf("places A %lld%lld%lld%lld%lld: boxes %ld (nonspecial %d curve %d crossing %d) places %ld missing %ld (excused by wild %ld), curves paid in full %ld, cost too low %ld; compatible "
         "couples %ld wrongly excluded %ld; cells: pairs %ld, called incompatible %ld, compatible %ld, wrongly excluded %ld\n",
         A[0], A[1], A[2], A[3], A[4], bx, kinds[0], kinds[1], kinds[2], pl, mis, exc, nfull, low, cp, wr, pr, said, cc, w3);
  return mis || wr || w3 || low;
}

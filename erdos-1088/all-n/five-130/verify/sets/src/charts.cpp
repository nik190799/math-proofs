// nonspecial y in polar charts, limit included. near a: y=a+s(C,S), 0<=s<=s0. far: y=(C,S), A scaled by s (y at distance 1/s in units of 1/2 about the middle of A), 0<=s<=s0
// chart = 0..4: about the points of A, 1000+2m: about a half integer m, 5: far
#include "charts.h"
typedef double D;
typedef long double LD;
struct PtL {
  LD x, y;
};
static long A[5];
static void setch(int ch) { // ch=1000+m: polar chart about the point m/2 of l, unit 1/2
  if (ch >= 500) {
    CH = GEN = true;
    NA = 5;
    NB = 6;
    NAx = 5;
    memset(LF, 0, sizeof LF);
    for (int i = 0; i < 6; i++) ZX[i] = ZY[i] = ZP();
    for (int i = 0; i < 5; i++) LF[i][0] = A[i], ZX[i].c[0][0] = 2 * A[i] - (ch - 1000);
    ZX[5].c[1][1] = 1;
    ZY[5].c[1][2] = 1;
    gensampleZ();
    return;
  }
  CH = GEN = true;
  NA = 5;
  NB = 6;
  NAx = 5;
  memset(LF, 0, sizeof LF);
  for (int i = 0; i < 6; i++) ZX[i] = ZY[i] = ZP();
  for (int i = 0; i < 5; i++) LF[i][0] = A[i];
  if (ch < 5) {
    for (int i = 0; i < 5; i++) ZX[i].c[0][0] = A[i] - A[ch];
    ZX[5].c[1][1] = 1;
    ZY[5].c[1][2] = 1;
  } else {
    for (int i = 0; i < 5; i++) ZX[i].c[1][0] = 2 * A[i] - A[0] - A[4];
    ZX[5].c[0][1] = 1;
    ZY[5].c[0][2] = 1;
  }
  gensampleZ();
}
static void setbox(D s1, D s2, D t1, D t2) {
  SS = par(s1, s2, 0);
  SS.cut(s1, s2);
  D c = (t1 + t2) / 2, h = (t2 - t1) / 2 * (1 + 1e-14) + 1e-15;
  auto mk = [&](D v, D dv, D lo, D hi) {
    I o;
    o.c = v;
    o.g[1] = dv * h;
    o.r = h * h / 2 + 1e-15;
    o.fin();
    o.cut(lo - 1e-15, hi + 1e-15);
    return o;
  };
  D cl = cos(t2), ch = cos(t1);
  D s_l = min(sin(t1), sin(t2)), sh = (t1 <= M_PI / 2 && t2 >= M_PI / 2) ? 1 : max(sin(t1), sin(t2));
  CC_ = mk(cos(c), -sin(c), cl, ch);
  SN_ = mk(sin(c), cos(c), s_l, sh);
  if (SN_.l < 0) SN_.l = 0;
  BSV[0] = I(1);
  BSV[1] = CC_;
  BSV[2] = SN_;
  BSV[3] = sq(CC_);
  BSV[4] = CC_ * SN_;
  for (int i = 0; i < NB; i++) B[i] = {evz(ZX[i], 0), evz(ZY[i], 0)};
  if (B[5].y.l < 0) B[5].y.l = 0;
}
static D TH0 = getenv("TH0") ? atof(getenv("TH0")) : .03; /* limit boxes wider than this are split in the angle first */
static long LMAX = getenv("LMAX") ? atol(getenv("LMAX")) : 200;
static bool DISC = getenv("DISC"), FLAT = getenv("FLAT");
static D SKIPZ = getenv("SKIPZ") ? atof(getenv("SKIPZ")) : 1e9, THZ = getenv("THZ") ? atof(getenv("THZ")) : .02;
static bool CONE = !getenv("NOCONE"),
            LOWC = getenv("LOWCONE"); /* LOWCONE: {0,1,2,3,4}: cones about 0 and pi of half angle .1, the others .006 (Lemma 12) */
int main(int c, char **v) {
  string m = v[1];
  int ch = atoi(v[2]);
  D s1 = atof(v[3]), s2 = atof(v[4]);
  CAP = 129;
  if (ch == 5 && getenv("CAPL")) {
    string q = getenv("CAPL");
    for (size_t i = 0; i < q.size();) {
      int k = atoi(q.c_str() + i);
      i = q.find(':', i) + 1;
      CAPL[k] = atoi(q.c_str() + i);
      i = q.find(',', i);
      if (i == string::npos) break;
      i++;
    }
  }
  if (m == "sweep") { // charts sweep chart 0 s2 TL out a0..a4 : theta in [0,pi], s in [0,s2]; 32 units in theta; leftover boxes to out.cells
    D TL = atof(v[5]);
    string out = v[6];
    for (int i = 0; i < 5; i++) A[i] = atoi(v[7 + i]);
    setch(ch);
    string nm;
    for (int i = 0; i < 5; i++) nm += to_string(A[i]) + (i < 4 ? "," : "");
    set<string> done;
    {
      ifstream f(out);
      string l;
      while (getline(f, l)) {
        stringstream q(l);
        string a;
        q >> a;
        done.insert(a);
      }
    }
    bool sym = true;
    for (int i = 0; i < 5; i++) sym &= (ch == 5 || (ch < 5 ? A[ch] * 2 : ch - 1000) == A[0] + A[4]) && A[i] + A[4 - i] == A[0] + A[4];
    int NU = 32, Um = sym ? 16 : 32;
    FILE *f = fopen(out.c_str(), "a"), *fc = fopen((out + ".cells").c_str(), "a");
    D t0 = clock();
    int cl = 0, op = 0;
    D thm = getenv("THM") ? atof(getenv("THM")) : 2e-4;
    D smin = getenv("SMIN") ? atof(getenv("SMIN")) : 1e-9;
    for (int u = getenv("UFROM") ? atoi(getenv("UFROM")) : 0; u < Um; u++) {
      char id[99];
      snprintf(id, 99, "%s;%d;%g;%d", nm.c_str(), ch, s2, u);
      if (done.count(id)) {
        cl++;
        continue;
      }
      if ((clock() - t0) / CLOCKS_PER_SEC > TL) break;
      D t1 = clock();
      long n = 0, left = 0, tg = 0, cn = 0, dc = 0;
      D ms = 1;
      function<void(D, D, D, D)> rec = [&](D a, D b, D p, D q) {
        if (left > LMAX) return;
        if ((DISC || (FLAT && (u == 0 || u == NU - 1))) && b <= .125) {
          dc++;
          return;
        } /* Lemma 6: whole disc, or only the units next to l */
        if (ch != 5 && b <= .0625 && p >= M_PI / 2 - M_PI / 64 - 1e-12 && q <= M_PI / 2 + M_PI / 64 + 1e-12) {
          tg++;
          return;
        } /* tongue lemma */
        D th = q - p;
        bool z = a == 0;
        const D SC = LOWC ? 1. / 256 : 1. / 1024;
        D HW = .06;
        bool nc = false;
        if (ch == 5 && CONE) {
          int in = -1, ci = 0;
          for (D z0 : {M_PI / 6, M_PI / 3, M_PI / 2, 2 * M_PI / 3, 5 * M_PI / 6, 0., M_PI}) {
            HW = LOWC ? (ci < 5 ? .006 : .1) : .06;
            if (p >= z0 - HW && q <= z0 + HW && ((ci == 2 && !LOWC) || b <= SC * (1 + 1e-12))) in = ci;
            nc |= q > z0 - HW && p < z0 + HW;
            ci++;
          }
          if (in >= 0) {
            cn |= 1 << in;
            return;
          }
        } /* cones: Lemmas 11 and 12 (cones.py) */
        D rs = z ? 1 : (b - a) / b;
        if (th < .12 && !(z && b > SKIPZ)) {
          for (int i = 0; i < 5; i++) AV[i] = (int)A[i];
          VB = CAPL.size() && (q <= .02 || p >= M_PI - .02);
          setbox(a, b, p, q);
          n++;
          NR = 2;
          TRIES = 2;
          if (boundBox() <= CAP) {
            if (z) ms = min(ms, b);
            return;
          }
          if (VB) {
            NR = 7;
            TRIES = 9;
            n++;
            if (boundBox() <= CAP) {
              if (z) ms = min(ms, b);
              return;
            }
          }
          if (z && th < THZ) {
            n++;
            TRIES = 9;
            if (boundBox() <= CAP) {
              ms = min(ms, b);
              return;
            }
            if (b <= smin * 2) {
              NR = 7;
              if (boundBox() <= CAP) return;
            }
          }
        }
        if (z && b > (nc && !(LOWC && th <= 1e-3) ? SC * 1.01 : smin) && th < TH0) {
          rec(a, b / 2, p, q);
          rec(b / 2, b, p, q);
          return;
        }
        if (nc && z && b <= SC * 1.01 && th > 1e-3) {
          D m = (p + q) / 2;
          rec(a, b, p, m);
          rec(a, b, m, q);
          return;
        }
        if (z ? b <= smin && th < thm : th < thm && rs < thm) {
          left++;
          fprintf(fc, "%s %.17g %.17g %.17g %.17g\n", id, a, b, p, q);
          return;
        }
        if (!z && rs > th && !(nc && th > 8 * b)) {
          D m = (a + b) / 2;
          rec(a, m, p, q);
          rec(m, b, p, q);
        } else {
          D m = (p + q) / 2;
          rec(a, b, p, m);
          rec(a, b, m, q);
        }
      };
      rec(0, s2, M_PI * u / NU * (u == 0 ? 0 : 1), M_PI * (u + 1) / NU * (u == NU - 1 ? 1 + 1e-15 : 1));
      (left ? op : cl)++;
      fflush(fc);
      fprintf(f, "%s %s boxes %ld left %ld smin %.3g time %.1f tongue %ld cone %ld disc %ld\n", id, left ? "open" : "closed", n, left, ms,
              (clock() - t1) / CLOCKS_PER_SEC, tg, cn, dc);
      fflush(f);
    }
    printf("%s chart %d s2 %g: closed %d open %d of %d, %.0f s\n", nm.c_str(), ch, s2, cl, op, Um, (clock() - t0) / CLOCKS_PER_SEC);
    return 0;
  }
  if (m ==
      "chk") { // chk ch s1 s2 h n a.. : boxes; a random exact point (s,theta) of the box; all places by brute force (long double) must lie in an item; compatible couples must not be called incompatible
    D h = atof(v[5]);
    int n = atoi(v[6]);
    for (int i = 0; i < 5; i++) A[i] = atoi(v[7 + i]);
    setch(ch);
    mt19937_64 g(17);
    auto U = [&] { return (LD)(g() >> 11) / (LD)(1ull << 53); };
    LD YM = getenv("YM") ? atof(getenv("YM")) : 0;
    LD SR = getenv("SR") ? atof(getenv("SR")) : 6, MG = getenv("MG") ? atof(getenv("MG")) : 1e-15L;
    long wildx = 0, pl = 0, mis = 0, cp = 0, wr = 0, bx = 0;
    for (int it = 0; it < n; it++) {
      LD th = h + (M_PIl - 2 * h) * U();
      setbox(s1, s2, th - h, th + h);
      CAP = 5000;
      boundBox();
      bx++;
      LD s = s1 + (s2 - s1) * (it % 3 == 0 ? U() : powl(10, -SR * U())), t = th - h + 2 * h * U();
      LD c_ = cosl(t), s_ = sinl(t);
      if (s <= 0) continue;
      if (s_ <= 1e-6) continue;
      PtL b[6];
      for (int i = 0; i < 6; i++) {
        auto e = [&](const ZP &p) {
          LD o = 0, pw = 1;
          for (int k = 0; k < 5; k++) {
            o += pw * (p.c[k][0] + p.c[k][1] * c_ + p.c[k][2] * s_ + p.c[k][3] * c_ * c_ + p.c[k][4] * c_ * s_);
            pw *= s;
          }
          return o;
        };
        b[i] = {e(ZX[i]), e(ZY[i])};
      }
      auto d2 = [&](PtL p, PtL q) { return (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y); };
      auto eq = [](LD p, LD q) { return fabsl(p - q) <= 1e-12L * (fabsl(p) + fabsl(q)); };
      // brute force: curves of two fours without/with y
      vector<array<int, 4>> FF;
      for (auto &f : F) FF.push_back({f.v[0], f.v[1], f.v[2], f.v[3]});
      struct CL {
        int t;
        LD a, b, c;
      };
      auto cv = [&](const array<int, 4> &f) {
        vector<CL> o;
        for (int x = 0; x < 4; x++)
          for (int y = 0; y < x; y++) {
            PtL p = b[f[x]], q = b[f[y]];
            LD A_ = q.x - p.x, B_ = q.y - p.y;
            o.push_back({0, A_, B_, (A_ * (q.x + p.x) + B_ * (q.y + p.y)) / 2});
            for (int z = 0; z < 4; z++) o.push_back({1, b[f[z]].x, b[f[z]].y, d2(p, q)});
          }
        return o;
      };
      auto X = [&](CL p, CL q, PtL *o) {
        if (p.t == 0 && q.t == 0) {
          LD d = p.a * q.b - p.b * q.a;
          if (fabsl(d) < 1e-15L * hypotl(p.a, p.b) * hypotl(q.a, q.b)) return 0;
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
          if (a == 0 && bb == 0) return 0;
          c = (p.c - q.c + a * a + bb * bb) / 2;
        }
        LD n2 = a * a + bb * bb, w = p.c * n2 - c * c;
        if (w <= 1e-14L * c * c) return 0;
        w = sqrtl(w);
        o[0] = {p.a + (c * a - w * bb) / n2, p.b + (c * bb + w * a) / n2};
        o[1] = {p.a + (c * a + w * bb) / n2, p.b + (c * bb - w * a) / n2};
        return 2;
      };
      auto okT = [&](const vector<PtL> &w, LD mg) {
        vector<LD> d;
        for (size_t i = 0; i < w.size(); i++)
          for (size_t j = 0; j < i; j++) d.push_back(d2(w[i], w[j]));
        sort(d.begin(), d.end());
        if (d[0] <= 0) return false;
        for (size_t i = 1; i < d.size(); i++)
          if (d[i] - d[i - 1] <= mg * d[i]) return false;
        return true;
      };
      vector<PtL> P0;
      vector<vector<CL>> CC;
      for (auto &f : FF) CC.push_back(cv(f));
      for (size_t f1 = 0; f1 < 2; f1++)
        for (size_t f2 = 0; f2 < CC.size(); f2++)
          if (f1 != f2 && (f2 == f1 + 1 || f2 == f1 + 2 || f2 == CC.size() - 1))
            for (auto &p : CC[f1])
              for (auto &q : CC[f2]) {
                PtL o[2];
                int k = X(p, q, o);
                for (int e = 0; e < k; e++) {
                  PtL z = o[e];
                  if (YM && fabsl(z.y) < YM) continue;
                  if (fabsl(z.y) < 1e-9L * (s2 < .01L && ch == 5 ? 1 : 1) * min((LD)1, s * s)) continue;
                  LD md = 1e9;
                  for (auto &w : b) md = min(md, d2(w, z));
                  if (md < 1e-14L * s * s) continue; /* the base point itself, inexactly */
                  bool al = true;
                  for (auto &f : FF) {
                    vector<PtL> w = {b[f[0]], b[f[1]], b[f[2]], b[f[3]], z};
                    if (okT(w, 1e-10L)) {
                      al = false;
                      break;
                    }
                  }
                  if (!al) continue;
                  bool dup = false;
                  for (auto &w : P0)
                    if (d2(w, z) < 1e-22L * md) dup = true;
                  if (!dup) P0.push_back(z);
                }
              }
      int wb = 0;
      vector<vector<int>> W(P0.size());
      for (size_t i = 0; i < P0.size(); i++) {
        PtL z = P0[i];
        bool in = false;
        for (size_t j = 0; j < lastAll.size(); j++) {
          auto &q = lastAll[j];
          LD m1 = 1e-12L;
          auto I_ = [&](LD x, const I &w) {
            LD v = w.c + w.g[0] * ((s - (s1 + s2) / 2.L) / ((s2 - s1) / 2.L)) + w.g[1] * ((t - th) / h);
            return x >= w.l - m1 * fabsl(x) - 1e-18L && x <= w.h + m1 * fabsl(x) + 1e-18L &&
                   fabsl(x - v) <= w.r + m1 * (fabsl(x) + fabsl(w.c) + fabs(w.g[0]) + fabs(w.g[1])) + 1e-18L;
          };
          bool ok = I_(z.x, q.y.x) && I_(z.y, q.y.y);
          for (int k = 0; k < 6 && ok; k++) ok = I_(d2(z, b[k]), q.d[k]);
          if (ok && q.cl >= 0 && s > 1e-9L) {
            LD ex, ey;
            int e = q.cl;
            LD r = sqrtl(3) / 2 * (e == 7 ? 1 : -1);
            if (e == 7 || e == 8)
              ex = c_ / 2 - r * s_, ey = s_ / 2 + r * c_;
            else if (e == 10)
              ex = 0, ey = 1 / (2 * s_);
            else {
              auto ev0 = [&](const ZP &p) { return p.c[0][0] + p.c[0][1] * c_ + p.c[0][2] * s_; };
              ex = ev0(e0x(e));
              ey = ev0(e0y(e));
            }
            LD zx = (z.x - ex) / s, zy = (z.y - ey) / s, m2 = 1e-15L / s * 1e2;
            auto J_ = [&](LD x, const I &w) {
              LD v = w.c + w.g[0] * ((s - (s1 + s2) / 2.L) / ((s2 - s1) / 2.L)) + w.g[1] * ((t - th) / h);
              return x >= w.l - m2 && x <= w.h + m2 && fabsl(x - v) <= w.r + m2 + 1e-12L * fabsl(x);
            };
            ok = J_(zx, q.zx) && J_(zy, q.zy);
          }
          if (ok)
            for (int k = 0; k < 6; k++)
              if (q.k[k] >= 0) {
                auto &p = ZREP[q.k[k]];
                LD o = 0, pw = 1;
                for (int e = 0; e < 5; e++) {
                  o += pw * (p.c[e][0] + p.c[e][1] * c_ + p.c[e][2] * s_ + p.c[e][3] * c_ * c_ + p.c[e][4] * c_ * s_);
                  pw *= s;
                }
                if (!(fabsl(d2(z, b[k]) - o) <= 1e-10L * o)) ok = false;
              }
          if (ok) {
            in = true;
            W[i].push_back(j);
          }
        }
        if (!in) { // on a common curve, or a wild crossing?
          for (auto &c : lastFull) {
            PtL p = b[c.i], q = b[c.j];
            if (c.t ? eq(d2(z, p), d2(b[c.j], b[c.k])) : eq(d2(z, p), d2(z, q))) in = true;
          }
          if (!in && lastWild > 0) {
            in = true;
            wildx++;
            wb++;
            if (getenv("UV")) printf("  unc s %.5Lg th %.5Lf z (%.18Lg,%.18Lg) wild %d\n", s, t, z.x, z.y, lastWild);
          }
        }
        pl++;
        if (!in) {
          mis++;
          if (mis < 6) printf("MISSING s %.6Lg th %.6Lf z (%.9Lg,%.9Lg)\n", s, t, z.x, z.y);
        }
      }
      if (wb > lastWild) {
        mis += wb - lastWild;
        printf("UNCOVERED %d > wild %d s %.4Lg\n", wb, lastWild, s);
      }
      vector<unsigned long long> G(lastAll.size(), 0);
      for (size_t i = 0; i < lastAll.size(); i++)
        for (size_t k = 0; k < TR.size(); k++)
          if (tgood(lastAll[i], TR[k])) G[i] |= 1ull << k;
      {
        vector<char> al(P0.size(), 1);
        for (size_t i = 0; i < P0.size(); i++)
          for (auto &f : FF) {
            vector<PtL> w = {b[f[0]], b[f[1]], b[f[2]], b[f[3]], P0[i]};
            if (okT(w, MG)) al[i] = 0;
          }
        for (size_t i = 0; i < P0.size(); i++)
          if (!al[i]) W[i].clear();
      }
      for (size_t i = 0; i < P0.size(); i++)
        for (size_t j = 0; j < i; j++) {
          if (W[i].empty() || W[j].empty()) continue;
          bool comp = true;
          for (int k = 0; k < (int)TR.size() && comp; k++) {
            vector<PtL> w = {b[TR[k].v[0]], b[TR[k].v[1]], b[TR[k].v[2]], P0[i], P0[j]};
            if (okT(w, MG)) comp = false;
          }
          if (!comp) continue;
          cp++;
          for (int x : W[i])
            for (int y : W[j])
              if (incomp(lastAll[x], lastAll[y], G[x], G[y])) {
                wr++;
                if (wr < 6) {
                  printf("WRONG s %.6Lg th %.6Lf z (%.9Lg,%.9Lg) w (%.9Lg,%.9Lg)\n", s, t, P0[i].x, P0[i].y, P0[j].x, P0[j].y);
                  if (getenv("VV")) {
                    It &A_ = lastAll[x], &B_ = lastAll[y];
                    auto pi = [&](It &q) {
                      printf("   item x %.10g..%.10g y %.10g..%.10g cl %d Z %.6g..%.6g %.6g..%.6g pc %d k", q.y.x.l, q.y.x.h, q.y.y.l, q.y.y.h, q.cl,
                             q.zx.l, q.zx.h, q.zy.l, q.zy.h, q.pc ? q.pc->id : -1);
                      for (int k = 0; k < 6; k++) printf(" %d", q.k[k]);
                      puts("");
                    };
                    pi(A_);
                    pi(B_);
                    for (int k = 0; k < (int)TR.size(); k++)
                      if ((G[x] & G[y]) >> k & 1) {
                        const int *v = TR[k].v;
                        string h;
                        bool re = false;
                        vector<pair<LD, string>> L;
                        for (int a1 = 0; a1 < 3; a1++) {
                          L.push_back({d2(P0[i], b[v[a1]]), "y" + to_string(v[a1])});
                          L.push_back({d2(P0[j], b[v[a1]]), "z" + to_string(v[a1])});
                          int a2 = (a1 + 1) % 3;
                          L.push_back({d2(b[v[a1]], b[v[a2]]), to_string(v[a1]) + to_string(v[a2])});
                        }
                        L.push_back({d2(P0[i], P0[j]), "yz"});
                        sort(L.begin(), L.end());
                        for (size_t u = 1; u < L.size(); u++)
                          if (L[u].first - L[u - 1].first <= 1e-9L * L[u].first)
                            h += " " + L[u].second + "=" + L[u - 1].second + ":" +
                                 to_string((double)((L[u].first - L[u - 1].first) / L[u].first * 1e12));
                        for (int a1 = 0; a1 < 3; a1++)
                          for (int a2 = 0; a2 < 3; a2++)
                            if (ovDD(A_, v[a1], B_, v[a2])) h += " [ov y" + to_string(v[a1]) + " z" + to_string(v[a2]) + "]";
                        printf("    T %d%d%d exact%s\n", v[0], v[1], v[2], h.c_str());
                      }
                  }
                }
                goto nx;
              }
        nx:;
        }
    }
    printf("chk chart %d s %g..%g h %g: boxes %ld places %ld missing %ld (excused by wild: %ld) compatible couples %ld wrongly incompatible %ld\n",
           ch, s1, s2, h, bx, pl, mis, wildx, cp, wr);
    return 0;
  }
  if (m ==
      "cur") { // charts cur 0 0 0 out a0..a4 : y on one special curve of A, near its ends: circle ends (s=tan of the half angle, all scaled by 1+s^2, origin at the end), lines at l and at infinity. s in [0,s2]
    string out = v[5];
    for (int i = 0; i < 5; i++) A[i] = atoi(v[6 + i]);
    D w = A[4] - A[0];
    string nm;
    for (int i = 0; i < 5; i++) nm += to_string(A[i]) + (i < 4 ? "," : "");
    FILE *f = fopen(out.c_str(), "a");
    int cl = 0, op = 0;
    D t0 = clock();
    CLU = false;
    set<array<long, 3>> sc;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < i; j++) {
        sc.insert({0, A[i] + A[j], 0});
        for (int k = 0; k < 5; k++) sc.insert({1, 2 * A[k], A[i] - A[j]});
      }
    set<string> done;
    {
      ifstream g(out);
      string l;
      while (getline(g, l)) {
        stringstream q(l);
        string a;
        q >> a;
        done.insert(a);
      }
    }
    D TL = atof(v[4]);
    bool LN = getenv("LINES");
    for (auto &c : sc)
      for (int e = 0; e < 2; e++) {
        if (!c[0] && !LN) continue;
        if (c[0] && getenv("STRONG")) {
          string q = string(",") + getenv("STRONG") + ",";
          char b[40];
          snprintf(b, 40, ",%.1f,", c[1] / 2. + (e ? -1. : 1.) * c[2]);
          if (q.find(b) != string::npos) continue;
        } /* Lemma 1 */
        char id[99];
        snprintf(id, 99, "%s;%s%g,%ld;%s", nm.c_str(), c[0] ? "circle" : "line", c[1] / 2., c[2], c[0] ? (e ? "left" : "right") : (e ? "inf" : "l"));
        if (done.count(id) || (getenv("ONLY") && !strstr(id, getenv("ONLY")))) continue;
        if ((clock() - t0) / CLOCKS_PER_SEC > TL) break;
        CH = GEN = true;
        NA = 5;
        NB = 6;
        NAx = 5;
        memset(LF, 0, sizeof LF);
        for (int i = 0; i < 5; i++) LF[i][0] = A[i];
        for (int i = 0; i < 6; i++) ZX[i] = ZY[i] = ZP();
        D s2;
        if (c[0]) {
          long r = c[2], m2 = c[1] + (e ? -2 * r : 2 * r);
          for (int i = 0; i < 5; i++) ZX[i].c[0][0] = ZX[i].c[2][0] = 2 * A[i] - m2;
          ZX[5].c[2][0] = e ? 4 * r : -4 * r;
          ZY[5].c[1][0] = 4 * r;
          s2 = .25;
        } else if (e == 0) {
          for (int i = 0; i < 5; i++) ZX[i].c[0][0] = 2 * A[i] - c[1];
          ZY[5].c[1][0] = 1;
          s2 = .5;
        } else {
          for (int i = 0; i < 5; i++) ZX[i].c[1][0] = 2 * A[i] - c[1];
          ZY[5].c[0][0] = 1;
          s2 = 1 / (6 * w);
        }
        CLU = true;
        VERT = c[0] == 0 && e == 1;
        gensampleZ();
        D t1 = clock();
        long n = 0, left = 0, left0 = 0;
        D ms = 1, L0 = getenv("L0") ? atof(getenv("L0")) : 1e-3;
        int b0 = 0;
        function<void(D, D)> rec = [&](D a, D b) {
          if (left > 5 || (left0 && a == 0)) return;
          SS = par(a, b, 0);
          SS.cut(a, b);
          BSV[0] = I(1);
          for (int i = 1; i < 5; i++) BSV[i] = I(0);
          CC_ = I(0);
          SN_ = I(VERT ? 1 : 0);
          for (int i = 0; i < 6; i++) B[i] = {evz(ZX[i], 0), evz(ZY[i], 0)};
          n++;
          NR = 2;
          TRIES = 2;
          int r = boundBox();
          if (r > CAP && (a == 0 || b - a < .02 * b)) {
            TRIES = 9;
            NR = 2;
            r = boundBox();
            if (r > CAP && a == 0 && b < 2 * L0) {
              NR = 7;
              r = boundBox();
            }
          }
          if (r <= CAP) {
            if (a == 0) ms = b, b0 = r;
            return;
          }
          if (a == 0 && b < L0 && getenv("DBGC")) {
            CAP = 5000;
            NR = 2;
            int z = boundBox();
            CAP = 129;
            printf("bound %d fours %d full %d wild %d items %d classes %d\n", z, dbg[0], dbg[1], dbg[2], dbg[3], dbg[4]);
            for (auto &q : lastAll) {
              printf("  (%.4g+-%.1g, %.4g+-%.1g) k", q.y.x.c, q.y.x.h - q.y.x.c, q.y.y.c, q.y.y.h - q.y.y.c);
              for (int i = 0; i < 6; i++) printf(" %d", q.k[i]);
              string t;
              for (size_t k = 0; k < TR.size(); k++)
                if (tgood(q, TR[k])) t += " " + to_string(TR[k].v[0]) + to_string(TR[k].v[1]) + to_string(TR[k].v[2]);
              printf(" good%s cl %d %.4g %.4g pc %d\n", t.c_str(), q.cl, q.zx.c, q.zy.c, q.pc ? q.pc->id : -1);
            }
          }
          if (a == 0 && b < L0) {
            left0++;
            ms = b;
            return;
          }
          if (b - a < 1e-3 * b) {
            left++;
            if (left < 3) printf("   left [%g,%g]\n", a, b);
            return;
          }
          rec(a, (a + b) / 2);
          rec((a + b) / 2, b);
        };
        rec(0, s2);
        ((left || left0) ? op : cl)++;
        fprintf(f, "%s;%s%g,%ld;%s %s boxes %ld left %ld smin %.3g bound0 %d time %.2f\n", nm.c_str(), c[0] ? "circle" : "line", c[1] / 2., c[2],
                c[0] ? (e ? "left" : "right") : (e ? "inf" : "l"),
                left    ? "open"
                : left0 ? "end3"
                        : "closed",
                n, left, ms, b0, (clock() - t1) / CLOCKS_PER_SEC);
        fflush(f);
      }
    printf("%s curve ends: closed %d open %d, %.0f s\n", nm.c_str(), cl, op, (clock() - t0) / CLOCKS_PER_SEC);
    return 0;
  }
}

// integer A: special y. (C) y on exactly one of the special curves (cells of the curve), (X) y a crossing of two special curves (exact classes in rationals).
// round 1: which cells / crossings have |S|<=129 by A+y; the rest is live. Then S\A inside live set: classes with T in A. Rounds 2..: A+y with all other points in the live set.
// usage: special RA H a0..a4 [cellfile of N] ; RA: discs about the points of A left out, H: lines up to height H*w
#include "core.h"
typedef double D;
typedef __int128 ZZ;
typedef long long L;
static L A[5];
static bool PAYL = getenv("PAYL"),
            LMODE = getenv("LMODE"); /* LMODE: lines are treated like circles: cells between height .25 and 3w, ends by charts.cpp cur LINES=1 */
static D RA, MS = getenv("MS") ? atof(getenv("MS")) : 2e-4;
struct Q_ {
  L n, d;
};
static Q_ mkq(ZZ n, ZZ d) {
  if (d < 0) n = -n, d = -d;
  ZZ a = n < 0 ? -n : n, b = d;
  while (b) {
    ZZ t = a % b;
    a = b;
    b = t;
  }
  if (a == 0) a = 1;
  return {(L)(n / a), (L)(d / a)};
}
static bool operator<(const Q_ &a, const Q_ &b) { return (ZZ)a.n * b.d < (ZZ)b.n * a.d; }
static bool operator==(const Q_ &a, const Q_ &b) { return a.n == b.n && a.d == b.d; }
static Q_ add(Q_ a, Q_ b) { return mkq((ZZ)a.n * b.d + (ZZ)b.n * a.d, (ZZ)a.d * b.d); }
static Q_ mul(Q_ a, Q_ b) { return mkq((ZZ)a.n * b.n, (ZZ)a.d * b.d); }
static Q_ sub(Q_ a, Q_ b) { return add(a, {-b.n, b.d}); }
static I qI(Q_ a) { return isz(I((D)a.n)) ? I(0) : I((D)a.n) * inv(I((D)a.d)); }
struct SC_ {
  int t;
  L c2;
  L r;
}; // circle centre c2/2 radius r ; line x=c2/2
static vector<SC_> SCV;
struct Item {
  int kind; /*0 cell of curve,1 crossing,2 nonspecial cell*/
  I x, y;
  int cu;
  D u0, u1, v0, v1;
  Q_ X, H;
  int k[5];
  bool dead = false;
  int last = 0;
};
static void setA() {
  NA = 5;
  NAx = 5;
  memset(LF, 0, sizeof LF);
  for (int i = 0; i < 5; i++) B[i] = {I((D)A[i]), I(0)}, LF[i][0] = A[i], gx[i] = A[i], gy[i] = 0;
}
static void genC(int cu) {
  setA();
  GEN = true;
  NB = 6;
  D w = A[4] - A[0];
  if (cu < 0)
    gx[5] = A[0] + .7137719312 * w, gy[5] = .5391270177 * w;
  else if (SCV[cu].t == 0)
    gx[5] = SCV[cu].c2 / 2., gy[5] = .7391270177 * w;
  else {
    D q = 1.0713377;
    gx[5] = SCV[cu].c2 / 2. + SCV[cu].r * cos(q);
    gy[5] = SCV[cu].r * sin(q);
  }
  gensample();
}
static void genX(const Item &t) {
  setA();
  GEN = true;
  NB = 6;
  D x = (D)t.X.n / t.X.d, h = sqrt((D)t.H.n / t.H.d);
  gx[5] = x;
  gy[5] = h;
  vector<Q_> v;
  Q_ d[5];
  for (int i = 0; i < 5; i++) {
    Q_ e = sub(t.X, {A[i], 1});
    d[i] = add(mul(e, e), t.H);
  }
  auto cl = [&](Q_ q) {
    for (size_t k = 0; k < v.size(); k++)
      if (v[k] == q) return (int)k;
    v.push_back(q);
    return (int)v.size() - 1;
  };
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) gc[i][j] = cl({(A[i] - A[j]) * (A[i] - A[j]), 1});
  for (int i = 0; i < 5; i++) gc[i][5] = gc[5][i] = cl(d[i]);
  gc[5][5] = gc[0][0];
}
static P ptC(int cu, D a, D b) {
  I u = par(a, b, 0);
  u.cut(a, b);
  if (SCV[cu].t == 0) return {I(SCV[cu].c2 / 2.), u};
  D r = SCV[cu].r;
  bool m = false; // circle: u in [0,2]: u<=1 half angle tan, u>1 mirrored
  if (a < 1 && b > 1) {
    b = up(1 / (2 - b));
    u = par(a, b, 0);
    u.cut(a, b);
  } /* cell across the top: u>1 means the mirrored half angle 2-u, i.e. tangent 1/(2-u) */
  if (a >= 1) {
    m = true;
    u = I(2) - u;
    u.cut(2 - b, 2 - a);
  }
  I e = inv(I(1) + sq(u));
  I c = I(2) * e - I(1);
  P o;
  o.x = I(SCV[cu].c2 / 2.) + I(m ? -r : r) * c;
  o.y = I(r) * I(2) * u * e;
  if (o.y.l < 0) o.y.l = 0;
  return o;
}
static vector<It> LV;
static bool useL = false;
static int LCOST = 0;
static vector<int> LCU;
static vector<vector<int>> LK; // live places: both signs
static void baseTR() {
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
        if (gc[a][b] != gc[a][c] && gc[a][b] != gc[b][c] && gc[a][c] != gc[b][c])
          TR.push_back({{a, b, c}, (1ull << pid[a][b]) | (1ull << pid[a][c]) | (1ull << pid[b][c])});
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
  lines(NA);
}
// classes of items (box, classes k as rational codes not used across different bases -> k only via gc of the base when |y a| is a distance of A)
static vector<int> CUR; // for each item: curve*2+side for cells of a curve, else -1
static bool incS(
    const It &a, const It &b, unsigned long long ga, unsigned long long gb, int ca,
    int cb) { // two points of one curve on the same side of l: their bisector meets l only in the centre (never, if the curve is a line); it may also hold y=B[5]
  if (ca < 0 || ca != cb) return incomp(a, b, ga, gb);
  static vector<unsigned> S;
  S = LM;
  unsigned m = (1u << NB) - 32u; /* all extra points */
  const SC_ &c = SCV[ca / 2];
  if (c.t)
    for (int i = 0; i < 5; i++)
      if (2 * A[i] == c.c2) m |= 1u << i;
  LM.assign(1, m);
  unsigned ax = AXM;
  AXM = m;
  bool r = incomp(a, b, ga, gb);
  LM = S;
  AXM = ax;
  return r;
}
static int greedy(vector<It> &v, int goal) {
  int n = v.size();
  vector<unsigned long long> g(n, 0);
  for (int i = 0; i < n; i++)
    for (size_t k = 0; k < TR.size(); k++)
      if (tgood(v[i], TR[k])) g[i] |= 1ull << k;
  vector<vector<char>> M(n, vector<char>(n, 0));
  vector<int> dg(n, 0), o(n);
  iota(o.begin(), o.end(), 0);
  int selfbad = 0;
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < i; j++)
      if (!incS(v[i], v[j], g[i], g[j], CUR[i], CUR[j])) M[i][j] = M[j][i] = 1, dg[i]++, dg[j]++;
  }
  stable_sort(o.begin(), o.end(), [&](int a, int b) { return dg[a] > dg[b]; });
  int best = n;
  for (int r = 0; r < 20 && best > goal; r++) {
    vector<vector<int>> K;
    for (int i : o) {
      bool put = false;
      for (auto &k : K) {
        bool ok = true;
        for (int j : k)
          if (M[i][j]) {
            ok = false;
            break;
          }
        if (ok) {
          k.push_back(i);
          put = true;
          break;
        }
      }
      if (!put) K.push_back({i});
    }
    best = min(best, (int)K.size());
    reverse(K.begin(), K.end());
    o.clear();
    for (auto &k : K)
      for (int i : k) o.push_back(i);
  }
  return best;
}
static bool NJ = !getenv("OLDEND"); /* ends are counted together with the other points near l (number J, given.py) */
static vector<Item> IT;
static int ECOST = 0;
static int JN = getenv("JN") ? atoi(getenv("JN")) : 0;
static vector<D> STR;
static void rdStrong() {
  const char *e = getenv("STRONG");
  if (!e) return;
  stringstream q(e);
  string a;
  while (getline(q, a, ','))
    if (a.size()) STR.push_back(atof(a.c_str()));
}
static bool isStrong(D m) {
  for (D s : STR)
    if (s == m) return true;
  return false;
}
static bool inStrong(const Item &t) {
  D y = max(fabs(t.y.l), fabs(t.y.h));
  for (D m : STR) {
    D x = max(fabs(t.x.l - m), fabs(t.x.h - m));
    if (x * x + y * y < 1 / 64. - 1e-9) return true;
  }
  return false;
}
static bool mkIt(const Item &t, int sg, It &q) {
  I ty = t.y;
  if (ty.l <= 0) ty.l = 1e-300; /* off l */
  q.y = {t.x, sg > 0 ? ty : -ty};
  for (int i = 0; i < 12; i++) q.k[i] = -1;
  for (int i = 0; i < 5; i++) {
    int c = t.k[i];
    if (c >= 0) {
      L d = c;
      for (int a = 0; a < 5; a++)
        for (int b = 0; b < a; b++)
          if (llabs(A[a] - A[b]) == d) q.k[i] = gc[a][b];
    }
  }
  return true;
}
// a cell of a special curve stands for points on this ONE special curve only, a nonspecial cell for points on none: equalities |y t|=|y t'| and |y t|=|t't''| (t in A) are known exactly
static bool XQ = !getenv("NOXQ");
static void exactEq(const Item &t, It &q) {
  if (!XQ || t.kind == 1) return;
  for (int i = 0; i < 5; i++) {
    for (int j = i + 1; j < 5; j++) {
      bool e = t.kind == 0 && SCV[t.cu].t == 0 && A[i] + A[j] == SCV[t.cu].c2;
      if (!e) q.eq &= ~(1ull << pid[i][j]);
    }
    for (int a = 0; a < 5; a++)
      for (int b = a + 1; b < 5; b++) {
        bool e = t.kind == 0 && SCV[t.cu].t == 1 && 2 * A[i] == SCV[t.cu].c2 && llabs(A[a] - A[b]) == SCV[t.cu].r;
        if (!e) q.eqL[i] &= ~(1ull << pid[a][b]);
      }
  }
}
// different cells have independent parameters: drop the error symbols (they would be taken as common to two cells). must be called after fill
static void deco(It &q) {
  auto f = [](I &a) {
    double l = a.l, h = a.h;
    a = I(l, h);
    a.l = l;
    a.h = h;
  };
  f(q.y.x);
  f(q.y.y);
  for (int i = 0; i < NB; i++) f(q.d[i]);
}
static int liveBound(int goal) {
  baseTR();
  if (F.empty()) return 999;
  vector<It> v;
  CUR.clear();
  int tot = NB + LCOST + ECOST + JN;
  if (tot > goal) return 999;
  for (auto &t : IT)
    if (!t.dead)
      for (int s = 1; s >= -1; s -= 2) {
        if (find(LCU.begin(), LCU.end(), t.kind == 0 ? t.cu : -9) != LCU.end()) continue;
        It q;
        mkIt(t, s, q);
        if (!fill(q)) continue;
        exactEq(t, q);
        exactEq(t, q);
        if (!alive(q)) continue;
        if (t.kind != 1) deco(q);
        int cu = t.kind == 0 ? t.cu * 2 + (s > 0) : -1;
        v.push_back(q);
        CUR.push_back(cu);
        unsigned long long g = 0;
        for (size_t k = 0; k < TR.size(); k++)
          if (tgood(q, TR[k])) g |= 1ull << k;
        if (!incS(q, q, g, g, cu, cu))
          for (int z = 0; z < (t.kind == 0 ? (SCV[t.cu].t ? 19 : 5) : 129); z++)
            v.push_back(q), CUR.push_back(cu); /* cell that is no class: counted in full, 20 points on a circle, 6 on a line, 130 otherwise */
      }
  return tot + greedy(v, goal - tot);
}
static vector<array<D, 2>> XP;
static int PCOST = 0; // crossings
static int capP(int b, D dl) {
  D r[5];
  for (int i = 0; i < 5; i++) r[i] = hypot(XP[b][0] - A[i], XP[b][1]);
  bool eq[5][5];
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) {
      D g = fabs(r[i] - r[j]);
      eq[i][j] = g < 1e-9;
      if (!eq[i][j] && g <= 5 * dl) return 999;
    }
  for (int i = 0; i < 5; i++)
    if (r[i] < 5 * dl + .1) return 999;
  set<vector<int>> S;
  function<void(vector<int>)> go = [&](vector<int> e) {
    int bad = -1;
    for (size_t k = 0; k < TR.size() && bad < 0; k++) {
      bool h = false;
      for (int x : e) {
        bool a = false, d = false;
        for (int z : TR[k].v) a |= z == x / 5, d |= z == x % 5;
        h |= a && d;
      }
      if (!h) bad = k;
    }
    if (bad < 0) {
      sort(e.begin(), e.end());
      S.insert(e);
      return;
    }
    for (int p : TR[bad].v)
      for (int q : TR[bad].v)
        if (eq[p][q]) {
          bool ok = true;
          int id = 0;
          for (int x : e) {
            if (x / 5 == p || x % 5 == q) ok = false;
            id += x / 5 == x % 5;
          }
          if (!ok || (p == q && id)) continue;
          auto f = e;
          f.push_back(p * 5 + q);
          go(f);
        }
  };
  go({});
  set<vector<int>> M;
  for (auto &x : S) {
    if (x.size() < 2) return 999;
    bool mn = true;
    for (auto &y : S)
      if (y != x && includes(x.begin(), x.end(), y.begin(), y.end())) mn = false;
    if (mn) M.insert(x);
  }
  { // all M = {(c,c),(p,q)} or {(c,c),(q,p)} with one c and one pair p,q: z=g(y) or y=g(z), g monotone on the circle about c: no three points
    set<int> cs, pq;
    bool ok = true;
    for (auto &x : M) {
      if (x.size() != 2) {
        ok = false;
        break;
      }
      int id = -1, o = -1;
      for (int e : x) (e / 5 == e % 5 ? id : o) = e;
      if (id < 0 || o < 0) {
        ok = false;
        break;
      }
      cs.insert(id / 5);
      int u = o / 5, v = o % 5;
      pq.insert(min(u, v) * 5 + max(u, v));
    }
    if (ok && cs.size() == 1 && pq.size() == 1 && M.size() <= 2) return 2;
  }
  return 1 + (int)M.size();
}
// Lemma 17: points near P (side +) and near Q (side sg) exclude one another if a good T has |Pt|!=|Qt'| for all t,t' in T and |PQ| is none of the other distances (all gaps > 6 dl)
static bool exclP(int b, int q, int sg, D dl) {
  for (auto &t : TR) {
    bool ok = true;
    D pq = hypot(XP[b][0] - XP[q][0], XP[b][1] - sg * XP[q][1]);
    for (int u : t.v) {
      D a = hypot(XP[b][0] - A[u], XP[b][1]), e = hypot(XP[q][0] - A[u], XP[q][1]);
      if (fabs(pq - a) < 6 * dl || fabs(pq - e) < 6 * dl) ok = false;
      for (int v : t.v) {
        D f = hypot(XP[q][0] - A[v], XP[q][1]);
        if (fabs(a - f) < 6 * dl) ok = false;
        if (u != v && fabs(pq - llabs(A[u] - A[v])) < 6 * dl) ok = false;
      }
    }
    if (ok && pq > .1) return true;
  }
  return false;
}
static vector<pair<int, Item>> PGI;
static map<int, int> PGC;
int main(int c, char **v) {
  setvbuf(stdout, 0, _IOLBF, 0);
  rdStrong();
  RA = atof(v[1]);
  D H = atof(v[2]);
  for (int i = 0; i < 5; i++) A[i] = atoi(v[3 + i]);
  CAP = 129;
  D w = A[4] - A[0];
  bool V = getenv("V");
  D t0 = clock();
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
  printf("A %lld %lld %lld %lld %lld curves %zu\n", A[0], A[1], A[2], A[3], A[4], SCV.size());
  // (C)
  map<string, string> LST;
  if (LMODE && c > 8) {
    string ef = v[8];
    ef = ef.substr(0, ef.size() - 6);
    ef[ef.rfind("N.")] = 'E';
    ifstream f(ef);
    string l;
    while (getline(f, l)) {
      stringstream q(l);
      string a, b;
      q >> a >> b;
      LST[a.substr(a.find(';') + 1)] = b;
    }
  }
  auto lineOK = [&](size_t s) {
    for (const char *e : {"l", "inf"}) {
      char id[99];
      snprintf(id, 99, "line%g,0;%s", SCV[s].c2 / 2., e);
      if (e[0] == 'l' && isStrong(SCV[s].c2 / 2.)) continue;
      string z = LST.count(id) ? LST[id] : "none";
      if (z != "closed" && z != "end3") return false;
    }
    return true;
  };
  vector<char> wall(SCV.size(), 0);
  long nb = 0, nl = 0;
  for (size_t s = 0; s < SCV.size(); s++) {
    if (SCV[s].t == 0 && (LMODE ? !lineOK(s) : PAYL)) {
      wall[s] = 1;
      printf("PAID LINE %g\n", SCV[s].c2 / 2.);
      continue;
    }
    genC(s);
    long n = 0, left = 0;
    mt19937 g(1 + s);
    int hv = 0;
    D top = SCV[s].t ? 2 : H * w;
    for (int i = 0; i < 6; i++) {
      D u = top * (.1 + .8 * (g() / 4294967296.));
      if (!SCV[s].t) u = w * (.2 + g() / 4294967296.);
      B[5] = ptC(s, u, u + 1e-7);
      hv += boundBox() > CAP;
    }
    if (SCV[s].t && getenv("SAVE"))
      for (const char *e : {"left", "right"}) {
        char id[99];
        snprintf(id, 99, "circle%g,%lld;%s", SCV[s].c2 / 2., SCV[s].r, e);
        if (LST.count(id) && LST[id] == "open") hv = 9;
      } /* an end that step E left open: cut the circle into pieces */
    if (hv >= 5) {
      wall[s] = 1;
      printf("  wall: %s c %g r %lld\n", SCV[s].t ? "circle" : "line", SCV[s].c2 / 2., SCV[s].r);
      continue;
    }
    vector<array<D, 2>> lf;
    function<void(D, D)> rec = [&](D a, D b) {
      B[5] = ptC(s, a, b);
      if (SCV[s].t)
        for (int i = 0; i < 5; i++) {
          D x = max(fabs(B[5].x.l - A[i]), fabs(B[5].x.h - A[i]));
          if (x * x + B[5].y.h * B[5].y.h < RA * RA) return;
        }
      else if (LMODE) {
        if (b <= (isStrong(SCV[s].c2 / 2.) ? .1249 : .25) || a >= 3 * w) return;
      } else
        for (int i = 0; i < 5; i++)
          if (SCV[s].c2 == 2 * A[i] && b < RA) return;
      n++;
      D ld = 1e9;
      for (int i = 0; i < 5; i++) ld = min(ld, hypot(B[5].x.c - A[i], B[5].y.c));
      ld = min(ld, w);
      D sz = SCV[s].t ? (b - a) * SCV[s].r : b - a;
      if (sz < .05 * max(ld, .3 * B[5].y.h) && boundBox() <= CAP) return;
      if (sz < MS * max(ld, RA)) {
        lf.push_back({a, b});
        left++;
        return;
      }
      rec(a, (a + b) / 2);
      rec((a + b) / 2, b);
    };
    int m0 = SCV[s].t ? 2 : (int)ceil(H);
    for (int i = 0; i < m0; i++) rec(top * i / m0, top * (i + 1) / m0);
    nb += n;
    nl += left;
    vector<array<D, 2>> mg;
    for (auto &z : lf) {
      if (mg.size() && mg.back()[1] == z[0] && z[1] - mg.back()[0] < 1e-3)
        mg.back()[1] = z[1];
      else
        mg.push_back(z);
    }
    for (auto &z : mg) {
      Item t;
      t.kind = 0;
      t.cu = s;
      t.u0 = z[0];
      t.u1 = z[1];
      P p = ptC(s, z[0], z[1]);
      t.x = p.x;
      t.y = p.y;
      for (int i = 0; i < 5; i++) t.k[i] = SCV[s].t && 2 * A[i] == SCV[s].c2 ? (int)SCV[s].r : -1;
      IT.push_back(t);
    }
    if (V || left)
      printf("  curve %zu %s c %g r %lld: boxes %ld left %ld (%zu cells)%s\n", s, SCV[s].t ? "circle" : "line", SCV[s].c2 / 2., SCV[s].r, n, left,
             mg.size(), mg.size() ? (" first x " + to_string(IT.back().x.c) + " y " + to_string(IT.back().y.c)).c_str() : "");
  }
  if (c > 8) {
    string ef = v[8];
    ef = ef.substr(0, ef.size() - 6);
    ef[ef.rfind("N.")] = 'E';
    map<string, string> st;
    ifstream f(ef);
    string l;
    while (getline(f, l)) {
      stringstream q(l);
      string a, b;
      q >> a >> b;
      st[a.substr(a.find(';') + 1)] = b;
    }
    int ce = 0, co = 0, dr = 0, cs_ = 0;
    map<string, int> ok;
    for (size_t s = 0; s < SCV.size(); s++)
      if (SCV[s].t)
        for (int e = 0; e < 2; e++) {
          char id[99];
          snprintf(id, 99, "circle%g,%lld;%s", SCV[s].c2 / 2., SCV[s].r, e ? "left" : "right");
          string z = st.count(id) ? st[id] : "none";
          if (isStrong(SCV[s].c2 / 2. + (e ? -1. : 1.) * SCV[s].r)) {
            ok[to_string(s) + (e ? "l" : "r")] = false;
            cs_++;
            continue;
          } /* counted by Lemma 1, cells dropped below */
          if (wall[s]) z = "wall";
          ok[to_string(s) + (e ? "l" : "r")] = z == "closed" || z == "end3";
          if (z == "closed")
            ce++;
          else if (z == "end3") {
            L m2 = SCV[s].c2 + (e ? -2 : 2) * SCV[s].r;
            bool good = false;
            for (int i = 0; i < 5; i++)
              if (2 * A[i] == m2)
                for (int x = 0; x < 5; x++)
                  for (int y = 0; y < x; y++) {
                    if (x == i || y == i || 2 * A[x] == SCV[s].c2 || 2 * A[y] == SCV[s].c2) continue;
                    L p = llabs(A[x] - A[i]), q = llabs(A[y] - A[i]), r = A[x] - A[y];
                    if (p != q && p != r && q != r) good = true;
                  }
            printf("END3 %g:%g:%d\n", m2 / 2., SCV[s].c2 / 2., good ? 2 : 4);
            ECOST += NJ ? 0 : good ? 2 : 4;
            co++;
          } // Lemma 3
          else if (z != "wall")
            ECOST += 500, printf("   END MISSING %s\n", id);
        }
    vector<Item> k;
    for (auto &t : IT) {
      bool d = false;
      if (t.kind == 0 && SCV[t.cu].t && (t.u1 < .25 || t.u0 > 1.75)) d = ok[to_string(t.cu) + (t.u0 > 1 ? "l" : "r")];
      if (d)
        dr++;
      else
        k.push_back(t);
    }
    IT = k;
    {
      vector<Item> k2;
      int ds = 0;
      for (auto &t : IT) {
        if (inStrong(t))
          ds++;
        else
          k2.push_back(t);
      }
      IT = k2;
      printf("ends at points m of Lemma 1: %d, cells in their discs dropped %d\n", cs_, ds);
    }
    printf("curve ends: closed %d, Lemma 3 (2 or 4 points) %d (cost %d); cells there dropped %d\n", ce, co, ECOST - PCOST, dr);
  }
  printf("(C) boxes %ld left %ld, %.1f s\n", nb, nl, (clock() - t0) / CLOCKS_PER_SEC);
  // (X)
  set<pair<Q_, Q_>> XS;
  for (size_t a = 0; a < SCV.size(); a++)
    for (size_t b = 0; b < a; b++) {
      SC_ p = SCV[a], q = SCV[b];
      if (!p.t && !q.t) continue;
      if (!p.t) swap(p, q);
      Q_ X;
      Q_ cp = mkq(p.c2, 2);
      if (!q.t)
        X = mkq(q.c2, 2);
      else {
        if (p.c2 == q.c2) continue; /*r1^2-r2^2 = 2x(c2-c1)+c1^2-c2^2*/
        X = mkq(4 * (ZZ)(p.r * p.r - q.r * q.r) + q.c2 * q.c2 - p.c2 * p.c2, 4 * (q.c2 - p.c2));
      }
      Q_ e = sub(X, cp);
      Q_ h = sub({p.r * p.r, 1}, mul(e, e));
      if (h.n <= 0) continue;
      XS.insert({X, h});
    }
  int nx = 0, hx = 0;
  auto setX = [&](const Item &t) {
    genX(t);
    B[5] = {qI(t.X), sqr(qI(t.H))};
  };
  for (auto &z : XS) {
    Item t;
    t.kind = 1;
    t.cu = -1;
    t.X = z.first;
    t.H = z.second;
    t.x = qI(t.X);
    t.y = sqr(qI(t.H));
    for (int i = 0; i < 5; i++) {
      Q_ e = sub(t.X, {A[i], 1});
      e = add(mul(e, e), t.H);
      t.k[i] = -1;
      for (int a = 0; a < 5; a++)
        for (int b = 0; b < a; b++)
          if (e == (Q_{(A[a] - A[b]) * (A[a] - A[b]), 1})) t.k[i] = abs((int)(A[a] - A[b]));
    }
    nx++;
    XP.push_back({t.x.c, t.y.c});
    setX(t);
    int r = boundBox();
    if (r > CAP) {
      hx++;
      IT.push_back(t);
    }
  }
  printf("(X) crossings %d heavy %d\n", nx, hx);
  if (c > 8) {
    int nd = 0;
    ifstream f(v[8]);
    string l;
    struct Pr {
      int &n;
      ~Pr() { printf("cells of N inside discs 1/16 about half integer points (charts): %d\n", n); }
    } pr{nd};
    bool sy = true;
    for (int i = 0; i < 5; i++)
      sy &= A[i] + A[4 - i] ==
            A[0] + A[4]; /* symmetric A: N has the units of one half only, every cell stands for its mirror image too */
    while (getline(f, l)) {
      stringstream q(l);
      string id;
      D a[4];
      q >> id;
      for (D &x : a) q >> x;
      D a0[2] = {a[0], a[1]};
      for (int mr = 0; mr < (sy ? 2 : 1); mr++) {
        if (mr) {
          a[0] = A[0] + A[4] - a0[1];
          a[1] = A[0] + A[4] - a0[0];
          if (a[0] >= a0[0] - 1e-12 && a[0] <= a0[0] + 1e-12) continue;
        }
        {
          D mx = .5 * round(a[0] + a[1]);
          bool in = true;
          for (int e = 0; e < 2; e++) in &= hypot(a[e] - mx, a[3]) < .12499;
          if (in) {
            nd++;
            continue;
          }
        }
        {
          Item t;
          t.x = par(a[0], a[1], 0);
          t.y = par(a[2], a[3], 1);
          if (inStrong(t)) {
            nd++;
            continue;
          }
        }
        Item t;
        t.kind = 2;
        t.cu = -1;
        t.x = par(a[0], a[1], 0);
        t.y = par(a[2], a[3], 1);
        t.u0 = a[0];
        t.u1 = a[1];
        t.v0 = a[2];
        t.v1 = a[3];
        for (int &k : t.k) k = -1;
        IT.push_back(t);
      }
    }
  }
  if (c > 8) { // boxes left open by the charts about points of A (L.<set>.cells: id s0 s1 th0 th1) are nonspecial cells of the count
    string ef = v[8];
    ef = ef.substr(0, ef.size() - 6);
    ef[ef.rfind("N.")] = 'L';
    ifstream f(ef + ".cells");
    string l;
    int n = 0;
    while (getline(f, l)) {
      stringstream q(l);
      string id;
      D s0, s1, p0, p1;
      q >> id >> s0 >> s1 >> p0 >> p1;
      int ch = atoi(id.substr(id.find(';') + 1).c_str());
      if (!q || ch > 4) continue;
      D cl = min(cos(p0), cos(p1)), chh = max(cos(p0), cos(p1)), sl = max(0., min(sin(p0), sin(p1))),
        sh = p0 < M_PI / 2 && p1 > M_PI / 2 ? 1 : max(sin(p0), sin(p1)), e = 1e-12;
      Item t;
      t.kind = 2;
      t.cu = -1;
      t.u0 = A[ch] + min(s0 * cl, s1 * cl) - e;
      t.u1 = A[ch] + max(s0 * chh, s1 * chh) + e;
      t.v0 = max(0., s0 * sl - e);
      t.v1 = s1 * sh + e;
      t.x = par(t.u0, t.u1, 0);
      t.y = par(t.v0, t.v1, 1);
      for (int &k : t.k) k = -1;
      IT.push_back(t);
      n++;
    }
    printf("boxes left open by the charts: %d\n", n);
  }
  { // cells that are not a class (two points of S in them are not excluded by T in A) are cut into parts that are
    setA();
    GEN = true;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
    NB = 5;
    baseTR();
    vector<Item> out;
    int cut = 0, parts = 0;
    auto self = [&](const Item &t) {
      for (int s = 1; s >= -1; s -= 2) {
        It q;
        mkIt(t, s, q);
        if (!fill(q)) continue;
        exactEq(t, q);
        if (t.kind != 1) deco(q);
        unsigned long long g = 0;
        for (size_t k = 0; k < TR.size(); k++)
          if (tgood(q, TR[k])) g |= 1ull << k;
        int cu = t.kind == 0 ? t.cu * 2 + (s > 0) : -1;
        if (!incS(q, q, g, g, cu, cu)) return false;
      }
      return true;
    };
    function<void(const Item &, int)> sp = [&](const Item &t, int d) {
      if (t.kind == 1 || (t.kind == 0 && wall[t.cu]) || d >= (t.kind == 0 ? 10 : 5) || self(t)) {
        out.push_back(t);
        parts += d > 0;
        return;
      }
      if (!d) cut++;
      if (t.kind == 0) {
        D m = (t.u0 + t.u1) / 2;
        for (int e = 0; e < 2; e++) {
          Item r = t;
          (e ? r.u0 : r.u1) = m;
          P p = ptC(t.cu, r.u0, r.u1);
          r.x = p.x;
          r.y = p.y;
          sp(r, d + 1);
        }
      } else
        for (int e = 0; e < 4; e++) {
          Item r = t;
          D x0 = t.u0, x1 = t.u1, y0 = t.v0, y1 = t.v1, xm = (x0 + x1) / 2, ym = (y0 + y1) / 2;
          r.u0 = e & 1 ? xm : x0;
          r.u1 = e & 1 ? x1 : xm;
          r.v0 = e & 2 ? ym : y0;
          r.v1 = e & 2 ? y1 : ym;
          r.x = par(r.u0, r.u1, 0);
          r.y = par(r.v0, r.v1, 1);
          sp(r, d + 1);
        }
    };
    for (auto &t : IT) sp(t, 0);
    IT.clear();
    // Lemma 16: nonspecial cells that are still no class lie close to a crossing P of special curves: at most 1+n points on each side of l
    map<int, int> PG;
    for (auto &t : out) {
      if (t.kind == 2 && !self(t)) {
        int b = -1;
        D bd = .02;
        for (size_t k = 0; k < XP.size(); k++) {
          D q = max(hypot(t.x.l - XP[k][0], t.y.l - XP[k][1]),
                    max(hypot(t.x.h - XP[k][0], t.y.h - XP[k][1]),
                        max(hypot(t.x.l - XP[k][0], t.y.h - XP[k][1]), hypot(t.x.h - XP[k][0], t.y.l - XP[k][1]))));
          if (q < bd) bd = q, b = k;
        }
        if (b >= 0 && capP(b, bd) < 100) {
          PG[b] = max(PG[b], capP(b, bd));
          PGI.push_back({b, t});
          PGC[b] = PG[b];
          continue;
        }
      }
      IT.push_back(t);
    }
    {
      vector<array<int, 3>> N;
      for (auto &z : PG) {
        printf("   near the crossing (%.5f,%.5f): at most %d nonspecial points on each side\n", XP[z.first][0], XP[z.first][1], z.second);
        for (int sg : {1, -1}) N.push_back({z.first, sg, z.second});
      }
      int n = N.size(), best = 0;
      vector<vector<char>> X(n, vector<char>(n, 0));
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) X[i][j] = N[i][0] != N[j][0] && exclP(N[i][0], N[j][0], N[i][1] * N[j][1], .02);
      function<void(int, vector<int>, int)> go = [&](int i, vector<int> K, int w) {
        best = max(best, w);
        for (int j = i; j < n; j++) {
          bool ok = true;
          for (int k : K)
            if (X[k][j]) ok = false;
          if (ok) {
            auto K2 = K;
            K2.push_back(j);
            go(j + 1, K2, w + N[j][2]);
          }
        }
      };
      go(0, {}, 0);
      if (n) printf("   together at most %d\n", best);
      ECOST += best;
      PCOST += best;
    }
    printf("cells cut because they are no class: %d into %d parts\n", cut, parts);
  }
  if (const char *sf = getenv("SAVE")) { /* state for elim.cpp: items (P: covered by Lemma 16 at crossing b), paid lines, crossings; END at the end */
    FILE *f = fopen(sf, "w");
    fprintf(f, "A %lld %lld %lld %lld %lld\n", A[0], A[1], A[2], A[3], A[4]);
    for (size_t s = 0; s < SCV.size(); s++)
      if (wall[s]) fprintf(f, "W %zu\n", s);
    auto w1 = [&](const char *h, const Item &t) {
      fprintf(f, "%s %d %d %.17g %.17g %.17g %.17g %lld %lld %lld %lld %.17g %.17g %.17g %.17g\n", h, t.kind, t.cu, t.kind == 1 ? 0 : t.u0,
              t.kind == 1 ? 0 : t.u1, t.kind == 2 ? t.v0 : 0, t.kind == 2 ? t.v1 : 0, t.kind == 1 ? t.X.n : 0, t.kind == 1 ? t.X.d : 1,
              t.kind == 1 ? t.H.n : 0, t.kind == 1 ? t.H.d : 1, t.x.l, t.x.h, t.y.l, t.y.h);
    };
    for (auto &t : IT) w1("I", t);
    for (size_t s = 0; s < SCV.size(); s++)
      if (wall[s] && SCV[s].t) {
        D lo[2];
        for (int e = 0; e < 2; e++) {
          D m = SCV[s].c2 / 2. + (e ? -1. : 1.) * SCV[s].r;
          char id[99];
          snprintf(id, 99, "circle%g,%lld;%s", SCV[s].c2 / 2., SCV[s].r, e ? "left" : "right");
          string z = LST.count(id) ? LST[id] : "none";
          lo[e] = isStrong(m)                    ? .1248 / (2 * SCV[s].r)
                  : z == "closed" || z == "end3" ? .25
                  : z == "open"                  ? .0624 / (2 * SCV[s].r) /* Lemma 3 up to distance 1/16 */
                                                 : -1;
          if (lo[e] < 0) {
            fprintf(f, "OPEN END %s\n", id);
            lo[e] = 0;
          }
        }
        /* pieces of a circle that is paid as a whole: u in [lo0,2-lo1]; the rest is covered by step E (Lemma 3, counted near l) or Lemma 1 */
        D hi = 2 - lo[1];
        for (D a = lo[0]; a < hi;) {
          D st = min(1 / 64., max(.002, min(a, 2 - a) / 6)), b = a + st > hi - 1e-9 ? hi : a + st;
          Item t;
          t.kind = 0;
          t.cu = s;
          t.u0 = a;
          t.u1 = b;
          P p = ptC(s, a, b);
          t.x = p.x;
          t.y = p.y;
          w1("V", t);
          a = b;
        }
      }
    for (auto &z : PGI) {
      fprintf(f, "P %d %d ", z.first, PGC[z.first]);
      w1("", z.second);
    }
    fprintf(f, "END\n");
    fclose(f);
    return 0;
  }
  for (int rd = 1; rd < 9; rd++) {
    LCOST = 0;
    LCU.clear();
    for (size_t s = 0; s < SCV.size(); s++)
      if (wall[s]) {
        int in = 0;
        if (SCV[s].t)
          for (int i = 0; i < 5; i++) in += llabs(2 * A[i] - SCV[s].c2) == 2 * SCV[s].r;
        else
          for (int i = 0; i < 5; i++) in += 2 * A[i] == SCV[s].c2;
        LCOST += (SCV[s].t ? 20 : 6) - in;
        LCU.push_back(s);
      }
    int al = 0, ce = 0, x2 = 0;
    for (auto &t : IT)
      if (!t.dead) {
        if (t.kind == 1) { // crossing on a wall is paid
          bool on = false;
          for (int s : LCU) {
            if (SCV[s].t == 0)
              on |= mkq(SCV[s].c2, 2) == t.X;
            else
              for (int i = 0; i < 5; i++) on |= 2 * A[i] == SCV[s].c2 && t.k[i] == SCV[s].r;
          }
          if (on) {
            t.last = -1;
            continue;
          }
          t.last = 0;
          al++;
        } else if (t.kind == 0 && wall[t.cu])
          continue;
        else if (t.kind == 0)
          ce++;
        else
          x2++;
      }
    // cover by classes with T in A
    setA();
    GEN = true;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
    NB = 5;
    vector<Item> sv = IT;
    IT.erase(remove_if(IT.begin(), IT.end(), [](const Item &t) { return t.dead || t.last == -1; }), IT.end());
    int b0 = 0;
    {
      baseTR();
      vector<It> u;
      CUR.clear();
      int bad = 0;
      for (auto &t : IT)
        if (!(t.kind == 0 && wall[t.cu]))
          for (int s = 1; s >= -1; s -= 2) {
            It q;
            mkIt(t, s, q);
            if (!fill(q)) continue;
            exactEq(t, q);
            if (t.kind != 1) deco(q);
            unsigned long long g = 0;
            for (size_t k = 0; k < TR.size(); k++)
              if (tgood(q, TR[k])) g |= 1ull << k;
            int cu = t.kind == 0 ? t.cu * 2 + (s > 0) : -1;
            u.push_back(q);
            CUR.push_back(cu);
            if (t.kind != 1 && !incS(q, q, g, g, cu, cu)) {
              bad++;
              for (int z = 0; z < (t.kind == 0 ? (SCV[t.cu].t ? 19 : 5) : 129); z++) u.push_back(q), CUR.push_back(cu);
              if (V) printf("   cell not a class: kind %d cu %d (%.5f,%.5f)+-%.2g\n", t.kind, t.cu, t.x.c, t.y.c, t.x.h - t.x.l);
            }
          }
      b0 = greedy(u, 0);
      printf("round %d: walls %zu cost %d, live crossings %d, curve cells %d, nonspecial cells %d, classes %d (cells not a class: %d) => |S| <= %d + "
             "joint bound of ends and tongues\n",
             rd, LCU.size(), LCOST, al, ce, x2, b0, bad, 5 + LCOST + b0 + ECOST);
      if (rd == 1) printf("VERDICT %s\n", 5 + LCOST + b0 + ECOST + JN <= 129 ? "|S|<=129 (if the joint bound fits, N, L, E closed)" : "open");
    }
    IT = sv;
    if (getenv("R1")) return 0;
    fflush(stdout);
    // next round
    int kill = 0, kw = 0;
    vector<int> dead;
    auto IT0 = IT;
    vector<char> w2 = wall;
    auto IU = IT;
    for (auto &t : IT)
      if (t.last == -1) t.dead = true; // paid with the wall
    auto IL = IT;
    for (size_t i = 0; i < IT0.size(); i++) {
      Item &t = IT0[i];
      if (t.dead || (t.kind == 0 && wall[t.cu])) continue;
      if (t.kind == 1)
        setX(t);
      else if (t.kind == 0) {
        genC(t.cu);
        B[5] = ptC(t.cu, t.u0, t.u1);
      } else {
        genC(-1);
        B[5] = {t.x, t.y};
      }
      if (liveBound(CAP) <= CAP) dead.push_back(i), kill++;
    }
    for (size_t s = 0; s < SCV.size(); s++)
      if (wall[s]) {
        genC(s);
        bool ok = true;
        long n = 0;
        vector<array<D, 2>> lf;
        D top = SCV[s].t ? 2 : H * w;
        function<void(D, D)> rec = [&](D a, D b) {
          if (lf.size() > 60) return;
          B[5] = ptC(s, a, b);
          if (SCV[s].t)
            for (int i = 0; i < 5; i++) {
              D x = max(fabs(B[5].x.l - A[i]), fabs(B[5].x.h - A[i]));
              if (x * x + B[5].y.h * B[5].y.h < RA * RA) return;
            }
          else
            for (int i = 0; i < 5; i++)
              if (SCV[s].c2 == 2 * A[i] && b < RA) return;
          n++;
          D ld = 1e9;
          for (int i = 0; i < 5; i++) ld = min(ld, hypot(B[5].x.c - A[i], B[5].y.c));
          ld = min(ld, w);
          D sz = SCV[s].t ? (b - a) * SCV[s].r : b - a;
          if (sz < .05 * max(ld, .3 * B[5].y.h) && liveBound(CAP) <= CAP) return;
          if (sz < MS * max(ld, RA)) {
            lf.push_back({a, b});
            return;
          }
          rec(a, (a + b) / 2);
          rec((a + b) / 2, b);
        };
        int m0 = SCV[s].t ? 2 : (int)ceil(H);
        for (int i = 0; i < m0; i++) rec(top * i / m0, top * (i + 1) / m0);
        if (lf.size() > 60) continue;
        kw++;
        w2[s] = 0;
        vector<array<D, 2>> mg;
        for (auto &z : lf) {
          if (mg.size() && mg.back()[1] == z[0] && z[1] - mg.back()[0] < 1e-3)
            mg.back()[1] = z[1];
          else
            mg.push_back(z);
        }
        printf("   wall %zu opened: %zu cells left of %ld boxes\n", s, mg.size(), n);
        for (auto &z : mg) {
          Item t;
          t.kind = 0;
          t.cu = s;
          t.u0 = z[0];
          t.u1 = z[1];
          P p = ptC(s, z[0], z[1]);
          t.x = p.x;
          t.y = p.y;
          for (int i = 0; i < 5; i++) t.k[i] = SCV[s].t && 2 * A[i] == SCV[s].c2 ? (int)SCV[s].r : -1;
          IT0.push_back(t);
        }
      }
    for (int i : dead) IT0[i].dead = true;
    for (auto &t : IT0) t.last = 0;
    IT = IT0;
    wall = w2;
    printf("   dropped: %d places, %d walls, %.1f s\n", kill, kw, (clock() - t0) / CLOCKS_PER_SEC);
    fflush(stdout);
    if (!kill && !kw) break;
  }
  if (V)
    for (auto &t : IT)
      if (!t.dead) printf("  live kind %d (%.6f,%.6f)\n", t.kind, t.x.c, t.y.c);
}

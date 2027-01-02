#define main spec_main
#include "special.cpp"
#undef main
struct EI {
  Item t;
  int pb;
  int cap;
  int J;
  bool w = false;   /*piece of a paid circle*/
  bool cls = false; /*at most one point of S in it, by good triples of A alone*/
};
static vector<EI> E;
static vector<vector<char>> XPX;
static map<int, int> PIX;
static bool mkY(const Item &t) {
  if (t.kind == 1) {
    genX(t);
    B[5] = {qI(t.X), sqr(qI(t.H))};
  } else if (t.kind == 0) {
    genC(t.cu);
    B[5] = ptC(t.cu, t.u0, t.u1);
  } else {
    genC(-1);
    B[5] = {t.x, t.y};
  }
  baseTR();
  return !F.empty();
}
static bool aliveItem(const Item &t, int s, It &q) {
  mkIt(t, s, q);
#ifndef SAB_SYMBOL
  if (t.kind != 1) {
    auto f = [](I &a) {
      double l = a.l, h = a.h;
      a = I(l, h);
      a.l = l;
      a.h = h;
    };
    f(q.y.x);
    f(q.y.y);
  } /* parameters of the live cell are independent of those of y */
#endif
  if (!fill(q)) return false;
  exactEq(t, q);
  return alive(q);
}
static int
pclique(const vector<array<int, 3>>
            &N0) { // largest weight of a set of groups without exclusions: exact (branch and bound), or the colour bound if that takes too long
  vector<array<int, 3>> N = N0;
  stable_sort(N.begin(), N.end(), [](const array<int, 3> &a, const array<int, 3> &b) { return a[2] > b[2]; });
  int n = N.size();
  vector<vector<char>> X(n, vector<char>(n, 0));
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) X[i][j] = N[i][0] != N[j][0] && XPX[PIX[N[i][0]] * 2 + (N[i][1] < 0)][PIX[N[j][0]] * 2 + (N[j][1] < 0)];
  auto col = [&](const vector<int> &C) {
    vector<vector<int>> K;
    int w = 0;
    for (int i : C) {
      bool put = false;
      for (auto &k : K) {
        bool ok = true;
        for (int j : k)
          if (!X[i][j]) {
            ok = false;
            break;
          }
        if (ok) {
          k.push_back(i);
          put = true;
          break;
        }
      }
      if (!put) {
        K.push_back({i});
        w += N[i][2];
      }
    }
    return w;
  }; /* C in order of decreasing weight: the first of a class is its maximum */
  vector<int> C(n);
  iota(C.begin(), C.end(), 0);
  int ub = col(C), best = 0;
  long cnt = 0;
  function<void(vector<int>, int)> go = [&](vector<int> C, int w) {
    best = max(best, w);
    if (++cnt > 3000) return;
    while (!C.empty()) {
      if (w + col(C) <= best) return;
      int i = C[0];
      vector<int> D;
      for (size_t j = 1; j < C.size(); j++)
        if (!X[i][C[j]]) D.push_back(C[j]);
      go(D, w + N[i][2]);
      if (cnt > 3000) return;
      C.erase(C.begin());
    }
  };
  go(C, 0);
  return cnt > 3000 ? ub : best;
}
// Lemma 16 (ii): cap for the points of S on ONE special circle (centre a, and on no other special curve), on one side of l, within dl of the crossing P on that circle
static int capC(int cu, int b, D dl) {
  int a = -1;
  for (int i = 0; i < 5; i++)
    if (2 * A[i] == SCV[cu].c2) a = i;
  D r[5];
  for (int i = 0; i < 5; i++) {
    r[i] = hypot(XP[b][0] - A[i], XP[b][1]);
    if (r[i] < 5 * dl + .1) return 999;
  }
  if (fabs(r[a] - SCV[cu].r) > 1e-9) return 999;
  bool eq[5][5];
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) {
      D g = fabs(r[i] - r[j]);
      eq[i][j] = g < 1e-9;
      if (!eq[i][j] && g <= 5 * dl) return 999;
    }
  // good triples T (of A) without a must contain p,q with (p,q) in e, p!=q, both !=a; e a partial matching
  set<vector<int>> S;
  vector<array<int, 3>> G;
  for (int i = 0; i < 5; i++)
    for (int j = i + 1; j < 5; j++)
      for (int k = j + 1; k < 5; k++) {
        L x = llabs(A[i] - A[j]), y = llabs(A[i] - A[k]), z = llabs(A[j] - A[k]);
        if (x != y && y != z && x != z && i != a && j != a && k != a) G.push_back({i, j, k});
      }
  if (G.empty()) return 999;
  function<void(vector<int>)> go = [&](vector<int> e) {
    int bad = -1;
    for (size_t k = 0; k < G.size() && bad < 0; k++) {
      bool h = false;
      for (int x : e) {
        bool u = false, d = false;
        for (int z : G[k]) u |= z == x / 5, d |= z == x % 5;
        h |= u && d;
      }
      if (!h) bad = k;
    }
    if (bad < 0) {
      sort(e.begin(), e.end());
      S.insert(e);
      return;
    }
    for (int p : G[bad])
      for (int q : G[bad])
        if (p != q && eq[p][q]) {
          bool ok = true;
          for (int x : e)
            if (x / 5 == p || x % 5 == q) ok = false;
          if (!ok) continue;
          auto f = e;
          f.push_back(p * 5 + q);
          go(f);
        }
  };
  go({});
  set<vector<int>> M;
  for (auto &x : S) {
    bool mn = true;
    for (auto &y : S)
      if (y != x && includes(x.begin(), x.end(), y.begin(), y.end())) mn = false;
    if (mn) M.insert(x);
  }
  if (M.size() == 2) {
    auto x = *M.begin(), y = *M.rbegin();
    if (x.size() == 1 && y.size() == 1 && x[0] / 5 == y[0] % 5 && x[0] % 5 == y[0] / 5) return 2;
  }
  return 1 + (int)M.size();
}
static bool nearP(const Item &t, int &b, D dl) {
  for (size_t k = 0; k < XP.size(); k++) {
    D m = 0;
    for (D x : {t.x.l, t.x.h})
      for (D y : {t.y.l, t.y.h}) m = max(m, hypot(x - XP[k][0], y - XP[k][1]));
    if (m <= dl) {
      b = k;
      return true;
    }
  }
  return false;
}
static const D DLG = .006; /* radius of the discs of Lemma 16 */
static vector<D> RDP; /* radius used for the nonspecial points at a crossing: .006, or .02 where special.cpp put cells further out under Lemma 16 */
static bool nearP2(const Item &t, int &b) {
  for (size_t k = 0; k < RDP.size(); k++) {
    D m = 0;
    for (D x : {t.x.l, t.x.h})
      for (D y : {t.y.l, t.y.h}) m = max(m, hypot(x - XP[k][0], y - XP[k][1]));
    if (m <= RDP[k]) {
      b = k;
      return true;
    }
  }
  return false;
}
static D cf2(int cu, int b) { return fabs(hypot(XP[b][0] - SCV[cu].c2 / 2., XP[b][1]) - SCV[cu].r); }
// exclusion of two groups (key = crossing + 1000*(curve+1)); a good T must also be good with the type (not on a circle about t of T with radius in d(T))
static bool tyOK(const Tr &t, int key) {
  int cu = key / 1000 - 1;
  if (cu < 0) return true;
  if (!SCV[cu].t) {
    for (int u : t.v)
      for (int w : t.v)
        if (u < w && A[u] + A[w] == SCV[cu].c2) return false;
    return true;
  }
  for (int u : t.v)
    if (2 * A[u] == SCV[cu].c2)
      for (int x : t.v)
        for (int y : t.v)
          if (x < y && llabs(A[x] - A[y]) == SCV[cu].r) return false;
  return true;
}
static bool exclG(int k1, int k2, int sg, D dl) {
  vector<Tr> S = TR, N;
  for (auto &t : TR)
    if (tyOK(t, k1) && tyOK(t, k2)) N.push_back(t);
  TR = N;
  bool r = exclP(k1 % 1000, k2 % 1000, sg, dl);
  TR = S;
  return r;
}
static int dbgP, dbgK, dbgA[3];
static int NMAX = 400;     // more alive places than this: not tried in this round
static vector<char> WL;    // per curve: paid (1)
static map<int, int> CAPK; /* Lemma 18: cap for the points of S\A in the pieces of a paid circle */
static int wcost(int s) {
  int in = 0;
  if (CAPK.count(s)) return CAPK[s];
  if (SCV[s].t)
    for (int i = 0; i < 5; i++) in += llabs(2 * A[i] - SCV[s].c2) == 2 * SCV[s].r;
  else
    for (int i = 0; i < 5; i++) in += 2 * A[i] == SCV[s].c2;
  return (SCV[s].t ? 20 : 6) - in;
}
static Crv wcrv(int s) {
  const SC_ &c = SCV[s];
  if (!c.t) {
    for (int i = 0; i < 5; i++)
      for (int j = i + 1; j < 5; j++)
        if (A[i] + A[j] == c.c2) return {0, i, j, 0};
  } else
    for (int i = 0; i < 5; i++)
      if (2 * A[i] == c.c2)
        for (int j = 0; j < 5; j++)
          for (int k = j + 1; k < 5; k++)
            if (llabs(A[j] - A[k]) == c.r) return {1, i, j, k};
  abort();
}
static bool inPiece(const It &q, const vector<const Item *> &pc) {
  for (auto p : pc) {
    double yl = q.y.y.l, yh = q.y.y.h;
    if (yl < 0 && yh <= 0) {
      swap(yl, yh);
      yl = -yl;
      yh = -yh;
    } else if (yl < 0) {
      yh = max(yh, -yl);
      yl = 0;
    }
    if (q.y.x.l <= p->x.h && p->x.l <= q.y.x.h && yl <= p->y.h && p->y.l <= yh) return true;
  }
  return false;
}
// points of S on a paid curve, if A+y lies in S: places (curve of A) x (curves of a good four of A+y that does not contain it), alive; they lie in live pieces. returns number added to v (classes counted later) or cost
// Lemma 3 : all live pieces of the circle within .2 of its ends m=centre+-r: at most 4 points (2 if m in A and {m,t1,t2} is good for some t1,t2 in A, not the centre) at each end
static int endCost(int s, const vector<const Item *> &pc) {
  const SC_ &c = SCV[s];
  if (!c.t || pc.empty()) return 999;
  bool us[2] = {false, false};
  for (auto p : pc) {
    bool f = false;
    for (int e = 0; e < 2; e++) {
      D m = c.c2 / 2. + (e ? -1. : 1.) * c.r, x = max(fabs(p->x.l - m), fabs(p->x.h - m)), y = max(fabs(p->y.l), fabs(p->y.h));
      if (hypot(x, y) <= .2) us[e] = f = true;
    }
    if (!f) return 999;
  }
  int k = 0;
  for (int e = 0; e < 2; e++)
    if (us[e]) {
      L m = c.c2 / 2 + (e ? -c.r : c.r);
      bool g = false;
      for (int i = 0; i < 5; i++)
        if (A[i] == m)
          for (int x = 0; x < 5; x++)
            for (int y = 0; y < x; y++) {
              if (x == i || y == i || 2 * A[x] == c.c2 || 2 * A[y] == c.c2) continue;
              L p = llabs(A[x] - m), q = llabs(A[y] - m), r = A[x] - A[y];
              if (p != q && p != r && q != r) g = true;
            }
      k += g ? 2 : 4;
    }
  return k;
}
static map<int, vector<vector<It>>> WPL;
static const int WPK = 8;
static bool WSAVE = false; /* places of the points of S on a paid circle, if all of them are resolved */
static int WM = 0;         /* 0: places of paid circles are counted with all other places; 1: caps of Lemma 18 where they are smaller */
static int wallCount(int s, const vector<const Item *> &pc, vector<It> &v, vector<int> &cu) {
  Crv w = wcrv(s);
  int c = min(wcost(s), endCost(s, pc)); /* paying c is always allowed */
  vector<It> best;
  int bw = -1, tries = 0;
  if (NB == 5) return c;
  for (size_t f = 0; f < F.size() && (tries < 6 || (WSAVE && SCV[s].t && (int)WPL[s].size() < WPK && tries < 60)); f++) {
    Crv ds[30];
    crvof(F[f], ds);
    bool sm = false;
    for (int b = 0; b < 30 && !sm; b++) sm = possSame(w, ds[b]);
    if (sm) continue;
    tries++;
    vector<It> o;
    int u = 0;
    for (int b = 0; b < 30; b++) {
      P p[2];
      int n = isect(w, ds[b], p);
      if (n == -2) {
        u++;
        continue;
      }
      if (n < 0) {
        u += 2;
        continue;
      }
      for (int e = 0; e < n; e++) {
        It q;
        q.y = p[e];
        if (!quick(q)) continue;
        setk(q, w, ds[b]);
        if (!fill(q)) continue;
        Item t;
        t.kind = 0;
        t.cu = s;
        if (SCV[s].t) exactEq(t, q); /* circles: the crossings of special curves on it are separate live places; lines: they are counted here, so equalities of a second special curve must stay possible */
        if (!alive(q)) continue;
        if (SCV[s].t && !inPiece(q, pc)) continue;
        o.push_back(q);
      }
    }
    if (WSAVE && u == 0 && SCV[s].t) WPL[s].push_back(o);
    if (bw < 0 || o.size() + u < best.size() + bw) {
      best.swap(o);
      bw = u;
    }
  }
  if (bw < 0) return c;
  if (!SCV[s].t && (int)best.size() + bw >= c) return c;
  if (SCV[s].t && (bw >= c || (int)best.size() + bw > (c > 8 || (!WM && CAPK.count(s)) ? 60 : c))) return c;
  for (auto &q : best) {
    int k = s * 2 + (q.y.y.l > 0);
    if (q.y.y.l <= 0 && q.y.y.h >= 0) k = -1;
    v.push_back(q);
    cu.push_back(k);
  }
  return bw;
}
static int total1(const vector<char> &dead, int base, int J, int goal);
static int total(const vector<char> &dead, int base, int J, int goal) {
  WM = 0;
  int r = total1(dead, base, J, goal);
  if (r <= goal || CAPK.empty()) return r;
  WM = 1;
  int q = total1(dead, base, J, goal);
  WM = 0;
  return min(r, q);
}
static int total1(const vector<char> &dead, int base, int J, int goal) { // base points in B; bound of |S|
  vector<It> v;
  CUR.clear();
  dbgA[0] = dbgA[1] = dbgA[2] = 0;
  set<array<int, 3>> P;
  int wc = 0;
  {
    map<int, vector<const Item *>> pc;
    for (size_t i = 0; i < E.size(); i++)
      if (!dead[i] && E[i].w) pc[E[i].t.cu].push_back(&E[i].t);
    for (int s : LCU) {
      if (SCV[s].t && !pc.count(s)) continue;
      wc += wallCount(s, pc[s], v, CUR);
    }
  }
  LCOST = wc;
  if (base + wc + J > goal) return 999;
  for (size_t i = 0; i < E.size(); i++)
    if (!dead[i] && !E[i].w)
      for (int s = 1; s >= -1; s -= 2) {
        if (E[i].pb >= 0 && P.count({E[i].pb, s, E[i].cap})) continue;
        It q;
        if (!aliveItem(E[i].t, s, q)) continue;
        if (E[i].pb >= 0) {
          P.insert({E[i].pb, s, E[i].cap});
          continue;
        }
        const Item &t = E[i].t;
        int cu = t.kind == 0 ? t.cu * 2 + (s > 0) : -1;
        v.push_back(q);
        CUR.push_back(cu);
        dbgA[t.kind]++;
        if (t.kind != 1 && !E[i].cls) {
          unsigned long long g = 0;
          for (size_t k = 0; k < TR.size(); k++)
            if (tgood(q, TR[k])) g |= 1ull << k;
          if (!incS(q, q, g, g, cu, cu))
            for (int z = 0; z < (t.kind == 0 ? (SCV[t.cu].t ? 19 : 5) : 129); z++) v.push_back(q), CUR.push_back(cu);
        }
      }
  int p = pclique({P.begin(), P.end()});
  dbgP = p;
  int tot = base + wc + J + p;
  dbgK = -(int)v.size();
  if (tot > goal || (int)v.size() > NMAX) return 999;
  dbgK = greedy(v, goal - tot);
  return tot + dbgK;
}
static bool dropY(const Item &t, const vector<char> &dead, int J, int goal, int d, int &w, bool d0 = false) {
  if (!mkY(t)) return false;
  int r = total(dead, 6, J, goal);
  if (!d) w = r;
  if (r <= goal) return true;
  if (t.kind == 1 || d >= (d0 ? 6 : 0)) return false;
  if (t.kind == 0) {
    D m = (t.u0 + t.u1) / 2;
    for (int e = 0; e < 2; e++) {
      Item r = t;
      (e ? r.u0 : r.u1) = m;
      P p = ptC(t.cu, r.u0, r.u1);
      r.x = p.x;
      r.y = p.y;
      if (!dropY(r, dead, J, goal, d + 1, w, d0)) return false;
    }
    return true;
  }
  for (int e = 0; e < 4; e++) {
    Item r = t;
    D x0 = t.u0, x1 = t.u1, y0 = t.v0, y1 = t.v1, xm = (x0 + x1) / 2, ym = (y0 + y1) / 2;
    r.u0 = e & 1 ? xm : x0;
    r.u1 = e & 1 ? x1 : xm;
    r.v0 = e & 2 ? ym : y0;
    r.v1 = e & 2 ? y1 : ym;
    r.x = par(r.u0, r.u1, 0);
    r.y = par(r.v0, r.v1, 1);
    if (!dropY(r, dead, J, goal, d + 1, w, d0)) return false;
  }
  return true;
}
static void curves() {
  set<array<L, 3>> s;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++)
      if (s.insert({0, A[i] + A[j], 0}).second) SCV.push_back({0, A[i] + A[j], 0});
  for (int k = 0; k < 5; k++)
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < i; j++)
        if (s.insert({1, 2 * A[k], A[i] - A[j]}).second) SCV.push_back({1, 2 * A[k], A[i] - A[j]});
  // crossings in the order of special.cpp (XP)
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
        if (p.c2 == q.c2) continue;
        X = mkq(4 * (ZZ)(p.r * p.r - q.r * q.r) + q.c2 * q.c2 - p.c2 * p.c2, 4 * (q.c2 - p.c2));
      }
      Q_ e = sub(X, cp);
      Q_ h = sub({p.r * p.r, 1}, mul(e, e));
      if (h.n <= 0) continue;
      XS.insert({X, h});
    }
  for (auto &z : XS) XP.push_back({(D)z.first.n / z.first.d, sqrt((D)z.second.n / z.second.d)});
}
static bool load(const char *sf) {
  ifstream f(sf);
  string l;
  bool end = false;
  while (getline(f, l)) {
    stringstream q(l);
    string a;
    q >> a;
    if (a == "A") {
      for (int i = 0; i < 5; i++) q >> A[i];
      curves();
    } else if (a == "W") {
      int s;
      q >> s;
      LCU.push_back(s);
    } else if (a == "OPEN") {
      puts(l.c_str());
      return false;
    } else if (a == "END")
      end = true;
    else {
      EI e;
      e.pb = -1;
      e.cap = 0;
      e.J = 999;
      e.w = a == "V";
      if (a == "P") q >> e.pb >> e.cap;
      Item &t = e.t;
      D x0, x1, y0, y1;
      q >> t.kind >> t.cu >> t.u0 >> t.u1 >> t.v0 >> t.v1 >> t.X.n >> t.X.d >> t.H.n >> t.H.d >> x0 >> x1 >> y0 >> y1;
      if (!q) return false;
      for (int &k : t.k) k = -1;
      if (t.kind == 1) {
        t.x = qI(t.X);
        t.y = sqr(qI(t.H));
        for (int i = 0; i < 5; i++) {
          Q_ e2 = sub(t.X, {A[i], 1});
          e2 = add(mul(e2, e2), t.H);
          for (int a = 0; a < 5; a++)
            for (int b = 0; b < a; b++)
              if (e2 == (Q_{(A[a] - A[b]) * (A[a] - A[b]), 1})) t.k[i] = abs((int)(A[a] - A[b]));
        }
      } else if (t.kind == 0) {
        t.u0 -= 1e-12;
        t.u1 += 1e-12; /* mirror images must overlap */
        P p = ptC(t.cu, t.u0, t.u1);
        t.x = p.x;
        t.y = p.y;
        for (int i = 0; i < 5; i++) t.k[i] = SCV[t.cu].t && 2 * A[i] == SCV[t.cu].c2 ? (int)SCV[t.cu].r : -1;
      } else {
        t.x = par(t.u0, t.u1, 0);
        t.y = par(t.v0, t.v1, 1);
      }
      E.push_back(e);
    }
  }
  return end;
}
static void buildXPX() {
  for (auto &e : E)
    if (e.pb >= 0 && !PIX.count(e.pb)) {
      int k = PIX.size();
      PIX[e.pb] = k;
    }
  {
    int n = PIX.size();
    setA();
    GEN = true;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
    NB = 5;
    baseTR();
    XPX.assign(2 * n, vector<char>(2 * n, 0));
    for (auto &a : PIX)
      for (auto &b : PIX)
        if (a.first != b.first)
          for (int s = 0; s < 2; s++)
            for (int u = 0; u < 2; u++)
              XPX[a.second * 2 + s][b.second * 2 + u] =
                  a.first % 1000 != b.first % 1000 && exclG(a.first, b.first, s == u ? 1 : -1,
                                                            max(a.first % 1000 < (int)RDP.size() ? RDP[a.first % 1000] : DLG,
                                                                b.first % 1000 < (int)RDP.size() ? RDP[b.first % 1000] : DLG));
  }
}
#include "nested.h"
#ifndef CHK
int main(int c, char **v) {
  setvbuf(stdout, 0, _IOLBF, 0);
  if (c < 4 || !load(v[1])) {
    puts("bad input");
    return 2;
  }
  int goal = atoi(v[2]);
  if (!loadNX(v[3])) {
    puts("bad file of exclusions");
    return 2;
  }
  RESUMEF = c > 4 ? v[4] : nullptr;
  {
    long a = 0;
    int mx = 0;
    for (size_t i = 0; i < E.size(); i++) a += E[i].J = nearJ({(int)i}), mx = max(mx, E[i].J);
    printf("J(y): mean %.1f, largest %d; computed %ld, node limit reached %ld\njoint bound without extra point: %d\n", (double)a / E.size(), mx, njN,
           njF, nearJ({}));
  }
  auto t0 = clock();
  // crossings lying on a paid line are paid: they are no live places any more, wallCount counts them with the line (cost 6, or the places of the line)
  vector<char> dead(E.size(), 0);
  int paid = 0;
  for (size_t i = 0; i < E.size(); i++)
    if (E[i].t.kind == 1)
      for (int s : LCU)
        if (!SCV[s].t && mkq(SCV[s].c2, 2) == E[i].t.X) dead[i] = 1;
  for (char x : dead) paid += x;
  {
    setA();
    GEN = true;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
    NB = 5;
    baseTR();
    int g = 0, far = 0;
    map<int, int> CP;
    RDP.assign(XP.size(), DLG);
    for (auto &e : E)
      if (e.pb >= 0) {
        int b;
        if (!nearP(e.t, b, DLG) && nearP(e.t, b, .02) && capP(b, .02) < 100) RDP[b] = .02;
      }
    for (auto &e : E) {
      if (e.t.kind == 1 || e.w) continue;
      int b;
      if (!(e.t.kind == 2 ? nearP2(e.t, b) : nearP(e.t, b, DLG))) {
        if (e.pb >= 0) {
          puts("cell of Lemma 16 outside all discs");
          return 2;
        }
        far++;
        continue;
      }
      int key = b;
      if (e.t.kind == 0) {
        if (!SCV[e.t.cu].t || cf2(e.t.cu, b) > 1e-9) {
          far++;
          continue;
        }
        key += 1000 * (e.t.cu + 1);
      }
      if (!CP.count(key)) CP[key] = e.t.kind == 2 ? capP(b, RDP[b]) : capC(e.t.cu, b, DLG);
      if (CP[key] < 100) {
        e.pb = key;
        e.cap = CP[key];
        g++;
      } else if (e.pb >= 0) {
        puts("Lemma 16 does not apply");
        return 2;
      } else
        far++;
    }
    { // nonspecial cells that are no class and lie near no crossing: Lemma 16 holds about any point P off l; P on a line x=c (c in Z/2), at the height of the first cell
      NB = 5;
      setA();
      GEN = true;
      for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
      baseTR();
      for (size_t i = 0; i < E.size(); i++) {
        auto &e = E[i];
        if (e.t.kind != 2 || e.pb >= 0) continue;
        D x = round(2 * e.t.x.c) / 2;
        if (fabs(e.t.x.c - x) > .004) {
          if (e.t.y.h > .002) continue;
          x = e.t.x.c;
        } /* next to l: P = the cell itself */
        XP.push_back({x, e.t.y.c});
        int key = XP.size() - 1, cp = capP(key, DLG);
        if (cp >= 100 || key >= 1000) {
          XP.pop_back();
          continue;
        }
        CP[key] = cp;
        int k = 0;
        for (auto &f : E)
          if (f.t.kind == 2 && f.pb < 0) {
            D m = 0;
            for (D u : {f.t.x.l, f.t.x.h})
              for (D w : {f.t.y.l, f.t.y.h}) m = max(m, hypot(u - x, w - XP[key][1]));
            if (m <= DLG) f.pb = key, f.cap = cp, g++, far--, k++;
          }
        printf("extra point of Lemma 16 (%.4f,%.4f): %d cells\n", x, XP[key][1], k);
      }
    }
    printf("cells in groups (Lemma 16): %d, other cells %d; caps:", g, far);
    for (auto &x : CP) printf(" %d:%d", x.first, x.second);
    puts("");
  }
  { // ungrouped cells must be classes in the sense of total() (error symbols dropped before the distances are formed): split those that are not (parts keep J and the near/far data)
    setA();
    GEN = true;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
    NB = 5;
    baseTR();
    int n0 = 0, n1 = 0;
    for (int d = 0; d < 4; d++)
      for (size_t i = 0, m = E.size(); i < m; i++) {
        if (E[i].t.kind == 1 || E[i].w || E[i].pb >= 0) continue;
        It q;
        if (!aliveItem(E[i].t, 1, q)) continue;
        int cu = E[i].t.kind == 0 ? E[i].t.cu * 2 + 1 : -1;
        unsigned long long g = 0;
        for (size_t r = 0; r < TR.size(); r++)
          if (tgood(q, TR[r])) g |= 1ull << r;
        if (incS(q, q, g, g, cu, cu)) continue;
        if (!d) n0++;
        EI p = E[i];
        const Item t = p.t;
        int k = t.kind == 0 ? 2 : 4;
        for (int e = 0; e < k; e++) {
          Item r = t;
          if (k == 2) {
            D m = (t.u0 + t.u1) / 2;
            (e ? r.u0 : r.u1) = m;
            P z = ptC(t.cu, r.u0, r.u1);
            r.x = z.x;
            r.y = z.y;
          } else {
            D xm = (t.u0 + t.u1) / 2, ym = (t.v0 + t.v1) / 2;
            (e & 1 ? r.u0 : r.u1) = xm;
            (e & 2 ? r.v0 : r.v1) = ym;
            r.x = par(r.u0, r.u1, 0);
            r.y = par(r.v0, r.v1, 1);
          }
          EI w = p;
          w.t = r;
          if (!e)
            E[i] = w;
          else {
            E.push_back(w);
            if (NID.size()) NID.push_back(NID[i]);
            n1++;
          }
        }
      }
    dead.resize(E.size(), 0);
    printf("cells split because they were no class: %d, %d more parts\n", n0, n1);
  }
  {
    setA();
    GEN = true;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
    NB = 5;
    baseTR();
    for (auto &e : E) {
      e.cls = false;
      if (e.t.kind == 1 || e.w || e.pb >= 0) continue;
      It q;
      if (!aliveItem(e.t, 1, q)) continue;
      int cu = e.t.kind == 0 ? e.t.cu * 2 + 1 : -1;
      unsigned long long g = 0;
      for (size_t r = 0; r < TR.size(); r++)
        if (tgood(q, TR[r])) g |= 1ull << r;
      e.cls = incS(q, q, g, g, cu, cu);
    }
  }
  buildXPX();
  auto cnt = [&](const char *h) {
    map<int, int> k;
    for (size_t i = 0; i < E.size(); i++)
      if (!dead[i]) k[E[i].w ? 8 : E[i].pb >= 0 ? 9 : E[i].t.kind]++;
    printf("%s: live crossings %d, curve cells %d, nonspecial cells %d, cells in groups %d, pieces of paid circles %d; paid now %d; %.1f s\n", h,
           k[1], k[0], k[2], k[9], k[8], LCOST, (double)(clock() - t0) / CLOCKS_PER_SEC);
  };
  cnt("start");
  // nonspecial cells in one square of side 1/256 (1/1024): first tried together, y in the hull of the cells
  for (int q : {256, 1024}) {
    map<array<int, 3>, vector<int>> K;
    for (size_t i = 0; i < E.size(); i++)
      if (!dead[i] && E[i].t.kind == 2) K[{(int)floor(E[i].t.x.c * q), (int)floor(E[i].t.y.c * q), E[i].pb}].push_back(i);
    int k = 0, ok = 0;
    for (auto &z : K) {
      if (z.second.size() < 2) continue;
      Item h = E[z.second[0]].t;
      int J = 0;
      for (int i : z.second) {
        const Item &t = E[i].t;
        h.u0 = min(h.u0, t.u0);
        h.u1 = max(h.u1, t.u1);
        h.v0 = min(h.v0, t.v0);
        h.v1 = max(h.v1, t.v1);
        J = max(J, E[i].J);
      }
      h.x = par(h.u0, h.u1, 0);
      h.y = par(h.v0, h.v1, 1);
      int w = 999;
      k++;
      if (mkY(h) && total(dead, 6, J, goal) <= goal) {
        ok++;
        for (int i : z.second) dead[i] = 1;
      }
    }
    char b[90];
    snprintf(b, 90, "squares 1/%d: %d of %d dropped", q, ok, k);
    cnt(b);
  }
  { // live nonspecial cells of one group (Lemma 16) in one square 1/512 are replaced by their hull (still in the disc of the group); near/far data: what holds for all of them
    map<array<int, 3>, vector<int>> K;
    for (size_t i = 0; i < E.size(); i++)
      if (!dead[i] && E[i].t.kind == 2 && E[i].pb >= 0) K[{(int)floor(E[i].t.x.c * 512), (int)floor(E[i].t.y.c * 512), E[i].pb}].push_back(i);
    int n0 = 0, n1 = 0;
    for (auto &z : K) {
      if (z.second.size() < 2) continue;
      EI h = E[z.second[0]];
      NY y = NYV[NID[z.second[0]]];
      set<pair<int, int>> p(y.p.begin(), y.p.end());
      auto has = [](const NY &q, pair<int, int> x) {
        return (q.kill >> x.first & 1) || (q.kill >> x.second & 1) || find(q.p.begin(), q.p.end(), x) != q.p.end();
      };
      M128 k0 = ~(M128)0;
      set<int> ids;
      for (int i : z.second) {
        const Item &t = E[i].t;
        h.t.u0 = min(h.t.u0, t.u0);
        h.t.u1 = max(h.t.u1, t.u1);
        h.t.v0 = min(h.t.v0, t.v0);
        h.t.v1 = max(h.t.v1, t.v1);
        h.J = max(h.J, E[i].J);
        ids.insert(NID[i]);
        dead[i] = 1;
        n0++;
      }
      for (int i : ids) k0 &= NYV[i].kill;
      NY w;
      w.kill = k0;
      for (int i : ids)
        for (auto &x : NYV[i].p) {
          bool ok = true;
          for (int j : ids)
            if (!has(NYV[j], x)) {
              ok = false;
              break;
            }
          if (ok && find(w.p.begin(), w.p.end(), x) == w.p.end()) w.p.push_back(x);
        }
      h.t.x = par(h.t.u0, h.t.u1, 0);
      h.t.y = par(h.t.v0, h.t.v1, 1);
      NID.push_back(NYV.size());
      NYV.push_back(w);
      E.push_back(h);
      dead.push_back(0);
      E.back().J = nearJ({(int)E.size() - 1});
      n1++;
    }
    printf("cells of groups: %d replaced by %d hulls\n", n0, n1);
    cnt("hulls");
  }
  capCircles(dead, 4);
  {
    int kill = 0;
    for (size_t i = 0; i < E.size(); i++)
      if (!dead[i]) {
        int w = 999;
        if (dropY(E[i].t, dead, E[i].J, goal, 0, w, E[i].w)) dead[i] = 1, kill++;
      }
    char h[50];
    snprintf(h, 50, "round with one extra point, dropped %d", kill);
    cnt(h);
  }
  return nestedRounds(dead, goal);
}
#endif

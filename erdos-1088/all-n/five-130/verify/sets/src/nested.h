static const char *RESUMEF = nullptr;
typedef unsigned __int128 M128;
struct LE {
  const Item *t;
  int s;
  int id;
  int pb, cap;
  bool w;
}; // live place with side s of l; id: index in E (J, near/far data)
struct NS {
  int g, k;
  M128 m;
};
static vector<NS> NV;
static int NT = 0;
static vector<M128> NX0;
struct NY {
  M128 kill;
  vector<pair<int, int>> p;
};
static vector<NY> NYV;
static vector<int> NID;
static vector<int> GM; /* group -> 2m (999: far) */
static M128 hex128(const string &s) {
  M128 r = 0;
  for (char c : s) r = r * 16 + (c <= '9' ? c - '0' : c - 'a' + 10);
  return r;
}
static bool loadNX(const char *f) {
  ifstream g(f);
  string l;
  bool end = false;
  while (getline(g, l)) {
    stringstream q(l);
    string a;
    q >> a;
    if (a == "T") {
      q >> NT;
      NX0.assign(NT, 0);
    } else if (a == "S") {
      NS s;
      int n;
      q >> s.g >> s.k >> n;
      s.m = 0;
      while (n--) {
        int x;
        q >> x;
        s.m |= (M128)1 << x;
      }
      NV.push_back(s);
    } else if (a == "G") {
      int g, m;
      q >> g >> m;
      if ((int)GM.size() <= g) GM.resize(g + 1, 999);
      GM[g] = m;
    } else if (a == "X") {
      int x, y;
      q >> x >> y;
      NX0[x] |= (M128)1 << y;
      NX0[y] |= (M128)1 << x;
    } else if (a == "Y") {
      int i, n;
      string h;
      q >> i >> h >> n;
      NY y;
      y.kill = hex128(h);
      while (n--) {
        int u, w;
        q >> u >> w;
        y.p.push_back({u, w});
      }
      if (i != (int)NYV.size() || !q) return false;
      NYV.push_back(y);
    } else if (a == "I") {
      int i;
      q >> i;
      NID.push_back(i);
    } else if (a == "END")
      end = true;
  }
  return end && NID.size() == E.size() && GM.size() <= 64; /* sets of groups are kept in 64 bits */
}
// Lemma 9: sites = half integers m whose disc D(m) (radius 1/8) holds a point of S\A. {base points}+{points of A}+{sites} never has ten limit distances that differ by more than the errors
struct HB {
  double x0, x1, y0, y1;
};
static vector<int> HID;
static vector<HB> HBV;
static map<array<double, 4>, int> HBM;
static int hid(int id) {
  if ((int)HID.size() <= id) HID.resize(id + 1, -1);
  if (HID[id] >= 0) return HID[id];
  const Item &t = E[id].t;
  HB b;
  if (t.kind == 1) {
    b = {t.x.l, t.x.h, t.y.l, t.y.h};
  } else {
    double g = 128;
    b = {floor(t.x.l * g) / g, ceil(t.x.h * g) / g, floor(t.y.l * g) / g, ceil(t.y.h * g) / g};
  }
  array<double, 4> k = {b.x0, b.x1, b.y0, b.y1};
  auto f = HBM.find(k);
  if (f != HBM.end()) return HID[id] = f->second;
  HBM[k] = HBV.size();
  HBV.push_back(b);
  return HID[id] = HBV.size() - 1;
}
typedef unsigned long long U32;
struct PT5 {
  double x;
  int g;
}; // g>=0: site, error 1/8; g=-1 point of A
static vector<PT5> PTS;
static map<vector<int>, vector<U32>> GCA;
static void dly(const HB &b, double p, double &l, double &h) {
  double a = p >= b.x0 && p <= b.x1 ? 0 : min(fabs(b.x0 - p), fabs(b.x1 - p)), c = max(fabs(b.x0 - p), fabs(b.x1 - p));
  l = sqrt(a * a + b.y0 * b.y0) - 1e-9;
  h = sqrt(c * c + b.y1 * b.y1) + 1e-9;
}
static void minim(vector<U32> &v) {
  sort(v.begin(), v.end(), [](U32 a, U32 b) {
    int p = __builtin_popcountll(a), q = __builtin_popcountll(b);
    return p != q ? p < q : a < b;
  });
  v.erase(unique(v.begin(), v.end()), v.end());
  vector<U32> o;
  for (U32 x : v) {
    bool k = false;
    for (U32 y : o)
      if ((x & y) == y) {
        k = true;
        break;
      }
    if (!k) o.push_back(x);
  }
  v = o;
}
static const vector<U32> &
gol(const vector<int>
        &hs) { // forbidden sets of sites with exactly the base points hs (0,1 or 2 of them; indices into HBV, side of l unknown for two)
  auto f = GCA.find(hs);
  if (f != GCA.end()) return f->second;
  if (PTS.empty()) {
    for (int i = 0; i < 5; i++) PTS.push_back({(double)A[i], -1});
    for (size_t g = 0; g < GM.size(); g++)
      if (GM[g] != 999) PTS.push_back({GM[g] / 2., (int)g});
  }
  int n = PTS.size(), nb = hs.size(), K = 5 - nb;
  vector<vector<array<double, 2>>> yd(nb, vector<array<double, 2>>(n));
  for (int b = 0; b < nb; b++)
    for (int i = 0; i < n; i++) {
      double l, h;
      dly(HBV[hs[b]], PTS[i].x, l, h);
      double e = PTS[i].g >= 0 ? .125 : 0;
      yd[b][i] = {l - e, h + e};
    }
  vector<U32> o;
  int id[5];
  double dl[10], dh[10];
  vector<array<double, 2>> yy;
  if (nb == 2) {
    const HB &a = HBV[hs[0]], &b = HBV[hs[1]];
    double dx = max({0., a.x0 - b.x1, b.x0 - a.x1}), DX = max(fabs(a.x1 - b.x0), fabs(b.x1 - a.x0));
    double e0 = max({0., a.y0 - b.y1, b.y0 - a.y1}), E0 = max(fabs(a.y1 - b.y0), fabs(b.y1 - a.y0));
    yy.push_back({hypot(dx, e0) - 1e-9, hypot(DX, E0) + 1e-9});
    yy.push_back({hypot(dx, a.y0 + b.y0) - 1e-9, hypot(DX, a.y1 + b.y1) + 1e-9});
  } /* both sides must fail: only used if distinct for either */
  bool yf[10];
  auto isy = [&](int a) { return yf[a]; };
  function<void(int, int, int, U32)> go = [&](int k, int from, int nd, U32 m) {
    if (k == K) {
      if (m) o.push_back(m);
      return;
    }
    for (int i = from; i < n; i++) {
      const PT5 &p = PTS[i];
      bool ok = true;
      int c = nd;
      double e = p.g >= 0 ? .125 : 0;
      for (int j = 0; j < k && ok; j++) {
        const PT5 &q = PTS[id[j]];
        double d = fabs(p.x - q.x);
        if (d == 0) {
          ok = false;
          break;
        }
        double ee = e + (q.g >= 0 ? .125 : 0);
        yf[c] = false;
        dl[c] = d - ee;
        dh[c] = d + ee;
        c++;
      }
      for (int b = 0; b < nb && ok; b++) {
        yf[c] = true;
        dl[c] = yd[b][i][0];
        dh[c] = yd[b][i][1];
        c++;
      }
      // distances of sites only: limits in Z/2, equal or different by >=1/2 >= errors (strict, points off l): tolerance
      for (int a = nd; a < c && ok; a++)
        for (int z = 0; z < a; z++) {
          bool ya = isy(a), yz = isy(z);
          double t = ya || yz ? 0 : 1e-7;
          if ((!ya && !yz && fabs(dl[a] + dh[a] - dl[z] - dh[z]) < 1e-6) || (dl[a] <= dh[z] - t && dl[z] <= dh[a] - t)) {
            ok = false;
            break;
          }
        }
      if (ok)
        for (auto &y : yy)
          for (int a = nd; a < c && ok; a++)
            if (dl[a] <= y[1] && y[0] <= dh[a]) ok = false;
      if (!ok) continue;
      id[k] = i;
      go(k + 1, i + 1, c, p.g >= 0 ? m | 1ull << p.g : m);
    }
  };
  go(0, 0, 0, 0);
  minim(o);
  return GCA[hs] = o;
}
static map<vector<int>, int> NJC;
static const long NJL = 200000;
static long njN = 0, njF = 0;
static int nearJ(vector<int> ids) {
  vector<int> key;
  set<int> hs;
  for (int i : ids) {
    key.push_back(NID[i]);
    hs.insert(hid(i));
  }
  sort(key.begin(), key.end());
  key.erase(unique(key.begin(), key.end()), key.end());
  key.push_back(-1);
  for (int h : hs) key.push_back(h);
  auto f = NJC.find(key);
  if (f != NJC.end()) return f->second;
  njN++;
  vector<U32> bad = gol({});
  for (int h : hs) {
    auto &v = gol({h});
    bad.insert(bad.end(), v.begin(), v.end());
  }
  if (hs.size() >= 2)
    for (int a : hs)
      for (int b : hs)
        if (a < b) {
          auto &v = gol({a, b});
          bad.insert(bad.end(), v.begin(), v.end());
        }
  minim(bad);
  M128 K = 0;
  vector<M128> X = NX0;
  for (int i : ids) {
    const NY &y = NYV[NID[i]];
    K |= y.kill;
    for (auto &p : y.p) X[p.first] |= (M128)1 << p.second, X[p.second] |= (M128)1 << p.first;
  }
  int ng = GM.size();
  vector<vector<pair<int, M128>>> S(ng);
  for (auto &s : NV)
    if (!(s.m & K)) S[s.g].push_back({s.k, s.m});
  vector<int> o, mx(ng, 0);
  for (int g = 0; g < ng; g++)
    if (S[g].size()) {
      sort(S[g].begin(), S[g].end(), [](auto &a, auto &b) { return a.first > b.first; });
      mx[g] = S[g][0].first;
      o.push_back(g);
    }
  sort(o.begin(), o.end(), [&](int a, int b) { return mx[a] > mx[b]; });
  vector<vector<U32>> bb(ng);
  for (U32 b : bad)
    for (int g = 0; g < ng; g++)
      if (b >> g & 1) bb[g].push_back(b);
  int n = o.size();
  // Russian dolls: RD[i] = optimum on the groups o[i..]; if the node limit is reached at stage i, RD[i] = RD[i+1]+mx (still an upper bound)
  vector<int> RD(n + 1, 0);
  long cnt = 0;
  bool lim = false;
  vector<vector<pair<M128, M128>>> SX(ng);
  vector<int> pos(ng, -1);
  for (int i = 0; i < n; i++) pos[o[i]] = i;
  for (int g : o)
    for (auto &x : S[g]) {
      M128 U = 0;
      for (int a = 0; a < NT; a++)
        if (x.second >> a & 1) U |= X[a];
      SX[g].push_back({x.second, U});
    }
  vector<vector<vector<char>>> XC(n);
  for (int st = n - 1; st >= 0; st--) {
    int best = RD[st + 1];
    cnt = 0;
    bool stop = false;
    function<void(int, U32, M128, int)> go = [&](int i, U32 M, M128 F, int w) {
      if (w > best) {
        best = w;
        if (best >= RD[st + 1] + mx[o[st]]) {
          stop = true;
          return;
        }
      }
      if (stop || ++cnt > NJL) {
        if (cnt > NJL) stop = true;
        return;
      }
      // remaining groups: largest compatible set
      int rest = 0;
      int mw[90];
      for (int k = i; k < n; k++) {
        int g = o[k], m = 0;
        bool b = false;
        for (U32 x : bb[g])
          if (!(x & ~(M | (GM[g] != 999 ? 1ull << g : 0)))) {
            b = true;
            break;
          }
        if (!b)
          for (auto &s : S[g])
            if (!(s.second & F)) {
              m = s.first;
              break;
            }
        mw[k] = m;
        rest += m;
      }
      for (int k = i; k < n; k++) {
        if (w + min(rest, RD[k]) <= best) return;
        if (mw[k]) {
          int g = o[k];
          for (size_t a = 0; a < S[g].size(); a++) {
            auto &s = S[g][a];
            if (s.second & F) continue;
            go(k + 1, GM[g] != 999 ? M | 1ull << g : M, F | SX[g][a].second, w + s.first);
            if (stop) return;
          }
        }
        rest -= mw[k];
      }
    };
    {
      int g = o[st];
      for (size_t a = 0; a < S[g].size() && !stop; a++) go(st + 1, GM[g] != 999 ? 1ull << g : 0, SX[g][a].second, S[g][a].first);
    }
    if (stop && cnt > NJL) {
      lim = true;
      RD[st] = RD[st + 1] + mx[o[st]];
    } else
      RD[st] = best;
  }
  int best = RD[0];
  if (lim) njF++;
  return NJC[key] = best;
}
static Q_ rat(const LE &e, int t) {
  const Item &i = *e.t;
  if (i.kind == 1) {
    Q_ q = sub(i.X, {A[t], 1});
    return add(mul(q, q), i.H);
  }
  if (i.kind == 0 && SCV[i.cu].t && SCV[i.cu].c2 == 2 * A[t]) return {SCV[i.cu].r * SCV[i.cu].r, 1};
  return {-1, 1};
}
static void mkBase(const vector<LE> &X) {
  setA();
  GEN = true;
  int n = X.size();
  NB = 5 + n;
  MULTI = true;
  int sy = 0;
  for (int e = 0; e < n; e++) {
    const Item &t = *X[e].t;
    P p;
    if (t.kind == 1)
      p = {qI(t.X), sqr(qI(t.H))};
    else if (t.kind == 0) {
      p = ptC(t.cu, t.u0, t.u1);
      for (I *a : {&p.x, &p.y}) {
        if (sy == 0) continue;
        if (sy < 3)
          swap(a->g[0], a->g[sy]);
        else {
          double l = a->l, h = a->h;
          *a = I(l, h);
          a->l = l;
          a->h = h;
        }
      }
      sy++;
    } else if (sy < 2) {
      p.x = par(t.u0, t.u1, sy);
      p.y = par(t.v0, t.v1, sy + 1);
      sy += 2;
    } else {
      p.x = I(t.u0, t.u1);
      p.y = I(t.v0, t.v1);
    }
    if (X[e].s < 0) p.y = -p.y;
    B[5 + e] = p;
    gx[5 + e] = p.x.c;
    gy[5 + e] = p.y.c;
  }
  for (int i = 0; i < NB; i++)
    for (int j = i + 1; j < NB; j++) L2[i][j] = L2[j][i] = sq(B[i].x - B[j].x) + sq(B[i].y - B[j].y);
  // nodes of distances. exact: union-find ue; possible equality: um
  static vector<int> ue, um;
  ue.clear();
  um.clear();
  vector<Q_> val;
  function<int(vector<int> &, int)> fd = [&](vector<int> &u, int x) {
    while (u[x] != x) x = u[x] = u[u[x]];
    return x;
  };
  auto nw = [&](Q_ q) {
    if (q.n >= 0)
      for (size_t i = 0; i < val.size(); i++)
        if (val[i] == q) return (int)i;
    val.push_back(q);
    ue.push_back(ue.size());
    um.push_back(um.size());
    return (int)ue.size() - 1;
  };
  int nd[12][12];
  int z = nw({0, 1});
  for (int i = 0; i < NB; i++) nd[i][i] = z;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++) nd[i][j] = nd[j][i] = nw({(A[i] - A[j]) * (A[i] - A[j]), 1});
  for (int e = 0; e < n; e++)
    for (int t = 0; t < 5; t++) {
      const Item &it = *X[e].t;
      int f = -1;
      if (it.kind == 0 && !SCV[it.cu].t)
        for (int s = 0; s < t; s++)
          if (A[s] + A[t] == SCV[it.cu].c2) f = nd[5 + e][s];
      nd[5 + e][t] = nd[t][5 + e] = f >= 0 ? f : nw(rat(X[e], t));
    }
  auto un = [&](vector<int> &u, int a, int b) { u[fd(u, a)] = fd(u, b); };
  for (int e = 0; e < n; e++)
    for (int f = 0; f < e; f++)
      for (int t = 0; t < 5; t++)
        for (int s = 0; s < 5; s++) {
          int a = nd[5 + e][t], b = nd[5 + f][s];
          if (a == b || (val[a].n >= 0 && val[b].n >= 0)) continue;
          if (ov(L2[5 + e][t], L2[5 + f][s])) {
            if (s == t) {
              Ln p = bis(5 + f, 5 + e);
              if (!ov(p.a * B[t].x + p.b * B[t].y, p.c)) continue;
            }
            un(um, a, b);
          }
        }
  vector<array<int, 3>> Z;
  for (int e = 0; e < n; e++)
    for (int f = 0; f < e; f++) {
      int a = nw({-1, 1});
      nd[5 + e][5 + f] = nd[5 + f][5 + e] = a;
      Z.push_back({a, e, f});
    }
  for (auto &q : Z) {
    int a = q[0], e = 5 + q[1], f = 5 + q[2];
    const Item &u = *X[q[1]].t, &w = *X[q[2]].t;
    bool ex = u.kind == 1 && w.kind == 1;
    Q_ R{0, 1}, H{0, 1};
    if (ex) {
      Q_ d = sub(u.X, w.X);
      R = add(mul(d, d), add(u.H, w.H));
      H = mul({4, 1}, mul(u.H, w.H));
    }
    for (int i = 0; i < NB; i++)
      for (int j = 0; j < i; j++) {
        int b = nd[i][j];
        if (b == a) continue;
        if (!ov(L2[e][f], L2[i][j])) continue;
        if (ex && val[b].n >= 0) {
          Q_ g = sub(val[b], R);
          bool sg = X[q[1]].s == X[q[2]].s ? g.n < 0 : g.n > 0;
          if (sg && mul(g, g) == H) un(ue, a, b), un(um, a, b);
          continue;
        }
        un(um, a, b);
      }
  }
  for (int i = 0; i < NB; i++)
    for (int j = 0; j < NB; j++) {
      gcE[i][j] = fd(ue, nd[i][j]);
      gc[i][j] = fd(um, nd[i][j]);
    }
#if DAMAGE == 1 /* only for the tests: damaged: possible equalities of distances of the base forgotten */
  memcpy(gc, gcE, sizeof gc);
#endif

  baseTR();
}
static long NBD = 0;
#ifdef CHK /* only for the tests: places of a real set, which must never be removed */
static vector<pair<const Item *, int>> TRK;
static long TRKBAD = 0;
#endif
static deque<Item> POOL;
// the part of a piece of a circle that holds the place q (angle range of its box)
static bool cutPiece(const LE &l, const It &q, Item &r) {
  r = *l.t;
  double yl = q.y.y.l, yh = q.y.y.h;
  if (l.s < 0) {
    swap(yl, yh);
    yl = -yl;
    yh = -yh;
  }
  if (yh <= 0) return false;
  yl = max(yl, 0.);
  double c = SCV[r.cu].c2 / 2., a0 = 9, a1 = -9;
  for (double x : {q.y.x.l, q.y.x.h})
    for (double y : {yl, yh}) {
      double f = atan2(y, x - c);
      a0 = min(a0, f);
      a1 = max(a1, f);
    }
  if (yh - yl > .5 || q.y.x.h - q.y.x.l > .5) return true; /* box far from the centre: the extreme angles are at corners */
  auto U = [](double f) {
    f = min(max(f, 0.), M_PI);
    return f <= M_PI / 2 ? tan(f / 2) : 2 - tan((M_PI - f) / 2);
  };
  r.u0 = max(r.u0, U(a0) - 1e-9);
  r.u1 = min(r.u1, U(a1) + 1e-9);
  if (r.u0 > r.u1) return false;
  P p = ptC(r.cu, r.u0, r.u1);
  r.x = p.x;
  r.y = p.y;
  return true;
}
static int bound3(const vector<LE> &X, const vector<LE> &L, vector<LE> *al, int goal);
static int bound2(const vector<LE> &X, const vector<LE> &L, vector<LE> *al, int goal) {
  NBD++;
  WM = CAPK.empty() ? 0 : 1;
  int r = bound3(X, L, al, goal);
  if (r <= goal || CAPK.empty()) return r;
  WM = 0;
  int q = bound3(X, L, nullptr, goal);
  return min(r, q);
}
// largest weight of the groups; the groups of one paid circle K (Lemma 16 (ii), made by split()) hold at most CAPK points together (they are parts of its pieces: Lemma 18)
static int pgroups(const set<array<int, 3>> &P) {
  int a = pclique({P.begin(), P.end()});
  if (CAPK.empty()) return a;
  vector<array<int, 3>> o;
  map<int, vector<array<int, 3>>> m;
  for (auto &x : P) {
    int cu = x[0] / 1000 - 1;
    if (cu >= 0 && CAPK.count(cu))
      m[cu].push_back(x);
    else
      o.push_back(x);
  }
  int b = pclique(o);
  for (auto &x : m) b += min(CAPK[x.first], pclique(x.second));
  return min(a, b);
}
static int bound3(const vector<LE> &X, const vector<LE> &L, vector<LE> *al, int goal) {
  mkBase(X);
  if (al) al->clear(); /* no good four: every place is alive, paid curves cost their full price */
  vector<It> v;
  vector<int> cu;
  map<int, vector<const Item *>> pc;
  map<int, vector<It>> pq;
  set<array<int, 3>> P;
  int tot = NB;
  vector<pair<It, LE>> K;
  for (auto &l : L) {
    bool same = false;
    if (l.t->kind == 1)
      for (auto &x : X) same |= x.t->kind == 1 && x.s == l.s && x.t->X == l.t->X && x.t->H == l.t->H;
    if (same) continue;
    It q;
    if (!aliveItem(*l.t, l.s, q)) continue;
#if DAMAGE == 3 /* only for the tests: damaged: one place in DAMAGEV lost */
    {
      static int zz = 0;
      if (++zz % DAMAGEV == 0) continue;
    }
#endif
    if (al) al->push_back(l);
    if (l.w) {
      auto &p = pc[l.t->cu];
      if (p.empty() || p.back() != l.t) p.push_back(l.t);
    }
    if (l.pb >= 0) {
      P.insert({l.pb, l.s, l.cap});
      continue;
    }
    K.push_back({q, l});
  }
  WSAVE = al && X.size() == 1;
  WPL.clear();
  for (int s : LCU) {
    if (SCV[s].t) {
      if (!pc.count(s)) continue;
      size_t n0 = v.size();
      int c = wallCount(s, pc[s], v, cu), f = wcost(s);
      if (v.size() == n0 && c >= min(f, endCost(s, pc[s]))) { // not resolved: cells of the circle as places, if all of them are classes
        vector<It> w;
        CUR.clear();
        bool ok = true;
        for (auto &k : K)
          if (k.second.w && k.second.t->cu == s) {
            const It &q = k.first;
            int u = s * 2 + (k.second.s > 0);
            unsigned long long g = 0;
            for (size_t r = 0; r < TR.size(); r++)
              if (tgood(q, TR[r])) g |= 1ull << r;
            if (!incS(q, q, g, g, u, u)) {
              ok = false;
              break;
            }
            w.push_back(q);
            CUR.push_back(u);
          }
        if (ok && w.size() < 400 && greedy(w, 0) < c) {
          c = 0;
          for (size_t i = 0; i < w.size(); i++) v.push_back(w[i]), cu.push_back(CUR[i]);
        }
      }
      tot += c;
    } else
      tot += wallCount(s, {}, v, cu);
  }
  if (WSAVE) {
    WSAVE = false;
    vector<LE> o;
    for (auto &l0 : *al) {
      if (!l0.w || !WPL.count(l0.t->cu)) {
        o.push_back(l0);
        continue;
      }
      vector<LE> cur{l0};
      for (auto &pl : WPL[l0.t->cu]) {
        vector<LE> nx;
        for (auto &l : cur) {
          vector<pair<D, D>> R;
          for (auto &q : pl) {
            if (q.y.y.h > 0 && q.y.y.l >= 0 ? l.s < 0 : q.y.y.l < 0 && q.y.y.h <= 0 ? l.s > 0 : false) continue;
            if (!inPiece(q, {l.t})) continue;
            Item r;
            if (cutPiece(l, q, r)) R.push_back({r.u0, r.u1});
          }
          sort(R.begin(), R.end());
          for (size_t i = 0; i < R.size();) {
            D a = R[i].first, b = R[i].second;
            size_t j = i + 1;
            while (j < R.size() && R[j].first <= b) b = max(b, R[j++].second);
            i = j;
            Item r = *l.t;
            r.u0 = a;
            r.u1 = b;
            ::P p = ptC(r.cu, a, b);
            r.x = p.x;
            r.y = p.y;
            POOL.push_back(r);
            LE z = l;
            z.t = &POOL.back();
            nx.push_back(z);
          }
        }
        cur.swap(nx);
      }
      for (auto &z : cur) o.push_back(z);
    }
    al->swap(o);
  }
  for (auto &k : K)
    if (!k.second.w) {
      const Item &t = *k.second.t;
      int u = t.kind == 0 ? t.cu * 2 + (k.second.s > 0) : -1;
      v.push_back(k.first);
      cu.push_back(u);
      if (t.kind != 1 && !E[k.second.id].cls) {
        unsigned long long g = 0;
        for (size_t r = 0; r < TR.size(); r++)
          if (tgood(k.first, TR[r])) g |= 1ull << r;
        if (!incS(k.first, k.first, g, g, u, u))
          for (int z = 0; z < (t.kind == 0 ? (SCV[t.cu].t ? 19 : 5) : 129); z++) v.push_back(k.first), cu.push_back(u);
      }
    }
  CUR = cu;
  tot += pgroups(P);
  vector<int> id;
  int J = 999;
  for (auto &x : X) id.push_back(x.id), J = min(J, E[x.id].J);
  if (tot + (X.size() == 1 ? J : 0) <= goal + 60) J = min(J, nearJ(id));
  tot += J;
  if (tot > goal || v.size() > 900) {
    MULTI = false;
    return max(tot, goal + 1);
  }
  tot += greedy(v, goal - tot);
  MULTI = false;
  return tot;
}
static bool halves(const LE &l, vector<LE> &o) {
  const Item &t = *l.t;
  if (t.kind == 1) return false;
  if (t.kind == 0) {
    D m = (t.u0 + t.u1) / 2;
    for (int e = 0; e < 2; e++) {
      Item r = t;
      (e ? r.u0 : r.u1) = m;
      P p = ptC(t.cu, r.u0, r.u1);
      r.x = p.x;
      r.y = p.y;
      POOL.push_back(r);
      LE q = l;
      q.t = &POOL.back();
      o.push_back(q);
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
    POOL.push_back(r);
    LE q = l;
    q.t = &POOL.back();
    o.push_back(q);
  }
  return true;
}
static long BLIM = 1l << 60; /* when NBD reaches it every test says 'not shown' */
static bool nested(const vector<LE> &X, const vector<LE> &L, int goal, int maxd) {
  vector<LE> al;
  int r = bound2(X, L, &al, goal);
  if (r <= goal) return true;
  if ((int)X.size() >= maxd || NBD > BLIM) return false;
  for (int pass = 0; pass < 6; pass++) {
    int rem = 0, since = 0;
    for (size_t i = 0; i < al.size();) {
      if (NBD > BLIM) return false;
      vector<LE> Y = X;
      Y.push_back(al[i]);
      bool k = nested(Y, al,
                      goal
#if DAMAGE == 2 /* only for the tests: damaged: places removed a little too early */
                          + DAMAGEV
#endif
                      ,
                      maxd);
#ifdef CHK
      if (k)
        for (auto &x : TRK)
          if (x.first == al[i].t && x.second == al[i].s) TRKBAD++;
#endif
      if (k) {
        al.erase(al.begin() + i);
        rem++;
        since++;
      } else
        i++;
      if (since >= 8) {
        since = 0;
        r = bound2(X, al, nullptr, goal);
        if (r <= goal) return true;
      }
    }
    if (!rem) return false;
    r = bound2(X, al, nullptr, goal);
    if (r <= goal) return true;
  }
  return false;
}
// rounds with a limit on the work per item (doubled from round to round; an item that hits the limit stays), cheap items first; symmetric A: no S has a point in the mirror image (x -> w-x) of a dropped place
// log lines "DROP id": state for RESUME=file
// Lemma 18: if z in S lies in a piece of the paid circle K, every other point of S in the pieces of K lies in a place K x (curves of a good four of A+z that does not contain K)
static int capAt(const LE &z, const vector<const Item *> &pc, int goal) {
  mkBase({z});
  int s = z.t->cu, best = 999;
  Crv w = wcrv(s);
  int tr = 0;
  CUR.clear();
  for (size_t f = 0; f < F.size() && tr < 40 && best > goal; f++) {
    Crv ds[30];
    crvof(F[f], ds);
    bool sm = false;
    for (int b = 0; b < 30 && !sm; b++) sm = possSame(w, ds[b]);
    if (sm) continue;
    tr++;
    vector<It> o;
    int u = 0;
    for (int b = 0; b < 30; b++) {
      ::P p[2];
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
        exactEq(t, q);
        if (!alive(q)) continue;
        if (!inPiece(q, pc)) continue;
        o.push_back(q);
      }
    }
    if (1 + u >= best) continue;
    CUR.clear();
    for (auto &q : o) CUR.push_back(q.y.y.l <= 0 && q.y.y.h >= 0 ? -1 : s * 2 + (q.y.y.l > 0));
    best = min(best, 1 + u + (o.empty() ? 0 : greedy(o, 0)));
  }
  MULTI = false;
  return best;
}
static void capRec(const LE &z, const vector<const Item *> &pc, int goal, int d, vector<pair<int, Item>> &out) {
  int b = capAt(z, pc, goal);
  if (b <= goal || d <= 0) {
    out.push_back({b, *z.t});
    return;
  }
  vector<LE> h;
  halves(z, h);
  for (auto &x : h) capRec(x, pc, goal, d - 1, out);
}
// n points of S in the pieces of K: each of them lies in a leaf with cap>=n; leaves with a cap above goal are grouped by crossings (Lemma 16 (ii)): n <= B(n) = sum of the caps of the groups with a leaf of cap >= n
static void capCircles(const vector<char> &dead, int goal) {
  auto t0 = clock();
  const int dd = 9;
  for (int s : LCU)
    if (SCV[s].t) {
      vector<const Item *> pc;
      vector<size_t> id;
      for (size_t i = 0; i < E.size(); i++)
        if (!dead[i] && E[i].w && E[i].t.cu == s) {
          pc.push_back(&E[i].t);
          id.push_back(i);
        }
      vector<pair<int, Item>> o;
      for (size_t i : id) capRec({&E[i].t, 1, (int)i, -1, 0, true}, pc, goal, dd, o);
      setA();
      GEN = true;
      for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
      NB = 5;
      baseTR();
      map<int, int> H;
      int big = 0;
      for (auto &x : o) H[x.first]++, big = max(big, x.first);
      int cap = 0;
      string inf;
      for (int n = 1; n <= big; n++) {
        int B = 0;
        bool low = false;
        map<int, int> G;
        for (auto &x : o)
          if (x.first >= n) {
            if (x.first <= goal) {
              low = true;
              break;
            }
            int b;
            int c = 999;
            if (nearP(x.second, b, DLG) && cf2(s, b) < 1e-9)
              c = 2 * capC(s, b, DLG);
            else
              b = -1;
            G[b] = min(c, 999);
          }
        if (low) {
          cap = n;
          continue;
        }
        for (auto &g : G) B += g.second;
        if (B >= n) cap = n;
        if (n == goal + 1)
          for (auto &g : G) {
            char t[60];
            if (g.first < 0)
              snprintf(t, 60, " none:%d", g.second);
            else
              snprintf(t, 60, " (%.3f,%.3f):%d", XP[g.first][0], XP[g.first][1], g.second);
            inf += t;
          }
      }
      printf("circle %d (centre %g r %lld): %zu pieces, cost %d -> %d;", s, SCV[s].c2 / 2., SCV[s].r, pc.size(), wcost(s), cap);
      for (auto &h : H) printf(" %d:%d", h.first, h.second);
      printf(" groups%s  %.1f s\n", inf.c_str(), (double)(clock() - t0) / CLOCKS_PER_SEC);
      if (cap < wcost(s)) CAPK[s] = cap;
      POOL.clear();
    }
}
static int curMir(int cu) {
  SC_ c = SCV[cu];
  c.c2 = 2 * A[4] - c.c2;
  for (size_t i = 0; i < SCV.size(); i++)
    if (SCV[i].t == c.t && SCV[i].c2 == c.c2 && (!c.t || SCV[i].r == c.r)) return i;
  return -1;
}
/* {0,1,2,3,4}: every live place lies within .0199 of a point (x2/2, j sqrt3/2) of the triangular lattice, j>=1: the rest is done by lattice.py */
static bool allLattice(const vector<char> &dead) {
  if (!(A[0] == 0 && A[1] == 1 && A[2] == 2 && A[3] == 3 && A[4] == 4)) return false;
  const double h = sqrt(3) / 2;
  for (size_t i = 0; i < E.size(); i++)
    if (!dead[i]) {
      const Item &t = E[i].t;
      int j = (int)round(t.y.c / h);
      if (j < 1) return false;
      double x = round(t.x.c - .5 * (j % 2)) + .5 * (j % 2);
      for (double u : {t.x.l, t.x.h})
        for (double v : {t.y.l, t.y.h})
          if (hypot(u - x, v - j * h) > .0199) return false;
    }
  return true;
}
static int nestedRounds(vector<char> &dead, int goal) {
  auto t0 = clock();
  auto T = [&] { return (double)(clock() - t0) / CLOCKS_PER_SEC; };
  bool sym = true;
  for (int i = 0; i < 5; i++) sym &= A[i] + A[4 - i] == A[4];
  size_t n = E.size();
  bool newk = false; /* cells of curves were enlarged by 1e-12 on both sides in load(), so that mirror images overlap */
  map<int, vector<pair<D, D>>> DI;
  auto cover = [&](int cu, D a, D b) {
    auto &v = DI[cu];
    sort(v.begin(), v.end());
    D x = a;
    for (auto &p : v)
      if (p.first <= x && p.second > x) x = p.second;
    return x >= b;
  };
  auto mark = [&](size_t i) {
    dead[i] = 1;
    if (!sym) return;
    const Item &t = E[i].t;
    if (t.kind == 0) {
      int c = curMir(t.cu);
      if (c < 0) return;
      pair<D, D> q = SCV[t.cu].t ? make_pair(2 - t.u1, 2 - t.u0) : make_pair(t.u0, t.u1);
      DI[c].push_back(q);
      for (size_t k = 0; k < n; k++)
        if (!dead[k] && k != i && E[k].t.kind == 0 && E[k].t.cu == c && E[k].t.u1 > q.first && E[k].t.u0 < q.second &&
            cover(c, E[k].t.u0 + 1e-12, E[k].t.u1 - 1e-12))
          dead[k] = 2;
    } else
      for (size_t k = 0; k < n; k++)
        if (!dead[k] && E[k].t.kind == t.kind) {
          const Item &z = E[k].t;
          if (t.kind == 1 ? add(z.X, t.X) == (Q_{A[4], 1}) && z.H == t.H : z.u0 >= A[4] - t.u1 && z.u1 <= A[4] - t.u0 && z.v0 >= t.v0 && z.v1 <= t.v1)
            dead[k] = 2;
        }
  };
  // split a place that stays (not because of the work limit); parts of a paid circle within .006 of one of its crossings become a group of Lemma 16 (ii)
  auto split = [&](size_t i) {
    const Item t = E[i].t;
    EI p = E[i];
    int nid = NID[i];
    vector<Item> R;
    if (t.kind == 0) {
      D cut = -1;
      if (SCV[t.cu].t)
        for (size_t b = 0; b < XP.size() && b < 1000; b++) {
          if (cf2(t.cu, b) > 1e-9) continue;
          D r = SCV[t.cu].r, x = XP[b][0] - SCV[t.cu].c2 / 2., y = XP[b][1], u = x >= 0 ? y / (r + x) : 2 - y / (r - x);
          if (u < t.u0 || u > t.u1) continue;
          cut = u;
          if (capC(t.cu, b, DLG) < 100) break;
        }
      vector<D> c{t.u0, t.u1};
      D d = .002 / max((D)1, (D)SCV[t.cu].r);
      if (cut >= 0 && t.u1 - t.u0 > 4 * d) {
        if (cut - d > t.u0) c.push_back(cut - d);
        if (cut + d < t.u1) c.push_back(cut + d);
      } else
        c.push_back((t.u0 + t.u1) / 2);
      sort(c.begin(), c.end());
      for (size_t q = 0; q + 1 < c.size(); q++) {
        Item r = t;
        r.u0 = c[q] - (q ? 1e-12 : 0);
        r.u1 = c[q + 1] + (q + 2 < c.size() ? 1e-12 : 0);
        ::P z = ptC(t.cu, r.u0, r.u1);
        r.x = z.x;
        r.y = z.y;
        R.push_back(r);
      }
    } else
      for (int q = 0; q < 4; q++) {
        Item r = t;
        D xm = (t.u0 + t.u1) / 2, ym = (t.v0 + t.v1) / 2;
        (q & 1 ? r.u0 : r.u1) = xm;
        (q & 2 ? r.v0 : r.v1) = ym;
        r.x = par(r.u0, r.u1, 0);
        r.y = par(r.v0, r.v1, 1);
        R.push_back(r);
      }
    for (auto &r : R) {
      EI w = p;
      w.t = r;
      if (w.w)
        for (size_t b = 0; b < XP.size() && b < 1000; b++) {
          if (cf2(r.cu, b) > 1e-9) continue;
          D m = 0;
          for (D x : {r.x.l, r.x.h})
            for (D y : {r.y.l, r.y.h}) m = max(m, hypot(x - XP[b][0], y - XP[b][1]));
          if (m > DLG) continue;
          int c = capC(r.cu, b, DLG);
          if (c < 100) {
            w.w = false;
            w.cls = false;
            w.pb = b + 1000 * (r.cu + 1);
            w.cap = c;
            if (!PIX.count(w.pb)) newk = true;
          }
          break;
        }
      E.push_back(w);
      NID.push_back(nid);
      dead.push_back(0);
    }
    dead[i] = 3;
    n = E.size();
    if (getenv("TSPLIT")) {
      static mt19937_64 rg(5);
      static long sn = 0, sb = 0;
      for (int z = 0; z < 400; z++) {
        double f = (rg() >> 11) * 0x1p-53, f2 = (rg() >> 11) * 0x1p-53, x, y;
        if (z == 0) f = f2 = 0;
        if (z == 1) f = f2 = 1;
        double u = t.u0 + f * (t.u1 - t.u0), w = t.v0 + f2 * (t.v1 - t.v0);
        if (t.kind == 0) {
          const SC_ &c = SCV[t.cu];
          if (!c.t)
            x = c.c2 / 2., y = u;
          else {
            double q = u <= 1 ? u : 2 - u;
            x = c.c2 / 2. + (u <= 1 ? 1 : -1) * c.r * (1 - q * q) / (1 + q * q);
            y = c.r * 2 * q / (1 + q * q);
          }
        } else
          x = u, y = w;
        bool in = false;
        int q = 0;
        for (auto &r : R) {
          q++;
#ifdef DSPL
          if (q == DSPL) continue;
#endif
          if ((t.kind == 0 ? u >= r.u0 && u <= r.u1 : true) && x >= r.x.l - 1e-15 && x <= r.x.h + 1e-15 && y >= r.y.l - 1e-15 && y <= r.y.h + 1e-15)
            in = true;
        }
        sn++;
        if (!in) {
          sb++;
          if (sb < 4) printf("SPLIT LOSES A POINT item %zu (%.9f,%.9f)\n", i, x, y);
        }
      }
      for (size_t k = E.size() - R.size(); k < E.size(); k++)
        if (E[k].pb >= 0 && t.kind == 0) {
          int b = E[k].pb % 1000;
          if (cf2(E[k].t.cu, b) > 1e-9 || E[k].pb / 1000 - 1 != E[k].t.cu || hypot(E[k].t.x.c - XP[b][0], E[k].t.y.c - XP[b][1]) > DLG) {
            sb++;
            puts("SPLIT: wrong group");
          }
        }
      printf("TSPLIT %ld points, %ld lost\n", sn, sb);
    }
    if (newk) {
      PIX.clear();
      buildXPX();
      newk = false;
    }
  };
  if (RESUMEF) {
    ifstream f(RESUMEF);
    string a;
    size_t i;
    int k = 0;
    while (f >> a) {
      if (a == "DROP" && f >> i && i < n) {
        mark(i);
        k++;
        printf("DROP %zu\n", i);
      } else if (a == "SPLIT" && f >> i && i < n) {
        split(i);
        printf("SPLIT %zu\n", i);
      }
    }
    printf("resumed: %d dropped places read\n", k);
  }
  long B0 = 400;
  const double SPM = 1e-4;
  for (int rd = 1; rd < 40 && !allLattice(dead); rd++, B0 *= 2) {
    vector<pair<int, size_t>> o;
    for (size_t i = 0; i < n; i++)
      if (!dead[i]) o.push_back({E[i].J + (E[i].w ? 0 : E[i].t.kind == 0 ? 20 : E[i].t.kind == 1 ? 40 : 60), i});
    sort(o.begin(), o.end());
    int kill = 0, lim = 0, sp = 0;
    if (o.empty()) break;
    for (auto &q : o) {
      size_t i = q.second;
      if (dead[i]) continue;
      vector<LE> L;
      for (int w = 0; w < 2; w++)
        for (size_t k = 0; k < n; k++)
          if (!dead[k] && E[k].w == (w == 1))
            for (int s : {1, -1}) L.push_back({&E[k].t, s, (int)k, E[k].pb, E[k].cap, E[k].w});
      POOL.clear();
      BLIM = NBD + B0;
      bool k = nested({{&E[i].t, 1, (int)i, E[i].pb, E[i].cap, E[i].w}}, L, goal, 2);
      bool hit = NBD > BLIM;
      BLIM = 1l << 60;
      lim += hit && !k;
      if (k) {
        kill++;
        mark(i);
        printf("DROP %zu\n", i);
      } else if (!hit && E[i].t.kind != 1 && (E[i].w || (E[i].pb < 0 && E[i].t.u1 - E[i].t.u0 > SPM))) {
        split(i);
        sp++;
        printf("SPLIT %zu\n", i);
      }
    }
    int left = 0;
    for (char x : dead) left += !x;
    printf("nested round %d: dropped %d, left %d, work limit reached %d, %.1f s\n", rd, kill, left, lim, T());
    if (!left || (!kill && !lim && !sp)) break;
  }
  setA();
  GEN = true;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
  NB = 5;
  baseTR();
  int pay = 0, cl = 0, left = 0;
  set<int> pc;
  set<array<int, 3>> P;
  vector<It> v;
  CUR.clear();
  for (size_t i = 0; i < n; i++)
    if (!dead[i]) {
      left++;
      const Item &t = E[i].t;
      printf("LIVE %zu kind %d cu %d X %lld/%lld H %lld/%lld box %.9f %.9f %.9f %.9f\n", i, t.kind, t.cu, t.X.n, t.X.d, t.H.n, t.H.d, t.x.l, t.x.h,
             t.y.l, t.y.h);
      for (int s : {1, -1}) {
        if (E[i].w)
          pc.insert(t.cu);
        else if (E[i].pb >= 0)
          P.insert({E[i].pb, s, E[i].cap});
        else {
          It q;
          if (!aliveItem(t, s, q)) continue;
          int u = t.kind == 0 ? t.cu * 2 + (s > 0) : -1;
          int m = t.kind == 1 || E[i].cls ? 1 : t.kind == 0 ? 20 : 130;
          while (m--) v.push_back(q), CUR.push_back(u);
        }
      }
    }
  for (size_t i = 0; i < SCV.size(); i++) printf("CURVE %zu t %d c2 %lld r %lld\n", i, SCV[i].t, SCV[i].c2, SCV[i].r);
  for (int s : LCU)
    if (!SCV[s].t || pc.count(s)) pay += wcost(s);
  cl = greedy(v, 0);
  int p = pgroups(P);
  int J = nearJ({});
  printf("ELIM A %lld%lld%lld%lld%lld: places left %d; 5 + paid %d + groups %d + classes %d + near and far points %d = %d\n", A[0], A[1], A[2], A[3],
         A[4], left, pay, p, cl, J, 5 + pay + p + cl + J);
  return 0;
}

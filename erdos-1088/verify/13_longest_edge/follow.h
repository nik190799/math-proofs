// Test (compile shared_radius.cpp with -DTEST):  test SEED SECONDS SETS RULE.  A pair a, b at the largest distance of a known tame set (or of a subset)
// and a pair c, d as in one of the charts are chosen, the set is thinned until it obeys the caps and the forbidden radii, and a random box around the
// position of (c,d) is taken.  The other points are followed: every point must have a cell and a type, every pair must be accepted by together().
// Then the whole search is made with the target equal to the number of these points; the box must stay open.
// RULE 0: the true rules; 1: |pq| is never one of the numbers |pX|, |qX|; 2: |pc| = |qd| never; 3: |pq| = |ab| never; 4: a disc counts nothing.
// Exit status 0: nothing lost and no box closed.  With a wrong rule the exit status must be 1.
long levels = 0, npoint = 0, npair = 0, lostp = 0, lostq = 0;
static double ds(Pt p, Pt q) { return hypot(p.x - q.x, p.y - q.y); }
static bool eqd(double x, double y) { return fabs(x - y) < 1e-7; }
static bool isF(Pt p) {
  double u = ds(p, {0, 0}), v = ds(p, {1, 0});
  return u > .0625 && v > .0625 && !eqd(u, v) && !eqd(u, 1) && !eqd(v, 1);
}
// Version W: env WT = radius (in 2^-20) of W used when the sets are thinned, env WNUM = radius used by the program; WNUM < WT is a planted error.
static double WT = 0;
static int inW(Pt p) { return ds(p, {.5, .8660254037844386}) <= WT ? 1 : ds(p, {.5, -.8660254037844386}) <= WT ? -1 : 0; }
long exempt = 0;
static bool isU(Pt p) { return ds(p, {.5, 0}) <= .04; }
static void follow(vector<Cell> &C) {
  double L[6];
  fill(L, L + 6, -1.);
  static Pair c; // only for the true partition of the base distances
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < i; j++) {
      double z = ds(TB[i], TB[j]), &x = L[bl[i][j]];
      if (x < 0)
        x = z;
      else if (!eqd(x, z))
        return;
    }
  for (int i = 0; i < NL; i++)
    for (int j = 0; j < i; j++)
      if (eqd(L[i], L[j])) return;
  levels++;
  vector<pair<int, Type>> f;
  for (auto &p : TP) {
    signed char l[4];
    int nx = NL, k = -1, hit = -1;
    npoint++;
    for (int X = 0; X < 4; X++) {
      double z = ds(p, TB[X]);
      int g = -1;
      for (int i = 0; i < NL; i++)
        if (eqd(z, L[i])) g = i;
      for (int Y = 0; Y < X && g < 0; Y++)
        if (eqd(ds(p, TB[Y]), z)) g = l[Y];
      l[X] = g < 0 ? nx++ : g;
    }
    for (int q = 0; q < 12 && k < 0; q++)
      if (on(CU[q], l)) k = q;
    if (k < 0) {
      lostp++;
      continue;
    }
    const Curve &u = CU[k];
    Pt v = TB[u.Y], w = TB[u.Z];
    double dx = w.x - v.x, dy = w.y - v.y, s;
    if (u.X >= 0) {
      Pt o = TB[u.X];
      s = atan2(dx * (p.y - o.y) - dy * (p.x - o.x), dx * (p.x - o.x) + dy * (p.y - o.y));
    } else
      s = (-(p.x - (v.x + w.x) / 2) * dy + (p.y - (v.y + w.y) / 2) * dx) / (dx * dx + dy * dy);
    Type t;
    for (size_t i = 0; i < C.size() && hit < 0; i++)
      if (C[i].k == k && fabs(s - C[i].t) <= C[i].h + 1e-9)
        for (auto &y : C[i].ty)
          if (!memcmp(y.l, l, 4)) hit = i, t = y;
    if (hit < 0)
      lostp++;
    else
      f.push_back({hit, t});
  }
  for (size_t i = 0; i < f.size(); i++)
    for (size_t j = i + 1; j < f.size(); j++) {
      prepare(C[f[i].first], C[f[j].first], c);
      npair++;
      if (c.dead || !together(c, f[i].second, f[j].second)) lostq++;
    }
}
int main(int argc, char **argv) {
  init();
  mt19937_64 rng(atoi(argv[1]));
  double T = atof(argv[2]);
  RULE = atoi(argv[4]);
  if (getenv("WT")) WT = atof(getenv("WT")) / 1048576.;
  if (getenv("WNUM")) WNUM = atoi(getenv("WNUM"));
  OMG2 = (WNUM / 1048576.) * (WNUM / 1048576.);
  vector<vector<Pt>> sets;
  ifstream in(argv[3]);
  string line;
  while (getline(in, line)) {
    istringstream s(line);
    int k;
    s >> k;
    vector<Pt> v(k);
    for (auto &p : v) s >> p.x >> p.y;
    sets.push_back(v);
  }
  auto U = [&]() { return rng() / 18446744073709551616.; };
  long boxes = 0, wrong = 0, most = 0, bych[6] = {0, 0, 0, 0, 0, 0};
  set<int> used;
  double t0 = now();
  NODES = 100000000;
  if (sets.empty()) {
    puts("no sets");
    return 2;
  }
  while (now() - t0 < T) {
    int si = rng() % sets.size();
    auto S = sets[si];
    double D = 0;
    for (auto p : S)
      for (auto q : S) D = max(D, ds(p, q));
    int i = rng() % S.size(), j = rng() % S.size();
    if (i == j) continue;
    if (rng() % 3) {
      double e = ds(S[i], S[j]);
      vector<Pt> V;
      for (auto p : S) {
        bool far = false;
        for (auto q : V) far |= ds(p, q) > e + 1e-9;
        if (ds(p, S[i]) <= e + 1e-9 && ds(p, S[j]) <= e + 1e-9 && !far) V.push_back(p);
      }
      Pt a = S[i], b = S[j];
      S = V;
      i = j = -1;
      for (size_t k = 0; k < S.size(); k++) {
        if (ds(S[k], a) < 1e-9) i = k;
        if (ds(S[k], b) < 1e-9) j = k;
      }
      if (i < 0 || j < 0) continue;
      D = e;
    } // also subsets whose largest distance is not that of the set
    if (!eqd(ds(S[i], S[j]), D)) continue;
    Pt a = S[i], b = S[j];
    double ux = (b.x - a.x) / D / D, uy = (b.y - a.y) / D / D, fl = rng() % 2 ? 1 : -1;
    vector<Pt> R;
    for (size_t k = 0; k < S.size(); k++)
      if ((int)k != i && (int)k != j) {
        Pt p = {S[k].x - a.x, S[k].y - a.y};
        R.push_back({p.x * ux + p.y * uy, fl * (p.y * ux - p.x * uy)});
      }
    shuffle(R.begin(), R.end(), rng);
    int c = -1, d = -1;
    CHART = PAIRF ? 1 + rng() % 2 : 4 + rng() % 2;
    const Pt O{0, 0}, E{1, 0};
    for (size_t x = 0; x < R.size() && c < 0; x++)
      for (size_t y = 0; y < R.size() && c < 0; y++)
        if (x != y && isF(R[x]) && isF(R[y]) && !(isU(R[x]) && isU(R[y])) && (CHART < 4 ? eqd(ds(R[x], O), ds(R[y], CHART == 1 ? O : E)) : eqd(ds(R[x], R[y]), CHART == 4 ? ds(R[x], O) : 1))) c = x, d = y;
    if (c < 0) continue;
    TB = {O, E, R[c], R[d]};
    double r = ds(R[c], O), v[3];
    if (CHART == 1) {
      double x = atan2(R[c].y, R[c].x), y = atan2(R[d].y, R[d].x);
      v[0] = r;
      v[1] = (x + y) / 2;
      v[2] = (x - y) / 2;
      if (v[2] < 0 || v[1] < -1e-12) continue;
    } else if (CHART >= 4) {
      v[0] = r;
      v[1] = atan2(R[c].y, R[c].x);
      v[2] = atan2(R[d].y - R[c].y, R[d].x - R[c].x);
      if (v[1] < -1e-12) continue;
    } else if (CHART == 2) {
      v[0] = r;
      v[1] = atan2(R[c].y, R[c].x);
      v[2] = atan2(R[d].y, 1 - R[d].x);
    } else {
      v[0] = R[c].y;
      v[2] = ds(R[c], R[d]);
      v[1] = atan2(R[d].y - R[c].y, R[d].x - R[c].x);
      if (v[1] < 0) continue;
    }
    // thin the set until it obeys the caps, the disc lemma excepted, and the bans
    auto banned0 = [&](Pt p, Pt q) {
      if (!isF(p) || !isF(q)) return false;
      if (!ORD.empty() && CHART == 4) {
        double e = ds(p, q), R[4] = {ds(p, O), ds(p, E), ds(q, O), ds(q, E)};
        coin_set(r, r);
        for (double x : R) if (eqd(x, e)) for (auto &z : COIN) if (e > z.first + 1e-7 && e < z.second - 1e-7) return true;
        return false;
      }
      if (NOBAN && !PAIRF) return false;
      if (PAIRF) {
        double pa = ds(p, O), pb = ds(p, E), qa = ds(q, O), qb = ds(q, E), e = ds(p, q);
        bool sh = eqd(pa, qa) || eqd(pa, qb) || eqd(pb, qa) || eqd(pb, qb), D1 = eqd(e, 1);
        if (eqd(e, pa) || eqd(e, pb) || eqd(e, qa) || eqd(e, qb)) return true;
        if (PAIRF & 4) return (!sh && !D1) || (PAIRF & 2 && e > ds(TB[2], TB[3]) + 1e-7 && (sh || !D1));
        if (!sh) return true;
        return D1 || (PAIRF & 2 && e > ds(TB[2], TB[3]) + 1e-7);
      }
      for (int X = 0; X < 2; X++)
        for (int Y = 0; Y < 2; Y++) {
          double z = ds(p, TB[X]);
          if (eqd(z, ds(q, TB[Y]))) {
            if (CHART > 1 && X != Y && z > r + 1e-7 && inW(p) && inW(p) == inW(q)) { exempt++; continue; }
            if (CHART == 1 ? X == Y && z > r + 1e-7 : X == Y || z > r + 1e-7) return true;
          }
        }
      return false;
    };
    vector<Pt> G = TB;
    if (banned0(TB[2], TB[3])) continue;
    if (PAIRF && ds(TB[2], TB[3]) < MINCD + 1e-6) continue;
    TP.clear();
    for (size_t k = 0; k < R.size(); k++)
      if ((int)k != c && (int)k != d) {
        G.push_back(R[k]);
        bool ok = true;
        int n1 = 0;
        for (size_t q = 2; q + 1 < G.size(); q++) ok &= !banned0(G[q], R[k]);
        for (size_t q = 2; q < G.size(); q++) n1 += eqd(ds(G[q], O), 1) || eqd(ds(G[q], E), 1);
        ok &= n1 <= 2;
        for (auto &x : G)
          for (auto &y : G) {
            int nb = 0, nc = 0;
            double z = ds(x, y);
            if (z < 1e-9) continue;
            for (auto &w : G) nb += eqd(ds(w, x), ds(w, y)), nc += eqd(ds(w, x), z);
            bool ab = ds(x, O) < 1e-9 || ds(x, E) < 1e-9;
            if (nb > 3 || nc > (ab || z > .57736 ? 3 : 4)) ok = false;
          }
        if (ok)
          TP.push_back(R[k]);
        else
          G.pop_back();
      }
    if (TP.empty()) continue;
    Box q;
    double w = pow(2, -4 - 7 * U());
    long h = w * ONE;
    for (int k = 0; k < 3; k++) {
      long x = v[k] * ONE - h * (.02 + .96 * U());
      q.a[2 * k] = x;
      q.a[2 * k + 1] = x + h;
    }
    if (CHART == 1) {
      q.a[2] = max(q.a[2], 0L);
      q.a[4] = max(q.a[4], 0L);
      
      if (rng() % 2) {
        q.a[2] = max(0L, (long)(v[1] * ONE) - h);
        q.a[3] = q.a[2] + h + 1;
      }
      if (v[1] < 1e-9) q.a[2] = 0, q.a[3] = h;
    }
    if (CHART == 3 && q.a[4] < 0) q.a[4] = 0;
    if (q.a[0] <= 0 || (q.a[0] > v[0] * ONE)) continue;
    boxes++;
    bych[CHART]++;
    used.insert(si);
    most = max(most, (long)TP.size());
    if (closed(q, TP.size(), 10) && WHY == 'C') {
      wrong++;
      if (wrong < 4) printf("wrong: chart %d set %d points %zu box %g\n", CHART, si, TP.size(), w);
    }
  }
  printf("rule %d boxes %ld (P %ld, P2 %ld, P2 near %ld) sets %zu, at most %ld further points; levels %ld points %ld lost %ld, pairs %ld lost %ld, "
         "boxes wrongly closed %ld; exempt pairs met %ld\n",
         RULE, boxes, bych[1], bych[2], bych[3], used.size(), most, levels, npoint, lostp, npair, lostq, wrong, exempt);
  return lostp || lostq || wrong;
}

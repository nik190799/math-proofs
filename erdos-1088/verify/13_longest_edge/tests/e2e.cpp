// e2e.cpp: end-to-end control with the constants of Claim C15 for |S| = 15: factor 23 (rule SMALL), 1/46, |cd| > .0217, unions of discs, caps of Lemma 58(d), artificial refuted vectors. See mk_e2e.sh.
// End-to-end falsifier for the box search of edge_search.cpp: artificial point sets in a RELAXED sense.
// The copy of the program is patched so that together() is always true (every pair of vertices is joined).  Then for a box the program may use only:
// types of single points (tame with every three base points, normal rule, forbidden radii with c, d), curve caps, disc caps, SMALL {X,Y,p}, FOUR, FIVE.
// For a random position of (c,d) all points on a curve of abc and a curve of abd are computed here (own code), and a random large subset that obeys exactly
// these constraints is built.  closed(box, size of the subset) must be false.  usage: e2e SEED N MODE  (MODE 0 random charts, 1 near the y* box; +10: only sets with 4 or 5 points in one of the discs)
#define main search_main
#include SRC
#undef main
struct Q { double x, y; };
static double D(Q p, Q q) { return hypot(p.x - q.x, p.y - q.y); }
static const double TOL = getenv("PAIRS") ? 1e-12 : 1e-9; // with the pair rules 1e-9 is too coarse: near alpha = 0 distances that differ by 7e-10 were taken as equal, and a set that does not obey the rules was built
static bool eq(double x, double y) { return fabs(x - y) < TOL; }
static const double e36 = M_PI / 5, h3 = sqrt(3.) / 2, qq = (sqrt(3.) - 1) / 2; // own list of the patterns, checked against the program's by the test
static const vector<vector<Q>> PT33 = {{{0,0},{1,0},{.25*(3-sqrt(5.)),sin(e36)},{.25*(1+sqrt(5.)),sin(e36)},{.5,-tan(e36)/2},{.5,tan(e36/2)/2}}, {{0,0},{1,0},{.5,sqrt(1/12.)},{.5,-sqrt(1/12.)},{.5,0}},
 {{0,0},{1,0},{.5,0},{.25,h3/2},{.75,h3/2},{.25,-h3/2},{.75,-h3/2}}, {{0,0},{1,0},{.5,0},{.25,h3/2},{.75,h3/2},{.5,h3}}, {{0,0},{1,0},{.2,0},{.4,0},{.6,0},{.8,0}}, {{0,0},{1,0},{1/3.,0},{2/3.,0}},
 {{0,0},{1,0},{.5,0},{.5,.5},{.5,-.5},{.5-qq/2,qq/2},{.5+qq/2,qq/2},{.5-qq/2,-qq/2},{.5+qq/2,-qq/2}}, {{0,0},{1,0},{0.5,-0.36327126400268},{0.809016994374947,0.587785252292473},{0.190983005625053,0.587785252292473},{0.690983005625053,0.224513988289793},{0.5,0.36327126400268},{0.309016994374947,0.224513988289793},{0.381966011250105,-2.77555756156289e-17},{0.618033988749895,-2.77555756156289e-17},{0.5,0.162459848116453}},
 {{0,0},{1,0},{.5,1-h3},{.5,h3-1},{1-h3,.5},{1-h3,-.5},{.5,h3},{h3,.5},{(3-2*h3)/2,qq},{(3-2*h3)/2,-qq}}};
static const int NPAT = 9; // P, R, Ta, Tb, L5, L3, Q, PG, H
static Q BB[4]; static vector<Q> SET; static double RC; static bool VOID;
static const double e0 = .0555, FLO = getenv("FLO") ? atof(getenv("FLO")) : -4;
// my own statement of the disc rules for centre M; true = obeyed
static int capT(Q M, double e) { double D0 = 0; for (int X = 0; X < 4; X++) D0 = max(D0, D(BB[X], M)); return 17 * e < D0 ? 5 : e <= .0555 || 9 * e < D0 ? 6 : 3 * e < D0 ? 7 : 99; }
static bool disc_ok(Q M, double e, const vector<Q> &P, int *big = nullptr) {
  vector<Q> all(BB, BB + 4); all.insert(all.end(), P.begin(), P.end());
  int N = 0; for (auto &p : all) N += D(p, M) <= e + 1e-9; if (big) *big = max(*big, N);
  int far = 0; for (int X = 0; X < 4; X++) far += D(BB[X], M) > 3 * e + 1e-9; if (N > capT(M, e)) return false; if (N < 4) return true;
  for (int X = 0; X < 4; X++) for (size_t j = X + 1; j < all.size(); j++) { // one of the two is a base point
    double z = D(BB[X], M), w = D(all[j], M), t = D(BB[X], all[j]);
    if (z <= 3 * e || w <= 3 * e) continue;
    if (t > 2 * e && fabs(z - w) > 2 * e && fabs(z - t) > e && fabs(w - t) > e) return false; }
  return true;
}
static const int MM[NPAT] = {10, 12, 13, 13, 10, 10, 12, 11, 12}; static bool un_ok(const vector<Q> &P) { // union caps of Lemma 60, own statement, all four images, radius .0236 for all patterns
  vector<Q> all(BB, BB + 4); all.insert(all.end(), P.begin(), P.end());
  for (int k = 0; k < NPAT; k++) for (int sg = 0; sg < 4; sg++) { int c = 0; for (auto &p : all) { bool in = false; for (auto &z : PT33[k]) in |= D(p, {sg > 1 ? 1 - z.x : z.x, sg % 2 ? -z.y : z.y}) <= .0236; c += in; } if (c > MM[k]) return false; }
  return true; }
static int inD(Q M) { int c = 0; for (int i = 0; i < 4; i++) c += D(BB[i], M) <= e0 + 1e-9; for (auto &p : SET) c += D(p, M) <= e0 + 1e-9; return c; }
extern "C" void hook() { for (auto &g : CG) for (auto &h : CG) if (g.kind == 3 && h.kind == 3 && hypot(g.u - h.u, g.v - h.v) > .36 && inD({g.u, g.v}) >= 5 && inD({h.u, h.v}) >= 4) VOID = true;
  for (auto &g : CG) if (g.kind == 3 && !disc_ok({g.u, g.v}, g.eta, SET)) VOID = true; }
static bool tiers(Q M, const vector<Q> &P) { double D0 = 0; for (int X = 0; X < 4; X++) D0 = max(D0, D(BB[X], M)); for (double q : {17., 9., 3.}) if (!disc_ok(M, min(.34, D0 / q) * .9999, P)) return false; return true; }
static int fill_(const array<double, 2> &m, double R) { int c = 0; for (int i = 0; i < 4; i++) c += D(BB[i], {m[0], m[1]}) <= R; for (auto &p : SET) c += D(p, {m[0], m[1]}) <= R; return c; }
static bool filled(double R, const vector<array<double, 2>> &M, const vector<int> &v) { for (int im = 0; im < 4; im++) { bool f = true; for (size_t i = 0; i < v.size(); i++) f = f && fill_({im & 2 ? 1 - M[i][0] : M[i][0], im & 1 ? -M[i][1] : M[i][1]}, R) >= v[i]; if (f) return true; } return false; }
static long OR = 0, OY = 0, OS = 0, OSY = 0; static bool o_vec(double R, const vector<array<double, 2>> &M, const vector<int> &v) { OR++; if (filled(R, M, v)) return false; OY++; return true; }
static void hookP(const vector<array<double, 2>> &M, double R) { for (auto &m : M) if (!disc_ok({m[0], m[1]}, R, SET)) VOID = true; }
static void o_set(vector<Nogood> &rep) { OS++; for (double R : {.0555, .028, .0108, .005, .002}) { vector<array<double, 2>> M; vector<int> v; bool ok = true; vector<P> z(B, B + 4); for (int x : STK) z.push_back((*DC)[(*DCI)[x]].p);
    for (auto &p : z) { double x = p.x.x[0], y = p.y.x[0], e = spread(p); bool h = false; for (size_t i = 0; i < M.size() && !h; i++) if (hypot(x - M[i][0], y - M[i][1]) + e < .98 * R) v[i]++, h = true;
      if (!h) { array<double, 2> c{round(x * 1e4) / 1e4, round(y * 1e4) / 1e4}; if (hypot(x - c[0], y - c[1]) + e >= .98 * R) ok = false; for (auto &m : M) if (hypot(c[0] - m[0], c[1] - m[1]) <= 2.05 * R) ok = false; if (!ok) break; M.push_back(c); v.push_back(1); } }
    if (!ok || filled(R, M, v)) continue; Nogood g; g.R = R; g.M = M; g.v = v; rep.push_back(g); OSY++; return; } }
static bool curves_ok(const vector<Q> &P) {
  vector<Q> all(BB, BB + 4); all.insert(all.end(), P.begin(), P.end());
  for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { int k = 0; for (auto &p : all) k += eq(D(p, BB[i]), D(p, BB[j])); if (k > 3) return false; }
  int k = 0; for (size_t i = 2; i < all.size(); i++) k += eq(D(all[i], BB[0]), 1) || eq(D(all[i], BB[1]), 1); if (k > 2) return false;
  for (int X = 0; X < 4; X++) for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { double r = D(BB[i], BB[j]); if (X < 2 && eq(r, 1)) continue; int k = 0;
    for (auto &p : all) k += D(p, X[BB]) > 0 && eq(D(p, BB[X]), r); if (k > (X < 2 || r > 1 / sqrt(3.) - 1e-9 ? 3 : 4)) return false; }
  return true;
}
static bool isF(Q p) { double u = D(p, BB[0]), v = D(p, BB[1]); return u > 1 / 46. && v > 1 / 46. && !eq(u, v) && !eq(u, 1) && !eq(v, 1); }
static bool isU(Q p) { return D(p, {.5, 0}) <= .04; }
static double sec(int X) { double u[3]; int n = 0; for (int i = 0; i < 4; i++) if (i != X) u[n++] = D(BB[X], BB[i]); (void)u; return max(X == 0 ? 0. : D(BB[X], BB[0]), X == 1 ? 0. : D(BB[X], BB[1])); }
// my statement of COIN (chart 4) and (B') (charts 1, 2) for two different points of F
static bool pairF(Q p, Q q) {
  double e = D(p, q), R[4] = {D(p, BB[0]), D(p, BB[1]), D(q, BB[0]), D(q, BB[1])}; bool co = false; for (double x : R) co |= eq(x, e);
  if (CHART == 4) return !(co && e < RC - 1e-9);
  bool sh = eq(R[0], R[2]) || eq(R[0], R[3]) || eq(R[1], R[2]) || eq(R[1], R[3]); if (co || (!sh && !eq(e, 1))) return false;
  return !(sh && e > D(BB[2], BB[3]) + 1e-9);
}
static bool forb(int kind, double v, int top) { return false; // kind 0: first kind
  if (CHART > 1) return kind == 0 || v > RC + 1e-9;
  if (kind) return false; return top ? v < .9375 || v > RC + 1e-9 : v > RC + 1e-9 && v < .9375; }
static bool point_ok(Q p, int top) {
  double far[4]; for (int X = 0; X < 4; X++) { if (D(p, BB[X]) > 1 || D(p, BB[X]) < 1e-5) return false; far[X] = sec(X); }
  for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { double u = D(p, BB[i]), v = D(p, BB[j]), o = D(BB[i], BB[j]); // SMALL
    if (!eq(u, v) && !eq(u, o) && !eq(v, o) && max(u, max(v, o)) * 23 < max(far[i], far[j])) return false; }
  for (int o = 0; o < 4; o++) { int q[3], n = 0; for (int i = 0; i < 4; i++) if (i != o) q[n++] = i;
    double v[6] = {D(BB[q[0]], BB[q[1]]), D(BB[q[0]], BB[q[2]]), D(BB[q[1]], BB[q[2]]), D(p, BB[q[0]]), D(p, BB[q[1]]), D(p, BB[q[2]])}; bool r = false;
    for (int i = 0; i < 6; i++) for (int j = 0; j < i; j++) r |= eq(v[i], v[j]); if (!r) return false; }
  if (isF(p)) for (int j = 2; j < 4; j++) if (!pairF(p, BB[j])) return false;
  if (isF(p)) for (int j = 2; j < 4; j++) if (!(isU(p) && isU(BB[j]))) for (int X = 0; X < 2; X++) for (int k = 0; k < 2; k++)
    if (eq(D(p, BB[X]), D(BB[j], BB[k])) && forb(X != k, D(BB[j], BB[k]), top)) return false;
  return true;
}
static bool PAIRS = getenv("PAIRS");   // env PAIRS=1 (with the unpatched together()): any two points of the set must also obey the pair rules
static bool pair_ok(Q p, Q q, int top) {
  double e = D(p, q); if (e > 1) return false;
  for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { double v[6] = {D(BB[i], BB[j]), e, D(p, BB[i]), D(p, BB[j]), D(q, BB[i]), D(q, BB[j])}; bool r = false; for (int x = 0; x < 6; x++) for (int y = 0; y < x; y++) r |= eq(v[x], v[y]); if (!r) return false; }
  for (int X = 0; X < 4; X++) { double u = D(p, BB[X]), v = D(q, BB[X]); if (max(e, max(u, v)) * 23 < sec(X)) { if (!eq(u, v) && !eq(u, e) && !eq(v, e)) return false; } }
  if (isF(p) && isF(q) && !pairF(p, q)) return false;
  if (isF(p) && isF(q) && !(isU(p) && isU(q))) for (int X = 0; X < 2; X++) for (int Y = 0; Y < 2; Y++) if (eq(D(p, BB[X]), D(q, BB[Y])) && forb(X != Y, D(p, BB[X]), top)) return false;
  return true;
}
struct Cu { bool line; Q p; double r; Q n; };
static vector<Q> meet(const Cu &a, const Cu &b) {
  vector<Q> o;
  if (a.line && b.line) { double d = a.n.x * b.n.y - a.n.y * b.n.x; if (fabs(d) < 1e-9) return o; double s = a.n.x * a.p.x + a.n.y * a.p.y, t = b.n.x * b.p.x + b.n.y * b.p.y; o.push_back({(s * b.n.y - t * a.n.y) / d, (a.n.x * t - b.n.x * s) / d}); return o; }
  if (a.line) return meet(b, a);
  Q n, p; if (b.line) { n = b.n; double l = hypot(n.x, n.y); n.x /= l, n.y /= l; double h = (b.p.x - a.p.x) * n.x + (b.p.y - a.p.y) * n.y; p = {a.p.x + h * n.x, a.p.y + h * n.y}; if (fabs(h) >= a.r) return o; double s = sqrt(a.r * a.r - h * h); o.push_back({p.x - s * n.y, p.y + s * n.x}); o.push_back({p.x + s * n.y, p.y - s * n.x}); return o; }
  double d = D(a.p, b.p); if (d < 1e-9) return o; double h = (a.r * a.r - b.r * b.r + d * d) / (2 * d); Q u{(b.p.x - a.p.x) / d, (b.p.y - a.p.y) / d}; Cu l{true, {a.p.x + h * u.x, a.p.y + h * u.y}, 0, u}; return meet(a, l);
}
// env FILTER=1: only cells and types that carry a point of the set are kept (true partition of the base distances only), so a single wrong exclusion closes the box
static bool FILTER = getenv("FILTER"); static double EE[3]; static long lostpt = 0, kept = 0;
static double evalA(const A &a) { return a.x[0] + a.x[1] * EE[0] + a.x[2] * EE[1] + a.x[3] * EE[2]; }
#ifdef VARIANT
static double VV[3];
#endif
extern "C" void hookC(vector<Cell> &C) {
#ifdef VARIANT
  { long double u[3], y[3]; for (int i = 0; i < 3; i++) y[i] = u[i] = VV[i] * ONE - (XF.on ? XF.x0[i] : 0); if (XF.on) for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (j != i) y[i] -= XF.T[i][j] * u[j];
    bool in = true; for (int i = 0; i < 3; i++) { EE[i] = (2 * y[i] - CURB.a[2 * i] - CURB.a[2 * i + 1]) / (CURB.a[2 * i + 1] - CURB.a[2 * i]); in &= fabs(EE[i]) <= 1 + 1e-6; } if (!in) { C.clear(); return; } }
#endif
  if (!FILTER) return;
  double L[6]; fill(L, L + 6, -1.); bool tr = true;
  for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { double z = D(BB[i], BB[j]), &x = L[bl[i][j]]; if (x < 0) x = z; else if (!eq(x, z)) tr = false; }
  for (int i = 0; i < NL; i++) for (int j = 0; j < i; j++) if (eq(L[i], L[j])) tr = false;
  if (!tr) { C.clear(); return; }
  vector<Cell> Z; vector<vector<Type>> ty(C.size());
  for (auto &p : SET) {
    signed char l[4]; int nx = NL; bool hit = false;
    for (int X = 0; X < 4; X++) { double z = D(p, BB[X]); int g = -1; for (int i = 0; i < NL; i++) if (eq(z, L[i])) g = i; for (int Y = 0; Y < X && g < 0; Y++) if (eq(D(p, BB[Y]), z)) g = l[Y]; l[X] = g < 0 ? nx++ : g; }
    for (size_t i = 0; i < C.size(); i++)  /* keep ALL cells that may carry p: a neighbour can match within its remainder */ for (auto &y : C[i].ty) if (!memcmp(y.l, l, 4)) { // does the cell contain p for this position of the base?
      double rx[2]; A c[2] = {C[i].p.x, C[i].p.y}; double num = 0, den = 0, q[2] = {p.x, p.y}, R0 = 0;
      for (int k = 0; k < 2; k++) { rx[k] = q[k] - c[k].x[0]; for (int j = 0; j < 3; j++) rx[k] -= c[k].x[1 + j] * EE[j]; num += rx[k] * c[k].x[4], den += c[k].x[4] * c[k].x[4]; }
      double e3 = den > 0 ? max(-1., min(1., num / den)) : 0; bool in = hypot(rx[0] - e3 * c[0].x[4], rx[1] - e3 * c[1].x[4]) <= hypot(c[0].x[6], c[1].x[6]) + 1e-9; // L2 projection
      if (in) { bool h = false; for (auto &z : ty[i]) h |= !memcmp(z.l, l, 4); if (!h) ty[i].push_back(y); hit = true; break; } }
    if (hit) kept++; else { lostpt++; if (getenv("SHOW") && lostpt < 6) { double md = 9; for (auto &z : C) md = min(md, hypot(z.p.x.x[0] - p.x, z.p.y.x[0] - p.y));
      printf("lost p (%.9f,%.9f) labels %d %d %d %d dist %.6f %.6f %.6f %.6f | NL %d L", p.x, p.y, l[0], l[1], l[2], l[3], D(p,BB[0]), D(p,BB[1]), D(p,BB[2]), D(p,BB[3]), NL); for (int i = 0; i < NL; i++) printf(" %.6f", L[i]); printf(" | cells %zu nearest %.1e; c (%.6f,%.6f) d (%.6f,%.6f)\n", C.size(), md, BB[2].x, BB[2].y, BB[3].x, BB[3].y);
      printf("  box e = %.4f %.4f %.4f; base error c %.1e %.1e (R %.1e) d %.1e %.1e\n", EE[0], EE[1], EE[2], BB[2].x - evalA(B[2].x), BB[2].y - evalA(B[2].y), B[2].x.x[6], BB[3].x - evalA(B[3].x), BB[3].y - evalA(B[3].y));
      for (auto &z : C) { double dx = p.x - evalA(z.p.x), dy = p.y - evalA(z.p.y), tt = hypot(z.p.x.x[4], z.p.y.x[4]); if (hypot(dx, dy) < tt + z.p.x.x[6] + z.p.y.x[6]) { printf("   cell curve %d (X%d Y%d Z%d l%d) dx %.2e %.2e lin %.2e %.2e R %.1e %.1e types", z.k, CU[z.k].X, CU[z.k].Y, CU[z.k].Z, CU[z.k].l, dx, dy, z.p.x.x[4], z.p.y.x[4], z.p.x.x[6], z.p.y.x[6]); for (auto &y : z.ty) printf(" %d%d%d%d", y.l[0], y.l[1], y.l[2], y.l[3]); puts(""); } } } }
  }
  for (size_t i = 0; i < C.size(); i++) if (!ty[i].empty()) { Cell z = C[i]; z.ty = ty[i]; Z.push_back(z); }
  C.swap(Z);
}
int main(int ac, char **av) {
  mt19937 g(atoi(av[1])); int NT = atoi(av[2]), mode = atoi(av[3]); long n7 = 0, spb = 0, spin = 0; map<int, int> chn; bool needbig = mode >= 10; mode %= 10; init(); auto R = [&](double a, double b) { return uniform_real_distribution<double>(a, b)(g); };
  long done = 0, bad = 0, voids = 0, s16 = 0, n4 = 0, n5 = 0, tries = 0, slow = 0; map<int, int> hist;
  while (done < NT && tries < 3000000) {
    tries++; { static const int ch[4] = {4, 4, 1, 2}; const char *oc = getenv("CH"); CHART = oc ? atoi(oc) : ch[g() % 4]; } PAIRF = CHART == 4 ? 0 : 7; MINCD = CHART == 4 ? 0 : .0217; double v[3]; bool spec = g() % 4;
    static const double SR[16] = {.5773502691896258, .5, .6180339887498949, .5257311121180336, .3819660112501051, .7071067811865476, .8660254037844386, .2886751345948129, .5176380902050415, .7653668647301796, .25, .3249196962329063, .8506508083520399, .3568220897730899, .4450418679126287, .2679491924311227};
    double sr = SR[g() % 16]; auto sa = [&]() { static const int st[5] = {15, 18, 12, 20, 30}; int s = st[g() % 5]; return s * (double)(int)(g() % (180 / s)) * M_PI / 180; }; int sp = g() % 4;
    if (CHART == 1) { v[0] = R(.0218, 1), v[1] = g() % 3 ? R(0, 1.4) : 0, v[2] = g() % 3 ? R(.01, 1.4) : R(.001, .05); }
    if (CHART == 2) { v[0] = R(.0218, 1), v[1] = R(0, 1.4), v[2] = R(-v[1], v[1]); }
    if (CHART == 4) { v[0] = R(.0218, 1), v[1] = R(0, 1.56), v[2] = R(-3.14, 3.14); if (spec) { v[0] = sr; v[1] = fmod(sa(), M_PI / 2); v[2] = sa() * (g() % 2 ? 1 : -1); if (g() % 4 == 0) v[1] = acos(min(1., v[0] / 2)) ; if (g() % 5 == 0) v[1] = acos(min(1., .5 / v[0] + (v[0] > .5 ? 0 : 0))); } if (getenv("SMR")) { v[0] = R(.0417, .08); if (g() % 2) v[2] = v[1] + (g() % 2 ? 1 : -1) * (M_PI - M_PI / 3); if (v[2] > 3.15) v[2] -= 2 * M_PI; }
      if (getenv("SPT")) { int k = g() % NPAT; auto &WW = PT33[k]; Q c = WW[2 + g() % (WW.size() - 2)], d = WW[2 + g() % (WW.size() - 2)];
        double sg = c.y < -1e-9 || (fabs(c.y) < 1e-9 && g() % 2) ? -1 : 1; c.y *= sg, d.y *= sg; if (D(c, d) < 1e-6) continue; double e = g() % 3 ? 0 : R(-.003, .003), l = D(c, {0, 0});
        v[1] = atan2(c.y, c.x) ; if (g() % 3 == 0) v[1] = fabs(v[1] + R(-.004, .004)); v[2] = atan2(d.y - c.y, d.x - c.x) + (g() % 3 ? 0 : R(-.004, .004)); v[0] = l + e; if (!eq(l, D(c, d)) || fabs(v[2]) > 3.15) continue; }
#ifdef VARIANT
      if (getenv("NR")) { double r = .5773502691896258 + R(-.006, .006), al = acos(.75 * r + .25 / r); v[0] = r, v[1] = al, v[2] = atan2(-2 * r * sin(al), 1 - 2 * r * cos(al)); } if (!(v[1] >= 0)) continue; }
#else
      if (!(v[1] >= 0)) continue; }
#endif
    if (getenv("FACE")) { if (CHART == 2) { v[0] = R(.0218, atof(getenv("FACE"))); v[1] = pow(10, R(FLO, -2)); v[2] = (g() % 2 ? 1 : -1) * R(.1, 1) * v[1]; } else if (CHART == 4) { v[0] = R(.0218, atof(getenv("FACE"))); v[1] = pow(10, R(FLO, -2)); v[2] = R(-1, 1) * pow(10, R(FLO, -2)); } } // c, d nearly on ab
    if (CHART < 3 && spec) { v[0] = sr; v[1] = fmod(sa(), M_PI / 2); v[2] = fmod(sa(), M_PI / 2) * (CHART == 2 && g() % 2 ? -1 : 1); if (CHART == 2 && fabs(v[2]) > v[1]) continue; }
    if (CHART == 3) { v[0] = mode || sp == 0 ? R(.85, .866) : R(-.03, .86), v[1] = sp == 1 ? 3.141592653589793 : sp == 2 ? 0 : R(0, 3.14), v[2] = R(.0005, .03); if (mode) v[1] = R(3.0, 3.1415), v[2] = R(.0002, .005); }
    BB[0] = {0, 0}, BB[1] = {1, 0};
    if (CHART == 1) BB[2] = {v[0] * cos(v[1] + v[2]), v[0] * sin(v[1] + v[2])}, BB[3] = {v[0] * cos(v[1] - v[2]), v[0] * sin(v[1] - v[2])}, RC = v[0];
    if (CHART == 2) BB[2] = {v[0] * cos(v[1]), v[0] * sin(v[1])}, BB[3] = {1 - v[0] * cos(v[2]), v[0] * sin(v[2])}, RC = v[0];
    if (CHART == 3) { double u = v[2] * (v[2] - cos(v[1]) + 2 * v[0] * sin(v[1])) / (2 - 2 * v[2] * cos(v[1])); BB[2] = {.5 + u, v[0]}; BB[3] = {BB[2].x + v[2] * cos(v[1]), BB[2].y + v[2] * sin(v[1])}; RC = D(BB[2], BB[0]); }
    if (CHART == 4) RC = v[0], BB[2] = {v[0] * cos(v[1]), v[0] * sin(v[1])}, BB[3] = {BB[2].x + v[0] * cos(v[2]), BB[2].y + v[0] * sin(v[2])};
    int top = 0; bool ok = true; if (CHART < 3 && (D(BB[2], BB[3]) < .0218 || !pairF(BB[2], BB[3]))) continue; if (CHART == 4 && !pairF(BB[2], BB[3])) continue;
    for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) ok &= D(BB[i], BB[j]) <= 1; if (!ok || !isF(BB[2]) || !isF(BB[3])) continue;
    { double c[2] = {D(BB[2], BB[0]), D(BB[2], BB[1])}, d[2] = {D(BB[3], BB[0]), D(BB[3], BB[1])}; for (int X = 0; X < 2; X++) for (int Y = 0; Y < 2; Y++) if (eq(c[X], d[Y]) && forb(X != Y, c[X], top)) ok = false; }
    if (!ok || !curves_ok({})) continue;
    vector<Cu> A[2]; for (int z = 0; z < 2; z++) { Q T[3] = {BB[0], BB[1], BB[2 + z]}; for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) { A[z].push_back({true, {(T[i].x + T[j].x) / 2, (T[i].y + T[j].y) / 2}, 0, {T[j].x - T[i].x, T[j].y - T[i].y}}); for (int k = 0; k < 3; k++) A[z].push_back({false, T[k], D(T[i], T[j]), {}}); } }
    vector<Q> cand; auto add = [&](Q p) { if (!point_ok(p, top)) return; for (auto &q : cand) if (D(p, q) < 1e-6) return; cand.push_back(p); };
    for (auto &a : A[0]) for (auto &b : A[1]) { bool sameC = a.line == b.line && (a.line ? fabs(a.n.x * b.n.y - a.n.y * b.n.x) < 1e-9 && fabs((a.p.x - b.p.x) * a.n.x + (a.p.y - b.p.y) * a.n.y) < 1e-9 : D(a.p, b.p) < 1e-9 && eq(a.r, b.r));
      if (!sameC) for (auto &p : meet(a, b)) add(p);
      else for (int i = 0; i < 12; i++) { double t = R(0, 6.2832); if (a.line) { double l = hypot(a.n.x, a.n.y), s = i % 2 ? R(-1, 1) : R(-.06, .06) + (i % 4 ? .2887 : .5767); add({a.p.x - s * a.n.y / l, a.p.y + s * a.n.x / l}); } else { if (i % 2) { Q M{.5, .2887}; t = atan2(M.y - a.p.y, M.x - a.p.x) + R(-.1, .1); } add({a.p.x + a.r * cos(t), a.p.y + a.r * sin(t)}); } } }
    // random maximal subset; several restarts, first a cluster is favoured
    vector<Q> best; for (int rs = 0; rs < 30; rs++) { vector<Q> s; shuffle(cand.begin(), cand.end(), g); vector<Q> o = cand; if (!o.empty() && rs % 2) { Q M = o[0]; stable_sort(o.begin(), o.end(), [&](Q p, Q q) { return (D(p, M) > e0) < (D(q, M) > e0); }); }
      for (auto &p : o) { bool k = true; for (auto &q : s) k &= D(p, q) <= 1 - 1e-9; if (PAIRS) for (auto &q : s) k = k && pair_ok(p, q, top); if (!k) continue; s.push_back(p); k = curves_ok(s) && un_ok(s); for (int i = 0; k && i < NFIXED; i++) k = disc_ok({FIXED[i][0], FIXED[i][1]}, e0, s); for (int i = 0; k && i < 4; i++) for (int j = 0; k && j < i; j++) if (D(BB[i], BB[j]) < 2 * e0) k = disc_ok({(BB[i].x + BB[j].x) / 2, (BB[i].y + BB[j].y) / 2}, e0, s); /* midpoint discs */ for (auto &q : s) if (k) k = disc_ok(q, e0, s) && tiers(q, s); for (int i = 0; k && i < 4; i++) k = tiers(BB[i], s); if (k) k = tiers({.5, 0}, s); if (!k) s.pop_back(); }
      bool k = true; for (auto &q : s) k &= disc_ok(q, e0, s); if (k && s.size() > best.size()) best = s; }
    if ((int)best.size() < (PAIRS ? 3 : 4)) continue; SET = best;
    int big = 0; for (auto &q : SET) disc_ok(q, e0, SET, &big); for (int i = 0; i < NFIXED; i++) disc_ok({FIXED[i][0], FIXED[i][1]}, e0, SET, &big);
    if (needbig && big < 4) continue;
    { vector<Q> all(BB, BB + 4); bool base = false, in = false;
      for (int k = 0; k < NPAT; k++) for (int sg = 0; sg < 4; sg++) { auto ins = [&](Q p) { for (auto &z : PT33[k]) if (D(p, {sg > 1 ? 1 - z.x : z.x, sg % 2 ? -z.y : z.y}) < .0151) return true; return false; }; bool bb = true, ss = true; for (auto &p : all) bb &= ins(p); for (auto &p : SET) ss &= ins(p); base |= bb; in |= bb && ss; }
      if (in) { spin++; if (getenv("SPOT")) continue; } if (base) spb++; }
    // random box around the position, corners on the grid of the program
    double wd = pow(10, getenv("WIDE") ? R(-2.5, -1.5) : R(-4.5, -2.5)); Box b; for (int i = 0; i < 3; i++) { double l = floor((v[i] - wd * R(0, 1)) * ONE), h = l + max(2., ceil(wd * ONE)); if (CHART == 1 && i == 1 && v[1] == 0) l = 0, h = max(2., ceil(wd * ONE)); if (h <= v[i] * ONE) h = ceil(v[i] * ONE) + 1; if (i == 2 && CHART == 1) l = max(l, 0.); b.a[2 * i] = l, b.a[2 * i + 1] = h; }
    b.a[1] = min(b.a[1], 1048576L); b.a[0] = max(b.a[0], 21846L); if (b.a[1] - b.a[0] < 1) continue; if (CHART == 4) { double e4 = (b.a[0] + b.a[1]) / 2; } // r in [2/96,1]
    for (int i = 0; i < 3; i++) EE[i] = (v[i] * ONE - (b.a[2 * i] + b.a[2 * i + 1]) / 2.) / ((b.a[2 * i + 1] - b.a[2 * i]) / 2.);
#ifdef VARIANT
    for (int i = 0; i < 3; i++) VV[i] = v[i]; LS1 = LS2 = LS3 = getenv("TLP") ? atof(getenv("TLP")) : .5; OWN = true; VOID = false; NGP.clear(); NGS.clear(); DT.clear(); DID.clear(); KSAT.clear(); UP.clear(); SIDE = 0; for (int i = 0; i < 3; i++) SIDE = max(SIDE, (b.a[2 * i + 1] - b.a[2 * i]) / ONE); PLON = false; QLEFT = 40; ASKOK = g() % 4; // tight artificial pool vectors: one disc asks for one point more than the set has
#else
    OWN = true; VOID = false; NGP.clear(); NGS.clear(); DT.clear(); DID.clear(); KSAT.clear(); UP.clear(); SIDE = 0; for (int i = 0; i < 3; i++) SIDE = max(SIDE, (b.a[2 * i + 1] - b.a[2 * i]) / ONE); PLON = false; QLEFT = 40; ASKOK = g() % 4; // tight artificial pool vectors: one disc asks for one point more than the set has
#endif
    { static const bool WV = getenv("WRONGVEC"); vector<Q> all(BB, BB + 4); all.insert(all.end(), SET.begin(), SET.end()); for (int z = 0; z < 40; z++) { Nogood u; u.R = (double[]){.0108, .028, .0555, .005}[g() % 4]; int kk = 1 + g() % 6; for (int y = 0; y < 3 * kk && (int)u.v.size() < kk; y++) { Q p = all[g() % all.size()]; double a = R(0, 6.28), s = u.R * sqrt(R(0, 1)); array<double, 2> m{round((p.x + s * cos(a)) * 1e9) / 1e9, round((p.y + s * sin(a)) * 1e9) / 1e9}; bool ok = true; for (auto &o : u.M) ok = ok && hypot(o[0] - m[0], o[1] - m[1]) > 2.05 * u.R; if (ok) u.M.push_back(m), u.v.push_back(fill_(m, u.R)); }
#ifdef VARIANT
        if (!WV) u.v[g() % u.v.size()]++; if (WV ? z == 0 : !filled(u.R, u.M, u.v)) add_ng(u, false); } } { vector<Q> all(BB, BB + 4); all.insert(all.end(), SET.begin(), SET.end()); static const int UK = getenv("UK") ? atoi(getenv("UK")) : 0; static long un = 0; // tight unions
      for (int z = 0; z < (getenv("UZ") ? 1 : 4); z++) { UCap u; u.R = 0; const double h = .28867513459481287; if (z == 0) u.M = {{0, 0}, {1, 0}, {.5, h}, {.5, -h}, {.5, 0}}, u.RR = {.0222, .0222, .0128, .0128, .0111}; else { int kk = 2 + g() % 5; for (int y = 0; y < kk; y++) { Q p = all[g() % all.size()]; double q = R(.008, .06), a = R(0, 6.28), s = q * sqrt(R(0, 1)); u.M.push_back({p.x + s * cos(a), p.y + s * sin(a)}); u.RR.push_back(q); } }
        int c = 0; for (auto &p : all) { bool in = false; for (size_t i = 0; i < u.M.size(); i++) in |= hypot(p.x - u.M[i][0], p.y - u.M[i][1]) <= u.RR[i]; c += in; } u.K = c + UK; un += c; if (getenv("SHOWU") && z == 0) printf("U %d\n", c); UP.push_back(u); } }
    long l0 = lostpt; double t0 = now(); bool cl = closed(b, SET.size(), getenv("TL") ? pow(10, R(-4, -1)) : 3); if (now() - t0 > 2.9) slow++;
#else
        if (!WV) u.v[g() % u.v.size()]++; if (WV ? z == 0 : !filled(u.R, u.M, u.v)) add_ng(u, false); } } long l0 = lostpt; double t0 = now(); bool cl = closed(b, SET.size(), getenv("TL") ? pow(10, R(-4, -1)) : 3); if (now() - t0 > 2.9) slow++;
#endif
    if (VOID) { voids++; lostpt = l0; continue; }
    done++; hist[SET.size()]++; s16 += SET.size() >= 14; n4 += big == 4; n5 += big >= 5; if (big >= 7) n7++; chn[CHART]++;
    if (cl) { bad++; if (bad < 4) printf("CLOSED: chart %d par %.6f %.6f %.6f size %zu why %c big %d\n", CHART, v[0], v[1], v[2], SET.size(), WHY, big); }
  }
  printf("boxes %ld (void %ld, at time limit %ld), sets with >= 14 points %ld, largest disc 4: %ld, >=5: %ld; points kept %ld lost %ld; WRONGLY CLOSED %ld; sizes", done, voids, slow, s16, n4, n5, kept, lostpt, bad); printf(" (>=7 in a disc: %ld; charts 1:%d 2:%d 4:%d) sizes", n7, chn[1], chn[2], chn[4]); for (auto &h : hist) printf(" %d:%d", h.first, h.second); printf("; base in spots %ld, with all points in spots %ld", spb, spin); printf("; oracle vec %ld yes %ld, sets %ld yes %ld, caps %ld closed by caps %ld", OR, OY, OS, OSY, CGOOD, CCL); puts("");
  return bad > 0 || lostpt;
}

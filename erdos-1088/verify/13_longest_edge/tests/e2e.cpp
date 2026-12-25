// End-to-end falsifier for the box search of sr6.cpp: artificial point sets in a RELAXED sense.
// The copy of the program is patched so that together() is always true (every pair of vertices is joined).  Then for a box the program may use only:
// types of single points (tame with every three base points, normal rule, forbidden radii with c, d), curve caps, disc caps, SMALL {X,Y,p}, FOUR, FIVE.
// For a random position of (c,d) all points on a curve of abc and a curve of abd are computed here (own code), and a random large subset that obeys exactly
// these constraints is built.  closed(box, size of the subset) must be false.  usage: e2e SEED N MODE  (MODE 0 random charts, 1 near the y* box; +10: only sets with 4 or 5 points in one of the discs)
#define main sr6_main
#include SRC
#undef main
struct Q { double x, y; };
static double D(Q p, Q q) { return hypot(p.x - q.x, p.y - q.y); }
static bool eq(double x, double y) { return fabs(x - y) < 1e-9; }
static Q BB[4]; static vector<Q> SET; static double RC; static bool VOID;
static const double e0 = .0555;
// my own statement of the disc rules for centre M; true = obeyed
static bool disc_ok(Q M, double e, const vector<Q> &P, int *big = nullptr) {
  vector<Q> all(BB, BB + 4); all.insert(all.end(), P.begin(), P.end());
  int N = 0; for (auto &p : all) N += D(p, M) <= e + 1e-9; if (big) *big = max(*big, N);
  int far = 0; for (int X = 0; X < 4; X++) far += D(BB[X], M) > 3 * e + 1e-9; if (N > (far >= 4 ? 7 : far >= 2 ? 8 : far == 1 ? 9 : 99)) return false; if (N < 4) return true;
  for (int X = 0; X < 4; X++) for (size_t j = X + 1; j < all.size(); j++) { // one of the two is a base point
    double z = D(BB[X], M), w = D(all[j], M), t = D(BB[X], all[j]);
    if (z <= 3 * e || w <= 3 * e) continue;
    if (t > 2 * e && fabs(z - w) > 2 * e && fabs(z - t) > e && fabs(w - t) > e) return false; }
  return true;
}
extern "C" void hook() { for (auto &g : CG) if (g.kind == 3 && !disc_ok({g.u, g.v}, g.eta, SET)) VOID = true; }
static bool curves_ok(const vector<Q> &P) {
  vector<Q> all(BB, BB + 4); all.insert(all.end(), P.begin(), P.end());
  for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { int k = 0; for (auto &p : all) k += eq(D(p, BB[i]), D(p, BB[j])); if (k > 3) return false; }
  int k = 0; for (size_t i = 2; i < all.size(); i++) k += eq(D(all[i], BB[0]), 1) || eq(D(all[i], BB[1]), 1); if (k > 2) return false;
  for (int X = 0; X < 4; X++) for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { double r = D(BB[i], BB[j]); if (X < 2 && eq(r, 1)) continue; int k = 0;
    for (auto &p : all) k += D(p, X[BB]) > 0 && eq(D(p, BB[X]), r); if (k > (X < 2 || r > 1 / sqrt(3.) - 1e-9 ? 3 : 4)) return false; }
  return true;
}
static bool isF(Q p) { double u = D(p, BB[0]), v = D(p, BB[1]); return u > .0625 && v > .0625 && !eq(u, v) && !eq(u, 1) && !eq(v, 1); }
static bool isU(Q p) { return D(p, {.5, 0}) <= .04; }
static double sec(int X) { double u[3]; int n = 0; for (int i = 0; i < 4; i++) if (i != X) u[n++] = D(BB[X], BB[i]); sort(u, u + 3); return u[1]; }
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
    if (!eq(u, v) && !eq(u, o) && !eq(v, o) && max(u, max(v, o)) * 5 < max(far[i], far[j])) return false; }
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
  for (int X = 0; X < 4; X++) { double u = D(p, BB[X]), v = D(q, BB[X]); if (max(e, max(u, v)) * 5 < sec(X)) { if (!eq(u, v) && !eq(u, e) && !eq(v, e)) return false; } }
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
extern "C" void hookC(vector<Cell> &C) {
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
  mt19937 g(atoi(av[1])); int NT = atoi(av[2]), mode = atoi(av[3]); long n7 = 0, spb = 0, spin = 0; map<int, int> chn; bool needbig = mode >= 10; mode %= 10; if (getenv("RULE")) RULE = atoi(getenv("RULE")); init(); CLUS = 1; DCAP = 0; SMALL = 2; NOBAN = 1; if (getenv("XCAP")) DCAP = atoi(getenv("XCAP")); auto R = [&](double a, double b) { return uniform_real_distribution<double>(a, b)(g); };
  long done = 0, bad = 0, voids = 0, s16 = 0, n4 = 0, n5 = 0, tries = 0, slow = 0; map<int, int> hist;
  while (done < NT && tries < 3000000) {
    tries++; { static const int ch[4] = {4, 4, 1, 2}; const char *oc = getenv("CH"); CHART = oc ? atoi(oc) : ch[g() % 4]; } PAIRF = CHART == 4 ? 0 : 7; MINCD = .08; double v[3]; bool spec = g() % 4;
    static const double SR[16] = {.5773502691896258, .5, .6180339887498949, .5257311121180336, .3819660112501051, .7071067811865476, .8660254037844386, .2886751345948129, .5176380902050415, .7653668647301796, .25, .3249196962329063, .8506508083520399, .3568220897730899, .4450418679126287, .2679491924311227};
    double sr = SR[g() % 16]; auto sa = [&]() { static const int st[5] = {15, 18, 12, 20, 30}; int s = st[g() % 5]; return s * (double)(int)(g() % (180 / s)) * M_PI / 180; }; int sp = g() % 4;
    if (CHART == 1) { v[0] = R(.1, 1), v[1] = g() % 3 ? R(0, 1.4) : 0, v[2] = g() % 3 ? R(.01, 1.4) : R(.001, .05); }
    if (CHART == 2) { v[0] = R(.1, 1), v[1] = R(0, 1.4), v[2] = R(-v[1], v[1]); }
    if (CHART == 4) { v[0] = R(.07, 1), v[1] = R(0, 1.56), v[2] = R(-3.14, 3.14); if (spec) { v[0] = sr; v[1] = fmod(sa(), M_PI / 2); v[2] = sa() * (g() % 2 ? 1 : -1); if (g() % 4 == 0) v[1] = acos(min(1., v[0] / 2)) ; if (g() % 5 == 0) v[1] = acos(min(1., .5 / v[0] + (v[0] > .5 ? 0 : 0))); } if (getenv("SMR")) { v[0] = R(.0626, .11); if (g() % 2) v[2] = v[1] + (g() % 2 ? 1 : -1) * (M_PI - M_PI / 3); if (v[2] > 3.15) v[2] -= 2 * M_PI; }
      if (getenv("SPT")) { static const Q W[2][6] = {{{0, 0}, {1, 0}, {.25 * (3 - sqrt(5.)), sin(M_PI / 5)}, {.25 * (1 + sqrt(5.)), sin(M_PI / 5)}, {.5, -tan(M_PI / 5) / 2}, {.5, tan(M_PI / 10) / 2}}, {{0, 0}, {1, 0}, {.5, sqrt(1 / 12.)}, {.5, -sqrt(1 / 12.)}, {.5, 0}, {.5, 0}}};
        int k = g() % 2; Q c = W[k][2 + g() % 4], d = W[k][2 + g() % 4]; double sg = c.y < -1e-9 || (fabs(c.y) < 1e-9 && g() % 2) ? -1 : 1; c.y *= sg, d.y *= sg; if (D(c, d) < 1e-6) continue; double e = g() % 3 ? 0 : R(-.003, .003), l = D(c, {0, 0});
        v[1] = atan2(c.y, c.x) ; if (g() % 3 == 0) v[1] = fabs(v[1] + R(-.004, .004)); v[2] = atan2(d.y - c.y, d.x - c.x) + (g() % 3 ? 0 : R(-.004, .004)); v[0] = l + e; if (!eq(l, D(c, d)) || fabs(v[2]) > 3.15) continue; }
      if (!(v[1] >= 0)) continue; }
    if (CHART < 3 && spec) { v[0] = sr; v[1] = fmod(sa(), M_PI / 2); v[2] = fmod(sa(), M_PI / 2) * (CHART == 2 && g() % 2 ? -1 : 1); if (CHART == 2 && fabs(v[2]) > v[1]) continue; }
    if (CHART == 3) { v[0] = mode || sp == 0 ? R(.85, .866) : R(-.03, .86), v[1] = sp == 1 ? 3.141592653589793 : sp == 2 ? 0 : R(0, 3.14), v[2] = R(.0005, .03); if (mode) v[1] = R(3.0, 3.1415), v[2] = R(.0002, .005); }
    BB[0] = {0, 0}, BB[1] = {1, 0};
    if (CHART == 1) BB[2] = {v[0] * cos(v[1] + v[2]), v[0] * sin(v[1] + v[2])}, BB[3] = {v[0] * cos(v[1] - v[2]), v[0] * sin(v[1] - v[2])}, RC = v[0];
    if (CHART == 2) BB[2] = {v[0] * cos(v[1]), v[0] * sin(v[1])}, BB[3] = {1 - v[0] * cos(v[2]), v[0] * sin(v[2])}, RC = v[0];
    if (CHART == 3) { double u = v[2] * (v[2] - cos(v[1]) + 2 * v[0] * sin(v[1])) / (2 - 2 * v[2] * cos(v[1])); BB[2] = {.5 + u, v[0]}; BB[3] = {BB[2].x + v[2] * cos(v[1]), BB[2].y + v[2] * sin(v[1])}; RC = D(BB[2], BB[0]); }
    if (CHART == 4) RC = v[0], BB[2] = {v[0] * cos(v[1]), v[0] * sin(v[1])}, BB[3] = {BB[2].x + v[0] * cos(v[2]), BB[2].y + v[0] * sin(v[2])};
    int top = 0; bool ok = true; if (CHART < 3 && (D(BB[2], BB[3]) < .0801 || !pairF(BB[2], BB[3]))) continue; if (CHART == 4 && !pairF(BB[2], BB[3])) continue;
    for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) ok &= D(BB[i], BB[j]) <= 1; if (!ok || !isF(BB[2]) || !isF(BB[3]) || (isU(BB[2]) && isU(BB[3])) || (CHART == 2 && D(BB[2], BB[3]) < 1 / 32.)) continue;
    { double c[2] = {D(BB[2], BB[0]), D(BB[2], BB[1])}, d[2] = {D(BB[3], BB[0]), D(BB[3], BB[1])}; for (int X = 0; X < 2; X++) for (int Y = 0; Y < 2; Y++) if (eq(c[X], d[Y]) && forb(X != Y, c[X], top)) ok = false; }
    if (!ok || !curves_ok({})) continue;
    vector<Cu> A[2]; for (int z = 0; z < 2; z++) { Q T[3] = {BB[0], BB[1], BB[2 + z]}; for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) { A[z].push_back({true, {(T[i].x + T[j].x) / 2, (T[i].y + T[j].y) / 2}, 0, {T[j].x - T[i].x, T[j].y - T[i].y}}); for (int k = 0; k < 3; k++) A[z].push_back({false, T[k], D(T[i], T[j]), {}}); } }
    vector<Q> cand; auto add = [&](Q p) { if (!point_ok(p, top)) return; for (auto &q : cand) if (D(p, q) < 1e-6) return; cand.push_back(p); };
    for (auto &a : A[0]) for (auto &b : A[1]) { bool sameC = a.line == b.line && (a.line ? fabs(a.n.x * b.n.y - a.n.y * b.n.x) < 1e-9 && fabs((a.p.x - b.p.x) * a.n.x + (a.p.y - b.p.y) * a.n.y) < 1e-9 : D(a.p, b.p) < 1e-9 && eq(a.r, b.r));
      if (!sameC) for (auto &p : meet(a, b)) add(p);
      else for (int i = 0; i < 12; i++) { double t = R(0, 6.2832); if (a.line) { double l = hypot(a.n.x, a.n.y), s = i % 2 ? R(-1, 1) : R(-.06, .06) + (i % 4 ? .2887 : .5767); add({a.p.x - s * a.n.y / l, a.p.y + s * a.n.x / l}); } else { if (i % 2) { Q M{.5, .2887}; t = atan2(M.y - a.p.y, M.x - a.p.x) + R(-.1, .1); } add({a.p.x + a.r * cos(t), a.p.y + a.r * sin(t)}); } } }
    // random maximal subset; several restarts, first a cluster is favoured
    vector<Q> best; for (int rs = 0; rs < 30; rs++) { vector<Q> s; shuffle(cand.begin(), cand.end(), g); vector<Q> o = cand; if (!o.empty() && rs % 2) { Q M = o[0]; stable_sort(o.begin(), o.end(), [&](Q p, Q q) { return (D(p, M) > e0) < (D(q, M) > e0); }); }
      for (auto &p : o) { bool k = true; for (auto &q : s) k &= D(p, q) <= 1 - 1e-9; if (PAIRS) for (auto &q : s) k = k && pair_ok(p, q, top); if (!k) continue; s.push_back(p); k = curves_ok(s); for (int i = 0; k && i < NFIXED; i++) k = disc_ok({FIXED[i][0], FIXED[i][1]}, e0, s); for (auto &q : s) if (k) k = disc_ok(q, e0, s); if (!k) s.pop_back(); }
      bool k = true; for (auto &q : s) k &= disc_ok(q, e0, s); if (k && s.size() > best.size()) best = s; }
    if ((int)best.size() < (PAIRS ? 3 : 4)) continue; SET = best;
    int big = 0; for (auto &q : SET) disc_ok(q, e0, SET, &big); for (int i = 0; i < NFIXED; i++) disc_ok({FIXED[i][0], FIXED[i][1]}, e0, SET, &big);
    if (needbig && big < 4) continue;
    { static const double Z[3][6][2] = {{{0,0},{1,0},{.190983005625,.587785252292},{.809016994375,.587785252292},{.5,-.363271264003},{.5,.162459848116}},{{0,0},{1,0},{.190983005625,-.587785252292},{.809016994375,-.587785252292},{.5,.363271264003},{.5,-.162459848116}},{{0,0},{1,0},{.5,.288675134595},{.5,-.288675134595},{.5,0},{.5,0}}};
      vector<Q> all(BB, BB + 4); bool base = false, in = false; for (int k = 0; k < 3; k++) { auto ins = [&](Q p) { for (auto &z : Z[k]) if (D(p, {z[0], z[1]}) < .0151) return true; return false; }; bool bb = true, ss = true; for (auto &p : all) bb &= ins(p); for (auto &p : SET) ss &= ins(p); base |= bb; in |= bb && ss; }
      if (in) { spin++; if (getenv("SPOT")) continue; } if (base) spb++; }
    // random box around the position, corners on the grid of the program
    double wd = pow(10, getenv("WIDE") ? R(-2.5, -1.5) : R(-4.5, -2.5)); Box b; for (int i = 0; i < 3; i++) { double l = floor((v[i] - wd * R(0, 1)) * ONE), h = l + max(2., ceil(wd * ONE)); if (CHART == 1 && i == 1 && v[1] == 0) l = 0, h = max(2., ceil(wd * ONE)); if (h <= v[i] * ONE) h = ceil(v[i] * ONE) + 1; if (i == 2 && CHART == 1) l = max(l, 0.); b.a[2 * i] = l, b.a[2 * i + 1] = h; }
    b.a[1] = min(b.a[1], 1048576L); b.a[0] = max(b.a[0], 65536L); if (b.a[1] - b.a[0] < 1) continue; if (CHART == 4) { double e4 = (b.a[0] + b.a[1]) / 2; } // r in [1/16,1]
    for (int i = 0; i < 3; i++) EE[i] = (v[i] * ONE - (b.a[2 * i] + b.a[2 * i + 1]) / 2.) / ((b.a[2 * i + 1] - b.a[2 * i]) / 2.);
    OWN = g() % 2; VOID = false; long l0 = lostpt; double t0 = now(); bool cl = closed(b, SET.size(), getenv("TL") ? pow(10, R(-4, -1)) : 3); if (now() - t0 > 2.9) slow++;
    if (VOID) { voids++; lostpt = l0; continue; }
    done++; hist[SET.size()]++; s16 += SET.size() >= 14; n4 += big == 4; n5 += big >= 5; if (big >= 7) n7++; chn[CHART]++;
    if (cl) { bad++; if (bad < 4) printf("CLOSED: chart %d par %.6f %.6f %.6f size %zu why %c big %d\n", CHART, v[0], v[1], v[2], SET.size(), WHY, big); }
  }
  printf("boxes %ld (void %ld, at time limit %ld), sets with >= 14 points %ld, largest disc 4: %ld, >=5: %ld; points kept %ld lost %ld; WRONGLY CLOSED %ld; sizes", done, voids, slow, s16, n4, n5, kept, lostpt, bad); printf(" (>=7 in a disc: %ld; charts 1:%d 2:%d 4:%d) sizes", n7, chn[1], chn[2], chn[4]); for (auto &h : hist) printf(" %d:%d", h.first, h.second); printf("; base in spots %ld, with all points in spots %ld", spb, spin); puts("");
  return bad > 0 || lostpt;
}

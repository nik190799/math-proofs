// far.cpp SET N CAP: a far point y in one of the cones of Lemmas 11 and 12 (random, in 90 degrees also with rational abscissa), exact places of all other far points (float128), largest possible number by classes. exit 1 if it is larger than CAP
#include <quadmath.h>
#include <bits/stdc++.h>
using namespace std;
typedef __float128 Q;
struct Pt {
  Q x, y;
};
static Q TOL = 1e-22Q;
static Q d2(Pt a, Pt b) { return (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y); }
static bool eqq(Q a, Q b) {
  Q m = fabsq(a) + fabsq(b);
  return fabsq(a - b) <= TOL * m;
}
static bool good(const vector<Pt> &v) {
  Q d[10];
  int n = 0;
  for (size_t i = 0; i < v.size(); i++)
    for (size_t j = 0; j < i; j++) {
      Q e = d2(v[i], v[j]);
      for (int k = 0; k < n; k++)
        if (eqq(d[k], e)) return false;
      d[n++] = e;
    }
  return true;
}
struct Cu {
  int t;
  Q a, b, c;
}; // line ax+by=c (unit normal), circle centre a,b radius^2 c
static Cu bis(Pt p, Pt q) {
  Q a = q.x - p.x, b = q.y - p.y, n = sqrtq(a * a + b * b);
  a /= n;
  b /= n;
  if (a < -1e-15Q || (fabsq(a) < 1e-15Q && b < 0)) a = -a, b = -b;
  return {0, a, b, a * (p.x + q.x) / 2 + b * (p.y + q.y) / 2};
}
static bool same(const Cu &u, const Cu &v) {
  if (u.t != v.t) return false;
  Q s = 1 + fabsq(u.c) + fabsq(u.a) + fabsq(u.b);
  return fabsq(u.a - v.a) < 1e-20Q * s && fabsq(u.b - v.b) < 1e-20Q * s && fabsq(u.c - v.c) < 1e-20Q * s;
}
static int inter(Cu p, Cu q, Pt *o) {
  if (p.t == 0 && q.t == 0) {
    Q d = p.a * q.b - p.b * q.a;
    if (fabsq(d) < 1e-22Q) return 0;
    o[0] = {(p.c * q.b - p.b * q.c) / d, (p.a * q.c - p.c * q.a) / d};
    return 1;
  }
  if (p.t == 0) swap(p, q);
  Q a, b, c;
  if (q.t == 0) {
    a = q.a;
    b = q.b;
    c = q.c - a * p.a - b * p.b;
  } else {
    a = q.a - p.a;
    b = q.b - p.b;
    Q n = sqrtq(a * a + b * b);
    if (n < 1e-22Q) return 0;
    c = (p.c - q.c + a * a + b * b) / 2 / n;
    a /= n;
    b /= n;
  }
  Q w = p.c - c * c;
  if (w < -1e-24Q * (p.c + c * c)) return 0;
  if (w < 0) w = 0;
  w = sqrtq(w);
  o[0] = {p.a + a * c - b * w, p.b + b * c + a * w};
  o[1] = {p.a + a * c + b * w, p.b + b * c - a * w};
  return w < 1e-13Q ? 1 : 2;
}
static void curves4(const vector<Pt> &P, const array<int, 4> &f, vector<Cu> &o) {
  o.clear();
  Q e[6];
  int n = 0;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < i; j++) {
      e[n++] = d2(P[f[i]], P[f[j]]);
      o.push_back(bis(P[f[i]], P[f[j]]));
    }
  for (int i = 0; i < 4; i++)
    for (int k = 0; k < 6; k++) o.push_back({1, P[f[i]].x, P[f[i]].y, e[k]});
}
struct Res {
  vector<Pt> z;
  vector<Cu> paid;
  vector<vector<Pt>> T;
  int nf = 0;
};
static bool on(const Cu &c, Pt z) {
  if (c.t == 0) return fabsq(c.a * z.x + c.b * z.y - c.c) < 1e-18Q * (1 + fabsq(z.x) + fabsq(z.y));
  return eqq(c.c, (z.x - c.a) * (z.x - c.a) + (z.y - c.b) * (z.y - c.b));
}
typedef long double LD;
struct PL {
  LD x, y;
};
static LD dl(PL a, PL b) { return (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y); }
static bool eql(LD a, LD b) { return fabsl(a - b) <= 1e-11L * (fabsl(a) + fabsl(b)); }
static PL L(Pt p) { return {(LD)p.x, (LD)p.y}; }
static bool hasDefL(const vector<PL> &P, const array<int, 4> &f, PL z) {
  LD d[4];
  for (int i = 0; i < 4; i++) d[i] = dl(P[f[i]], z);
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < i; j++) {
      if (eql(d[i], d[j])) return true;
      LD e = dl(P[f[i]], P[f[j]]);
      for (int k = 0; k < 4; k++)
        if (eql(e, d[k])) return true;
    }
  return false;
}
static bool hasDef(const vector<Pt> &P, const array<int, 4> &f, Pt z) {
  Q d[10];
  int n = 0;
  for (int i = 0; i < 4; i++) d[n++] = d2(P[f[i]], z);
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < i; j++)
      if (eqq(d[i], d[j])) return true;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < i; j++) {
      Q e = d2(P[f[i]], P[f[j]]);
      for (int k = 0; k < 4; k++)
        if (eqq(e, d[k])) return true;
    }
  return false;
}
static function<bool(PL)> PRED;
static Res places(const vector<Pt> &P) {
  Res R;
  vector<PL> PLL;
  for (auto &p : P) PLL.push_back(L(p));
  int n = P.size();
  vector<array<int, 4>> F;
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++)
      for (int c = b + 1; c < n; c++) {
        if (good({P[a], P[b], P[c]})) R.T.push_back({P[a], P[b], P[c]});
        for (int d = c + 1; d < n; d++)
          if (good({P[a], P[b], P[c], P[d]})) F.push_back({a, b, c, d});
      }
  R.nf = F.size();
  if (F.empty()) return R;
  vector<vector<Cu>> C(F.size());
  for (size_t i = 0; i < F.size(); i++) curves4(P, F[i], C[i]);
  vector<pair<const Cu *, int>> go;
  for (auto &c : C[0]) {
    bool dup = false;
    for (auto &x : R.paid) dup |= same(x, c);
    if (dup) continue;
    int q = -1;
    for (size_t i = 1; i < F.size() && q < 0; i++) {
      bool h = false;
      for (auto &x : C[i])
        if (same(x, c)) {
          h = true;
          break;
        }
      if (!h) q = i;
    }
    if (q < 0)
      R.paid.push_back(c);
    else
      go.push_back({&c, q});
  }
  for (auto &g : go)
    for (auto &c : C[g.second]) {
      Pt o[2];
      int m = inter(*g.first, c, o);
      for (int e = 0; e < m; e++) {
        Pt z = o[e];
        if (fabsq(z.y) < 1e-14Q) continue;
        bool bad = false;
        PL zl = L(z);
        if (PRED && !PRED(zl)) continue;
        for (auto &f : F)
          if (!hasDefL(PLL, f, zl)) {
            bad = true;
            break;
          }
        if (bad) continue;
        for (auto &p : P)
          if (d2(p, z) < 1e-24Q) {
            bad = true;
            break;
          }
        if (bad) continue;
        for (auto &f : F)
          if (!hasDef(P, f, z)) {
            bad = true;
            break;
          }
        if (bad) continue;
        for (auto &x : R.paid)
          if (on(x, z)) {
            bad = true;
            break;
          }
        if (bad) continue;
        for (auto &x : R.z)
          if (d2(x, z) < 1e-26Q * (1 + d2(z, {0, 0}))) {
            bad = true;
            break;
          }
        if (!bad) R.z.push_back(z);
      }
    }
  return R;
}
static int classes(const Res &R, const vector<Pt> &z);
static bool goodD(const LD *d, int n) {
  LD v[10];
  memcpy(v, d, n * sizeof(LD));
  sort(v, v + n);
  for (int i = 1; i < n; i++)
    if (v[i] - v[i - 1] <= 1e-12L * v[i]) return false;
  return true;
}
static int cover(const vector<vector<char>> &M, int tries = 20) {
  int n = M.size();
  vector<int> dg(n, 0), o(n);
  iota(o.begin(), o.end(), 0);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) dg[i] += M[i][j];
  stable_sort(o.begin(), o.end(), [&](int a, int b) { return dg[a] > dg[b]; });
  int best = n;
  for (int r = 0; r < tries; r++) {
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
static int classes(const Res &R, const vector<Pt> &z) {
  int n = z.size(), m = R.T.size();
  if (n < 2) return n;
  vector<PL> Z;
  for (auto &p : z) Z.push_back(L(p));
  vector<array<LD, 3>> te(m);
  vector<array<PL, 3>> tp(m);
  for (int t = 0; t < m; t++) {
    for (int i = 0; i < 3; i++) tp[t][i] = L(R.T[t][i]);
    te[t] = {dl(tp[t][0], tp[t][1]), dl(tp[t][0], tp[t][2]), dl(tp[t][1], tp[t][2])};
  }
  vector<vector<char>> ok(n, vector<char>(m));
  for (int i = 0; i < n; i++)
    for (int t = 0; t < m; t++) {
      LD d[6] = {te[t][0], te[t][1], te[t][2], dl(Z[i], tp[t][0]), dl(Z[i], tp[t][1]), dl(Z[i], tp[t][2])};
      ok[i][t] = goodD(d, 6);
    }
  vector<vector<char>> M(n, vector<char>(n, 0));
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) {
      bool c = true;
      for (int t = 0; t < m && c; t++)
        if (ok[i][t] && ok[j][t]) {
          LD d[10] = {te[t][0],           te[t][1],           te[t][2],           dl(Z[i], tp[t][0]), dl(Z[i], tp[t][1]),
                      dl(Z[i], tp[t][2]), dl(Z[j], tp[t][0]), dl(Z[j], tp[t][1]), dl(Z[j], tp[t][2]), dl(Z[i], Z[j])};
          if (goodD(d, 10)) c = false;
        }
      M[i][j] = M[j][i] = c;
    }
  return cover(M);
}
// special curves
struct SCu {
  int t;
  Q c, r;
};
static vector<SCu> special(const vector<int> &A) {
  set<array<int, 3>> s;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++) {
      s.insert({0, A[i] + A[j], 0});
      for (int k = 0; k < 5; k++) s.insert({1, 2 * A[k], abs(A[i] - A[j])});
    }
  vector<SCu> o;
  for (auto &x : s) o.push_back({x[0], x[1] / (Q)2, (Q)x[2]});
  return o;
}
static vector<Pt> crossings(const vector<SCu> &S) {
  vector<Pt> o;
  for (size_t i = 0; i < S.size(); i++)
    for (size_t j = 0; j < i; j++) {
      auto cv = [](SCu s) { return s.t ? Cu{1, s.c, 0, s.r * s.r} : Cu{0, 1, 0, s.c}; };
      Pt p[2];
      int m = inter(cv(S[i]), cv(S[j]), p);
      for (int e = 0; e < m; e++) {
        if (p[e].y < 1e-12Q) continue;
        bool d = false;
        for (auto &x : o) d |= d2(x, p[e]) < 1e-24Q;
        if (!d) o.push_back(p[e]);
      }
    }
  return o;
}
int main(int c, char **v) {
  vector<int> A;
  for (char *p = v[1]; *p; p++) A.push_back(*p - '0');
  int N = atoi(v[2]), cap = atoi(v[3]), bad = 0;
  mt19937_64 g(7);
  auto U = [&] { return (Q)(g() >> 11) / (Q)(1ull << 53); };
  Q w = A[4];
  bool s4 = !strcmp(v[1], "01234");
  Q pi = 3.14159265358979323846264338327950288Q;
  for (int dir : {0, 30, 60, 90, 91}) {
    int mf = 0, mt = 0;
    Pt wp{0, 0};
    for (int i = 0; i < N; i++) {
      Q R = (dir >= 90 && !s4 ? 16 * w : s4 ? 128 : 512) * powq(10, 2 * U());
      Pt y;
      if (dir == 91)
        y = {(Q)(((long)(g() % 81)) - 20) / 4 + (g() % 2 ? 0 : U() * 1e-3Q), R};
      else {
        Q t = dir * pi / 180 + (2 * U() - 1) * (s4 && dir ? .006Q : .06Q);
        y = {w / 2 + R * cosq(t), fabsq(R * sinq(t))};
      }
      if (dir == 91) {
        bool on_ = false;
        for (int a : A)
          for (int b : A)
            if (a < b && y.x == (Q)(a + b) / 2) on_ = true;
        if (on_) y.x += 1e-4Q;
      }
      vector<Pt> P;
      for (int a : A) P.push_back({(Q)a, 0});
      P.push_back(y);
      Res r = places(P);
      vector<Pt> z;
      for (auto &p : r.z)
        if (d2(p, {w / 2, 0}) > R * R / 16) z.push_back(p);
      int k = 1 + classes(r, z);
      if (k > mf) mf = k, wp = y;
      mt = max(mt, (int)r.paid.size());
    }
    bad |= mf > cap;
    printf("%s direction %d: with y far, at most %d far points (cap %d)\n", v[1], dir == 91 ? 90 : dir, mf, cap);
  }
  return bad;
}

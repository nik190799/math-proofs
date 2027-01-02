// forbidden sets of typed elements (Lemma 22): elements = points of S near half integers of l (site types), near lattice points (cluster types), points of A.
// input: lines "S id 2m type rho" (type: N L or c0..c4), "K id j 2x side type eps"; output: minimal forbidden sets of ids (sizes 1..5)
#include <bits/stdc++.h>
using namespace std;
struct El {
  bool K;
  double x, y, e;
  int ty; /*-3 X,-2 N,-1 L,0..4 circle*/
  int x2, j, sd, gr;
};
static vector<El> E;
struct Di {
  bool ex;
  int q; /*4*d^2*/
  double l, h;
  bool z; /*|zt|, z on no special circle about t: never an integer 1..4*/
  int a, t;
};
static const double T6 = 1e-9;
static Di mk(double v, double e) { return {false, 0, max(0., v - e), v + e, false, -1, -1}; }
static Di ex4(int q) {
  double v = sqrt(q / 4.);
  return {true, q, v - 1e-12, v + 1e-12, false, -1, -1};
}
static Di toA(int a, int t) {
  const El &z = E[a];
  Di d;
  int dx = z.x2 - 2 * t;
  if (z.K) {
    int q = dx * dx + 3 * z.j * z.j;
    if (z.ty == -3 || z.ty == t)
      d = ex4(q);
    else
      d = mk(sqrt(q / 4.), z.e), d.z = true;
  } else {
    if (z.ty == t)
      d = ex4(dx * dx);
    else
      d = mk(abs(dx) / 2., z.e), d.z = true;
  }
  d.a = a;
  d.t = t;
  return d;
}
static Di two(int a, int b) {
  const El &y = E[a], &z = E[b];
  int dx = y.x2 - z.x2;
  double dy = y.y - z.y;
  if (y.ty == -3 && z.ty == -3) {
    int dj = y.j * y.sd - z.j * z.sd;
    return ex4(dx * dx + 3 * dj * dj);
  }
  return mk(hypot(dx / 2., dy), y.e + z.e);
}
static bool intq(int q) { return q == 4 || q == 16 || q == 36 || q == 64; }
static bool dist(const Di &p, const Di &q) { // surely different
  if (p.ex && q.ex) return p.q != q.q;
  if (p.a >= 0 && p.a == q.a && p.t >= 0 && q.t >= 0 && p.t != q.t) {
    const El &z = E[p.a];
    if (z.ty == -3) return p.q != q.q;
    if (z.ty == -1 || (!z.K && z.ty == -2 && z.x2 % 2 != 0)) return p.t + q.t != z.x2;
    return true;
  } // y is on the bisector of t,t' only if its type says so (N at a half integer may lie on x=m)
  if (p.ex && p.a < 0 && intq(p.q) && q.z) return true;
  if (q.ex && q.a < 0 && intq(q.q) && p.z) return true; // |zt| against a distance of A
  return p.h <= q.l || q.h <= p.l;
}
static map<int, vector<vector<int>>> F;
static vector<set<int>> P2;
static set<vector<int>> BAD;
static bool hasBad(const vector<int> &v) {
  int n = v.size();
  for (int m = 1; m < (1 << n) - 1; m++) {
    vector<int> w;
    for (int i = 0; i < n; i++)
      if (m >> i & 1) w.push_back(v[i]);
    if (BAD.count(w)) return true;
  }
  return false;
}
static vector<vector<Di>> TA;
static vector<vector<Di>> TW;
static vector<vector<char>> P2b;
static bool extendA(vector<Di> &D, vector<int> &As, const vector<int> &v, int from, int need) {
  if (!need) return true;
  for (int t = from; t < 5; t++) {
    size_t n = D.size();
    bool ok = true;
    auto add = [&](const Di &d) {
      for (auto &x : D)
        if (!dist(x, d)) {
          ok = false;
          return;
        }
      D.push_back(d);
    };
    for (int s : As) {
      Di d = ex4(4 * (s - t) * (s - t));
      add(d);
      if (!ok) break;
    }
    if (ok)
      for (int a : v) {
        add(TA[a][t]);
        if (!ok) break;
      }
    if (ok) {
      As.push_back(t);
      if (extendA(D, As, v, t + 1, need - 1)) return true;
      As.pop_back();
    }
    D.resize(n);
  }
  return false;
}
int main(int c, char **argv) {
  int KM = atoi(argv[1]);
  string l;
  while (getline(cin, l)) {
    stringstream q(l);
    string a, ty;
    int id;
    q >> a >> id;
    El z;
    if (a == "S") {
      q >> z.x2 >> ty >> z.e;
      z.K = false;
      z.x = z.x2 / 2.;
      z.y = 0;
      z.j = 0;
      z.sd = 0;
      z.gr = 1000 + z.x2;
    } else {
      q >> z.j >> z.x2 >> z.sd >> ty >> z.e;
      z.K = true;
      z.x = z.x2 / 2.;
      z.y = z.sd * z.j * sqrt(3) / 2;
      z.e += T6;
      z.gr = z.sd * (100 * z.j + z.x2 + 20);
    }
    z.ty = ty == "X" ? -3 : ty == "N" ? -2 : ty == "L" ? -1 : ty[1] - '0';
    E.push_back(z);
  }
  int n = E.size();
  TA.resize(n);
  TW.assign(n, vector<Di>(n));
  for (int i = 0; i < n; i++) {
    for (int t = 0; t < 5; t++) TA[i].push_back(toA(i, t));
    for (int j = 0; j < n; j++)
      if (i != j) TW[i][j] = two(i, j);
  }
  P2b.assign(n, vector<char>(n, 0));
  for (int k = 1; k <= KM; k++) {
    long cnt = 0;
    vector<vector<int>> nw;
    vector<int> v;
    vector<Di> D;
    function<void(int)> go = [&](int from) {
      if ((int)v.size() == k) {
        if (k >= 3 && hasBad(v)) return;
        vector<int> As;
        vector<Di> D2 = D;
        if (extendA(D2, As, v, 0, 5 - k)) {
          nw.push_back(v);
          cnt++;
        }
        return;
      }
      for (int i = from; i < n; i++) {
        bool ok = true;
        for (int a : v)
          if (E[a].gr == E[i].gr || P2b[a][i]) {
            ok = false;
            break;
          }
        if (!ok || BAD.count({i})) continue;
        size_t m = D.size();
        for (int a : v) {
          const Di &d = TW[a][i];
          for (auto &x : D)
            if (!dist(x, d)) {
              ok = false;
              break;
            }
          if (!ok) break;
          D.push_back(d);
        }
        if (ok) {
          v.push_back(i);
          go(i + 1);
          v.pop_back();
        }
        D.resize(m);
      }
    };
    go(0);
    for (auto &w : nw) {
      BAD.insert(w);
      if (k == 2) P2b[w[0]][w[1]] = P2b[w[1]][w[0]] = 1;
      printf("F");
      for (int x : w) printf(" %d", x);
      puts("");
    }
    fprintf(stderr, "size %d: %ld\n", k, cnt);
  }
}

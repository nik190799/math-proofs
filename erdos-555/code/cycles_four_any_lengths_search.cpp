// Search for the certificates of proof-cycles-four-any-lengths.md (Section 6).
//
// Build:  g++ -O2 -march=native -std=c++17 -o search cycles_four_any_lengths_search.cpp
// Usage:  FIXZ=1 VB=1 CERT=prefix ONLY="root" ./search s seconds  k_1 .. k_s B  k_1 .. k_s B  ...
//
// s is the number of colours. Each group k_1 .. k_s B is a ray of the region with the claim at this ray. The
// certificate goes to the file prefix.root.cert. Without ONLY all roots are treated. LIST=1 VB=1 prints the
// roots in their order and stops. FRONT="root root ..." puts these roots first. The script
// make-four-any-lengths.sh calls the program for all roots of all regions.
// Exit code: 0 if every root was finished, 3 if not (time limit, or no certificate found), 4 if writing failed.
//
// The proof does not depend on this program. The linear programs are solved in floating point, and the
// checking program tests everything again in integers. Another processor or compiler can give another tree,
// which is just as good if the checking program accepts it.
//
// Method: at every node a linear program bounds the total weight; the capacities are unknowns too, as sums of
// the rays with factors >= 0. If the bound is small enough, the dual solution is rounded to integers and
// written. Otherwise the program branches on a list of patterns of which P must contain one: the possible
// witnesses of an entry, or a clause read off from a dual solution.
//
// Other settings (environment): PROBE=1 estimates the size of a tree and proves nothing; NOSYM, RNDX, SEED,
// AL, ME, RO, NOX, DOM, STRICT change the order or the rules of the search. The script uses none of them.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const int FR = 20;
int s;
typedef array<signed char, 5> T;
ll THI;
double thr, tl;
bool found = false;
double RNDX = 0;
long nodes = 0, lps = 0, its = 0, cutsn = 0, cold = 0, certfail = 0;
bool stop_ = false;
int LO = 0, HI = 1000000, LO2 = 0, HI2 = 1000000, CH = -1, CH2 = -1, SC = 8;
double SCW = 20;
int ROOT = 0;
T F0;
map<int, long> dep;
FILE* lg = nullptr;
const double BM = 60;
const int CAP = 160;
auto t0 = chrono::steady_clock::now();
double el() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); }
inline int lab(int e) { return e / 3; }
inline int val(int e) { return e % 3; }
static unsigned char CT[64][64], NT[64][64];
int DOM = 1;
// NT bits: 1 meet, 2 a does not dominate b in this colour, 4 b does not dominate a. nd = no domination (exchange lemma)
inline bool nd(const T& a, const T& b) {
  if (!DOM) return true;
  int r = 0;
  for (int c = 0; c < 5; c++) r |= NT[(int)a[c]][(int)b[c]];
  return (r & 6) == 6;
}
inline int comp(const T& a, const T& b, int mask) {
  int r = 0;
  for (int c = 0; c < 5; c++) r |= CT[(int)a[c]][(int)b[c]] & -(mask >> c & 1);
  return r & 2 ? 2 : r;
}
bool single(const T& a) {
  for (int c = 0; c < s; c++)
    if (lab(a[c]) == FR) return false;
  return true;
}
string str(const T& t) {
  string r;
  for (int c = 0; c < s; c++) {
    r += lab(t[c]) == FR ? '*' : char('a' + lab(t[c]));
    r += "0h1"[val(t[c])];
  }
  return r;
}
struct Row {
  char k;
  int a, b, c;
};
// certificate output: OB = text buffer, EM = on
string OB;
bool EM = false;
FILE* CF = nullptr;
bool FIXZ = false, STRICT = false;
long nCl = 0, badZ = 0, badR = 0, useBadZ = 0, useBadR = 0, nC = 0, nc = 0;
vector<pair<Row, ll>> lastI;
vector<int> PL;
string rstr(const Row& r, ll x) {
  char b[80];
  if (r.k == 'O')
    sprintf(b, " O:%lld", x);
  else if (r.k == 'U' || r.k == 'M' || r.k == 'Z')
    sprintf(b, " %c%d:%lld", r.k, r.a, x);
  else if (r.k == 'R')
    sprintf(b, " R%d,%d,%d:%lld", r.a, r.b, r.c, x);
  else
    sprintf(b, " %c%d,%d:%lld", r.k, r.a, r.b, x);
  return b;
}
// rows: L c l | T c l | Q c l | U c | R c l l2 | M mk | O | K id
struct Cut {
  int id, mk;
  vector<char> in;
};
ll cpI[5];
int J = 1;
ll RK[8][5], RB = 0; /* rays: capacities*1e4, all scaled to the same claim RB */
ll Fsub(int zm, int j) {
  const ll* KI = RK[j];
  ll S = 0;
  int m = -1;
  for (int c = 0; c < s; c++)
    if (!(zm >> c & 1)) {
      S += KI[c];
      if (m < 0 || c > m) m = c;
    }
  return S + (m >= 0 ? KI[m] : 0);
} /* capacities are sorted in every ray */  // sum+max for <=3 colours
struct Node {
  vector<array<int, 5>> wc;
  vector<int> par;
  vector<vector<int>> cl;
  vector<int> cid;
  vector<T> A;
  vector<char> al;
  vector<T> F;
  array<int, 5> u;
  vector<Row> R;
  vector<Cut> K;  // K parallel store for rows 'K' (index in b)
  vector<unsigned char> zm;
  int m = 0;
  vector<double> rb, x, p;
  vector<ll> bi;
  vector<int> B;
  vector<double> Bi; /*m x CAP*/
};
int cutid = 0, RD = 0, PK = 1, BB = 2, PROBE = 0, HONLY = 0;
double kw = 1, eRec = 0, eTm = 0;
mt19937_64 rng(12345);
const signed char MK = 63;  // marker entries of the column lam
const int MF[5] = {0, 2, 3, 4, 6};
ll rhj(const Row& r, int j) {
  const ll* KI = RK[j];
  switch (r.k) {
    case 'V': return 0;
    case 'Z': {
      ll q = -RB;
      for (int c = 0; c < s; c++) q += (r.a >> c & 1 ? 1 : 2) * KI[c];
      return q;
    }
    case 'L': return KI[r.a];
    case 'T': return -2 * KI[r.a];
    case 'R': return -KI[r.a];
    case 'M': return Fsub(r.a, j);
    case 'O': {
      ll z = 0;
      for (int c = 0; c < s; c++) z += (val(F0[c]) == 0 ? 2 : val(F0[c]) == 2 ? -2 : 0) * KI[c];
      return z;
    }
  }
  return 0;
}
inline ll rhs(const Row& r) { return r.k == 'V' ? 10000 : rhj(r, 0); }  // LP right side: ray 0; row V: sum mu_j <= 1
inline double mc(const Row& r, int j) {
  return r.k == 'V' ? 1 : (rhj(r, 0) - rhj(r, j)) * 1e-4;
}  // coefficient of mu_j, j>=1
inline bool ismu(int e) { return e <= -3000; }
struct Tot {
  double a[8] = {0};
  void add(const Row& r, double p) {
    for (int j = 0; j < J; j++) a[j] += p * rhj(r, j) * 1e-4;
  }
  double v() const {
    double m = -1e18;
    for (int j = 0; j < J; j++) m = max(m, a[j]);
    return m;
  }
};
// doubled coefficient and rhs*1e4
int co(const Node& n, const Row& r, int j) {
  if (j == 0) return 0;
  const T& t = n.A[j];
  switch (r.k) {
    case 'L': return lab(t[r.a]) == r.b ? val(t[r.a]) : 0;
    case 'T': return lab(t[r.a]) == r.b ? -2 : 0;
    case 'Q':
      if (lab(t[r.a]) != r.b)
        return 0;
      else {
        int v = val(t[r.a]);
        return v == 2 ? 2 : v == 0 ? -2 : 0;
      }
    case 'U':
      if (lab(t[r.a]) != FR)
        return 0;
      else {
        int v = val(t[r.a]);
        return v == 2 ? 2 : v == 0 ? -2 : 0;
      }
    case 'R': return (lab(t[r.a]) == r.b || lab(t[r.a]) == r.c) ? -val(t[r.a]) : 0;
    case 'M':
      for (int c = 0; c < s; c++)
        if (r.a >> c & 1 && val(t[c])) return 0;
      return 2;
    case 'O': {
      int z = 0;
      for (int c = 0; c < s; c++)
        if (lab(t[c]) == 0) {
          int v = val(t[c]), x = val(F0[c]);
          if (x == 2) z += v == 0 ? 1 : v == 2 ? -2 : 0;
          if (x == 0 && v == 2) z++;
        }
      return 2 * z;
    }
    case 'K': return n.K[r.b].in[j] ? 2 : 0;
  }
  return 0;
}
struct PT {
  double P[5][64], Z[32];
  PT(const Node& n, const double* p) {
    memset(P, 0, sizeof P);
    memset(Z, 0, sizeof Z);
    for (int i = 0; i < n.m; i++) {
      double x = p[i];
      if (!x) continue;
      const Row& r = n.R[i];
      switch (r.k) {
        case 'L':
          P[r.a][r.b * 3 + 1] += x * .5;
          P[r.a][r.b * 3 + 2] += x;
          break;
        case 'T':
          for (int v = 0; v < 3; v++) P[r.a][r.b * 3 + v] -= x;
          break;
        case 'Q':
          P[r.a][r.b * 3 + 2] += x;
          P[r.a][r.b * 3] -= x;
          break;
        case 'U':
          P[r.a][FR * 3 + 2] += x;
          P[r.a][FR * 3] -= x;
          break;
        case 'R':
          for (int l : {r.b, r.c}) {
            P[r.a][l * 3 + 1] -= x * .5;
            P[r.a][l * 3 + 2] -= x;
          }
          break;
        case 'M':
          for (int z = 0; z < 32; z++)
            if ((z & r.a) == r.a) Z[z] += x;
          break;
        case 'O':
          for (int c = 0; c < s; c++) {
            int q = val(F0[c]);
            if (q == 2) P[c][0] += x, P[c][2] -= 2 * x;
            if (q == 0) P[c][2] += x;
          }
          break;
      }
    }
  }
  inline double operator()(const Node& n, int j) const {
    const T& t = n.A[j];
    double z = Z[n.zm[j]];
    for (int c = 0; c < 5; c++) z += P[c][(int)t[c]];
    return z;
  }
};
void zmk(Node& n) {
  if (n.zm.size() == n.A.size()) return;
  n.zm.resize(n.A.size());
  for (size_t j = 0; j < n.A.size(); j++) {
    int z = 0;
    for (int c = 0; c < s; c++)
      if (val(n.A[j][c]) == 0) z |= 1 << c;
    n.zm[j] = z;
  }
}
double cst(const Node& n, int e) { return e >= 0 ? (n.al[e] ? 1 : -BM) : ismu(e) ? 0 : e <= -1000 ? -BM : 0; }
void addrow(Node& n, const Row& r) {
  int i = n.m, N = n.A.size();
  assert(i < CAP);
  n.R.push_back(r);
  n.bi.push_back(rhs(r));
  (void)N;
  zmk(n);
  double b = rhs(r) * 1e-4 + 1e-6 * ((cutsn * 7 + i * 37) % 23 + 1);
  n.rb.push_back(b);
  n.Bi.resize((i + 1) * CAP, 0.0);
  double ax = 0;
  vector<double> g(CAP, 0.0);
  for (int k = 0; k < i; k++)
    if (n.B[k] >= 0 || ismu(n.B[k])) {
      double a = n.B[k] >= 0 ? co(n, r, n.B[k]) * .5 : mc(r, -3000 - n.B[k]);
      if (a) {
        ax += a * n.x[k];
        for (int q = 0; q < i; q++) g[q] += a * n.Bi[k * CAP + q];
      }
    }
  for (int k = 0; k <= i; k++) n.Bi[k * CAP + i] = 0;
  double* z = &n.Bi[i * CAP];
  if (b - ax >= 0) {
    for (int q = 0; q < i; q++) z[q] = -g[q];
    z[i] = 1;
    n.B.push_back(-1 - i);
    n.x.push_back(b - ax);
    n.p.push_back(0);
  } else {
    for (int q = 0; q < i; q++) z[q] = g[q];
    z[i] = -1;
    n.B.push_back(-1000 - i);
    n.x.push_back(ax - b);
    n.p.push_back(BM);
    for (int q = 0; q < i; q++) n.p[q] -= BM * g[q];
  }
  n.m++;
}
void rep(Node& n) {
  int m = n.m;
  for (int q = 0; q < m; q++) n.p[q] = 0;
  for (int k = 0; k < m; k++) {
    double c = cst(n, n.B[k]);
    if (c)
      for (int q = 0; q < m; q++) n.p[q] += c * n.Bi[k * CAP + q];
  }
}
void coldstart(Node& n) {
  auto R = n.R;
  n.R.clear();
  n.bi.clear();
  n.rb.clear();
  n.x.clear();
  n.p.clear();
  n.B.clear();
  n.Bi.clear();
  n.m = 0;
  for (auto& r : R) addrow(n, r);
  cold++;
}
double sbound(const Node& n) {
  int m = n.m, N = n.A.size();
  double mn = 1;
  Tot TT;
  alignas(64) double pp[CAP];
  for (int i = 0; i < m; i++) {
    pp[i] = max(0.0, n.p[i]);
    if (pp[i]) TT.add(n.R[i], pp[i]);
  }
  double tot = TT.v();
  PT pt(n, pp);
  for (int j = 1; j < N; j++)
    if (n.al[j]) {
      double r = pt(n, j);
      if (r < mn) mn = r;
    }
  if (mn < 1e-3) return 1e9;
  return tot / mn;
}
double simplex(Node& n) {
  lps++;
  int N = n.A.size();
  alignas(64) double d[CAP];
  double res = 1e9;
  int it = 0;
  static vector<int> L;
  static vector<pair<double, int>> pr;
  L.clear();
  int since = 0;
  for (; it < 6000; it++) {
    int m = n.m;
    int e = INT_MIN;
    double be = 1e-8;
    const double* p = n.p.data();
    PT pt(n, p);
    auto red = [&](int j) { return 1 - pt(n, j); };
    for (int i = 0; i < m; i++)
      if (-p[i] > be) {
        be = -p[i];
        e = -1 - i;
      }
    for (int j = 1; j < J; j++) {
      double z = 0;
      for (int i = 0; i < m; i++)
        if (p[i]) z -= p[i] * mc(n.R[i], j);
      if (z > be) {
        be = z;
        e = -3000 - j;
      }
    }
    double b2 = 0;
    int e2 = -1;
    for (int j : L) {
      double r = red(j);
      if (r > b2) {
        b2 = r;
        e2 = j;
      }
    }
    if (b2 > 1e-7 && since < 60) {
      since++;
      if (b2 > be) {
        be = b2;
        e = e2;
      }
    } else if (since < 60 && e != INT_MIN && be > 1e-3) {
      since++;
    } else {
      since = 0;
      pr.clear();
      double mn = 1;
      for (int j = 1; j < N; j++)
        if (n.al[j]) {
          double r = red(j);
          if (r > 1e-8) pr.push_back({-r, j});
          mn = min(mn, 1 - r);
        }
      if (mn > 1e-3) {
        Tot TT;
        for (int i = 0; i < m; i++)
          if (p[i] > 0) TT.add(n.R[i], p[i]);
        double tot = TT.v();
        bool neg = false;
        for (int i = 0; i < m; i++)
          if (p[i] < -1e-9) neg = true;
        if (!neg && tot / mn <= thr - 2e-5) {
          its += it;
          return tot / mn;
        }
      }
      size_t K = min<size_t>(150, pr.size());
      if (K < pr.size()) nth_element(pr.begin(), pr.begin() + K, pr.end());
      L.clear();
      for (size_t i = 0; i < K; i++) {
        L.push_back(pr[i].second);
        if (-pr[i].first > be) {
          be = -pr[i].first;
          e = pr[i].second;
        }
      }
    }
    if (e == INT_MIN) break;
    if (e >= 0 || ismu(e)) {
      double q[CAP];
      for (int k = 0; k < m; k++) q[k] = e >= 0 ? co(n, n.R[k], e) * .5 : mc(n.R[k], -3000 - e);
      int nz[CAP], nn = 0;
      for (int k = 0; k < m; k++)
        if (q[k]) nz[nn++] = k;
      for (int i = 0; i < m; i++) {
        double z = 0;
        const double* b = &n.Bi[i * CAP];
        for (int k = 0; k < nn; k++) z += b[nz[k]] * q[nz[k]];
        d[i] = z;
      }
    } else
      for (int i = 0; i < m; i++) d[i] = n.Bi[i * CAP - 1 - e];
    int r = -1;
    double q = 1e18;
    for (int i = 0; i < m; i++)
      if (d[i] > 1e-9) {
        double z = n.x[i] / d[i];
        if (z < q - 1e-13 || (z < q + 1e-13 && d[i] > d[r])) {
          q = z;
          r = i;
        }
      }
    if (r < 0) break;
    double dr = 1 / d[r];
    double* br = &n.Bi[r * CAP];
    for (int j = 0; j < m; j++) br[j] *= dr;
    n.x[r] *= dr;
    if (n.x[r] < 0) n.x[r] = 0;
    for (int i = 0; i < m; i++)
      if (i != r && fabs(d[i]) > 1e-13) {
        double f = d[i];
        double* b = &n.Bi[i * CAP];
        for (int j = 0; j < m; j++) b[j] -= f * br[j];
        n.x[i] -= f * n.x[r];
      }
    for (int j = 0; j < m; j++) n.p[j] += be * br[j];
    n.B[r] = e;
  }
  its += it;
  return sbound(n);
}
double solve(Node& n) {
  double v = simplex(n);
  if (v > thr - 2e-5) {
    double o = 0;
    for (int k = 0; k < n.m; k++) o += cst(n, n.B[k]) * n.x[k];
    if (fabs(o - v) > 1e-3 && v > -1) {
      coldstart(n);
      v = simplex(n);
    }
  }
  return v;
}
bool okm(const T& a, int mk) {
  if (!single(a) && comp(a, a, mk)) return false;
  if (mk == (1 << s) - 1) return true;
  for (int c = 0; c < s; c++)
    if (!(mk >> c & 1) && val(a[c])) return true;
  return false;
}
void getw(const Node& n, vector<double>& w) {
  w.assign(n.A.size(), 0);
  for (int k = 0; k < n.m; k++)
    if (n.B[k] >= 0 && n.al[n.B[k]]) w[n.B[k]] = n.x[k];
}
int pool(Node& n, const vector<double>& w) {
  int N = n.A.size(), add = 0;
  vector<Row> P;
  double mu[8] = {0};
  for (int k = 0; k < n.m; k++)
    if (ismu(n.B[k])) mu[-3000 - n.B[k]] = n.x[k];
  for (int c = 0; c < s; c++) {
    P.push_back({'U', c, 0, 0});
    for (int l = 0; l < n.u[c]; l++) {
      P.push_back({'Q', c, l, 0});
      for (int k = 0; k < l; k++) P.push_back({'R', c, l, k});
    }
  }
  for (int mk = 1; mk < (1 << s) - 1; mk++) P.push_back({'M', mk, 0, 0});
  for (auto& r : P) {
    double z = 0;
    for (int j = 0; j < N; j++)
      if (w[j] > 0) z += w[j] * co(n, r, j) * .5;
    for (int j = 1; j < J; j++) z += mu[j] * mc(r, j);
    if (z > rhs(r) * 1e-4 + 1e-3) {
      bool dup = false;
      for (auto& q : n.R)
        if (q.k == r.k && q.a == r.a && q.b == r.b && q.c == r.c) dup = true;
      if (!dup) {
        addrow(n, r);
        add++;
      }
    }
  }
  return add;
}
int cliq(Node& n, const vector<double>& w) {
  int N = n.A.size(), add = 0;
  auto& A = n.A;
  vector<int> S;
  for (int j = 0; j < N; j++)
    if (w[j] > 1e-6) S.push_back(j);
  sort(S.begin(), S.end(), [&](int a, int b) { return w[a] > w[b]; });
  for (int mk = 1; mk < (1 << s); mk++) {
    double b = cpI[s - __builtin_popcount(mk)] * 1e-4, best = b + 0.02;
    vector<int> bq;
    for (int st : S) {
      if (w[st] < 0.05) break;
      if (!okm(A[st], mk)) continue;
      vector<int> Q{st};
      double z = w[st];
      for (int j : S)
        if (j != st && okm(A[j], mk)) {
          bool ok = true;
          for (int k : Q)
            if (comp(A[j], A[k], mk)) {
              ok = false;
              break;
            }
          if (ok) {
            Q.push_back(j);
            z += w[j];
          }
        }
      if (z > best) {
        best = z;
        bq = Q;
      }
    }
    if (bq.size() && n.m < CAP - 40) {
      Cut K;
      K.id = ++cutid;
      K.mk = mk;
      K.in.assign(N, 0);
      for (int j : bq) K.in[j] = 1;
      vector<int> Q = bq;
      for (int j = 0; j < N; j++)
        if (n.al[j] && !K.in[j] && okm(A[j], mk)) {
          bool ok = true;
          for (int k : Q)
            if (comp(A[j], A[k], mk)) {
              ok = false;
              break;
            }
          if (ok) {
            Q.push_back(j);
            K.in[j] = 1;
          }
        }
      if (lg) {
        fprintf(lg, "K%d %d ", K.id, mk);
        for (int j : Q) fputs(str(A[j]).c_str(), lg);
        fputc('\n', lg);
      }
      n.K.push_back(K);
      cutsn++;
      addrow(n, {'K', K.id, (int)n.K.size() - 1, mk});
      add++;
    }
  }
  return add;
}
double bound(Node& n, vector<double>& w, int rounds) {
  double v = solve(n);
  for (int r = 0; v > thr - 2e-5; r++) {
    getw(n, w);
    int a = pool(n, w);
    if (!a) {
      if (r >= rounds) break;
      a = cliq(n, w);
      if (!a) break;
    }
    v = solve(n);
  }
  return v;
}
// exact integer certificate; true if proved. First p*2^22 rounded up, then p*D rounded to nearest for small common denominators D.
bool cert(const Node& n, string& out) {
  int m = n.m, N = n.A.size();
  vector<ll> P(m);
  bool ok = false;
  for (int D = 0; D <= 5000 && !ok; D++) {
    ll tot = 0;
    if (D == 0) {
      for (int i = 0; i < m; i++) P[i] = n.p[i] > 1e-7 ? (ll)ceil(n.p[i] * 4194304) : 0;
    } else {
      bool g = true;
      for (int i = 0; i < m && g; i++) {
        double z = max(0.0, n.p[i]) * D;
        P[i] = llround(z);
        if (fabs(z - P[i]) > 1e-5 * D + 1e-7 || fabs(z - P[i]) > .01) g = false;
      }
      if (!g) continue;
    }
    tot = LLONG_MIN;
    for (int j = 0; j < J; j++) {
      ll y = 0;
      for (int i = 0; i < m; i++)
        if (P[i]) y += P[i] * rhj(n.R[i], j);
      tot = max(tot, y);
    }
    ll mn = LLONG_MAX;
    ll CP[5][64] = {}, CZ[32] = {};
    {  // exact doubled coefficients, separable by colour (rows L,T,Q,U,R,O) plus zero mask (M)
      for (int i = 0; i < m; i++)
        if (P[i]) {
          const Row& r = n.R[i];
          ll x = P[i];
          switch (r.k) {
            case 'L':
              CP[r.a][r.b * 3 + 1] += x;
              CP[r.a][r.b * 3 + 2] += 2 * x;
              break;
            case 'T':
              for (int v = 0; v < 3; v++) CP[r.a][r.b * 3 + v] -= 2 * x;
              break;
            case 'Q':
              CP[r.a][r.b * 3 + 2] += 2 * x;
              CP[r.a][r.b * 3] -= 2 * x;
              break;
            case 'U':
              CP[r.a][FR * 3 + 2] += 2 * x;
              CP[r.a][FR * 3] -= 2 * x;
              break;
            case 'R':
              for (int l : {r.b, r.c}) {
                CP[r.a][l * 3 + 1] -= x;
                CP[r.a][l * 3 + 2] -= 2 * x;
              }
              break;
            case 'M':
              for (int z = 0; z < 32; z++)
                if ((z & r.a) == r.a) CZ[z] += 2 * x;
              break;
            case 'O':
              for (int c = 0; c < s; c++) {
                int q = val(F0[c]);
                if (q == 2) CP[c][0] += 2 * x, CP[c][2] -= 4 * x;
                if (q == 0) CP[c][2] += 2 * x;
              }
              break;
          }
        }
    }
    for (int j = 1; j < N; j++)
      if (n.al[j]) {
        ll r = 0;
        const T& x = n.A[j];
        for (int c = 0; c < s; c++) r += CP[c][(int)x[c]];
        r += CZ[n.zm[j]];
        mn = min(mn, r);
      }
    if (mn < 0) continue;
    ok = (mn >= 0 && tot < 0) || (mn > 0 && 2 * (__int128)tot <= (__int128)THI * mn);
  }
  if (ok && EM) {
    lastI.clear();
    OB += "P";
    for (int i = 0; i < m; i++)
      if (P[i] && n.R[i].k != 'V') {
        lastI.push_back({n.R[i], P[i]});
        OB += rstr(n.R[i], P[i]);
      }
    OB += "\n";
  }
  if (ok && lg) {
    out = "P";
    char b[64];
    for (int i = 0; i < m; i++)
      if (P[i]) {
        auto& r = n.R[i];
        if (r.k == 'K')
          sprintf(b, " K%d:%lld", r.a, P[i]);
        else if (r.k == 'O' || r.k == 'V')
          sprintf(b, " %c:%lld", r.k, P[i]);
        else if (r.k == 'U' || r.k == 'M')
          sprintf(b, " %c%d:%lld", r.k, r.a, P[i]);
        else if (r.k == 'R')
          sprintf(b, " R%d,%d,%d:%lld", r.a, r.b, r.c, P[i]);
        else
          sprintf(b, " %c%d,%d:%lld", r.k, r.a, r.b, P[i]);
        out += b;
      }
    out += "\n";
  }
  return ok;
}
inline bool selfw(const T& t, int c) {
  if (val(t[c]) != 1) return false;
  for (int d = 0; d < s; d++)
    if (d != c && val(t[d])) return false;
  return true;
}
inline bool wit(const T& t, int c, const T& y) {
  int v = val(t[c]);
  if (lab(t[c]) != lab(y[c]) || val(y[c]) != (v == 2 ? 0 : 1)) return false;
  return comp(t, y, ((1 << s) - 1) & ~(1 << c)) < 2 && nd(t, y);
}
bool in(const vector<T>& F, const T& t) { return find(F.begin(), F.end(), t) != F.end(); }
int ZR = 0;
long zk = 0;
static int LW[5][FR + 1][3];
bool filter(Node& n) {
  int N = n.A.size();
  if (n.wc.size() != (size_t)N) n.wc.assign(N, {0, 0, 0, 0, 0});
  static vector<int> bk[5][FR + 1][3];
  bool ch = true;
  while (ch) {
    ch = false;
    for (int c = 0; c < s; c++)
      for (auto& x : bk[c])
        for (auto& y : x) y.clear();
    for (int j = 1; j < N; j++)
      if (n.al[j])
        for (int c = 0; c < s; c++) bk[c][lab(n.A[j][c])][val(n.A[j][c])].push_back(j);
    if (ZR)
      for (int c = 0; c < s; c++) {
        bool hF = false, bare = false;
        for (auto& f : n.F) hF |= val(f[c]) == 2;
        for (auto& f : n.F)
          if (val(f[c]) == 0 && bk[c][lab(f[c])][2].empty()) bare = true;
        if (hF && bare) return false;
        if (bare) {
          for (int l = 0; l <= FR; l++)
            for (int j : bk[c][l][2])
              if (n.al[j]) {
                n.al[j] = 0;
                ch = true;
                zk++;
              }
        }
        if (hF)
          for (int l = 0; l <= FR; l++)
            if (bk[c][l][2].empty())
              for (int j : bk[c][l][0])
                if (n.al[j]) {
                  n.al[j] = 0;
                  ch = true;
                  zk++;
                }
      }
    for (int i = 1; i < N; i++)
      if (n.al[i]) {
        const T& t = n.A[i];
        bool ok = true;
        for (int c = 0; c < s && ok; c++)
          if (val(t[c]) && !selfw(t, c)) {
            if (n.wc[i][c] && n.al[n.wc[i][c]]) continue;
            bool f = false;
            int mk = ((1 << s) - 1) & ~(1 << c);
            int& lw = LW[c][lab(t[c])][val(t[c]) == 2 ? 0 : 1];
            if (lw > 0 && lw < N && n.al[lw] && n.A[lw][c] == lab(t[c]) * 3 + (val(t[c]) == 2 ? 0 : 1) &&
                comp(t, n.A[lw], mk) < 2 && nd(t, n.A[lw])) {
              n.wc[i][c] = lw;
              continue;
            }
            for (int j : bk[c][lab(t[c])][val(t[c]) == 2 ? 0 : 1])
              if (n.al[j] && comp(t, n.A[j], mk) < 2 && nd(t, n.A[j])) {
                f = true;
                n.wc[i][c] = lw = j;
                break;
              }
            ok = f;
          }
        if (!ok) {
          n.al[i] = 0;
          ch = true;
          if (in(n.F, t)) return false;
        }
      }
  }
  return true;
}
bool NOSYM = getenv("NOSYM") != nullptr;
bool eqc(int a, int b) {
  if (NOSYM) return a == b;
  for (int j = 0; j < J; j++)
    if (RK[j][a] != RK[j][b]) return false;
  return true;
}
void orbit(const vector<T>& F, const array<int, 5>& u, const T& t, set<T>& O) {
  O.insert(t);
  int P[5] = {0, 1, 2, 3, 4};
  do {
    bool ok = true;
    int mp[5][FR + 1];
    memset(mp, -1, sizeof mp);
    for (int c = 0; c < s && ok; c++) {
      if (u[c] != u[P[c]] || !eqc(c, P[c])) ok = false;
      for (auto& f : F)
        if (ok) {
          if (val(f[c]) != val(f[P[c]])) {
            ok = false;
            break;
          }
          int a = lab(f[c]), b = lab(f[P[c]]);
          if (mp[c][a] == -1)
            mp[c][a] = b;
          else if (mp[c][a] != b)
            ok = false;
        }
      for (int a = 0; a < u[c] && ok; a++)
        for (int b = 0; b < a; b++)
          if (mp[c][a] == mp[c][b]) ok = false;
    }
    if (ok) {
      T y{};
      for (int c = 0; c < s; c++) {
        int l = lab(t[c]);
        y[P[c]] = (l == FR ? FR : mp[c][l]) * 3 + val(t[c]);
      }
      O.insert(y);
    }
  } while (next_permutation(P, P + s));
}
void rowsfor(Node& n, const array<int, 5>& u0) {  // base rows for labels not yet having them
  for (int c = 0; c < s; c++)
    for (int l = 0; l < n.u[c]; l++) {
      if (l >= u0[c]) addrow(n, {'L', c, l, 0});
      bool hub = false;
      for (auto& f : n.F) hub |= f[c] == l * 3 + 2;
      if (hub) {
        bool h = false;
        for (auto& r : n.R)
          if (r.k == 'T' && r.a == c && r.b == l) h = true;
        if (!h) addrow(n, {'T', c, l, 0});
      }
    }
}
long exk = 0;
void zrow(Node& n, const T& t) {
  if (J == 1) return;
  int z = 0;
  for (int c = 0; c < s; c++) {
    if (val(t[c]) == 2) return;
    if (val(t[c]) == 0) z |= 1 << c;
  }
  if (!z) return;
  bool nt = false;
  for (int j = 0; j < J; j++) nt |= rhj({'Z', z, 0, 0}, j) < 0;
  if (!nt) return;
  for (auto& r : n.R)
    if (r.k == 'Z' && r.a == z) return;
  addrow(n, {'Z', z, 0, 0});
}
struct Kill {
  vector<array<array<bool, 64>, 5>> K;
  vector<vector<int>> M;
  mutable vector<char> used;
  void init(const vector<T>& F, const array<int, 5>& u) {
    int f = F.size(), R = f <= 4 ? 2 : f <= 6 ? 1 : 0;
    if (!DOM) return;
    if (DOM == 1) R = 0;
    vector<int> mu(f, -R);
    auto tryit = [&]() {
      int S = 0;
      bool nz = false;
      for (int x : mu) S += x, nz |= x != 0;
      if (!nz || S == 0) return;
      int mj = -S;
      array<array<bool, 64>, 5> A;
      for (int c = 0; c < s; c++) {
        int L[FR + 1] = {0};
        for (int i = 0; i < f; i++) L[lab(F[i][c])] += mu[i] * val(F[i][c]);
        int pos = 0;
        for (int l = 0; l < u[c]; l++) pos += L[l] > 0;
        if (mj > 0 && pos) return;
        if (pos > 1) return;
        A[c].fill(false);
        for (int l = 0; l <= FR; l++)
          if (l < u[c] || l == FR)
            for (int v = 0; v < 3; v++) {
              bool ok;
              if (l == FR)
                ok = pos == 0 && (mj < 0 || v == 0);
              else
                ok = (pos == 0 || L[l] > 0) && L[l] + mj * v <= 0;
              A[c][l * 3 + v] = ok;
            }
      }
      K.push_back(A);
      M.push_back(mu);
      used.push_back(0);
    };
    if (R == 0) {
      for (int i = 0; i < f; i++)
        for (int q : {-1, 1}) {
          fill(mu.begin(), mu.end(), 0);
          mu[i] = q;
          tryit();
        }
      return;
    }
    while (true) {
      tryit();
      int i = 0;
      while (i < f && ++mu[i] > R) mu[i++] = -R;
      if (i == f) break;
    }
  }
  bool operator()(const T& t) const {
    for (size_t i = 0; i < K.size(); i++) {
      auto& A = K[i];
      bool ok = true;
      for (int c = 0; c < s && ok; c++) ok = A[c][(int)t[c]];
      if (ok) {
        used[i] = 1;
        return true;
      }
    }
    return false;
  }
  void emit() const {
    if (EM)
      for (size_t i = 0; i < K.size(); i++)
        if (used[i]) {
          OB += "E";
          for (int x : M[i]) OB += " " + to_string(x);
          OB += "\n";
        }
  }
};
void child(const Node& n, const T& t, Node& k) {
  if (EM) OB += "B " + str(t) + "\n";
  T ti = t;
  k.u = n.u;
  for (int c = 0; c < s; c++)
    if (lab(t[c]) == FR) {
      ti[c] = n.u[c] * 3 + val(t[c]);
      k.u[c]++;
    }
  k.F = n.F;
  k.F.push_back(ti);
  Kill KL;
  KL.init(k.F, k.u);
  vector<int>& par = k.par;
  int N = n.A.size();
  vector<int> mapo(N, -1);
  vector<char> bas(N, 0);
  for (int e : n.B)
    if (e >= 0) bas[e] = 1;
  for (int j = 0; j < N; j++) {
    if (j == 0) {
      k.A.push_back(n.A[0]);
      k.al.push_back(0);
      par.push_back(0);
      mapo[0] = 0;
      continue;
    }
    bool got = false;
    if (n.al[j]) {
      const T& a = n.A[j];
      vector<T> L{a};
      for (int c = 0; c < s; c++)
        if (lab(t[c]) == FR && lab(a[c]) == FR) {
          int z = L.size();
          for (int i = 0; i < z; i++) {
            T b = L[i];
            b[c] = n.u[c] * 3 + val(a[c]);
            L.push_back(b);
          }
        }
      for (size_t q = 0; q < L.size(); q++)
        if (comp(L[q], ti, (1 << s) - 1) == 2 && (in(k.F, L[q]) || !KL(L[q]) || (exk++, false))) {
          if (q == 0) {
            got = true;
            mapo[j] = k.A.size();
          }
          k.A.push_back(L[q]);
          k.al.push_back(1);
          par.push_back(j);
        }
    }
    if (!got && bas[j]) {
      mapo[j] = k.A.size();
      k.A.push_back(n.A[j]);
      k.al.push_back(0);
      par.push_back(j);
    }
  }
  // drop rows with basic slack among lazily added kinds
  vector<char> dr(n.m, 0), dc(n.m, 0);
  for (int r = 0; r < n.m; r++) {
    int e = n.B[r];
    if (e < 0 && e > -1000) {
      int i = -1 - e;
      char c = n.R[i].k;
      if (c == 'K' || c == 'R' || c == 'M' || c == 'Q' || c == 'U') {
        dr[r] = 1;
        dc[i] = 1;
      }
    }
  }
  vector<int> ni(n.m, -1);
  int m = 0;
  for (int i = 0; i < n.m; i++)
    if (!dc[i]) ni[i] = m++;
  k.m = m;
  int K = k.A.size();
  k.Bi.assign(m * CAP, 0.0);
  for (int i = 0; i < n.m; i++)
    if (!dc[i]) {
      Row r = n.R[i];
      if (r.k == 'K') {
        Cut q;
        q.id = n.K[r.b].id;
        q.mk = n.K[r.b].mk;
        q.in.resize(K);
        for (int j = 0; j < K; j++) q.in[j] = n.K[r.b].in[par[j]];
        k.K.push_back(q);
        r.b = k.K.size() - 1;
      }
      k.R.push_back(r);
      k.rb.push_back(n.rb[i]);
      k.bi.push_back(n.bi[i]);
      k.p.push_back(n.p[i]);
    }
  int z = 0;
  for (int r = 0; r < n.m; r++)
    if (!dr[r]) {
      int e = n.B[r];
      k.B.push_back(e >= 0 ? mapo[e] : ismu(e) ? e : e <= -1000 ? -1000 - ni[-1000 - e] : -1 - ni[-1 - e]);
      k.x.push_back(n.x[r]);
      for (int i = 0; i < n.m; i++)
        if (!dc[i]) k.Bi[z * CAP + ni[i]] = n.Bi[r * CAP + i];
      z++;
    }
  KL.emit();
  zmk(k);
  rep(k);
  rowsfor(k, n.u);
  zrow(k, t);
}
struct Tim {
  double& a;
  double b;
  Tim(double& x) : a(x), b(el()) {}
  ~Tim() { a += el() - b; }
};
double tN, tR, tF, tP, tL, tC, tM, tE, tO;
// work at a node: lists of witnesses and clauses; estimate of a branch = (number of patterns compatible)^AL
double AL = 2, GA = 1;
int MODE = 3, RC = 1, ORD = 0, MAXDEL = 400;
long cntW = 0, cntM = 0, cntS = 0;
int VB = 0, BD = 8, LPF = 1;
double SF = 1.5;
int ES = 600;
struct Est {
  const Node& n;
  vector<float> e;
  vector<int> al;
  Est(const Node& n_) : n(n_), e(n_.A.size(), -1.f) {
    for (int j = 1; j < (int)n.A.size(); j++)
      if (n.al[j]) al.push_back(j);
    if ((int)al.size() > ES) {
      vector<int> b;
      for (int i = 0; i < ES; i++) b.push_back(al[(size_t)i * al.size() / ES]);
      sc = al.size() / (double)ES;
      al = b;
    }
  }
  double sc = 1;
  double operator()(int j) {
    if (e[j] >= 0) return e[j];
    unsigned char tb[5][64];
    for (int c = 0; c < s; c++)
      for (int x = 0; x < 63; x++) tb[c][x] = DOM ? NT[(int)n.A[j][c]][x] : CT[(int)n.A[j][c]][x] ? 7 : 0;
    int k = 0;
    for (int i : al) {
      const T& t = n.A[i];
      int r = 0;
      for (int c = 0; c < s; c++) r |= tb[c][(int)t[c]];
      k += r == 7;
    }
    return e[j] = pow(k * sc * .01 + 1e-3, AL);
  }
};
// greedy: delete support patterns until the LP closes; the patterns not covered by the last dual are the clause
vector<Row> mR;
vector<double> mP;
bool missed(Node& n, Est& E, double lim, vector<int>& C, double& sc) {
  vector<char> sal = n.al;
  auto sB = n.B;
  auto sx = n.x, sp = n.p, sBi = n.Bi;
  bool ok = false;
  vector<double> w;
  double sum = 0;
  double v = 1e9;
  int ndel = 0;
  for (int it = 0; it < MAXDEL; it++) {
    getw(n, w);
    int b = -1;
    double bg = 0;
    for (int k = 0; k < n.m; k++) {
      int j = n.B[k];
      if (j > 0 && n.al[j] && w[j] > 1e-7 && !in(n.F, n.A[j])) {
        double g = w[j] / pow(E(j), GA);
        if (g > bg) {
          bg = g;
          b = j;
        }
      }
    }
    if (b < 0) break;
    n.al[b] = 0;
    sum += E(b);
    if (BD > 1) {
      static vector<pair<double, int>> g;
      g.clear();
      for (int k = 0; k < n.m; k++) {
        int j = n.B[k];
        if (j > 0 && n.al[j] && w[j] > 1e-7 && !in(n.F, n.A[j])) g.push_back({-w[j] / pow(E(j), GA), j});
      }
      sort(g.begin(), g.end());
      int bd = max(BD - 1, ndel / 2);
      for (int q = 0; q < bd && q < (int)g.size() && -g[q].first > bg * (ndel > 50 ? .3 : .6); q++, ndel++) {
        n.al[g[q].second] = 0;
        sum += E(g[q].second);
      }
    }
    if (sum > lim * SF) break;
    rep(n);
    v = simplex(n);
    if (v <= thr - 1e-5) {
      ok = true;
      break;
    }
  }
  if (ok) {
    alignas(64) double pp[CAP];
    double mn = 1;
    Tot TT;
    for (int i = 0; i < n.m; i++) {
      pp[i] = max(0.0, n.p[i]);
      if (pp[i]) TT.add(n.R[i], pp[i]);
    }
    mR = n.R;
    mP.assign(pp, pp + n.m);
    double tot = TT.v();
    (void)mn;
    int N = n.A.size();
    PT pt(n, pp);
    double m0 = max(tot / thr, 1e-6);
    C.clear();
    sc = 0;
    for (int j = 1; j < N; j++)
      if (sal[j] && !n.al[j] && pt(n, j) < m0 + 1e-7) {
        if (in(n.F, n.A[j])) {
          ok = false;
          break;
        }
        C.push_back(j);
        sc += E(j);
      }
  }
  n.al = sal;
  n.B = sB;
  n.x = sx;
  n.p = sp;
  n.Bi = sBi;
  return ok && C.size();
}

// clause store: every P at the node contains a pattern of each stored clause (coefficient too small in a dual solution).
int LEARN = 1, MAXCL = 80, LF = 6;
double dT[20];
long dC[20], dA[20];
long acdel = 0;
struct Dual {
  bool ok = false;
  vector<Row> R;
  vector<double> p;
};
Dual last;
struct CB {
  unsigned char tb[5][64];
  CB(const T& a) {
    for (int c = 0; c < s; c++)
      for (int x = 0; x < 63; x++) tb[c][x] = CT[(int)a[c]][x] ? 1 : 0;
  }
  bool operator()(const T& t) const {
    int r = 0;
    for (int c = 0; c < s; c++) r |= tb[c][(int)t[c]];
    return r;
  }
};
// arc consistency: delete a pattern that meets no member of some clause. false if some clause is empty
bool prop(Node& n) {
  int N = n.A.size();
  bool ch = true;
  int rounds = 0;
  while (ch && rounds++ < 4) {
    ch = false;
    for (auto& C : n.cl) {
      size_t z = 0;
      for (int j : C)
        if (n.al[j]) C[z++] = j;
      C.resize(z);
      int cid_ = n.cid[&C - &n.cl[0]];
      if (C.empty()) {
        PL.push_back(cid_);
        return false;
      }
      bool lg_ = false;
      if (z > 400) continue;
      // members sorted as they come; early exit
      vector<unsigned char> okv;
      for (int j = 1; j < N; j++)
        if (n.al[j]) {
          bool ok = false;
          const T& t = n.A[j];
          for (size_t i = 0; i < z && !ok; i++) {
            const T& a = n.A[C[(i * 7 + j) % z]];
            int r = 0;
            for (int c = 0; c < s; c++) r |= NT[(int)a[c]][(int)t[c]];
            ok = (DOM ? r == 7 : (r & 1)) || C[(i * 7 + j) % z] == j;
          }
          if (!ok && z % 7 == 0)
            for (size_t i = 0; i < z && !ok; i++) {
              const T& a = n.A[C[i]];
              int r = 0;
              for (int c = 0; c < s; c++) r |= NT[(int)a[c]][(int)t[c]];
              ok = (DOM ? r == 7 : (r & 1)) || C[i] == j;
            }
          if (!ok) {
            if (!lg_) PL.push_back(cid_), lg_ = true;
            n.al[j] = 0;
            ch = true;
            acdel++;
            if (in(n.F, t)) return false;
          }
        }
    }
  }
  return true;
}
bool propE(Node& n) {
  PL.clear();
  bool r = prop(n);
  if (EM && PL.size()) {
    OB += "N";
    for (int x : PL) {
      if (x == -2)
        useBadZ++;
      else if (x == -1)
        useBadR++;
      OB += " " + to_string(x);
    }
    OB += "\n";
    if (!r) OB += "X\n";
  }
  return r;
}
bool filterE(Node& n) {
  long a = EM ? count(n.al.begin(), n.al.end(), 1) : 0;
  bool r = filter(n);
  if (EM && (!r || count(n.al.begin(), n.al.end(), 1) != a)) {
    OB += "W\n";
    if (!r) OB += "X\n";
  }
  return r;
}
// integers for a clause: every living pattern outside C must be covered exactly
bool exact(const Node& n, const vector<char>& inC, const vector<pair<Row, ll>>& I) {
  ll tot = LLONG_MIN;
  for (int j = 0; j < J; j++) {
    ll y = 0;
    for (auto& x : I) y += x.second * rhj(x.first, j);
    tot = max(tot, y);
  }
  for (int j = 1; j < (int)n.A.size(); j++)
    if (n.al[j] && !inC[j]) {
      ll b = 0;
      for (auto& x : I) b += x.second * co(n, x.first, j);
      if (b < 1 || 2 * (__int128)tot > (__int128)THI * b) return false;
    }
  return true;
}
int emitcl(const Node& n, const vector<int>& C, const vector<Row>& R, const vector<double>& p, bool fromlast,
           bool zbad) {
  if (!EM) return 0;
  if (zbad) return badZ++, -2;
  vector<char> in(n.A.size(), 0);
  for (int j : C) in[j] = 1;
  if (fromlast && exact(n, in, lastI)) {
    OB += "c\n";
    nc++;
    return nCl++;
  }
  vector<pair<Row, ll>> I;
  auto go = [&] {
    if (!exact(n, in, I)) return false;
    OB += "C";
    for (auto& x : I) OB += rstr(x.first, x.second);
    OB += "\n";
    return true;
  };
  for (int D = 1; D <= 1000000; D += 1) {
    I.clear();
    bool g = true;
    for (size_t i = 0; i < R.size() && g; i++) {
      double z = max(0.0, p[i]) * D;
      ll q = llround(z);
      if (fabs(z - q) > 1e-5 * D + 1e-7 || fabs(z - q) > .01) g = false;
      if (q && R[i].k != 'V') I.push_back({R[i], q});
    }
    if (g && go()) {
      nC++;
      return nCl++;
    }
  }
  for (int sh : {0, 1}) {
    I.clear();
    for (size_t i = 0; i < R.size(); i++)
      if (p[i] > 1e-7 && R[i].k != 'V')
        I.push_back({R[i], sh ? (ll)llround(p[i] * 4194304) : (ll)ceil(p[i] * 4194304)});
    if (go()) {
      nC++;
      return nCl++;
    }
  }
  badR++;
  return -1;
}
void addcl(Node& n, vector<int> C, const vector<Row>& R, const vector<double>& p, bool fromlast, bool zbad) {
  if (C.empty()) return;
  for (int j : C)
    if (in(n.F, n.A[j])) return;
  for (auto& D : n.cl)
    if (D == C) return;
  int id = emitcl(n, C, R, p, fromlast, zbad);
  if (id < 0 && STRICT) return;
  n.cl.push_back(C);
  n.cid.push_back(id);
  if ((int)n.cl.size() > MAXCL) {
    size_t b = 0;
    for (size_t i = 0; i < n.cl.size(); i++)
      if (n.cl[i].size() > n.cl[b].size()) b = i;
    n.cl.erase(n.cl.begin() + b);
    n.cid.erase(n.cid.begin() + b);
  }
}
void learn(Node& n, const Dual& D) {
  Tim _(tN);
  if (!D.ok || !LEARN) return;
  bool zbad = false, dropped = false;
  Tot TT;
  vector<pair<Row, double>> U;
  for (size_t i = 0; i < D.R.size(); i++) {
    double p = D.p[i];
    if (p < 1e-7) continue;
    const Row& r = D.R[i];
    bool good = true;
    if (r.k == 'Z') {
      bool h = false;
      for (auto& q : n.R) h |= q.k == 'Z' && q.a == r.a;
      if (!h) {
        if (FIXZ) {
          dropped = true;
          continue;
        }
        zbad = true;
      }
    }  // row Z needs a type of F at this node; with FIXZ it is left out, and the clause gets longer

    if (strchr("LTQR", r.k) && (r.b >= n.u[r.a])) good = false;
    if (r.k == 'R' && r.c >= n.u[r.a]) good = false;
    if (r.k == 'T') {
      bool h = false;
      for (auto& f : n.F) h |= f[r.a] == r.b * 3 + 2;
      good &= h;
    }
    if (r.k == 'U') good = false;
    if (!good) {
      if (r.k == 'L') return;
      return;
    }
    U.push_back({r, p});
    TT.add(r, p);
  }
  double tot = TT.v();
  if (tot <= 1e-6) return;
  double m0 = tot / thr;
  vector<int> C;
  int N = n.A.size();
  for (int j = 1; j < N; j++)
    if (n.al[j]) {
      double r = 0;
      for (auto& x : U) r += x.second * co(n, x.first, j) * .5;
      if (r < m0 - 1e-7) { C.push_back(j); }
    }
  vector<Row> UR;
  vector<double> Up;
  for (auto& x : U) UR.push_back(x.first), Up.push_back(x.second);
  addcl(n, C, UR, Up, !dropped, zbad);
}
void mkchild(const Node& n, const T& pt, Node& k) {
  Tim _(tO);
  child(n, pt, k);
  if (!LEARN) return;
  int K = k.A.size();
  vector<char> m(n.A.size());
  for (auto& C : n.cl) {
    fill(m.begin(), m.end(), 0);
    bool sat = false;
    for (int j : C) {
      m[j] = 1;
      if (n.A[j] == pt) sat = true;
    }
    if (sat) continue;
    vector<int> D;
    for (int q = 1; q < K; q++)
      if (k.al[q] && m[k.par[q]]) D.push_back(q);
    k.cl.push_back(D);
    k.cid.push_back(n.cid[&C - &n.cl[0]]);
  }
  // a clause that contains the pattern pt is satisfied by the new type; others stay, refined
}
// filter + clauses + LP; true if the node is closed
int FL = 1;
bool close_(Node& n, vector<double>& w, double& v, bool light = false) {
  last.ok = false;
  if (LPF && n.wc.empty()) {
    {
      Tim _(tL);
      rep(n);
      v = bound(n, w, 0);
    }
    if (v <= thr + 1e-5) {
      string o;
      if (cert(n, o)) {
        last.ok = true;
        last.R = n.R;
        last.p = n.p;
        return true;
      }
    }
  }
  for (int r = 0; r < 3; r++) {
    long a0 = acdel;
    if (!light || !FL) {
      Tim _(tF);
      if (!filterE(n)) return true;
    }
    {
      Tim _(tP);
      if (LEARN && !propE(n)) return true;
    }
    if (acdel == a0) break;
  }
  {
    Tim _(tL);
    rep(n);
    v = bound(n, w, 0);
  }
  if (v <= thr + 1e-5) {
    Tim _(tC);
    string o;
    bool ok = cert(n, o);
    if (!ok) {
      coldstart(n);
      simplex(n);
      ok = cert(n, o);
    }
    if (ok) {
      last.ok = true;
      last.R = n.R;
      last.p = n.p;
      return true;
    }
    certfail++;
  }
  return false;
}
double PA = 1;
int SR = 1, ME = 4;
vector<Node> kids;
vector<double> kidE;
vector<string> kidS;
void rec(Node& n) {
  if (stop_) return;
  if (el() > tl) {
    stop_ = true;
    return;
  }
  if (CF && OB.size() > (1u << 20)) {
    fputs(OB.c_str(), CF);
    OB.clear();
  }
  nodes++;
  eRec += kw;
  dep[n.F.size()]++;
  vector<double> w;
  int depth = n.F.size();
  set<T> open;
  int loopno = 0;
  while (true) {
    double ti0 = el(), v = 0;
    if (close_(n, w, v)) {
      eTm += kw * (el() - ti0);
      return;
    }
    if (VB && nodes <= 1) {
      printf("  root bound %.4f cand %zu alive %ld rows %d t %.2f\n", v, n.A.size(),
             (long)count(n.al.begin(), n.al.end(), 1), n.m, el());
      fflush(stdout);
    }
    if (certfail > 200) {
      puts("certfail");
      stop_ = true;
      return;
    }
    if (el() > tl) {
      stop_ = true;
      return;
    }
    getw(n, w);
    int N = n.A.size();
    dC[depth]++;
    dA[depth] += count(n.al.begin(), n.al.end(), 1);
    dT[depth] += el() - ti0;
    Est E(n);
    double te = el();
    double best = 1e300;
    vector<int> bc;
    int kind = -1;
    if (MODE & 1)
      for (int fi = 0; fi < depth; fi++)
        for (int c = 0; c < s; c++) {
          const T& f = n.F[fi];
          if (!val(f[c]) || selfw(f, c)) continue;
          bool ok = false;
          for (auto& y : n.F)
            if (wit(f, c, y)) ok = true;
          if (ok) continue;
          vector<int> X;
          double z = 0;
          for (int j = 1; j < N; j++)
            if (n.al[j] && wit(f, c, n.A[j]) && !in(n.F, n.A[j])) {
              X.push_back(j);
              if (z < best) z += E(j);
            }
          if (X.empty()) {
            if (EM) OB += "W\nX\n";
            return;
          }
          if (z < best) {
            best = z;
            bc = X;
            kind = 0;
          }
        }
    if (ZR)
      for (int c = 0; c < s; c++) {
        bool hF = false;
        for (auto& f : n.F) hF |= val(f[c]) == 2;
        if (!hF) continue;
        for (auto& g : n.F)
          if (val(g[c]) == 0) {
            bool h = false;
            for (auto& f : n.F) h |= f[c] == lab(g[c]) * 3 + 2;
            if (h) continue;
            vector<int> X;
            double z = 0;
            for (int j = 1; j < N; j++)
              if (n.al[j] && n.A[j][c] == lab(g[c]) * 3 + 2) {
                X.push_back(j);
                if (z < best) z += E(j);
              }
            if (X.empty()) return;
            if (z < best) {
              best = z;
              bc = X;
              kind = 0;
            }
          }
      }
    for (auto& C : n.cl) {
      double z = 0;
      for (int j : C)
        if (n.al[j] && z < best) z += E(j);
      if (z < best) {
        best = z;
        bc.clear();
        for (int j : C)
          if (n.al[j]) bc.push_back(j);
        kind = 2;
      }
    }
    tE += el() - te;
    if (MODE & 2 && (kind < 0 || loopno++ % ME == 0)) {
      Tim _(tM);
      vector<int> X;
      double z;
      if (missed(n, E, best, X, z)) {
        if (LEARN) addcl(n, X, mR, mP, false, false);
        if (z < best) {
          best = z;
          bc = X;
          kind = 1;
        }
      }
    }
    if (kind < 0) {
      found = true;
      printf("no branching possible, bound %.5f, F =", v);
      for (auto& f : n.F) printf(" %s", str(f).c_str());
      puts("");
      stop_ = true;
      return;
    }
    if (kind == 0) cntW++;
    if (kind == 1) cntM++;
    if (kind == 2) cntS++;
    if (VB && depth == 1) {
      printf("   root clause kind %d size %zu score %.4g v %.4f\n", kind, bc.size(), best, v);
      fflush(stdout);
    }
    if (RNDX > 0) {
      map<int, double> q;
      for (int j : bc) q[j] = E(j) * exp(RNDX * normal_distribution<double>(0, 1)(rng));
      sort(bc.begin(), bc.end(), [&](int a, int b) { return q[a] < q[b]; });
    } else
      sort(bc.begin(), bc.end(), [&](int a, int b) { return E(a) < E(b); });
    eTm += kw * (el() - ti0);
    bool changed = false;
    int fail = 0;
    if (LF) {
      for (int j : bc)
        if (n.al[j] && !open.count(n.A[j]) && fail < LF) {
          double t1 = el();
          size_t ob = OB.size();
          long s1 = nCl;
          Node k;
          mkchild(n, n.A[j], k);
          double vv;
          vector<double> ww;
          bool cl = close_(k, ww, vv, true);
          if (cl) {
            nodes++;
            eRec += kw;
            dep[depth + 1]++;
            set<T> O;
            double tr = el();
            orbit(n.F, n.u, n.A[j], O);
            for (int q = 0; q < N; q++)
              if (n.al[q] && O.count(n.A[q])) n.al[q] = 0;
            tR += el() - tr;
            Dual D = last;
            learn(n, D);
            if (LEARN && !propE(n)) {
              eTm += kw * (el() - t1);
              return;
            }
            changed = true;
          } else {
            OB.resize(ob);
            assert(s1 == nCl);
            open.insert(n.A[j]);
            fail++;
          }
          eTm += kw * (el() - t1);
          if (el() > tl) {
            stop_ = true;
            return;
          }
        }
      if (changed) continue;
    }
    int pick = bc[0];
    T pt = n.A[pick];
    double rem = 0;
    for (int j : bc) rem += E(j);
    set<T> O;
    orbit(n.F, n.u, pt, O);
    if (PROBE && depth == 1 && SR) {
      Node k;
      mkchild(n, pt, k);
      kids.push_back(move(k));
      kidE.push_back(E(pick));
      kidS.push_back(str(pt));
      for (int j = 0; j < N; j++)
        if (n.al[j] && O.count(n.A[j])) n.al[j] = 0;
      continue;
    }
    if (PROBE) {
      double eo = 0;
      rem = 0;
      for (int j : bc) {
        double x = pow(E(j), PA);
        rem += x;
        if (O.count(n.A[j])) eo += x;
      }
      double pl = min(.97, max(.02, eo / rem));
      if (uniform_real_distribution<double>(0, 1)(rng) < pl) {
        kw /= pl;
        Node k;
        mkchild(n, pt, k);
        {
          Node z;
          swap(z, n);
        }
        rec(k);
        return;
      }
      kw /= (1 - pl);
    } else {
      double e0 = el();
      long n0 = nodes;
      {
        Node k;
        mkchild(n, pt, k);
        rec(k);
      }
      if (VB && depth == 1) {
        printf("child %s %s nodes %ld t %.1f\n", str(pt).c_str(), stop_ ? "UNFINISHED" : "done", nodes - n0,
               el() - e0);
        fflush(stdout);
      }
      if (stop_) return;
    }
    for (int j = 0; j < N; j++)
      if (n.al[j] && O.count(n.A[j])) n.al[j] = 0;
    if (!PROBE) {
      Dual D = last;
      learn(n, D);
    }
  }
}

// all rays are scaled to the same claim RB, so that one bound serves for all of them
int main(int ac, char** av) {
  for (int a = 0; a < 63; a++)
    for (int b = 0; b < 63; b++) CT[a][b] = (a / 3 == b / 3 && a % 3 + b % 3 >= 2) ? (a / 3 == FR ? 1 : 2) : 0;
  DOM = 2;
  AL = 1;
  if (getenv("DOM")) DOM = atoi(getenv("DOM"));
  for (int a = 0; a < 63; a++)
    for (int b = 0; b < 63; b++) {
      auto dom = [&](int x, int y) { return y % 3 == 0 || (x / 3 == y / 3 && x / 3 != FR && x % 3 >= y % 3); };
      NT[a][b] = (CT[a][b] ? 1 : 0) | (dom(a, b) ? 0 : 2) | (dom(b, a) ? 0 : 4);
    }
  s = atoi(av[1]);
  tl = atof(av[2]);
  J = (ac - 3) / (s + 1);
  ll raw[8][5];
  {
    ll L = 1;
    for (int j = 0; j < J; j++) {
      for (int c = 0; c < s; c++) raw[j][c] = atoll(av[3 + j * (s + 1) + c]);
      L = lcm(L, atoll(av[3 + j * (s + 1) + s]));
    }
    RB = L * max(1LL, 42000 / L);
    for (int j = 0; j < J; j++) {
      ll b = atoll(av[3 + j * (s + 1) + s]);
      for (int c = 0; c < s; c++) RK[j][c] = raw[j][c] * (RB / b);
      for (int c = 1; c < s; c++) assert(RK[j][c] >= RK[j][c - 1]);
    }
  }
  THI = RB;
  thr = THI * 1e-4;
  ll* k = raw[0];
  ll B = atoll(av[3 + s]);
  auto less_q = [&](int mask) {
    for (int j = 0; j < J; j++)
      if (rhj({'Z', mask, 0, 0}, j) > 0) return true;
    return false;
  };  // sum over mask < q somewhere in the region
  if (getenv("AL")) AL = atof(getenv("AL"));
  if (getenv("VB")) VB = atoi(getenv("VB"));
  if (getenv("ME")) ME = atoi(getenv("ME"));
  FIXZ = getenv("FIXZ") != nullptr;
  STRICT = getenv("STRICT") != nullptr;
  if (getenv("CERT")) { EM = true; }
  bool useX = !getenv("NOX");
  if (getenv("PROBE")) PROBE = 1;
  if (getenv("PA")) PA = atof(getenv("PA"));
  if (getenv("RNDX")) RNDX = atof(getenv("RNDX"));
  if (getenv("SEED")) rng.seed(atoi(getenv("SEED")));
  string only = getenv("ONLY") ? getenv("ONLY") : "";
  auto canon = [&](array<int, 5> v) {
    for (int i = 0; i < s; i++)
      for (int j = i + 1; j < s; j++)
        if (eqc(i, j) && v[i] < v[j]) swap(v[i], v[j]);
    return v;
  };
  vector<array<int, 5>> R0, R1;
  int NP = pow(3, s) + .5;
  for (int z = 0; z < NP; z++) {
    array<int, 5> v{};
    int y = z;
    int kz = 0, kh = 0;
    int nz = 0, nh = 0, nn = 0;
    for (int i = 0; i < s; i++) {
      v[i] = y % 3;
      y /= 3;
      if (v[i] == 0)
        kz |= 1 << i, nz++;
      else if (v[i] == 2)
        kh |= 1 << i, nh++;
      else
        nn++;
    }
    if (canon(v) != v) continue;
    if (!nh && nz && nn && less_q(kz)) R0.push_back(v);
    if (nh && nz && less_q(kh)) R1.push_back(v);
  }
  auto cnt = [&](const array<int, 5>& v, int x) {
    int r = 0;
    for (int i = 0; i < s; i++) r += v[i] == x;
    return r;
  };
  stable_sort(R0.begin(), R0.end(), [&](auto& a, auto& b) { return cnt(a, 0) > cnt(b, 0); });
  int RO = getenv("RO") ? atoi(getenv("RO")) : 0;
  auto key = [&](const array<int, 5>& v) {
    int h = cnt(v, 1), o = cnt(v, 2);
    return RO == 0 ? h * 10 + o : RO == 1 ? o * 10 + h : -(h * 10 + o);
  };
  stable_sort(R1.begin(), R1.end(), [&](auto& a, auto& b) { return key(a) < key(b); });
  struct RT {
    array<int, 5> v;
    int kind;
  };
  vector<RT> RS;
  for (auto& v : R0) RS.push_back({v, 0});
  for (auto& v : R1) RS.push_back({v, 2});
  {
    array<int, 5> v{};
    for (int i = 0; i < s; i++) v[i] = 1;
    RS.push_back({v, 1});
  }
  auto nm = [&](const array<int, 5>& v) {
    string r;
    for (int i = 0; i < s; i++) r += "0h1"[v[i]];
    return r;
  };
  set<array<int, 5>> dead;
  if (getenv("FRONT")) {
    stringstream q(getenv("FRONT"));
    string w;
    vector<string> W;
    while (q >> w) W.push_back(w);
    auto pos = [&](const RT& r) {
      if (r.kind == 1) return 1000;
      for (size_t i = 0; i < W.size(); i++)
        if (W[i] == nm(r.v)) return (int)i;
      return 500;
    };
    stable_sort(RS.begin(), RS.end(), [&](auto& a, auto& b) { return pos(a) < pos(b); });
    for (size_t i = 0, h = 0; i < RS.size(); i++) {
      h |= RS[i].kind == 2 && pos(RS[i]) == 500;
      if (h && RS[i].kind == 0) {
        puts("bad order");
        return 1;
      }
    }
  }
  long tot = 0;
  int left = 0;
  if (VB) {
    printf("roots %zu:", RS.size());
    for (auto& r : RS) printf(" %s", nm(r.v).c_str());
    puts("");
  }
  if (getenv("LIST")) return 0;
  for (size_t ri = 0; ri < RS.size(); ri++) {
    auto& rt = RS[ri];
    bool last = rt.kind == 2 && (ri + 1 == RS.size() || RS[ri + 1].kind != 2);
    bool useO = rt.kind == 2 && (last || !useX);
    if (only.size() && (" " + only + " ").find(" " + nm(rt.v) + " ") == string::npos) {
      if (rt.kind == 0 || (rt.kind == 2 && useX)) dead.insert(rt.v);
      continue;
    }
    Node n;
    {
      T m;
      m.fill(MK);
      n.A.push_back(m);
      n.al.push_back(0);
    }
    T f{};
    for (int i = 0; i < s; i++) f[i] = rt.v[i];
    F0 = f;
    n.u.fill(1);
    int NN = pow(6, s) + .5;
    for (int w = 0; w < NN; w++) {
      T t{};
      int z = w;
      int h = 0, ze = 0;
      int kz = 0;
      array<int, 5> v{};
      for (int i = 0; i < s; i++) {
        int y = z % 6;
        z /= 6;
        t[i] = (y / 3 ? FR : 0) * 3 + y % 3;
        v[i] = y % 3;
        h += v[i] == 2;
        if (!v[i]) ze++, kz |= 1 << i;
      }
      if (h == 0 && ze && (ze == s || !less_q(kz)))
        continue; /* earlier hubless profiles are in dead; without X hub roots assume all of them dead */
      if (h == 0 && ze && rt.kind && useO) continue;
      if (rt.kind == 1 && (h || ze)) continue;
      if (dead.count(canon(v))) continue;
      if (comp(t, f, (1 << s) - 1) < 2) continue;
      n.A.push_back(t);
      n.al.push_back(1);
    }
    if (EM) {
      string fn = string(getenv("CERT")) + "." + nm(rt.v) + ".cert";
      CF = fopen(fn.c_str(), "w");
      if (!CF) {
        puts("cannot write the certificate");
        return 4;
      }
      nCl = nC = nc = badZ = badR = useBadZ = useBadR = 0;
      OB = "H " + to_string(s) + " " + to_string(J);
      for (int j = 0; j < J; j++) {
        for (int c = 0; c < s; c++) OB += " " + to_string(raw[j][c]);
        OB += " " + string(av[3 + j * (s + 1) + s]);
      }
      OB += " root " + nm(rt.v) + " " + (rt.kind == 1 ? "A" : rt.kind == 0 ? "N" : useO ? "O" : "H");
      for (auto& d : dead) OB += " " + nm(d);
      OB += "\n";
    }
    n.F = {f};
    if (DOM) {
      Kill KL;
      KL.init(n.F, n.u);
      for (size_t j = 1; j < n.A.size(); j++)
        if (n.A[j] != f && KL(n.A[j])) n.al[j] = 0;
      KL.emit();
    }
    array<int, 5> z0{};
    if (J > 1) addrow(n, {'V', 0, 0, 0});
    rowsfor(n, z0);
    zrow(n, f);
    if (rt.kind == 2 && useO && J > 1) {
      int h = 0;
      for (int c = 0; c < s; c++)
        if (f[c] == 2) h |= 1 << c;
      addrow(n, {'Z', h, 0, 0});
    }
    if (useO) addrow(n, {'O', 0, 0, 0});
    if (PROBE) {
      kids.clear();
      kidE.clear();
      kidS.clear();
      kw = 1;
      eRec = 0;
      nodes = 0;
      double e0 = el();
      rec(n);
      double rootT = el() - e0;
      int K = kids.size();
      int KS = getenv("KS") ? atoi(getenv("KS")) : K;
      int NPR = getenv("NPR") ? atoi(getenv("NPR")) : 1;
      vector<int> ord(K);
      iota(ord.begin(), ord.end(), 0);
      shuffle(ord.begin(), ord.end(), rng);
      double sumN = 0, sumT = 0;
      int done = 0;
      for (int ii = 0; ii < min(K, KS); ii++) {
        int i = ord[ii];
        double mN = 0, mT = 0;
        for (int p = 0; p < NPR; p++) {
          Node c = kids[i];
          kw = 1;
          eRec = 0;
          eTm = 0;
          stop_ = false;
          double tt = el();
          rec(c);
          if (stop_) break;
          mN += eRec;
          mT += eTm;
        }
        mN /= NPR;
        mT /= NPR;
        sumN += mN;
        sumT += mT;
        done++;
        printf("  kid %s est %.3g nodes %.3g s\n", kidS[i].c_str(), mN, mT);
        fflush(stdout);
        if (found) {
          printf("FOUND under probe\n");
          return 0;
        }
        if (el() > tl) break;
      }
      double fN = done ? sumN * K / done : 0, fT = done ? sumT * K / done : 0;
      printf("PROBEROOT %s kids %d sampled %d estnodes %.3g estsec %.3g roottime %.2f\n", nm(rt.v).c_str(), K, done,
             1 + fN, fT + rootT, rootT);
      fflush(stdout);
      if (rt.kind == 0 || (rt.kind == 2 && useX)) dead.insert(rt.v);
      stop_ = false;
      continue;
    }
    double e0 = el();
    nodes = 0;
    rec(n);
    tot += nodes;
    if (CF) {
      if (!stop_) OB += "END\n";
      fputs(OB.c_str(), CF);
      if (ferror(CF) | fclose(CF)) {
        puts("cannot write the certificate");
        return 4;
      }
      CF = nullptr;
      OB.clear();
      printf("  cert: clauses %ld (c %ld C %ld) invalid-Z clauses %ld used %ld, no exact integers %ld used %ld\n",
             nc + nC, nc, nC, badZ, useBadZ, badR, useBadR);
    }
    if (VB)
      printf(" root %s %s nodes %ld t %.2f\n", nm(rt.v).c_str(), stop_ ? "PARTIAL" : "DONE", nodes, el() - e0),
          fflush(stdout);
    if (stop_) {
      left = RS.size() - ri;
      break;
    }
    if (rt.kind == 0 || (rt.kind == 2 && useX)) dead.insert(rt.v);
  }
  printf("%s s%d k", found ? "NO CERTIFICATE" : stop_ ? "PARTIAL" : "FINISHED", s);
  for (int i = 0; i < s; i++) printf(" %lld", k[i]);
  printf(" B %lld roots %zu left %d nodes %ld time %.1f certfail %ld\n", B, RS.size(), left, tot, el(), certfail);
  return stop_ ? 3 : 0;
}

// Search for the certificates of proof-cycles-five-colours-2.md (Sections 5 and 6).
//
// Build:  g++ -O3 -march=native -std=c++17 -o search cycles_five_colours_search.cpp
// Usage:  ./search ROOT FOLDER JOBS "EXCLUDED ..." [O]
//
// ROOT is one of hhhh0 10000 1h000 1hh00 1hhh0 hhhhh. The certificate is written to FOLDER: root.gz and one file
// NUMBER.gz for each piece. JOBS is the number of processes. The profiles in the list EXCLUDED are assumed not to
// occur; with O the inequality O for the root is used. make-five-colours.sh calls the program with the right words.
// The program can be stopped and started again: FOLDER/log names the pieces that are ready.
// Exit code: 0 if the root is closed, 1 if not.
//
// The proof does not depend on this program. The linear programs are solved in floating point, but a step is written
// only after a test in integers, and the checking programs test everything again. Another processor or compiler can
// give another tree, which is just as good if the checking programs accept it.
//
// Method: at every node a linear program bounds the total weight. If the bound is small enough, the dual solution is
// rounded to integers and written. Otherwise the program branches on a list of patterns of which P must contain one:
// the possible witnesses of an entry, or a clause read off from a dual solution. A piece that needs too many linear
// programs is divided: its children become pieces of their own.
#include <bits/stdc++.h>
#include <sys/wait.h>
#include <unistd.h>
using namespace std;
typedef long long ll;
const int s = 5;       // number of colours
const ll CLAIM = 810;  // the claim, in hundredths
const double thr = CLAIM / 100.0;
const ll THI = CLAIM * 100;
const int FR = 20;  // the label "*"; 0, 1, ... are the names a, b, ...
// A pattern: for every colour the number 3*label + (0, 1, 2 for the values 0, 1/2, 1).
typedef array<signed char, 5> T;
long nodes = 0, lps = 0, lpLimit = LONG_MAX, cutsn = 0, certfail = 0;
bool stop_ = false;  // the piece has used up its number of linear programs
T F0;                // the root
const double BM = 60;
const int CAP = 160;
inline int lab(int e) { return e / 3; }
inline int val(int e) { return e % 3; }
static unsigned char CT[64][64], NT[64][64];
// CT: 0 not compatible, 1 compatible if the labels "*" are the same, 2 compatible.
// NT bits: 1 possibly compatible, 2 a does not dominate b in this colour, 4 b does not dominate a.
// The pair rule (Lemma 8): two different types with different labels in a colour e, no hub in the other colours, and a
// cover with a sum <= claim made of the labels in the other colours. AP holds the part of the sum in one colour, or 256
// for a hub at labels that are certainly different, or 65536 for any other hub. Pairs without a hub are not looked at.
static int AP[64][64];
inline bool apart(const T& a, const T& b) {
  int r = 0;
  for (int c = 0; c < 5; c++) r += AP[(int)a[c]][(int)b[c]];
  return r >= 256 && (r - 256) * 100 <= CLAIM;
}
// nd: neither of the two dominates the other one (special case of the exchange lemma), and the pair rule allows them
inline bool nd(const T& a, const T& b) {
  int r = 0;
  for (int c = 0; c < 5; c++) r |= NT[(int)a[c]][(int)b[c]];
  return (r & 6) == 6 && !apart(a, b);
}
inline int comp(const T& a, const T& b, int mask) {
  int r = 0;
  for (int c = 0; c < 5; c++) r |= CT[(int)a[c]][(int)b[c]] & -(mask >> c & 1);
  return r & 2 ? 2 : r;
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
};  // the inequalities L c l | T c l | Q c l | U c | R c l l2 | M mask | O | V id (also for S c)
const int DD = 1024;
const int AI[5] = {0, 1024, 1448, 1773, 2048};  // AI[n]/1024 <= sqrt(n)
// A quadratic row: tau and q in units 1/1024, the names in use when it was made, groups of labels, classes.
// If hubc >= 0, it is not a quadratic row but the inequality S for the colour hubc, which is stored in the same way.
const int SID = 900000000;  // SID + c is the number of the inequality S for the colour c
struct VDef {
  int hubc = -1;
  int id = 0;
  ll tau = 0, q = 0;
  array<int, 5> u{};
  array<unsigned, 5> g{};
  struct Cl {
    ll U;
    vector<T> v;
  };
  vector<Cl> K;
};
typedef shared_ptr<VDef> VP;
struct VCut {
  VP d;
  int id;
  vector<int> vc;
  int rh;
};
string OB, YB;    // text for the certificate: steps, and lines Y
bool EM = false;  // write a certificate
FILE* CF = nullptr;
long nCl = 0;  // number of clauses in this file
set<int> emV;  // quadratic rows defined in this file
struct Node {
  vector<array<int, 5>> wc;  // a witness for each entry
  vector<int> par;           // the pattern of the parent node
  vector<vector<int>> cl;    // clauses, as lists of patterns
  vector<int> cid;           // their numbers
  vector<T> A;               // patterns
  vector<char> al;           // still possible?
  vector<T> F;               // types that are in P
  array<int, 5> u;           // number of names in each colour
  vector<Row> R;             // rows of the linear program
  vector<VCut> V;            // data of the rows V
  vector<unsigned char> zm;  // set of the zeros of a pattern
  int m = 0;                 // number of rows
  vector<double> rb, x, p;   // right sides, basic solution, dual solution
  vector<ll> bi;             // exact right sides
  vector<int> B;             // basis
  vector<double> Bi;         // its inverse, m x CAP
};
int DEF = -1;       // at this depth the children become pieces
bool NOCL = false;  // no clause was found
int cutid = 0;
const signed char MK = 63;          // marker entries of the unused column 0
const int MF[5] = {0, 2, 3, 4, 6};  // M(1), ..., M(4)
const int VS = 4 * DD * DD;
const int VR = 4;  // at most so many quadratic rows are added at one time
int rh(const Row& r) {
  switch (r.k) {
    case 'L': return 1;
    case 'T': return -2;
    case 'R': return -1;
    case 'M': return MF[s - __builtin_popcount(r.a)];
    case 'V': return 0;
    case 'O': {
      int z = 0;
      for (int c = 0; c < s; c++) z += (val(F0[c]) == 0 ? 2 : val(F0[c]) == 2 ? -2 : 0);
      return z;
    }
  }
  return 0;
}
// doubled coefficient and rhs*1e4
double co(const Node& n, const Row& r, int j) {
  if (j == 0) return 0;
  const T& t = n.A[j];
  switch (r.k) {
    case 'L': return lab(t[r.a]) == r.b ? val(t[r.a]) : 0;
    case 'T': return lab(t[r.a]) == r.b ? -2 : 0;
    case 'Q':
      if (lab(t[r.a]) != r.b) return 0;
      else {
        int v = val(t[r.a]);
        return v == 2 ? 2 : v == 0 ? -2 : 0;
      }
    case 'U':
      if (lab(t[r.a]) != FR) return 0;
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
    case 'V': return n.V[r.b].vc[j] * (1.0 / VS);
  }
  return 0;
}
ll rhs(const Row& r) { return r.k == 'V' ? (ll)r.c : 10000LL * rh(r); }
// the coefficients of a combination of rows, as a sum over the colours and the rows V
struct PT {
  double P[5][64], Z[32];
  int nv = 0;
  double pv[CAP];
  const int* vp[CAP];
  PT(const Node& n, const double* p) {
    memset(P, 0, sizeof P);
    memset(Z, 0, sizeof Z);
    for (int i = 0; i < n.m; i++) {
      double x = p[i];
      if (!x) continue;
      const Row& r = n.R[i];
      switch (r.k) {
        case 'V':
          pv[nv] = x * (.5 / VS);
          vp[nv++] = n.V[r.b].vc.data();
          break;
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
    for (int i = 0; i < nv; i++) z += pv[i] * vp[i][j];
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
double cst(const Node& n, int e) { return e >= 0 ? (n.al[e] ? 1 : -BM) : e <= -1000 ? -BM : 0; }
// adds a row to the linear program; the basis stays valid
void addrow(Node& n, const Row& r) {
  int i = n.m;
  assert(i < CAP);
  n.R.push_back(r);
  n.bi.push_back(rhs(r));
  zmk(n);
  double b = rhs(r) * 1e-4 + 1e-6 * ((cutsn * 7 + i * 37) % 23 + 1);
  n.rb.push_back(b);
  n.Bi.resize((i + 1) * CAP, 0.0);
  double ax = 0;
  vector<double> g(CAP, 0.0);
  for (int k = 0; k < i; k++)
    if (n.B[k] >= 0) {
      double a = co(n, r, n.B[k]) * .5;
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
}
// the bound that the present dual solution gives
double sbound(const Node& n) {
  int m = n.m, N = n.A.size();
  double tot = 0, mn = 1;
  alignas(64) double pp[CAP];
  for (int i = 0; i < m; i++) {
    pp[i] = max(0.0, n.p[i]);
    tot += pp[i] * n.bi[i] * 1e-4;
  }
  PT pt(n, pp);
  for (int j = 1; j < N; j++)
    if (n.al[j]) {
      double r = pt(n, j);
      if (r < mn) mn = r;
    }
  if (mn < 1e-3) return 1e9;
  return tot / mn;
}
// revised simplex method; ends early if the dual solution proves the claim
double simplex(Node& n) {
  lps++;
  int N = n.A.size();
  alignas(64) double d[CAP];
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
        double tot = 0;
        for (int i = 0; i < m; i++) tot += max(0.0, p[i]) * n.bi[i] * 1e-4;
        bool neg = false;
        for (int i = 0; i < m; i++)
          if (p[i] < -1e-9) neg = true;
        if (!neg && tot / mn <= thr - 2e-5) {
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
    if (e >= 0) {
      double q[CAP];
      for (int k = 0; k < m; k++) q[k] = co(n, n.R[k], e) * .5;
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
void getw(const Node& n, vector<double>& w) {
  w.assign(n.A.size(), 0);
  for (int k = 0; k < n.m; k++)
    if (n.B[k] >= 0 && n.al[n.B[k]]) w[n.B[k]] = n.x[k];
}
// adds the violated rows U, Q, R, M
int pool(Node& n, const vector<double>& w) {
  int N = n.A.size(), add = 0;
  vector<Row> P;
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
// every positive value is at a label with a name
inline bool one(const T& a) {
  for (int c = 0; c < s; c++)
    if (lab(a[c]) == FR && val(a[c])) return false;
  return true;
}
// may the two patterns be in one class?
inline bool join_(const T& a, const T& b, double aa, double ab) {
  int m = 0, any = 0;
  for (int c = 0; c < s; c++) {
    int q = CT[(int)a[c]][(int)b[c]];
    any |= q;
    m += q == 2;
  }
  if (!any || !nd(a, b)) return true;
  return m - 1 >= aa * ab - 1e-9;
}
// numbers of ones and halves
void prf(const T& t, int& p, int& h) {
  p = h = 0;
  for (int c = 0; c < s; c++) {
    p += val(t[c]) == 2;
    h += val(t[c]) == 1;
  }
}
const int LIFT = 60;  // greatest size of a class
inline unsigned key(const T& t) {
  unsigned k = 0;
  for (int c = 0; c < s; c++) k = k * 63 + t[c];
  return k;
}
// exact doubled coefficients times D^2 and right side; valid at every node (labels not named at the time of the
// definition are read as *)
void evalV(const Node& n, const VDef& d, vector<int>& vc, int& rh) {
  if (d.hubc >= 0) {  // S: the types with exactly one hub, in the colour hubc, and at most one half have weight <= 1
    int N = n.A.size();
    vc.assign(N, 0);
    rh = 10000;
    for (int j = 1; j < N; j++) {
      int p, h;
      prf(n.A[j], p, h);
      if (p == 1 && h <= 1 && val(n.A[j][d.hubc]) == 2) vc[j] = 2 * VS;
    }
    return;
  }
  static unordered_map<unsigned, int> H;
  H.clear();
  const ll D2 = (ll)DD * DD, L = d.q * d.q;
  ll RR = d.tau * d.tau;
  auto red = [&](T x) {
    for (int c = 0; c < s; c++)
      if (lab(x[c]) >= d.u[c]) x[c] = FR * 3 + val(x[c]);
    return x;
  };
  for (size_t k = 0; k < d.K.size(); k++) {
    bool f = false;
    for (auto& x : d.K[k].v) {
      H.emplace(key(x), k);
      for (auto& y : n.F) f |= red(y) == x;
    }
    ll z = d.K[k].U * d.K[k].U - L;
    RR += f ? z : max(0LL, z);
  }
  int N = n.A.size();
  vc.assign(N, 0);
  for (int j = 1; j < N; j++) {
    T x = red(n.A[j]);
    int p, h;
    prf(x, p, h);
    int a = max(0, p + h - 1);
    auto it = H.find(key(x));
    bool in = it != H.end();
    ll z = 4 * d.tau * DD - 4 * s * D2 + 2 * p * D2 - L * (2 * p + h);
    z += a == 0 ? (in ? 0 : 2 * L) : 4 * AI[a] * (in ? d.K[it->second].U : d.q);
    for (int c = 0; c < s; c++)
      if (d.g[c] >> lab(x[c]) & 1) {
        int v = val(x[c]);
        if (v == 0) z += 4 * D2;
        if (v == 2) z -= 4 * MF[s - 1] * D2;
      }
    vc[j] = (int)z;
  }
  ll q = RR * 2500;
  rh = (int)(q >= 0 ? (q + D2 - 1) / D2 : -((-q) / D2));
}
// makes a quadratic row for the present solution of the linear program
int vcut(Node& n, const vector<double>& w) {
  if (n.m >= CAP - 12) return 0;
  int N = n.A.size();
  auto& A = n.A;
  double sum = 0;
  vector<int> S;
  for (int j = 1; j < N; j++)
    if (w[j] > 1e-7 && n.al[j]) {
      S.push_back(j);
      sum += w[j];
    }
  double tau = max(sum, 2.0 * s - 2);
  auto aof = [&](int j) {
    int p, h;
    prf(A[j], p, h);
    return sqrt(max(0, p + h - 1));
  };
  sort(S.begin(), S.end(), [&](int x, int y) { return aof(x) * w[x] > aof(y) * w[y]; });
  struct C {
    vector<int> v;
    vector<double> a;
    double U;
    bool f;
  };
  vector<C> K;
  vector<int> kof(N, -1);
  // types of F always get their own class first
  for (auto& f : n.F)
    for (int j = 1; j < N; j++)
      if (n.al[j] && A[j] == f) {
        C c;
        c.v = {j};
        c.a = {aof(j)};
        c.U = aof(j) * w[j];
        c.f = true;
        kof[j] = K.size();
        K.push_back(c);
      }
  auto place = [&](int j, double x) {
    double a = aof(j);
    if (a == 0) return;
    int b = -1;
    for (int k = 0; k < (int)K.size(); k++) {
      if (b >= 0 && K[k].U <= K[b].U) continue;
      if ((int)K[k].v.size() >= LIFT) continue;
      bool ok = true;
      for (size_t i = 0; i < K[k].v.size() && ok; i++) ok = join_(A[j], A[K[k].v[i]], a, K[k].a[i]);
      if (ok) b = k;
    }
    if (b >= 0) {
      K[b].v.push_back(j);
      K[b].a.push_back(a);
      K[b].U += a * x;
      kof[j] = b;
    } else if (x > 0) {
      C c;
      c.v = {j};
      c.a = {a};
      c.U = a * x;
      c.f = false;
      kof[j] = K.size();
      K.push_back(c);
    }
  };
  for (int j : S)
    if (kof[j] < 0 && one(A[j])) place(j, w[j]);
  const double KZ = MF[s - 1];
  static double LZ[5][64];
  memset(LZ, 0, sizeof LZ);
  {
    double y[5][64] = {};
    for (int j : S)
      for (int c = 0; c < s; c++) y[c][(int)A[j][c]] += w[j];
    for (int c = 0; c < s; c++)
      for (int l = 0; l <= FR; l++)
        if (y[c][l * 3] > KZ * y[c][l * 3 + 2] + 1e-9) {
          LZ[c][l * 3] = 2;
          LZ[c][l * 3 + 2] = -2 * KZ;
        }
  }
  auto lz = [&](int j) {
    double z = 0;
    for (int c = 0; c < s; c++) z += LZ[c][(int)A[j][c]];
    return z;
  };
  auto ev = [&](double la, double& R) {
    double q = sqrt(la);
    R = tau * tau;
    for (auto& c : K) R += c.f ? c.U * c.U - la : max(0.0, c.U * c.U - la);
    double L = 0;
    for (int j : S) {
      int p, h;
      prf(A[j], p, h);
      double a = aof(j), U = kof[j] >= 0 ? (K[kof[j]].f ? K[kof[j]].U : max(q, K[kof[j]].U)) : q;
      double cf = lz(j) + 2 * tau - 2 * s + p - la * (p + h * .5) + (a == 0 ? (kof[j] >= 0 ? 0 : la) : 2 * a * U);
      L += cf * w[j];
    }
    return L - R;
  };
  double bl = 0, bv = -1e9, R;
  for (int i = 0; i <= 20; i++) {
    double la = i * .05, z = ev(la, R);
    if (z > bv) bv = z, bl = la;
  }
  if (bv < 4e-3) return 0;
  // the numbers U stay, the classes grow
  auto D = make_shared<VDef>();
  D->id = ++cutid;
  D->tau = llround(tau * DD);
  D->q = llround(sqrt(bl) * DD);
  D->u = n.u;
  for (int c = 0; c < s; c++)
    for (int l = 0; l <= FR; l++)
      if (LZ[c][l * 3] != 0) D->g[c] |= 1u << l;
  vector<ll> U;
  for (auto& c : K) {
    ll u = llround(c.U * DD);
    U.push_back(c.f ? u : max(D->q, u));
  }
  for (int j = 1; j < N; j++)
    if (n.al[j] && kof[j] < 0 && one(A[j]) && w[j] <= 1e-7) place(j, 0);
  for (size_t k = 0; k < K.size(); k++) {
    VDef::Cl c;
    c.U = U[k];
    for (int j : K[k].v) c.v.push_back(A[j]);
    D->K.push_back(c);
  }
  VCut V;
  V.d = D;
  V.id = D->id;
  evalV(n, *D, V.vc, V.rh);
  n.V.push_back(V);
  addrow(n, {'V', V.id, (int)n.V.size() - 1, V.rh});
  return 1;
}
// adds the violated inequalities S
int srow(Node& n, const vector<double>& w) {
  static VP D[5];
  int N = n.A.size(), add = 0;
  double z[5] = {};
  for (int j = 1; j < N; j++)
    if (w[j] > 1e-7) {
      int p, h;
      prf(n.A[j], p, h);
      if (p == 1 && h <= 1)
        for (int c = 0; c < s; c++)
          if (val(n.A[j][c]) == 2) z[c] += w[j];
    }
  for (int c = 0; c < s; c++)
    if (z[c] > 1.001) {
      bool dup = false;
      for (auto& q : n.R) dup |= q.k == 'V' && q.a == SID + c;
      if (dup || n.m >= CAP - 5) continue;
      if (!D[c]) {
        D[c] = make_shared<VDef>();
        D[c]->hubc = c;
        D[c]->id = SID + c;
      }
      VCut V;
      V.d = D[c];
      V.id = D[c]->id;
      evalV(n, *D[c], V.vc, V.rh);
      n.V.push_back(V);
      addrow(n, {'V', V.id, (int)n.V.size() - 1, V.rh});
      add++;
    }
  return add;
}
double bound(Node& n, vector<double>& w) {
  int vr = 0;
  double v = solve(n);
  while (v > thr - 2e-5) {
    getw(n, w);
    int a = pool(n, w) + srow(n, w);
    if (!a && vr < VR) {
      vr++;
      a = vcut(n, w);
    }
    if (!a) break;
    v = solve(n);
  }
  return v;
}
// Sums of rows with integer multipliers, exactly
struct Lin {
  ll CP[5][64] = {}, CZ[32] = {};
  vector<pair<ll, const int*>> V;
  ll tot = 0;
  void add(const Row& r, ll x, const int* vc, ll bi) {
    tot += x * bi;
    switch (r.k) {
      case 'V': V.push_back({x, vc}); break;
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
      default: abort();
    }
  }
  ll at(const Node& n, int j) const {
    ll r = 0;
    const T& x = n.A[j];
    for (int c = 0; c < s; c++) r += CP[c][(int)x[c]];
    r += CZ[n.zm[j]];
    r *= VS;
    for (auto& v : V) r += v.first * v.second[j];
    return r;
  }
  bool cov(ll r) const { return r > 0 && 2 * (__int128)tot * VS <= (__int128)THI * r; }
};
struct Mul {  // a row with its multiplier
  Row r;
  ll x;
  VP d;
};
struct Dual {
  bool ok = false;
  vector<Mul> I;
};
Dual last;  // the last certificate
string rowsstr(const vector<Mul>& I) {
  string o;
  char b[80];
  bool hv = false;
  for (auto& m : I) hv |= m.r.k == 'V';
  for (auto& m : I) {
    const Row& r = m.r;
    ll x = m.x;
    if (hv && r.k != 'V') x *= VS;
    if (r.k == 'V' && m.d->hubc >= 0) sprintf(b, " S%d:%lld", m.d->hubc, x * VS);
    else if (r.k == 'V') {
      sprintf(b, " V%d:%lld", r.a, x);
      if (emV.insert(r.a).second) {
        const VDef& d = *m.d;
        YB += "Y " + to_string(d.id);
        for (int c = 0; c < s; c++) YB += " " + to_string(d.u[c]);
        YB += " " + to_string(d.tau) + " " + to_string(d.q);
        for (int c = 0; c < s; c++) YB += " " + to_string(d.g[c]);
        for (auto& k : d.K) {
          YB += " / " + to_string(k.U);
          for (auto& y : k.v) YB += " " + str(y);
        }
        YB += "\n";
      }
    } else if (r.k == 'O') sprintf(b, " %c:%lld", r.k, x);
    else if (r.k == 'U' || r.k == 'M') sprintf(b, " %c%d:%lld", r.k, r.a, x);
    else if (r.k == 'R') sprintf(b, " R%d,%d,%d:%lld", r.a, r.b, r.c, x);
    else sprintf(b, " %c%d,%d:%lld", r.k, r.a, r.b, x);
    o += b;
  }
  return o + "\n";
}
// Tries to close the node in integers: first the dual solution times 2^22, rounded up, then times small
// denominators D, rounded to the nearest integer.
bool cert(const Node& n) {
  int m = n.m, N = n.A.size();
  vector<ll> P(m);
  bool ok = false;
  for (int D = 0; D <= 2000 && !ok; D++) {
    if (D == 0) {
      double pm = 1;
      for (int i = 0; i < m; i++) pm = max(pm, n.p[i]);
      double f = pm > 32 ? 4194304 * 32 / pm : 4194304;
      for (int i = 0; i < m; i++) P[i] = n.p[i] > 1e-7 ? (ll)ceil(n.p[i] * f) : 0;
    } else {
      bool g = true;
      for (int i = 0; i < m && g; i++) {
        double z = max(0.0, n.p[i]) * D;
        P[i] = llround(z);
        if (fabs(z - P[i]) > 1e-5 * D + 1e-7 || fabs(z - P[i]) > .01) g = false;
      }
      if (!g) continue;
      ll mx = 0;
      for (ll x : P) mx = max(mx, x);
      if (mx > (1 << 28)) continue;
    }
    Lin X;
    for (int i = 0; i < m; i++)
      if (P[i]) X.add(n.R[i], P[i], n.R[i].k == 'V' ? n.V[n.R[i].b].vc.data() : nullptr, n.bi[i]);
    ll mn = LLONG_MAX;
    for (int j = 1; j < N && mn >= 0; j++)
      if (n.al[j]) mn = min(mn, X.at(n, j));
    if (mn < 0) continue;
    ok = X.tot < 0 || X.cov(mn);
  }
  if (ok) {
    last.ok = true;
    last.I.clear();
    for (int i = 0; i < m; i++)
      if (P[i]) last.I.push_back({n.R[i], P[i], n.R[i].k == 'V' ? n.V[n.R[i].b].d : nullptr});
    if (EM) OB += "P" + rowsstr(last.I);
  }
  return ok;
}
// a half of a type whose other values are 0: needs no witness
inline bool selfw(const T& t, int c) {
  if (val(t[c]) != 1) return false;
  for (int d = 0; d < s; d++)
    if (d != c && val(t[d])) return false;
  return true;
}
// can y be a witness for the entry c of t?
inline bool wit(const T& t, int c, const T& y) {
  int v = val(t[c]);
  if (lab(t[c]) != lab(y[c]) || val(y[c]) != (v == 2 ? 0 : 1)) return false;
  return comp(t, y, ((1 << s) - 1) & ~(1 << c)) < 2 && nd(t, y);
}
bool in(const vector<T>& F, const T& t) { return find(F.begin(), F.end(), t) != F.end(); }
static int LW[5][FR + 1][3];
// the witness rule, repeated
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
// images of t under the permutations of the colours with maps of the names that fix F
void orbit(const vector<T>& F, const array<int, 5>& u, const T& t, set<T>& O) {
  O.insert(t);
  int P[5] = {0, 1, 2, 3, 4};
  do {
    bool ok = true;
    int mp[5][FR + 1];
    memset(mp, -1, sizeof mp);
    for (int c = 0; c < s && ok; c++) {
      if (u[c] != u[P[c]]) ok = false;
      for (auto& f : F)
        if (ok) {
          if (val(f[c]) != val(f[P[c]])) {
            ok = false;
            break;
          }
          int a = lab(f[c]), b = lab(f[P[c]]);
          if (mp[c][a] == -1) mp[c][a] = b;
          else if (mp[c][a] != b) ok = false;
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
// the exchange rule, with small numbers for the types of F
struct Kill {
  vector<array<array<bool, 64>, 5>> K;
  vector<vector<int>> M;
  mutable vector<char> used;
  void init(const vector<T>& F, const array<int, 5>& u) {
    int f = F.size(), R = f <= 4 ? 2 : f <= 6 ? 1 : 0;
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
              if (l == FR) ok = pos == 0 && (mj < 0 || v == 0);
              else ok = (pos == 0 || L[l] > 0) && L[l] + mj * v <= 0;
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
// the child node in which P contains a type of the pattern t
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
        if (comp(L[q], ti, (1 << s) - 1) == 2 && !apart(L[q], ti) && (in(k.F, L[q]) || !KL(L[q]))) {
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
      if (c == 'R' || c == 'M' || c == 'Q' || c == 'U' || c == 'V') {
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
      if (r.k == 'V') {
        const VCut& o = n.V[r.b];
        VCut q = o;
        q.vc.resize(K);
        for (int j = 0; j < K; j++) q.vc[j] = o.vc[par[j]];
        k.V.push_back(q);
        r.b = k.V.size() - 1;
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
      k.B.push_back(e >= 0 ? mapo[e] : e <= -1000 ? -1000 - ni[-1000 - e] : -1 - ni[-1 - e]);
      k.x.push_back(n.x[r]);
      for (int i = 0; i < n.m; i++)
        if (!dc[i]) k.Bi[z * CAP + ni[i]] = n.Bi[r * CAP + i];
      z++;
    }
  KL.emit();
  zmk(k);
  rep(k);
  rowsfor(k, n.u);
}
// Weight of a pattern in the choice of the branches: the share of the patterns that can be together with it
const int MAXDEL = 400, BD = 8, ES = 600;
const double SF = 1.5;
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
      for (int x = 0; x < 63; x++) tb[c][x] = NT[(int)n.A[j][c]][x];
    int k = 0;
    for (int i : al) {
      const T& t = n.A[i];
      int r = 0;
      for (int c = 0; c < s; c++) r |= tb[c][(int)t[c]];
      k += r == 7 && !apart(n.A[j], t);
    }
    return e[j] = k * sc * .01 + 1e-3;
  }
};
// Makes a clause: patterns with positive weight are left out until the linear program closes. The patterns that the
// last dual solution does not cover are the clause.
vector<Mul> mI;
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
        double g = w[j] / E(j);
        if (g > bg) {
          bg = g;
          b = j;
        }
      }
    }
    if (b < 0) break;
    n.al[b] = 0;
    sum += E(b);
    {
      static vector<pair<double, int>> g;
      g.clear();
      for (int k = 0; k < n.m; k++) {
        int j = n.B[k];
        if (j > 0 && n.al[j] && w[j] > 1e-7 && !in(n.F, n.A[j])) g.push_back({-w[j] / E(j), j});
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
    Lin X;
    int N = n.A.size();
    mI.clear();
    double pm = 1;
    for (int i = 0; i < n.m; i++) pm = max(pm, n.p[i]);
    double pf = pm > 32 ? 4194304 * 32 / pm : 4194304;
    for (int i = 0; i < n.m; i++) {
      ll x = n.p[i] > 1e-7 ? (ll)ceil(n.p[i] * pf) : 0;
      if (!x) continue;
      const VCut* v = n.R[i].k == 'V' ? &n.V[n.R[i].b] : nullptr;
      X.add(n.R[i], x, v ? v->vc.data() : nullptr, n.bi[i]);
      mI.push_back({n.R[i], x, v ? v->d : nullptr});
    }
    C.clear();
    sc = 0;
    for (int j = 1; j < N; j++)
      if (sal[j] && !X.cov(X.at(n, j))) {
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

const int MAXCL = 80, LF = 6;
long acdel = 0;
// Uses the clauses: deletes the patterns that cannot be together with any member. False if a clause has no member.
vector<int> PL;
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
      int id_ = n.cid[&C - &n.cl[0]];
      bool lg_ = false;
      if (C.empty()) {
        PL.push_back(id_);
        return false;
      }
      if (z > 400) continue;
      for (int j = 1; j < N; j++)
        if (n.al[j]) {
          bool ok = false;
          const T& t = n.A[j];
          for (size_t i = 0; i < z && !ok; i++) {
            const T& a = n.A[C[(i * 7 + j) % z]];
            int r = 0;
            for (int c = 0; c < s; c++) r |= NT[(int)a[c]][(int)t[c]];
            ok = (r == 7 && !apart(a, t)) || C[(i * 7 + j) % z] == j;
          }
          if (!ok && z % 7 == 0)
            for (size_t i = 0; i < z && !ok; i++) {
              const T& a = n.A[C[i]];
              int r = 0;
              for (int c = 0; c < s; c++) r |= NT[(int)a[c]][(int)t[c]];
              ok = (r == 7 && !apart(a, t)) || C[i] == j;
            }
          if (!ok) {
            if (!lg_) PL.push_back(id_), lg_ = true;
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
    for (int x : PL) OB += " " + to_string(x);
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
void addcl(Node& n, vector<int> C, const vector<Mul>* I) {
  if (C.empty()) return;
  for (int j : C)
    if (in(n.F, n.A[j])) return;
  for (auto& D : n.cl)
    if (D == C) return;
  if (EM) OB += I ? "C" + rowsstr(*I) : string("c\n");
  n.cl.push_back(C);
  n.cid.push_back(nCl++);
  if ((int)n.cl.size() > MAXCL) {
    size_t b = 0;
    for (size_t i = 0; i < n.cl.size(); i++)
      if (n.cl[i].size() > n.cl[b].size()) b = i;
    n.cl.erase(n.cl.begin() + b);
    n.cid.erase(n.cid.begin() + b);
  }
}
// states the last certificate of a child as a clause of the node
void learn(Node& n, const Dual& D) {
  if (!D.ok) return;
  Lin X;
  vector<vector<int>> tmp;
  tmp.reserve(D.I.size());
  for (auto& m : D.I) {
    const Row& r = m.r;
    if (r.k == 'U') return;
    if (strchr("LTQR", r.k) && r.b >= n.u[r.a]) return;
    if (r.k == 'R' && r.c >= n.u[r.a]) return;
    if (r.k == 'T') {
      bool h = false;
      for (auto& f : n.F) h |= f[r.a] == r.b * 3 + 2;
      if (!h) return;
    }
    if (r.k == 'V') {
      const VCut* v = nullptr;
      for (auto& o : n.V)
        if (o.id == r.a) v = &o;
      if (v) X.add(r, m.x, v->vc.data(), v->rh);
      else {
        int R;
        tmp.emplace_back();
        evalV(n, *m.d, tmp.back(), R);
        X.add(r, m.x, tmp.back().data(), R);
      }
    } else X.add(r, m.x, nullptr, rhs(r));
  }
  vector<int> C;
  int N = n.A.size();
  for (int j = 1; j < N; j++)
    if (n.al[j] && !X.cov(X.at(n, j))) C.push_back(j);
  addcl(n, C, nullptr);
}
void mkchild(const Node& n, const T& pt, Node& k) {
  child(n, pt, k);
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
  // a clause that contains the pattern pt is satisfied by the new type; the others stay, refined
}
// Witness rule, clauses and linear program; true if the node is closed
bool close_(Node& n, vector<double>& w, double& v, bool light = false) {
  last.ok = false;
  if (n.wc.empty()) {
    rep(n);
    v = bound(n, w);
    if (v <= thr + 1e-5 && cert(n)) return true;
  }
  for (int r = 0; r < 3; r++) {
    long a0 = acdel;
    if (!light && !filterE(n)) return true;
    if (!propE(n)) return true;
    if (acdel == a0) break;
  }
  rep(n);
  v = bound(n, w);
  if (v <= thr + 1e-5) {
    bool ok = cert(n);
    if (!ok) {
      coldstart(n);
      simplex(n);
      ok = cert(n);
    }
    if (ok) return true;
    certfail++;
  }
  return false;
}
void flushc() {
  if (!CF) return;
  fputs(YB.c_str(), CF);
  fputs(OB.c_str(), CF);
  YB.clear();
  OB.clear();
}
const int ME = 4;
vector<Node> kids;  // children that become pieces
vector<double> kidE;
vector<string> kidS;
vector<pair<long, int>> kidC;  // numbers of clauses and of quadratic rows made before the child
// a number for a node, the name of its piece
unsigned long long hsh(const Node& n) {
  unsigned long long h = 1469598103934665603ULL;
  auto ad = [&](unsigned long long x) { h = (h ^ x) * 1099511628211ULL; };
  for (auto& f : n.F) {
    for (int c = 0; c < s; c++) ad(f[c]);
    ad(99);
  }
  for (size_t j = 1; j < n.A.size(); j++)
    if (n.al[j]) {
      for (int c = 0; c < s; c++) ad(n.A[j][c]);
      ad(98);
    }
  for (auto& C : n.cl) {
    for (int j : C) ad(j + 200);
    ad(97);
  }
  for (auto& r : n.R) {
    ad(r.k);
    ad(r.a);
    ad(r.b);
    ad(r.c);
  }
  return h;
}
// Works out a node and everything below it
void rec(Node& n) {
  if (stop_) return;
  if (lps > lpLimit) {
    stop_ = true;
    return;
  }
  if (CF && OB.size() > (1u << 18)) flushc();
  nodes++;
  vector<double> w;
  int depth = n.F.size();
  set<T> open;
  int loopno = 0;
  while (true) {
    double v = 0;
    if (close_(n, w, v)) return;
    if (certfail > 200 || lps > lpLimit) {
      stop_ = true;
      return;
    }
    getw(n, w);
    int N = n.A.size();
    Est E(n);
    double best = 1e300;
    vector<int> bc;
    int kind = -1;
    // possible witnesses of an entry of a type in F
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
    // clauses that are known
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
    // a new clause
    if (kind < 0 || loopno++ % ME == 0) {
      vector<int> X;
      double z;
      if (missed(n, E, best, X, z)) {
        addcl(n, X, &mI);
        if (z < best) {
          best = z;
          bc = X;
          kind = 1;
        }
      }
    }
    if (kind < 0) {
      NOCL = true;
      printf("no clause, value %.5f, types:", v);
      for (auto& f : n.F) printf(" %s", str(f).c_str());
      puts("");
      stop_ = true;
      return;
    }
    sort(bc.begin(), bc.end(), [&](int a, int b) { return E(a) < E(b); });
    // first the children that close at once
    bool changed = false;
    int fail = 0;
    for (int j : bc)
      if (n.al[j] && !open.count(n.A[j]) && fail < LF) {
        size_t ob = OB.size();
        Node k;
        mkchild(n, n.A[j], k);
        double vv;
        vector<double> ww;
        if (close_(k, ww, vv, true)) {
          nodes++;
          set<T> O;
          orbit(n.F, n.u, n.A[j], O);
          for (int q = 0; q < N; q++)
            if (n.al[q] && O.count(n.A[q])) n.al[q] = 0;
          Dual D = last;
          learn(n, D);
          if (!propE(n)) return;
          changed = true;
        } else {
          OB.resize(ob);
          open.insert(n.A[j]);
          fail++;
        }
        if (lps > lpLimit) {
          stop_ = true;
          return;
        }
      }
    if (changed) continue;
    // then one other child
    T pt = n.A[bc[0]];
    set<T> O;
    orbit(n.F, n.u, pt, O);
    Node k;
    mkchild(n, pt, k);
    if (depth == DEF) {
      if (EM) OB += "G " + to_string(hsh(k)) + "\n";
      kidC.push_back({nCl, cutid});
      kidE.push_back(E(bc[0]));
      kidS.push_back(str(pt));
      kids.push_back(move(k));
    } else {
      rec(k);
      if (stop_) return;
    }
    for (int j = 0; j < N; j++)
      if (n.al[j] && O.count(n.A[j])) n.al[j] = 0;
    if (depth != DEF) {
      Dual D = last;
      learn(n, D);
    }
  }
}
struct Piece {
  Node n;
  string path;
  double e;
  int d;
  pair<long, int> c;
};
string CD;
void openc(const string& nm) {
  EM = true;
  OB.clear();
  YB.clear();
  emV.clear();
  CF = popen(("gzip -1 > '" + CD + "/" + nm + ".gz'").c_str(), "w");
  if (!CF) {
    puts("cannot start gzip");
    exit(1);
  }
}
void closec() {
  flushc();
  if (pclose(CF)) {
    puts("writing failed");
    exit(1);
  }
  CF = nullptr;
  EM = false;
}
// The state of the program is set in the same way before every piece, so the result does not depend on their order.
void fresh(const Piece& p) {
  nCl = p.c.first;
  cutid = p.c.second;
  cutsn = nodes = lps = certfail = 0;
  stop_ = NOCL = false;
  last = Dual();
  mI.clear();
  PL.clear();
  memset(LW, 0, sizeof LW);
}
// Lines of the log: number DONE|SPLIT depth nodes path
bool master(Node& root, int W, const string& head) {
  // greatest number of linear programs in a piece of depth 2, 3, ...
  const vector<long> cap{5000, 15000, 50000, 120000, 400000, 1000000};
  map<unsigned long long, string> L;
  string lf = CD + "/log";
  {
    ifstream f(lf);
    string x;
    while (getline(f, x)) {
      unsigned long long h;
      char st[32], path[1000];
      int d;
      long nd;
      if (sscanf(x.c_str(), "%llu %31s %d %ld %999s", &h, st, &d, &nd, path) == 5) L[h] = st;
    }
  }
  FILE* lo = fopen(lf.c_str(), "a");
  if (!lo) {
    puts("cannot write the log");
    return false;
  }
  vector<Piece> Q;
  long tot = 0, done = 0;
  map<pid_t, Piece> run;
  bool bad = false;
  auto expand = [&](Piece& p) {
    kids.clear();
    kidE.clear();
    kidS.clear();
    kidC.clear();
    fresh(p);
    DEF = p.d;
    lpLimit = LONG_MAX;
    openc(p.d > 1 ? to_string(hsh(p.n)) : "root");
    if (p.d == 1) fputs(head.c_str(), CF);
    Node c = move(p.n);
    rec(c);
    if (p.d == 1) OB += "END\n";
    closec();
    DEF = -1;
    if (stop_) {
      bad = true;
      return;
    }
    for (size_t i = 0; i < kids.size(); i++) {
      Q.push_back({move(kids[i]), p.path + "/" + kidS[i], kidE[i], p.d + 1, kidC[i]});
      tot++;
    }
    kids.clear();
    sort(Q.begin(), Q.end(), [](const Piece& a, const Piece& b) { return a.d != b.d ? a.d < b.d : a.e < b.e; });
  };
  Piece p0{root, "", 0, 1, {0, 0}};
  expand(p0);
  auto lastp = chrono::steady_clock::now();
  auto say = [&]() {
    string r;
    for (int e : F0) r += "0h1"[val(e)];
    printf("  %s: %ld/%ld pieces\n", r.c_str(), done, tot);
    fflush(stdout);
    lastp = chrono::steady_clock::now();
  };
  while ((Q.size() || run.size()) && !bad) {
    while (Q.size() && (int)run.size() < W && !bad) {
      Piece p = move(Q.back());
      Q.pop_back();
      unsigned long long h = hsh(p.n);
      auto it = L.find(h);
      if (it != L.end()) {
        done++;
        if (it->second == "SPLIT") expand(p);
        continue;
      }
      fflush(stdout);
      pid_t pid = fork();
      if (pid < 0) {
        puts("cannot start a process");
        bad = true;
        break;
      }
      if (!pid) {
        fresh(p);
        lpLimit = cap[min<int>(p.d - 2, cap.size() - 1)];
        openc(to_string(h));
        Node c = p.n;
        rec(c);
        closec();
        if (!NOCL) {
          fprintf(lo, "%llu %s %d %ld %s\n", h, stop_ ? "SPLIT" : "DONE", p.d, nodes, p.path.c_str());
          fflush(lo);
        }
        fflush(stdout);
        _exit(NOCL ? 3 : stop_ ? 5 : 0);
      }
      run.emplace(pid, move(p));
    }
    if (run.empty()) continue;
    int st;
    pid_t pid = waitpid(-1, &st, 0);
    auto it = run.find(pid);
    if (it == run.end()) continue;
    Piece p = move(it->second);
    run.erase(it);
    int ec = WIFEXITED(st) ? WEXITSTATUS(st) : 99;
    if (ec == 0) done++;
    else if (ec == 5) {
      done++;
      expand(p);
    } else {
      printf("piece %s: exit code %d\n", p.path.c_str(), ec);
      bad = true;
    }
    if (chrono::steady_clock::now() - lastp > chrono::seconds(20)) say();
  }
  while (run.size()) {
    int st;
    if (waitpid(-1, &st, 0) < 0) break;
    run.erase(run.begin());
  }
  say();
  return !bad;
}
int main(int ac, char** av) {
  if (ac < 5 || ac > 6) {
    puts("usage: search ROOT FOLDER JOBS \"EXCLUDED ...\" [O]");
    return 2;
  }
  for (int a = 0; a < 63; a++)
    for (int b = 0; b < 63; b++) {
      CT[a][b] = (a / 3 == b / 3 && a % 3 + b % 3 >= 2) ? (a / 3 == FR ? 1 : 2) : 0;
      auto dom = [&](int x, int y) { return y % 3 == 0 || (x / 3 == y / 3 && x / 3 != FR && x % 3 >= y % 3); };
      NT[a][b] = (CT[a][b] ? 1 : 0) | (dom(a, b) ? 0 : 2) | (dom(b, a) ? 0 : 4);
      bool star = a / 3 == FR && b / 3 == FR, same = a / 3 == b / 3 && !star;
      int ca = a % 3 + 1, cb = b % 3 + 1;  // 1 at a zero, 2 at a half
      AP[a][b] = a % 3 == 2 || b % 3 == 2 ? (same || star ? 65536 : 256) : same ? max(ca, cb) : ca + cb;
    }
  string root = av[1], ex = av[4];
  CD = av[2];
  bool useO = ac > 5 && string(av[5]) == "O";
  if (root.size() != 5 || root.find_first_not_of("0h1") != string::npos) {
    puts("bad root");
    return 2;
  }
  int hubs = count(root.begin(), root.end(), '1'), zer = count(root.begin(), root.end(), '0');
  bool halves = !hubs && !zer;  // the root hhhhh: all types have only halves
  Node n;
  T m;
  m.fill(MK);
  n.A.push_back(m);
  n.al.push_back(0);
  T f{};
  for (int i = 0; i < s; i++) f[i] = string("0h1").find(root[i]);
  F0 = f;
  n.u.fill(1);
  for (int q = 0; q < 7776; q++) {
    T t{};
    int z = q, h = 0, ze = 0;
    string k;
    for (int i = 0; i < s; i++) {
      int y = z % 6, v = y % 3;
      z /= 6;
      t[i] = (y / 3 ? FR : 0) * 3 + v;
      h += v == 2;
      ze += v == 0;
      k += "0h1"[v];
    }
    if (h == 0 && ze >= 2) continue;
    if (halves && (h || ze)) continue;
    sort(k.begin(), k.end(), [](char a, char b) {
      string o = "1h0";
      return o.find(a) < o.find(b);
    });
    if ((" " + ex + " ").find(" " + k + " ") != string::npos) continue;
    if (comp(t, f, (1 << s) - 1) < 2 || apart(t, f)) continue;
    n.A.push_back(t);
    n.al.push_back(1);
  }
  n.F = {f};
  string head = "H 5 1 100 100 100 100 100 " + to_string(CLAIM) + " root " + root + " " +
                (halves  ? "A"
                 : !hubs ? "N"
                 : useO  ? "O"
                         : "H") +
                (ex.size() ? " " + ex : "") + "\n";
  Kill KL;
  KL.init(n.F, n.u);
  for (size_t j = 1; j < n.A.size(); j++)
    if (n.A[j] != f && KL(n.A[j])) n.al[j] = 0;
  EM = true;
  KL.emit();
  head += OB;
  OB.clear();
  EM = false;
  array<int, 5> z0{};
  rowsfor(n, z0);
  if (hubs && useO) addrow(n, {'O', 0, 0, 0});
  bool ok = master(n, atoi(av[3]), head);
  puts(ok ? "closed" : "not closed");
  return ok ? 0 : 1;
}

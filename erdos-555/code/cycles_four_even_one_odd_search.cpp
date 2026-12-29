// Search for the certificates of proof-cycles-four-even-one-odd.md (Section 6).
//
// Build:  g++ -O2 -march=native -std=c++17 -o search cycles_four_even_one_odd_search.cpp
// Usage:  ./search list                         prints the roots in their order
//         ./search ROOT FILE                    writes the certificate of one root to FILE, with one process
//         ./search pieces FOLDER JOBS NAME...   writes roots in pieces, with up to JOBS processes in all
//
// Pieces. The branches of the root, and the branches one level below them, are written to files of their own in
// FOLDER: ROOT.K.gz and ROOT.K.J.gz, with K and J counted from 0. The rest is ROOT.top, where a line
// "I NAME CLAUSES" stands for the lines of the piece NAME (CLAUSES = number of clauses made before it).
// cycles_four_even_one_odd_join.py puts them together. A NAME on the command line is a root (all its pieces) or
// ROOT.K (only this branch of the root and the pieces below it, without ROOT.top). Finished pieces are kept, so the
// program can be stopped and started again, and different branches can be made on different computers and their
// files be put into one folder; at the end a call with the name of the root writes ROOT.top. No two calls may work
// on the same branch at the same time. The tree of a root written in pieces differs from that of a root written
// to one file, because the branches of the two upper levels do not learn from each other.
//
// Exit code: 0 finished, 2 wrong call, 3 no certificate found (one file), 4 a file could not be written, or some
// pieces are not finished.
//
// The proof does not depend on this program. The linear programs are solved in floating point, and the
// checking programs test everything again in integers. Another processor or compiler can give another tree,
// which is just as good if the checking programs accept it.
//
// Method: at every node a linear program bounds the value T. If the bound is small enough (6), the dual solution is
// rounded to integers and written as a line P. Otherwise the program branches on a list of patterns of which P must
// contain one: the possible witnesses of an entry (Lemma 5), or a clause read off from a dual solution (Rule C).
#include <bits/stdc++.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
using namespace std;
typedef long long ll;

// ---- patterns -------------------------------------------------------------------------------------------------
// Colours 0 to 3 are even, colour 4 is the odd one. An entry is 3*label+2*value; label FREE means "no name yet".
// In the odd colour a point type has the entry POINT.
const int s = 5, ODD = 4, FREE = 20, POINT = 57, NONE = 63, MAXROWS = 200;
typedef array<signed char, s> Type;
inline int lab(int e) { return e / 3; }
inline int val(int e) { return e % 3; }
inline int star(const Type& t) { return t[ODD] != POINT; }

const ll ONE = 7000, CLAIM = 6 * ONE;  // the capacity 1 and the claim 6, in the unit of the right sides
const double SCALE = 1e-4;             // from this unit to the one of the linear programs
const double BOUND = CLAIM * SCALE, BIG = 60;

unsigned char MEET[64][64];       // 0 the entries do not meet, 1 they may (label FREE), 2 they do
unsigned char REL[2][2][64][64];  // for kinds (0 point, 1 star): bit 1 may meet, bit 2 / 4: weight cannot be moved
                                  // from the first to the second / from the second to the first (Lemma 8)
void tables() {
  for (int a = 0; a < 63; a++)
    for (int b = 0; b < 63; b++) MEET[a][b] = lab(a) == lab(b) && val(a) + val(b) >= 2 ? (lab(a) == FREE ? 1 : 2) : 0;
  auto move = [](int x, int kx, int y, int ky) {  // no load of this colour grows if weight goes from x to y
    return val(y) == 0 || (lab(x) == lab(y) && lab(x) != FREE && (kx ? 1 : 2) * val(y) <= (ky ? 1 : 2) * val(x));
  };
  for (int ka = 0; ka < 2; ka++)
    for (int kb = 0; kb < 2; kb++)
      for (int a = 0; a < 63; a++)
        for (int b = 0; b < 63; b++)
          REL[ka][kb][a][b] = (MEET[a][b] ? 1 : 0) | (move(a, ka, b, kb) ? 0 : 2) | (move(b, kb, a, ka) ? 0 : 4);
}
inline int rel(const Type& a, const Type& b) {
  auto& R = REL[star(a)][star(b)];
  int r = 0;
  for (int c = 0; c < s; c++) r |= R[(int)a[c]][(int)b[c]];
  return r;
}
inline bool together(const Type& a, const Type& b) { return (rel(a, b) & 6) == 6; }
inline int meet(const Type& a, const Type& b, int skip = -1) {
  int r = 0;
  for (int c = 0; c < s; c++)
    if (c != skip) r |= MEET[(int)a[c]][(int)b[c]];
  return r & 2 ? 2 : r;
}
bool in(const vector<Type>& F, const Type& t) { return find(F.begin(), F.end(), t) != F.end(); }
string text(const Type& t) {
  string r;
  for (int c = 0; c < s; c++) {
    r += lab(t[c]) == FREE ? '*' : char('a' + lab(t[c]));
    r += "0h1"[val(t[c])];
  }
  return r;
}
// Rule W: which entries need a witness, and which pattern can be one
inline bool lonely(const Type& t, int c) {
  if (val(t[c]) != 1) return false;
  for (int d = 0; d < s; d++)
    if (d != c && val(t[d])) return false;
  return true;
}
inline bool needs(const Type& t, int c) { return val(t[c]) ? !lonely(t, c) : c == ODD && star(t); }
inline bool witness(const Type& t, int c, const Type& y) {
  return lab(t[c]) == lab(y[c]) && val(y[c]) == 2 - val(t[c]) && meet(t, y, c) < 2 && together(t, y);
}

// ---- inequalities ---------------------------------------------------------------------------------------------
// L c l | T c l | Q c l | U c | R c l l2 | M set | G set, as in the table of Section 6. Row Z is never useful: a type
// with two zeros and no hub is already left out at the start.
struct Row {
  char k;
  int a, b, c;
  bool operator==(const Row& o) const { return k == o.k && a == o.a && b == o.b && c == o.c; }
};
string text(const Row& r, ll x) {
  string t = string(" ") + r.k + to_string(r.a);
  if (strchr("LTQR", r.k)) t += "," + to_string(r.b);
  if (r.k == 'R') t += "," + to_string(r.c);
  return t + ":" + to_string(x);
}
ll right(const Row& r) {
  static const int F[5] = {9, 6, 4, 3, 2};  // inequality (4)
  int d = __builtin_popcount(r.a);          // for M and G
  switch (r.k) {
    case 'L':
      return ONE;
    case 'T':
      return -2 * ONE;
    case 'R':
      return -ONE;
    case 'M':
      return F[d] * ONE;
    case 'G':
      return (5 - d) * ONE;
  }
  return 0;
}

struct Node {
  vector<Type> F;       // types that are in P
  array<int, s> named;  // number of names in each colour
  vector<Type> A;       // patterns; entry 0 is not used
  vector<char> alive;
  vector<int> zeros;           // set of zeros of each pattern
  vector<int> parent;          // the pattern of the node above
  vector<array<int, s>> wit;   // last witness found
  vector<vector<int>> clause;  // members of the clauses, and their numbers in the file
  vector<int> clauseid;
  // linear program: rows, basis, solution, prices, inverse of the basis (rows of MAXROWS numbers)
  vector<Row> R;
  int m = 0;
  vector<double> x, p, inv;
  vector<int> basis;  // j >= 0 a pattern; -1-i slack of row i; -1000-i artificial
};

// Twice the coefficient of pattern j. The unknown is the value g_j w_j, so the weight of a star type counts twice.
int coef(const Node& n, const Row& r, int j) {
  if (j == 0) return 0;
  const Type& t = n.A[j];
  if (r.k == 'G') return (n.zeros[j] & r.a) == r.a ? 2 : 0;
  int l = lab(t[r.k == 'M' ? 0 : r.a]), v = val(t[r.k == 'M' ? 0 : r.a]), x = 0;
  switch (r.k) {
    case 'L':
      x = l == r.b ? v : 0;
      break;
    case 'T':
      x = l == r.b ? -2 : 0;
      break;
    case 'Q':
      x = l == r.b ? 2 * (v - 1) : 0;
      break;
    case 'U':
      x = l == FREE ? 2 * (v - 1) : 0;
      break;
    case 'R':
      x = l == r.b || l == r.c ? -v : 0;
      break;
    case 'M':
      x = (n.zeros[j] & r.a) == r.a ? 2 : 0;
      break;
  }
  return star(t) ? 2 * x : x;
}
// the same for a whole combination of rows, with a table for each colour and two for the set of zeros
template <class Num>
struct Combination {
  Num P[s][64], Z[32], G[32];
  void clear() { memset(P, 0, sizeof P), memset(Z, 0, sizeof Z), memset(G, 0, sizeof G); }
  void add(const Row& r, Num x) {  // coefficients are doubled
    switch (r.k) {
      case 'L':
        P[r.a][r.b * 3 + 1] += x, P[r.a][r.b * 3 + 2] += 2 * x;
        break;
      case 'T':
        for (int v = 0; v < 3; v++) P[r.a][r.b * 3 + v] -= 2 * x;
        break;
      case 'Q':
        P[r.a][r.b * 3 + 2] += 2 * x, P[r.a][r.b * 3] -= 2 * x;
        break;
      case 'U':
        P[r.a][FREE * 3 + 2] += 2 * x, P[r.a][FREE * 3] -= 2 * x;
        break;
      case 'R':
        for (int l : {r.b, r.c}) P[r.a][l * 3 + 1] -= x, P[r.a][l * 3 + 2] -= 2 * x;
        break;
      case 'M':
        for (int z = 0; z < 32; z++)
          if ((z & r.a) == r.a) Z[z] += 2 * x;
        break;
      case 'G':
        for (int z = 0; z < 32; z++)
          if ((z & r.a) == r.a) G[z] += 2 * x;
        break;
    }
  }
  Num operator()(const Node& n, int j) const {
    const Type& t = n.A[j];
    Num z = Z[n.zeros[j]];
    for (int c = 0; c < s; c++) z += P[c][(int)t[c]];
    if (star(t)) z *= 2;
    return z + G[n.zeros[j]];
  }
};
struct Prices : Combination<double> {
  Prices(const Node& n, const double* p) {
    clear();
    for (int i = 0; i < n.m; i++)
      if (p[i]) add(n.R[i], p[i] * .5);
  }
};
// ---- output ---------------------------------------------------------------------------------------------------
string out;
FILE* file = nullptr;
long clauses = 0, nodes = 0;
vector<pair<Row, ll>> lastrows;  // rows of the last line P
bool stopped = false;            // no certificate found, or a file could not be written
auto start = chrono::steady_clock::now();
double seconds() { return chrono::duration<double>(chrono::steady_clock::now() - start).count(); }

// ---- linear program (primal simplex method, columns chosen by price) ------------------------------------------
double cost(const Node& n, int e) { return e >= 0 ? (n.alive[e] ? 1 : -BIG) : e <= -1000 ? -BIG : 0; }
void setzeros(Node& n) {
  if (n.zeros.size() == n.A.size()) return;
  n.zeros.assign(n.A.size(), 0);
  for (size_t j = 0; j < n.A.size(); j++)
    for (int c = 0; c < s; c++)
      if (val(n.A[j][c]) == 0) n.zeros[j] |= 1 << c;
}
void addrow(Node& n, const Row& r) {
  int i = n.m;
  assert(i < MAXROWS);
  n.R.push_back(r);
  setzeros(n);
  double b = fma(1e-6, (i * 37) % 23 + 1, right(r) * SCALE), ax = 0;  // small changes against cycling
  n.inv.resize((i + 1) * MAXROWS, 0.0);
  vector<double> g(MAXROWS, 0.0);
  for (int k = 0; k < i; k++)
    if (n.basis[k] >= 0) {
      double a = coef(n, r, n.basis[k]) * .5;
      if (a) {
        ax += a * n.x[k];
        for (int q = 0; q < i; q++) g[q] += a * n.inv[k * MAXROWS + q];
      }
    }
  for (int k = 0; k <= i; k++) n.inv[k * MAXROWS + i] = 0;
  double* z = &n.inv[i * MAXROWS];
  if (b - ax >= 0) {
    for (int q = 0; q < i; q++) z[q] = -g[q];
    z[i] = 1;
    n.basis.push_back(-1 - i), n.x.push_back(b - ax), n.p.push_back(0);
  } else {
    for (int q = 0; q < i; q++) z[q] = g[q];
    z[i] = -1;
    n.basis.push_back(-1000 - i), n.x.push_back(ax - b), n.p.push_back(BIG);
    for (int q = 0; q < i; q++) n.p[q] -= BIG * g[q];
  }
  n.m++;
}
void reprice(Node& n) {
  int m = n.m;
  for (int q = 0; q < m; q++) n.p[q] = 0;
  for (int k = 0; k < m; k++) {
    double c = cost(n, n.basis[k]);
    if (c)
      for (int q = 0; q < m; q++) n.p[q] += c * n.inv[k * MAXROWS + q];
  }
}
void restart(Node& n) {
  auto R = n.R;
  n.R.clear(), n.x.clear(), n.p.clear(), n.basis.clear(), n.inv.clear(), n.m = 0;
  for (auto& r : R) addrow(n, r);
}
double dualbound(const Node& n) {  // bound for the value from the present prices
  int N = n.A.size();
  double total = 0, least = 1, p[MAXROWS];
  for (int i = 0; i < n.m; i++) {
    p[i] = max(0.0, n.p[i]);
    if (p[i]) total += p[i] * right(n.R[i]) * SCALE;
  }
  Prices price(n, p);
  for (int j = 1; j < N; j++)
    if (n.alive[j]) least = min(least, price(n, j));
  return least < 1e-3 ? 1e9 : total / least;
}
double simplex(Node& n) {
  int N = n.A.size(), since = 0;
  double d[MAXROWS];
  static vector<int> good;  // columns that looked good in the last full round
  static vector<pair<double, int>> list;
  good.clear();
  for (int it = 0; it < 6000; it++) {
    int m = n.m, e = INT_MIN;
    double best = 1e-8;
    const double* p = n.p.data();
    Prices price(n, p);
    for (int i = 0; i < m; i++)
      if (-p[i] > best) best = -p[i], e = -1 - i;
    double b2 = 0;
    int e2 = -1;
    for (int j : good) {
      double r = 1 - price(n, j);
      if (r > b2) b2 = r, e2 = j;
    }
    if (b2 > 1e-7 && since < 60) {
      since++;
      if (b2 > best) best = b2, e = e2;
    } else if (since < 60 && e != INT_MIN && best > 1e-3) {
      since++;
    } else {  // full round
      since = 0;
      list.clear();
      double least = 1;
      for (int j = 1; j < N; j++)
        if (n.alive[j]) {
          double r = 1 - price(n, j);
          if (r > 1e-8) list.push_back({-r, j});
          least = min(least, 1 - r);
        }
      if (least > 1e-3) {
        double total = 0;
        bool negative = false;
        for (int i = 0; i < m; i++) {
          if (p[i] > 0) total += p[i] * right(n.R[i]) * SCALE;
          if (p[i] < -1e-9) negative = true;
        }
        if (!negative && total / least <= BOUND - 2e-5) return total / least;
      }
      size_t K = min<size_t>(150, list.size());
      if (K < list.size()) nth_element(list.begin(), list.begin() + K, list.end());
      good.clear();
      for (size_t i = 0; i < K; i++) {
        good.push_back(list[i].second);
        if (-list[i].first > best) best = -list[i].first, e = list[i].second;
      }
    }
    if (e == INT_MIN) break;
    if (e >= 0) {
      double q[MAXROWS];
      int nz[MAXROWS], nn = 0;
      for (int k = 0; k < m; k++) {
        q[k] = coef(n, n.R[k], e) * .5;
        if (q[k]) nz[nn++] = k;
      }
      for (int i = 0; i < m; i++) {
        double z = 0;
        const double* b = &n.inv[i * MAXROWS];
        for (int k = 0; k < nn; k++) z += b[nz[k]] * q[nz[k]];
        d[i] = z;
      }
    } else
      for (int i = 0; i < m; i++) d[i] = n.inv[i * MAXROWS - 1 - e];
    int r = -1;
    double q = 1e18;
    for (int i = 0; i < m; i++)
      if (d[i] > 1e-9) {
        double z = n.x[i] / d[i];
        if (z < q - 1e-13 || (z < q + 1e-13 && d[i] > d[r])) q = z, r = i;
      }
    if (r < 0) break;
    double dr = 1 / d[r], *br = &n.inv[r * MAXROWS];
    for (int j = 0; j < m; j++) br[j] *= dr;
    n.x[r] = max(0.0, n.x[r] * dr);
    for (int i = 0; i < m; i++)
      if (i != r && fabs(d[i]) > 1e-13) {
        double f = d[i], *b = &n.inv[i * MAXROWS];
        for (int j = 0; j < m; j++) b[j] -= f * br[j];
        n.x[i] -= f * n.x[r];
      }
    for (int j = 0; j < m; j++) n.p[j] += best * br[j];
    n.basis[r] = e;
  }
  return dualbound(n);
}
double solve(Node& n) {
  double v = simplex(n);
  if (v > BOUND - 2e-5) {
    double o = 0;
    for (int k = 0; k < n.m; k++) o += cost(n, n.basis[k]) * n.x[k];
    if (fabs(o - v) > 1e-3 && v > -1) restart(n), v = simplex(n);
  }
  return v;
}
void solution(const Node& n, vector<double>& w) {
  w.assign(n.A.size(), 0);
  for (int k = 0; k < n.m; k++)
    if (n.basis[k] >= 0 && n.alive[n.basis[k]]) w[n.basis[k]] = n.x[k];
}
int addviolated(Node& n, const vector<double>& w) {
  int N = n.A.size(), added = 0;
  vector<Row> P;
  for (int c = 0; c < s; c++) {
    P.push_back({'U', c, 0, 0});
    for (int l = 0; l < n.named[c]; l++) {
      P.push_back({'Q', c, l, 0});
      for (int k = 0; k < l; k++) P.push_back({'R', c, l, k});
    }
  }
  for (int set = 0; set < (1 << s) - 1; set++) P.push_back({'M', set, 0, 0});
  for (int set = 1; set < (1 << ODD) - 1; set++) P.push_back({'G', set, 0, 0});
  for (auto& r : P) {
    double z = 0;
    for (int j = 0; j < N; j++)
      if (w[j] > 0) z += w[j] * coef(n, r, j) * .5;
    if (z > right(r) * SCALE + 1e-3 && find(n.R.begin(), n.R.end(), r) == n.R.end()) addrow(n, r), added++;
  }
  return added;
}
double bound(Node& n) {
  vector<double> w;
  double v = solve(n);
  while (v > BOUND - 2e-5) {
    solution(n, w);
    if (!addviolated(n, w)) break;
    v = solve(n);
  }
  return v;
}

// ---- closing a node -------------------------------------------------------------------------------------------
// Rule P. Turns the prices into integers (rounded up, or with a small common denominator) and tests them exactly.
bool certificate(const Node& n) {
  int N = n.A.size();
  vector<ll> P(n.m);
  for (int D = 0; D <= 5000; D++) {
    bool good = true;
    for (int i = 0; i < n.m && good; i++)
      if (D == 0)
        P[i] = n.p[i] > 1e-7 ? (ll)ceil(n.p[i] * 4194304) : 0;
      else {
        double z = max(0.0, n.p[i]) * D;
        P[i] = llround(z);
        good = fabs(z - P[i]) <= 1e-5 * D + 1e-7 && fabs(z - P[i]) <= .01;
      }
    if (!good) continue;
    ll total = 0, least = LLONG_MAX;
    for (int i = 0; i < n.m; i++) total += P[i] * right(n.R[i]);
    Combination<ll> C;
    C.clear();
    for (int i = 0; i < n.m; i++)
      if (P[i]) C.add(n.R[i], P[i]);
    for (int j = 1; j < N; j++)
      if (n.alive[j]) least = min(least, C(n, j));
    if (least < 0) continue;
    if (total < 0 || (least > 0 && 2 * (__int128)total <= (__int128)CLAIM * least)) {
      lastrows.clear();
      out += "P";
      for (int i = 0; i < n.m; i++)
        if (P[i]) lastrows.push_back({n.R[i], P[i]}), out += text(n.R[i], P[i]);
      out += "\n";
      return true;
    }
  }
  return false;
}
// Rule W: deletes patterns without a witness; false if a type of F is among them
bool witnessrule(Node& n) {
  int N = n.A.size();
  if (n.wit.size() != (size_t)N) n.wit.assign(N, {0, 0, 0, 0, 0});
  static vector<int> list[s][FREE + 1][3];
  static int last[s][FREE + 1][3];
  for (bool change = true; change;) {
    change = false;
    for (auto& x : list)
      for (auto& y : x)
        for (auto& z : y) z.clear();
    for (int j = 1; j < N; j++)
      if (n.alive[j])
        for (int c = 0; c < s; c++) list[c][lab(n.A[j][c])][val(n.A[j][c])].push_back(j);
    for (int i = 1; i < N; i++)
      if (n.alive[i]) {
        const Type& t = n.A[i];
        bool ok = true;
        for (int c = 0; c < s && ok; c++)
          if (needs(t, c)) {
            if (n.wit[i][c] && n.alive[n.wit[i][c]]) continue;
            int l = lab(t[c]), v = 2 - val(t[c]), &try1 = last[c][l][v];
            if (try1 > 0 && try1 < N && n.alive[try1] && witness(t, c, n.A[try1])) {
              n.wit[i][c] = try1;
              continue;
            }
            ok = false;
            for (int j : list[c][l][v])
              if (n.alive[j] && witness(t, c, n.A[j])) {
                ok = true, n.wit[i][c] = try1 = j;
                break;
              }
          }
        if (!ok) {
          n.alive[i] = 0, change = true;
          if (in(n.F, t)) return false;
        }
      }
  }
  return true;
}
bool witnessstep(Node& n) {
  long before = count(n.alive.begin(), n.alive.end(), 1);
  bool ok = witnessrule(n);
  if (!ok || count(n.alive.begin(), n.alive.end(), 1) != before) out += ok ? "W\n" : "W\nX\n";
  return ok;
}
// Rule N: deletes patterns that go with no member of some clause; false if the node is closed
long deleted = 0;
bool clauserule(Node& n, vector<int>& used) {
  int N = n.A.size();
  bool change = true;
  for (int rounds = 0; change && rounds < 4; rounds++) {
    change = false;
    for (size_t q = 0; q < n.clause.size(); q++) {
      auto& C = n.clause[q];
      C.erase(remove_if(C.begin(), C.end(), [&](int j) { return !n.alive[j]; }), C.end());
      size_t z = C.size();
      if (!z) return used.push_back(n.clauseid[q]), false;
      if (z > 400) continue;
      bool noted = false;
      for (int j = 1; j < N; j++)
        if (n.alive[j]) {
          const Type& t = n.A[j];
          bool ok = false;
          for (size_t i = 0; i < z && !ok; i++) {
            int a = C[(i * 7 + j) % z];
            ok = a == j || rel(n.A[a], t) == 7;
          }
          for (size_t i = 0; z % 7 == 0 && i < z && !ok; i++) ok = C[i] == j || rel(n.A[C[i]], t) == 7;
          if (!ok) {
            if (!noted) used.push_back(n.clauseid[q]), noted = true;
            n.alive[j] = 0, change = true, deleted++;
            if (in(n.F, t)) return false;
          }
        }
    }
  }
  return true;
}
bool clausestep(Node& n) {
  vector<int> used;
  bool ok = clauserule(n, used);
  if (used.size()) {
    out += "N";
    for (int x : used) out += " " + to_string(x);
    out += ok ? "\n" : "\nX\n";
  }
  return ok;
}

// ---- clauses (Rule C)
// --------------------------------------------------------------------------------------------------
struct Dual {
  bool ok = false;
  vector<Row> R;
  vector<double> p;
} lastdual;
// every living pattern outside the clause must have a sufficient coefficient, exactly
bool exact(const Node& n, const vector<char>& member, const vector<pair<Row, ll>>& I) {
  ll total = 0;
  for (auto& x : I) total += x.second * right(x.first);
  for (int j = 1; j < (int)n.A.size(); j++)
    if (n.alive[j] && !member[j]) {
      ll b = 0;
      for (auto& x : I) b += x.second * coef(n, x.first, j);
      if (b < 1 || 2 * (__int128)total > (__int128)CLAIM * b) return false;
    }
  return true;
}
int writeclause(const Node& n, const vector<int>& C, const vector<Row>& R, const vector<double>& p,
                bool same) {  // same: the rows of the last line P
  vector<char> member(n.A.size(), 0);
  for (int j : C) member[j] = 1;
  if (same && exact(n, member, lastrows)) return out += "c\n", clauses++;
  vector<pair<Row, ll>> I;
  auto write = [&] {
    if (!exact(n, member, I)) return false;
    out += "C";
    for (auto& x : I) out += text(x.first, x.second);
    out += "\n";
    return true;
  };
  for (int D = 1; D <= 1000000; D++) {
    I.clear();
    bool good = true;
    for (size_t i = 0; i < R.size() && good; i++) {
      double z = max(0.0, p[i]) * D;
      ll q = llround(z);
      good = fabs(z - q) <= 1e-5 * D + 1e-7 && fabs(z - q) <= .01;
      if (q) I.push_back({R[i], q});
    }
    if (good && write()) return clauses++;
  }
  for (bool nearest : {false, true}) {
    I.clear();
    for (size_t i = 0; i < R.size(); i++)
      if (p[i] > 1e-7) I.push_back({R[i], nearest ? llround(p[i] * 4194304) : (ll)ceil(p[i] * 4194304)});
    if (write()) return clauses++;
  }
  return -1;
}
void addclause(Node& n, const vector<int>& C, const vector<Row>& R, const vector<double>& p, bool same) {
  if (C.empty()) return;
  for (int j : C)
    if (in(n.F, n.A[j])) return;
  if (find(n.clause.begin(), n.clause.end(), C) != n.clause.end()) return;
  int id = writeclause(n, C, R, p, same);
  if (id < 0) return;
  n.clause.push_back(C), n.clauseid.push_back(id);
  if (n.clause.size() > 80) {  // forget the longest one
    size_t b = 0;
    for (size_t i = 0; i < n.clause.size(); i++)
      if (n.clause[i].size() > n.clause[b].size()) b = i;
    n.clause.erase(n.clause.begin() + b), n.clauseid.erase(n.clauseid.begin() + b);
  }
}
// The rows that closed a branch give a clause for the node above, if they are valid there.
void learn(Node& n, const Dual& D) {
  if (!D.ok) return;
  double total = 0;
  vector<Row> R;
  vector<double> p;
  for (size_t i = 0; i < D.R.size(); i++) {
    if (D.p[i] < 1e-7) continue;
    const Row& r = D.R[i];
    if (r.k == 'U' || (strchr("LTQR", r.k) && r.b >= n.named[r.a]) || (r.k == 'R' && r.c >= n.named[r.a])) return;
    if (r.k == 'T') {
      bool hub = false;
      for (auto& f : n.F) hub |= f[r.a] == r.b * 3 + 2;
      if (!hub) return;
    }
    R.push_back(r), p.push_back(D.p[i]);
    total += D.p[i] * right(r) * SCALE;
  }
  if (total <= 1e-6) return;
  vector<int> C;
  for (int j = 1; j < (int)n.A.size(); j++)
    if (n.alive[j]) {
      double b = 0;
      for (size_t i = 0; i < R.size(); i++) b += p[i] * coef(n, R[i], j) * .5;
      if (b < total / BOUND - 1e-7) C.push_back(j);
    }
  addclause(n, C, R, p, true);
}
// size of a branch, estimated by the number of patterns that go with the pattern (on a sample of 600)
struct Estimate {
  const Node& n;
  vector<float> e;
  vector<int> sample;
  double scale = 1;
  Estimate(const Node& n_) : n(n_), e(n_.A.size(), -1.f) {
    for (int j = 1; j < (int)n.A.size(); j++)
      if (n.alive[j]) sample.push_back(j);
    size_t z = sample.size();
    if (z > 600) {
      vector<int> b;
      for (size_t i = 0; i < 600; i++) b.push_back(sample[i * z / 600]);
      scale = z / 600.0, sample = b;
    }
  }
  double operator()(int j) {
    if (e[j] >= 0) return e[j];
    const Type& a = n.A[j];
    unsigned char r[2][s][64];  // the columns of REL for the pattern j
    for (int kind = 0; kind < 2; kind++)
      for (int c = 0; c < s; c++) memcpy(r[kind][c], REL[star(a)][kind][(int)a[c]], 64);
    int k = 0;
    for (int i : sample) {
      const Type& t = n.A[i];
      int x = 0;
      for (int c = 0; c < s; c++) x |= r[star(t)][c][(int)t[c]];
      k += x == 7;
    }
    return e[j] = k * scale * .01 + 1e-3;
  }
};
// Deletes patterns of the solution until the bound is small enough. Those not covered by the last prices are a clause.
bool cutoff(Node& n, Estimate& E, double most, vector<int>& C, double& size, vector<Row>& R, vector<double>& pr) {
  auto alive = n.alive;
  auto basis = n.basis;
  auto x = n.x, p = n.p, inv = n.inv;
  vector<double> w;
  double sum = 0;
  int gone = 0;
  bool ok = false;
  auto usable = [&](int j) { return j > 0 && n.alive[j] && w[j] > 1e-7 && !in(n.F, n.A[j]); };
  for (int it = 0; it < 400 && !ok; it++) {
    solution(n, w);
    int b = -1;
    double best = 0;
    for (int j : n.basis)
      if (usable(j) && w[j] / E(j) > best) best = w[j] / E(j), b = j;
    if (b < 0) break;
    n.alive[b] = 0, sum += E(b);
    vector<pair<double, int>> g;
    for (int j : n.basis)
      if (usable(j)) g.push_back({-w[j] / E(j), j});
    sort(g.begin(), g.end());
    int most1 = max(7, gone / 2);
    for (int q = 0; q < most1 && q < (int)g.size() && -g[q].first > best * (gone > 50 ? .3 : .6); q++, gone++)
      n.alive[g[q].second] = 0, sum += E(g[q].second);
    if (sum > most * 1.5) break;
    reprice(n);
    ok = simplex(n) <= BOUND - 1e-5;
  }
  if (ok) {
    double total = 0;
    pr.assign(n.m, 0);
    for (int i = 0; i < n.m; i++) {
      pr[i] = max(0.0, n.p[i]);
      if (pr[i]) total += pr[i] * right(n.R[i]) * SCALE;
    }
    R = n.R;
    Prices price(n, pr.data());
    double need = max(total / BOUND, 1e-6);
    C.clear(), size = 0;
    for (int j = 1; j < (int)n.A.size(); j++)
      if (alive[j] && !n.alive[j] && price(n, j) < need + 1e-7) {
        if (in(n.F, n.A[j])) {
          ok = false;
          break;
        }
        C.push_back(j), size += E(j);
      }
  }
  n.alive = alive, n.basis = basis, n.x = x, n.p = p, n.inv = inv;
  return ok && C.size();
}

// ---- branching ------------------------------------------------------------------------------------------------
void baserows(Node& n, const array<int, s>& old) {  // L for the new names, T for new hubs
  for (int c = 0; c < s; c++)
    for (int l = 0; l < n.named[c]; l++) {
      if (l >= old[c]) addrow(n, {'L', c, l, 0});
      bool hub = false;
      for (auto& f : n.F) hub |= f[c] == l * 3 + 2;
      Row t{'T', c, l, 0};
      if (hub && find(n.R.begin(), n.R.end(), t) == n.R.end()) addrow(n, t);
    }
}
// Rule E with numbers -2..2 (up to 4 types in F), -1..1 (up to 6) or a single 1 or -1
struct Exchange {
  vector<array<array<bool, 64>, s>> table;
  vector<vector<int>> numbers;
  vector<char> used;
  Exchange(const vector<Type>& F, const array<int, s>& named) {
    int f = F.size(), R = f <= 4 ? 2 : f <= 6 ? 1 : 0;
    vector<int> mu(f, -R);
    auto test = [&] {
      int S = 0;
      for (int i = 0; i < f; i++) S += mu[i] * (star(F[i]) ? 1 : 2);
      if (S == 0) return;
      for (int kind = 0; kind < 2; kind++) {  // the pattern t gets -S, the types of F get mu times (1 star, 2 point)
        array<array<bool, 64>, s> A;
        bool good = true;
        for (int c = 0; c < s && good; c++) {
          int L[FREE + 1] = {0}, pos = 0;
          for (int i = 0; i < f; i++) L[lab(F[i][c])] += (kind ? 1 : 2) * mu[i] * val(F[i][c]);
          for (int l = 0; l < named[c]; l++) pos += L[l] > 0;
          if ((S < 0 && pos) || pos > 1) {
            good = false;
            break;
          }
          A[c].fill(false);
          if (c == ODD && !kind) {
            A[c][POINT] = pos == 0;
            continue;
          }
          for (int v = 0; v < 3; v++) {
            for (int l = 0; l < named[c]; l++) A[c][l * 3 + v] = (pos == 0 || L[l] > 0) && L[l] - S * v <= 0;
            A[c][FREE * 3 + v] = pos == 0 && (S > 0 || v == 0);
          }
        }
        if (good) table.push_back(A), numbers.push_back(mu), used.push_back(0);
      }
    };
    if (R == 0) {
      for (int i = 0; i < f; i++)
        for (int q : {-1, 1}) fill(mu.begin(), mu.end(), 0), mu[i] = q, test();
      return;
    }
    while (true) {
      test();
      int i = 0;
      while (i < f && ++mu[i] > R) mu[i++] = -R;
      if (i == f) break;
    }
  }
  bool operator()(const Type& t) {
    for (size_t i = 0; i < table.size(); i++) {
      bool ok = true;
      for (int c = s - 1; c >= 0 && ok; c--) ok = table[i][c][(int)t[c]];
      if (ok) {
        used[i] = 1;
        return true;
      }
    }
    return false;
  }
  void write() const {
    for (size_t i = 0; i < table.size(); i++)
      if (used[i]) {
        out += "E";
        for (int x : numbers[i]) out += " " + to_string(x);
        out += "\n";
      }
  }
};
// Rule B: the branch in which P contains a type of the pattern t
void branch(const Node& n, const Type& t, Node& k) {
  out += "B " + text(t) + "\n";
  Type named = t;
  k.named = n.named;
  for (int c = 0; c < s; c++)
    if (lab(t[c]) == FREE) {
      named[c] = n.named[c] * 3 + val(t[c]);
      k.named[c]++;
      assert(k.named[c] < POINT / 3);
    }
  k.F = n.F;
  k.F.push_back(named);
  Exchange ex(k.F, k.named);
  int N = n.A.size();
  vector<int> place(N, -1);  // number of the old pattern in the new list
  vector<char> inbasis(N, 0);
  for (int e : n.basis)
    if (e >= 0) inbasis[e] = 1;
  auto put = [&](const Type& x, bool alive, int from) {
    k.A.push_back(x), k.alive.push_back(alive), k.parent.push_back(from);
  };
  put(n.A[0], false, 0), place[0] = 0;
  for (int j = 1; j < N; j++) {
    if (n.alive[j]) {
      vector<Type> L{n.A[j]};
      for (int c = 0; c < s; c++)
        if (lab(t[c]) == FREE && lab(L[0][c]) == FREE)
          for (size_t i = 0, z = L.size(); i < z; i++) {
            Type b = L[i];
            b[c] = n.named[c] * 3 + val(b[c]);
            L.push_back(b);
          }
      for (size_t q = 0; q < L.size(); q++)
        if (meet(L[q], named) == 2 && (in(k.F, L[q]) || !ex(L[q]))) {
          if (q == 0) place[j] = k.A.size();
          put(L[q], true, j);
        }
    }
    if (place[j] < 0 && inbasis[j]) place[j] = k.A.size(), put(n.A[j], false, j);
  }
  // the linear program is taken over, without the rows that can be added again and are not tight
  vector<char> dropplace(n.m, 0), droprow(n.m, 0);
  for (int r = 0; r < n.m; r++) {
    int e = n.basis[r];
    if (e < 0 && e > -1000) {
      const Row& q = n.R[-1 - e];
      if (q.k == 'R' || (q.k == 'M' && q.a) || q.k == 'G' || q.k == 'Q' || q.k == 'U')
        dropplace[r] = droprow[-1 - e] = 1;
    }
  }
  vector<int> newrow(n.m, -1);
  for (int i = 0; i < n.m; i++)
    if (!droprow[i]) newrow[i] = k.m++, k.R.push_back(n.R[i]), k.p.push_back(n.p[i]);
  k.inv.assign(k.m * MAXROWS, 0.0);
  int z = 0;
  for (int r = 0; r < n.m; r++)
    if (!dropplace[r]) {
      int e = n.basis[r];
      k.basis.push_back(e >= 0 ? place[e] : e <= -1000 ? -1000 - newrow[-1000 - e] : -1 - newrow[-1 - e]);
      k.x.push_back(n.x[r]);
      for (int i = 0; i < n.m; i++)
        if (!droprow[i]) k.inv[z * MAXROWS + newrow[i]] = n.inv[r * MAXROWS + i];
      z++;
    }
  ex.write();
  setzeros(k);
  reprice(k);
  baserows(k, n.named);
  // the clauses that the new type does not satisfy, refined
  vector<char> member(N);
  for (size_t q = 0; q < n.clause.size(); q++) {
    fill(member.begin(), member.end(), 0);
    bool satisfied = false;
    for (int j : n.clause[q]) member[j] = 1, satisfied |= n.A[j] == t;
    if (satisfied) continue;
    vector<int> D;
    for (int j = 1; j < (int)k.A.size(); j++)
      if (k.alive[j] && member[k.parent[j]]) D.push_back(j);
    k.clause.push_back(D), k.clauseid.push_back(n.clauseid[q]);
  }
}
// deletions and linear program; true if the node is closed
bool closed(Node& n, bool light = false) {
  lastdual.ok = false;
  auto done = [&] { return lastdual = {true, n.R, n.p}, true; };
  if (n.wit.empty()) {
    reprice(n);
    if (bound(n) <= BOUND + 1e-5 && certificate(n)) return done();
  }
  for (int r = 0; r < 3; r++) {
    long before = deleted;
    if (!light && !witnessstep(n)) return true;
    if (!clausestep(n)) return true;
    if (deleted == before) break;
  }
  reprice(n);
  if (bound(n) <= BOUND + 1e-5) {
    if (certificate(n)) return done();
    restart(n);
    simplex(n);
    if (certificate(n)) return done();
  }
  return false;
}
// All images of the pattern t under the permutations of the even colours that take every type of F to itself, with a
// one-to-one renaming of the names (Rule B).
set<Type> images(const Node& n, const Type& t) {
  set<Type> O{t};
  int p[ODD] = {0, 1, 2, 3};
  while (next_permutation(p, p + ODD)) {
    bool ok = true;
    int to[s][FREE + 1];  // to[c][l] = the name in colour p[c] that takes the place of the name l in colour c
    memset(to, -1, sizeof to);
    for (int c = 0; c < ODD && ok; c++) {
      if (n.named[c] != n.named[p[c]]) ok = false;
      for (auto& f : n.F) {
        int a = lab(f[c]), b = lab(f[p[c]]);
        if (val(f[c]) != val(f[p[c]])) ok = false;
        if (to[c][a] == -1) to[c][a] = b;
        if (to[c][a] != b) ok = false;
      }
      for (int a = 0; a < n.named[c] && ok; a++)
        for (int b = 0; b < a; b++)
          if (to[c][a] == to[c][b]) ok = false;
    }
    if (!ok) continue;
    Type y = t;
    for (int c = 0; c < ODD; c++) y[p[c]] = (lab(t[c]) == FREE ? FREE : to[c][lab(t[c])]) * 3 + val(t[c]);
    O.insert(y);
  }
  return O;
}
void drop(Node& n, const set<Type>& O) {
  for (size_t j = 1; j < n.A.size(); j++)
    if (n.alive[j] && O.count(n.A[j])) n.alive[j] = 0;
}

// ---- pieces ---------------------------------------------------------------------------------------------------
// Every working process holds one of JOBS tokens. If a token is free, a piece is given to a new process; if not, the
// process does it itself. A process that has finished gives its token back and then waits for its children.
bool inpieces = false;
string name;           // of the piece that is being written
int onlybranch = -1;   // the branch of the root that is wanted, or -1 for all
bool reached = false;  // it is finished
struct Shared {
  atomic<int> tokens;
  atomic<bool> failed;
}* shared = nullptr;
vector<pid_t> children;

bool taketoken() {
  int v = shared->tokens;
  while (v > 0)
    if (shared->tokens.compare_exchange_weak(v, v - 1)) return true;
  return false;
}
void collect(bool wait) {  // looks which children have ended
  for (size_t i = 0; i < children.size();) {
    int status;
    pid_t r = waitpid(children[i], &status, wait ? 0 : WNOHANG);
    if (r == 0) {
      i++;
      continue;
    }
    if (r < 0 || status != 0) shared->failed = true;
    if (r > 0 && WIFSIGNALED(status)) shared->tokens++;  // it could not give its token back
    children.erase(children.begin() + i);
  }
}
int finish() {  // the end of a process: exit code
  shared->tokens++;
  collect(true);
  return stopped || shared->failed ? 4 : 0;
}
bool exists(const string& id) { return access((id + ".gz").c_str(), F_OK) == 0; }
bool complete(const string& id) {  // the piece is there, and so are the pieces that it names
  if (!exists(id)) return false;
  FILE* f = popen(("gzip -dc " + id + ".gz").c_str(), "r");
  if (!f) return false;
  bool ok = true;
  char line[4096], sub[100];
  while (fgets(line, sizeof line, f))
    if (sscanf(line, "I %99s", sub) == 1 && !exists(sub)) ok = false;
  return pclose(f) == 0 && ok;
}
void search(Node& n);
void piece(Node& k, const string& id) {  // the node k with everything below it
  string temp = id + ".tmp" + to_string(getpid()), text;
  text.swap(out);
  FILE* outer = file;
  string outername = name;
  long clauses0 = clauses, nodes0 = nodes;
  double time0 = seconds();
  name = id;
  file = popen(("gzip -1 > " + temp).c_str(), "w");
  if (!file) {
    perror("gzip");
    _exit(4);
  }
  search(k);
  bool ok = fputs(out.c_str(), file) >= 0 && !ferror(file);
  ok = pclose(file) == 0 && ok && !stopped && rename(temp.c_str(), (id + ".gz").c_str()) == 0;
  if (ok)
    printf("%s finished, nodes %ld, seconds %.1f\n", id.c_str(), nodes - nodes0, seconds() - time0);
  else {
    printf("%s NOT FINISHED\n", id.c_str());
    unlink(temp.c_str());
    stopped = true;
    shared->failed = true;
  }
  fflush(stdout);
  out.swap(text), file = outer, name = outername, clauses = clauses0;
}
// does the piece, or gives it to a new process
void dopiece(Node& k, const string& id) {
  collect(false);
  if (taketoken()) {
    pid_t child = fork();
    if (child == 0) {
      if (file) close(fileno(file));  // otherwise the gzip of the other process would not see the end of its text
      file = nullptr;
      out.clear();
      children.clear();
      nodes = 0;
      piece(k, id);
      _exit(finish());
    }
    if (child > 0) {
      children.push_back(child);
      return;
    }
    shared->tokens++;  // no new process
  }
  piece(k, id);
}

// ---- the tree -------------------------------------------------------------------------------------------------
void search(Node& n) {
  if (shared && shared->failed) stopped = true;
  if (stopped) return;
  if (out.size() > 1u << 20) fputs(out.c_str(), file), out.clear();
  nodes++;
  int below = 0;   // number of pieces below this node
  set<Type> open;  // patterns whose branch did not close at once
  for (int tries = 0;;) {
    if (closed(n)) return;
    int N = n.A.size();
    Estimate E(n);
    double best = 1e300;
    vector<int> list;  // P contains one of these patterns
    bool have = false;
    for (auto& f : n.F)
      for (int c = 0; c < s; c++) {
        if (!needs(f, c)) continue;
        bool ok = false;
        for (auto& y : n.F) ok |= witness(f, c, y);
        if (ok) continue;
        vector<int> X;
        double z = 0;
        for (int j = 1; j < N; j++)
          if (n.alive[j] && witness(f, c, n.A[j]) && !in(n.F, n.A[j])) {
            X.push_back(j);
            if (z < best) z += E(j);
          }
        if (X.empty()) {
          out += "W\nX\n";
          return;
        }
        if (z < best) best = z, list = X, have = true;
      }
    for (auto& C : n.clause) {
      double z = 0;
      for (int j : C)
        if (n.alive[j] && z < best) z += E(j);
      if (z < best) {
        best = z, have = true, list.clear();
        for (int j : C)
          if (n.alive[j]) list.push_back(j);
      }
    }
    if (!have || tries++ % 4 == 0) {
      vector<int> X;
      double z;
      vector<Row> R;
      vector<double> p;
      if (cutoff(n, E, best, X, z, R, p)) {
        addclause(n, X, R, p, false);
        if (z < best) best = z, list = X, have = true;
      }
    }
    if (!have) {
      printf("no branching possible, F =");
      for (auto& f : n.F) printf(" %s", text(f).c_str());
      puts("");
      stopped = true;
      return;
    }
    sort(list.begin(), list.end(), [&](int a, int b) { return E(a) < E(b); });
    // first the branches that close at once
    bool change = false;
    int fail = 0;
    for (int j : list)
      if (n.alive[j] && !open.count(n.A[j]) && fail < 6) {
        size_t before = out.size();
        Node k;
        branch(n, n.A[j], k);
        if (closed(k, true)) {
          nodes++;
          drop(n, images(n, n.A[j]));
          Dual D = lastdual;
          learn(n, D);
          if (!clausestep(n)) return;
          change = true;
        } else {
          out.resize(before);
          open.insert(n.A[j]);
          fail++;
        }
      }
    if (change) continue;
    // then the smallest one of the others
    Type t = n.A[list[0]];
    if (inpieces && n.F.size() <= 2) {
      int b = below++;
      string id = name + "." + to_string(b);
      bool wanted = n.F.size() > 1 || onlybranch < 0 || b == onlybranch;
      Node k;
      branch(n, t, k);
      out += "I " + id + " " + to_string(clauses) + "\n";
      if (wanted && !complete(id)) dopiece(k, id);
      if (stopped) return;
      if (n.F.size() == 1 && b == onlybranch) {
        reached = true;
        return;
      }
      drop(n, images(n, t));
      continue;
    }
    {
      Node k;
      branch(n, t, k);
      search(k);
    }
    if (stopped) return;
    drop(n, images(n, t));
    Dual D = lastdual;
    learn(n, D);
  }
}

// ---- roots ----------------------------------------------------------------------------------------------------
// The list of Section 6 in its order: all 12 classes of point types, and 14 classes of star types.
const vector<string> ROOTS = {"hhh0p", "hhhhp", "1000p", "00001", "0000h", "h0000", "h000h", "hh000", "hhh00",
                              "hhhh0", "hh00h", "1100p", "1h00p", "1hh0p", "10000", "h0001", "hhh0h", "hhhhh",
                              "1hh01", "1h00h", "1hhhp", "11h0p", "11hhp", "1110p", "111hp", "1111p"};
typedef array<int, s> Profile;  // twice the values; 3 in the odd colour for a point type
Profile profile(const string& w) {
  Profile v;
  for (int c = 0; c < s; c++) v[c] = string("0h1p").find(w[c]);
  return v;
}
string text(const Profile& v) {
  string r;
  for (int c = 0; c < s; c++) r += "0h1p"[v[c]];
  return r;
}
int rootnumber(const string& w) { return find(ROOTS.begin(), ROOTS.end(), w) - ROOTS.begin(); }

// the whole tree of a root; the lines go to "file"
void searchroot(int number) {
  Profile root = profile(ROOTS[number]);
  set<Profile> before;  // the classes before the root
  for (int i = 0; i < number; i++) before.insert(profile(ROOTS[i]));
  bool starroot = root[ODD] != 3;
  Node n;
  Type f;
  for (int c = 0; c < s; c++) f[c] = root[c];
  if (!starroot) f[ODD] = POINT;
  n.F = {f};
  n.named = {1, 1, 1, 1, starroot};
  Type none;
  none.fill(NONE);
  n.A.push_back(none), n.alive.push_back(0);
  // All patterns that meet the root and are allowed. The star pattern with zeros only is among them; it is not
  // needed, but does no harm.
  for (int w = 0; w < (starroot ? 7 : 4) * 6 * 6 * 6 * 6; w++) {
    Type t;
    Profile v;
    int z = w, zeros = 0, hubs = 0;
    for (int c = 0; c < ODD; c++, z /= 6) {
      v[c] = z % 3, t[c] = (z % 6 < 3 ? 0 : FREE) * 3 + z % 3;
      hubs += v[c] == 2, zeros += v[c] == 0;
    }
    if (z == 3) {
      v[ODD] = 3, t[ODD] = POINT;
      if (zeros == ODD || (!hubs && zeros >= 2)) continue;  // Lemma 4
    } else {
      v[ODD] = z % 4, t[ODD] = z < 3 ? FREE * 3 + z : z - 4;
    }
    sort(v.begin(), v.begin() + ODD, greater<int>());  // the name of the class
    if (before.count(v) || meet(t, f) < 2) continue;
    n.A.push_back(t), n.alive.push_back(1);
  }
  // The letter after the root is not used by the checking programs.
  out = "H 5 1 1 1 1 1 1 6 root " + ROOTS[number] + (!starroot && !count(root.begin(), root.end(), 2) ? " N" : " H");
  for (auto& v : before) out += " " + text(v);
  out += "\n";
  Exchange ex(n.F, n.named);
  for (size_t j = 1; j < n.A.size(); j++)
    if (n.A[j] != f && ex(n.A[j])) n.alive[j] = 0;
  ex.write();
  baserows(n, {0, 0, 0, 0, 0});
  addrow(n, {'M', 0, 0, 0});
  search(n);
  if (!stopped && !reached) out += "END\n";
}
// Writes the root to PATH, under another name first, or only the pieces of one branch (then PATH is not made).
bool writeroot(int number, const string& path) {
  string temp = path + ".tmp" + to_string(getpid());
  file = fopen(temp.c_str(), "w");
  if (!file) {
    perror(temp.c_str());
    if (inpieces) finish();
    return false;
  }
  searchroot(number);
  fputs(out.c_str(), file);
  bool ok = !ferror(file);
  ok = fclose(file) == 0 && ok && !stopped;
  file = nullptr;
  if (inpieces) ok = finish() == 0 && ok;  // all pieces are there
  if (ok && onlybranch < 0)
    ok = rename(temp.c_str(), path.c_str()) == 0;
  else
    unlink(temp.c_str());
  return ok;
}
int usage() {
  puts("usage: search list | search ROOT FILE | search pieces FOLDER JOBS NAME...   (NAME = ROOT or ROOT.K)");
  return 2;
}
int main(int argc, char** argv) {
  tables();
  string mode = argc > 1 ? argv[1] : "";
  if (mode == "list" && argc == 2) {
    for (auto& r : ROOTS) puts(r.c_str());
    return 0;
  }
  if (mode != "pieces") {
    int r = rootnumber(mode);
    if (argc != 3 || r == (int)ROOTS.size()) return usage();
    if (!writeroot(r, argv[2])) return stopped ? 3 : 4;
    printf("%s finished, nodes %ld, clauses %ld, seconds %.1f\n", argv[1], nodes, clauses, seconds());
    return 0;
  }
  if (argc < 5 || atoi(argv[3]) < 1) return usage();
  vector<pair<int, int>> jobs;  // root, branch
  for (int i = 4; i < argc; i++) {
    string w = argv[i], k = w.size() > 6 && w[5] == '.' ? w.substr(6) : "";
    int r = rootnumber(w.substr(0, 5));
    if (r == (int)ROOTS.size() || (w.size() > 5 && k.empty()) || k.size() > 6 ||
        k.find_first_not_of("0123456789") != string::npos)
      return usage();
    jobs.push_back({r, k.empty() ? -1 : atoi(k.c_str())});
  }
  if (chdir(argv[2])) {
    perror(argv[2]);
    return 4;
  }
  inpieces = true;
  void* m = mmap(nullptr, sizeof(Shared), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) {
    perror("mmap");
    return 4;
  }
  shared = new (m) Shared;
  shared->tokens = atoi(argv[3]);
  shared->failed = false;
  for (auto& job : jobs) {  // one process for each root or branch; it starts others when tokens are free
    string id = ROOTS[job.first] + (job.second < 0 ? "" : "." + to_string(job.second));
    if (job.second < 0 ? access((id + ".top").c_str(), F_OK) == 0 : complete(id)) {
      printf("%s was finished before\n", id.c_str());
      continue;
    }
    while (!taketoken()) {
      collect(false);
      usleep(100000);
    }
    if (shared->failed) break;
    fflush(stdout);
    pid_t child = fork();
    if (child < 0) {
      perror("fork");
      shared->failed = true;
      break;
    }
    if (child > 0) {
      children.push_back(child);
      continue;
    }
    children.clear();
    onlybranch = job.second;
    name = ROOTS[job.first];
    bool ok = writeroot(job.first, name + ".top");
    if (ok && onlybranch >= 0 && !reached)
      printf("%s: the root has fewer branches, nothing to do\n", id.c_str());
    else
      printf("%s %s, seconds %.1f\n", id.c_str(), ok ? "complete" : "NOT COMPLETE", seconds());
    fflush(stdout);
    _exit(ok ? 0 : 4);
  }
  collect(true);
  puts(shared->failed ? "some pieces are NOT finished" : "all pieces finished");
  return shared->failed ? 4 : 0;
}

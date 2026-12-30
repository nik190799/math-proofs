// First checking program for proof-cycles-five-colours-2.md. Integers only.
//
// Build:  g++ -O2 -std=c++17 -o check cycles_five_colours_check.cpp
// Usage:  ./check JOBS FOLDER FOLDER ...
//
// Each FOLDER holds the certificate of one root: root.gz and the pieces NUMBER.gz. JOBS is the number of processes.
// The program rebuilds the lists of patterns and all inequalities from the rules of Section 5 of the page and reads
// only the steps from the files. The last line is "PROVED ..." and the exit code is 0 only if every folder is accepted
// and the folders contain all six roots with the right assumptions. Otherwise the last line is "NOT PROVED".
// The program needs gzip and Linux (fork, shared memory).
#include <cstdio>
#include <memory>
#include <unordered_map>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <semaphore.h>
#include <ext/stdio_filebuf.h>
#include <dirent.h>
#include <ctime>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <set>
#include <iostream>
#include <fstream>
#include <sstream>
#include <algorithm>
using std::set;
using std::string;
using std::vector;
typedef long long i64;
typedef __int128 i128;
[[noreturn]] void bad(const string& m) { throw m; }
const int STAR = -1, MAXC = 5;  // the label "*"; number of colours
// a pattern, or a type
struct Card {
  signed char lab[MAXC] = {0, 0, 0, 0, 0}, v[MAXC] = {0, 0, 0, 0, 0};
  bool operator==(const Card& o) const { return !memcmp(this, &o, sizeof(Card)); }
};  // v = 2*value
struct Ineq {
  char k;
  int a, b, c;
  i64 m;
  i64 r = 0; /*right side of V at this node*/
};
const int s = 5;
const i64 CAP = 100;
i64 claim = 0;  // colours, capacity, claim; loads and claim are written in hundredths
Card root;
char kind;  // the root; its kind N, H, O or A as in Section 6
set<string> excl;
string rootname;
i64 num(const string& t, i64 lo, i64 hi) {
  size_t i = 0;
  bool neg = false;
  if (i < t.size() && t[i] == '-') neg = true, i++;
  if (i == t.size() || t.size() - i > 18) bad("bad number " + t);
  i64 x = 0;
  for (; i < t.size(); i++) {
    if (t[i] < '0' || t[i] > '9') bad("bad number " + t);
    x = 10 * x + (t[i] - '0');
  }
  if (neg) x = -x;
  if (x < lo || x > hi) bad("number out of range " + t);
  return x;
}
bool sure(const Card& x, const Card& y, int skip = -1) {
  for (int c = 0; c < s; c++)
    if (c != skip && x.lab[c] != STAR && x.lab[c] == y.lab[c] && x.v[c] + y.v[c] >= 2) return true;
  return false;
}  // compatible through a named label
bool may(const Card& x, const Card& y) {
  for (int c = 0; c < s; c++)
    if (x.lab[c] == y.lab[c] && x.v[c] + y.v[c] >= 2) return true;
  return false;
}  // possibly compatible
bool above(const Card& x, const Card& y) {
  for (int c = 0; c < s; c++)
    if (y.v[c] && !(x.lab[c] != STAR && x.lab[c] == y.lab[c] && x.v[c] >= y.v[c])) return false;
  return true;
}  // x has at every label at least the values of y; then x and y are not both in P (exchange lemma)
// The pair rule (Lemma 8). If x and y are in P and their labels in c are different, every type of P misses one of these two
// labels and is compatible with x or y in another colour. If x and y have no hub there, the numbers 1 at the labels of
// their zeros and 2 at the labels of their halves are a cover. A sum <= claim is a contradiction. Two labels "*" may be
// equal: then c is not used, and in the other colours the greater sum is taken.
bool paired(const Card& x, const Card& y) {
  for (int c = 0; c < s; c++) {
    if (x.lab[c] == y.lab[c]) continue;
    i64 cost = 0;
    bool ok = true;
    for (int d = 0; d < s && ok; d++)
      if (d != c) {
        if (x.v[d] == 2 || y.v[d] == 2) {
          ok = false;
          break;
        }
        int a = x.v[d] ? 2 : 1, b = y.v[d] ? 2 : 1;
        cost += x.lab[d] == y.lab[d] && x.lab[d] != STAR ? std::max(a, b) : a + b;
      }
    if (ok && cost * CAP <= claim) return true;
  }
  return false;
}
// two different types with these patterns can be in P together
bool both(const Card& x, const Card& y) { return !above(x, y) && !above(y, x) && !paired(x, y); }
int zeros(const Card& x) {
  int z = 0;
  for (int c = 0; c < s; c++)
    if (!x.v[c]) z |= 1 << c;
  return z;
}
bool hub(const Card& x) {
  for (int c = 0; c < s; c++)
    if (x.v[c] == 2) return true;
  return false;
}
bool possible(int mask) {
  return __builtin_popcount(mask) * CAP < 10 * CAP - claim;
}  // number of colours less than 10-claim
string prof(const Card& x) {
  string r;
  for (int c = 0; c < s; c++) r += "0h1"[(int)x.v[c]];
  return r;
}

string canon(string p) {
  std::sort(p.begin(), p.end(), [](char a, char b) {
    string o = "1h0";
    return o.find(a) < o.find(b);
  });
  return p;
}
// Quadratic rows, inequality (V) of the page. D = 1024, QA[n]/D <= sqrt(n), lambda = (q/D)^2, t = tau/D.
// Coefficients are multiplied by 2D^2, right sides by D^2.
const i64 QD = 1024;
const i64 QA[5] = {0, 1024, 1448, 1773, 2048};
struct Quad {
  int u[MAXC];
  i64 tau, q;
  i64 g[MAXC];
  struct Cl {
    i64 U;
    vector<Card> v;
  };
  vector<Cl> K;
  std::unordered_map<i64, int> cls;
  static i64 key(const Card& x) {
    i64 k = 0;
    for (int c = 0; c < s; c++) k = k * 256 + (x.lab[c] + 1) * 3 + x.v[c];
    return k;
  }
  Card red(Card x) const {
    for (int c = 0; c < s; c++)
      if (x.lab[c] >= u[c]) x.lab[c] = STAR;
    return x;
  }
  static int cnt(const Card& x) {
    int n = 0;
    for (int c = 0; c < s; c++) n += x.v[c] > 0;
    return n - 1;
  }
  void valid() const {
    for (int n = 0; n < 5; n++)
      if (QA[n] * QA[n] > n * QD * QD) bad("sqrt table");
    for (auto& k : K)
      for (size_t i = 0; i < k.v.size(); i++) {
        const Card& x = k.v[i];
        if (cnt(x) < 0) bad("class: type with zeros only");
        for (int c = 0; c < s; c++)
          if (x.v[c] && x.lab[c] == STAR) bad("class: value at an unnamed label");
        for (size_t j = 0; j < i; j++) {
          const Card& y = k.v[j];
          if (!may(x, y) || !both(x, y)) continue;
          int m = -1;
          for (int c = 0; c < s; c++)
            if (x.lab[c] != STAR && x.lab[c] == y.lab[c] && x.v[c] + y.v[c] >= 2) m++;
          if (m < 0 || m * m < cnt(x) * cnt(y)) bad("class: pair not allowed");
        }
      }
  }
  i64 right(const vector<Card>& F) const {
    i64 r = tau * tau;
    for (auto& k : K) {
      bool f = false;
      for (auto& y : F) {
        auto it = cls.find(key(red(y)));
        if (it != cls.end() && &K[it->second] == &k) f = true;
      }
      i64 z = k.U * k.U - q * q;
      r += f ? z : std::max<i64>(0, z);
    }
    return r;
  }
  i64 at(const Card& y) const {
    Card x = red(y);
    i64 p = 0, h = 0, D2 = QD * QD;
    for (int c = 0; c < s; c++) p += x.v[c] == 2, h += x.v[c] == 1;
    if (p + h < 1) bad("type with zeros only");
    if (p + h == 1 && !p) bad("type with a single half");
    int n = p + h - 1;
    auto it = cls.find(key(x));
    bool in = it != cls.end();
    i64 z = 4 * tau * QD - 4 * s * D2 + 2 * p * D2 - q * q * (2 * p + h);
    if (n == 0) z += in ? 0 : 2 * q * q;
    else z += 4 * QA[n] * (in ? K[it->second].U : q);
    const i64 KK = 6; /* M(4) */
    for (int c = 0; c < s; c++)
      if (g[c] >> (x.lab[c] == STAR ? 20 : x.lab[c]) & 1) {
        if (x.v[c] == 0) z += 4 * D2;
        if (x.v[c] == 2) z -= 4 * KK * D2;
      }
    return z;
  }
};
std::unordered_map<i64, std::shared_ptr<Quad>> quads;  // definitions of the present file; they do not depend on a node
struct Dual {
  vector<Ineq> I;
  vector<std::shared_ptr<Quad>> Q;
  int u[MAXC];
  i64 need;
};  // clause: some type of P has a coefficient < need
struct Node {
  vector<Card> F, A;
  int u[MAXC];
};
vector<Dual> store;
vector<int> sid; /*ids of the clauses on the path*/
int nextid = 0;

void rowsok(const Node& n, vector<Ineq>& I) {
  for (auto& r : I) {
    if (r.k == 'V') {
      auto it = quads.find(r.a);
      if (it == quads.end()) bad("V not defined");
      r.r = it->second->right(n.F);
    }
    auto lab = [&](int l) {
      if (l < 0 || l >= n.u[r.a]) bad("label not named here");
    };
    if (r.k != 'O' && r.k != 'M' && r.k != 'V' && (r.a < 0 || r.a >= s)) bad("colour");
    switch (r.k) {
      case 'V': break;
      case 'S':
        if (claim < 8 * CAP) bad("S needs a claim >= 8");
        break;
      case 'L':
      case 'Q': lab(r.b); break;
      case 'U': break;
      case 'R':
        lab(r.b);
        lab(r.c);
        if (r.b == r.c) bad("R with equal labels");
        break;
      case 'T': {
        lab(r.b);
        bool h = false;
        for (auto& f : n.F) h |= f.lab[r.a] == r.b && f.v[r.a] == 2;
        if (!h) bad("T without a hub");
        break;
      }
      case 'M':
        if (r.a <= 0 || r.a >= (1 << s) - 1) bad("M mask");
        break;
      case 'O':
        if (kind != 'O') bad("O not allowed in this root");
        break;
      default: bad("row kind");
    }
  }
}
// right side in hundredths (inequality written with <=)
i64 right(const Ineq& r) {
  static const i64 M[5] = {0, 2, 3, 4, 6}; /* M(1), ..., M(4) */
  switch (r.k) {
    case 'V': return CAP * r.r;
    case 'S': return CAP;
    case 'L': return CAP;
    case 'Q':
    case 'U': return 0;
    case 'T': return -2 * CAP;
    case 'R': return -CAP;
    case 'M': return CAP * M[s - __builtin_popcount(r.a)];
    case 'O': {
      i64 z = 0;
      for (int c = 0; c < s; c++) {
        if (root.v[c] == 0) z += 2 * CAP;
        if (root.v[c] == 2) z -= 2 * CAP;
      }
      return z;
    }
  }
  bad("row");
}
struct Table {
  i64 t[MAXC][64][3], z[32];
  vector<std::pair<i64, const Quad*>>
      V;  // twice the coefficient of a type, as a sum over colours plus a term for its zero set
  i64 one[MAXC] = {0, 0, 0, 0, 0};  // the rows S, one number for each colour
  Table(const vector<Ineq>& I, const vector<std::shared_ptr<Quad>>* Q = nullptr) {
    size_t vi = 0;
    memset(t, 0, sizeof t);
    memset(z, 0, sizeof z);
    auto add = [&](i64& x, i64 y) {
      if (__builtin_add_overflow(x, y, &x)) bad("overflow");
    };
    for (auto& r : I) {
      i64 m = r.m;
      switch (r.k) {
        case 'V': V.push_back({m, Q ? (*Q)[vi++].get() : quads.at(r.a).get()}); break;
        case 'S': add(one[r.a], 2 * m); break;
        case 'L':
          add(t[r.a][r.b + 1][1], m);
          add(t[r.a][r.b + 1][2], 2 * m);
          break;
        case 'T':
          for (int v = 0; v < 3; v++) add(t[r.a][r.b + 1][v], -2 * m);
          break;
        case 'Q':
          add(t[r.a][r.b + 1][2], 2 * m);
          add(t[r.a][r.b + 1][0], -2 * m);
          break;
        case 'U':
          add(t[r.a][0][2], 2 * m);
          add(t[r.a][0][0], -2 * m);
          break;
        case 'R':
          for (int l : {r.b, r.c}) {
            add(t[r.a][l + 1][1], -m);
            add(t[r.a][l + 1][2], -2 * m);
          }
          break;
        case 'M':
          for (int y = 0; y < 32; y++)
            if ((y & r.a) == r.a) add(z[y], 2 * m);
          break;
        case 'O':
          for (int c = 0; c < s; c++) {
            if (root.v[c] == 2) {
              add(t[c][1][0], 2 * m);
              add(t[c][1][2], -4 * m);
            }
            if (root.v[c] == 0) add(t[c][1][2], 2 * m);
          }
          break;
      }
    }
    for (auto& a : t)
      for (auto& b : a)
        for (i64 x : b)
          if (x > (1LL << 59) || x < -(1LL << 59)) bad("overflow");
    for (i64 x : z)
      if (x > (1LL << 59) || x < -(1LL << 59)) bad("overflow");
    for (i64 x : one)
      if (x > (1LL << 59)) bad("overflow");
  }
  i64 at(const Card& x, const int* u) const {
    i64 r = z[zeros(x)];
    Card y = x;
    for (int c = 0; c < s; c++) {
      int l = x.lab[c];
      if (l >= u[c]) l = STAR;
      y.lab[c] = l;
      r += t[c][l + 1][(int)x.v[c]];
    }
    int hubs = 0, halves = 0, hc = 0;
    for (int c = 0; c < s; c++) {
      if (x.v[c] == 2) hubs++, hc = c;
      halves += x.v[c] == 1;
    }
    if (hubs == 1 && halves <= 1 && __builtin_add_overflow(r, one[hc], &r)) bad("overflow");
    for (auto& v : V) {
      i64 e;
      if (__builtin_mul_overflow(v.first, v.second->at(y), &e) || __builtin_add_overflow(r, e, &r)) bad("overflow");
    }
    return r;
  }
};
// need = least integer m with 2*right side <= m*claim ; neg = right side < 0
void level(const vector<Ineq>& I, i64& need, bool& neg) {
  i128 t = 0;
  for (auto& r : I) t += (i128)r.m * right(r);
  neg = t < 0;
  t *= 2;
  i128 q = t / claim;
  if (q * claim < t) q++;
  if (q > (1LL << 59) || q < -(1LL << 59)) bad("overflow");
  need = (i64)q;
}
vector<Ineq> parse(std::istringstream& in) {
  vector<Ineq> I;
  string w;
  while (in >> w) {
    Ineq r{w[0], 0, 0, 0, 0};
    size_t p = w.find(':');
    if (p == string::npos) bad("multiplier missing");
    r.m = num(w.substr(p + 1), 1, 1LL << 56);
    string a = w.substr(1, p - 1);
    vector<int> x;
    if (a.size()) {
      size_t i = 0;
      while (true) {
        size_t e = a.find(',', i);
        x.push_back((int)num(a.substr(i, e == string::npos ? e : e - i), 0, r.k == 'V' ? 2000000000 : 60));
        if (e == string::npos) break;
        i = e + 1;
      }
    }
    size_t want = r.k == 'O' ? 0 : strchr("UMVS", r.k) ? 1 : r.k == 'R' ? 3 : 2;
    if (x.size() != want) bad("row " + w);
    if (want > 0) r.a = x[0];
    if (want > 1) r.b = x[1];
    if (want > 2) r.c = x[2];
    I.push_back(r);
    if (I.size() > 400) bad("too many rows");
  }
  return I;
}
Card card(const string& w, const Node& n) {
  Card x;
  if ((int)w.size() != 2 * s) bad("card " + w);
  for (int c = 0; c < s; c++) {
    char l = w[2 * c], v = w[2 * c + 1];
    x.v[c] = v == '0' ? 0 : v == 'h' ? 1 : v == '1' ? 2 : (bad("value"), 0);
    if (l == '*') x.lab[c] = STAR;
    else if (l >= 'a' && l < 'a' + n.u[c]) x.lab[c] = l - 'a';
    else bad("label " + w);
  }
  return x;
}
bool gone(const Node& n) {
  for (auto& f : n.F)
    if (std::find(n.A.begin(), n.A.end(), f) == n.A.end()) return true;
  return false;
}
// witness rule to its fixed point. Buckets by (colour,label,value).
void witness(Node& n) {
  size_t N = n.A.size();
  vector<char> al(N, 1);
  static vector<int> B[MAXC][64][3];
  vector<int> hint(N * s, -1);
  static int hot[MAXC][64][3];
  for (int c = 0; c < s; c++)
    for (int l = 0; l <= n.u[c]; l++)
      for (int v = 0; v < 3; v++) B[c][l][v].clear(), hot[c][l][v] = -1;
  for (size_t i = 0; i < N; i++)
    for (int c = 0; c < s; c++) B[c][n.A[i].lab[c] + 1][(int)n.A[i].v[c]].push_back(i);
  bool ch = true;
  while (ch) {
    ch = false;
    for (size_t i = 0; i < N; i++)
      if (al[i]) {
        const Card& x = n.A[i];
        int pos = 0;
        for (int c = 0; c < s; c++) pos += x.v[c] > 0;
        for (int c = 0; c < s; c++)
          if (x.v[c] && !(x.v[c] == 1 && pos == 1)) {
            int& h = hint[i * s + c];
            if (h >= 0 && al[h]) continue;
            h = -1;
            int L = x.lab[c] + 1, V = 2 - x.v[c];
            int& H = hot[c][L][V];
            auto good = [&](int j) { return al[j] && !sure(x, n.A[j], c) && both(x, n.A[j]); };
            if (H >= 0 && good(H)) {
              h = H;
              continue;
            }
            for (int j : B[c][L][V])
              if (good(j)) {
                h = H = j;
                break;
              }
            if (h < 0) {
              al[i] = 0;
              ch = true;
              break;
            }
          }
      }
  }
  size_t z = 0;
  for (size_t i = 0; i < N; i++)
    if (al[i]) n.A[z++] = n.A[i];
  n.A.resize(z);
}
// uses a clause; true if this closes the node
bool useclause(Node& n, const Dual& D) {
  Table T(D.I, &D.Q);
  vector<Card> C;
  for (auto& f : n.F)
    if (T.at(f, D.u) < D.need) return false;  // a type of F is a member: says nothing
  vector<char> mem(n.A.size(), 0);
  for (size_t i = 0; i < n.A.size(); i++)
    if (T.at(n.A[i], D.u) < D.need) mem[i] = 1, C.push_back(n.A[i]);
  if (C.empty()) return true;
  size_t z = 0, h = 0;
  for (size_t i = 0; i < n.A.size(); i++) {
    const Card& x = n.A[i];
    bool ok = mem[i] || (may(x, C[h]) && both(x, C[h]));
    for (size_t q = 0; q < C.size() && !ok; q++)
      if (may(x, C[q]) && both(x, C[q])) ok = true, h = q;
    if (ok) n.A[z++] = x;
  }
  n.A.resize(z);
  return gone(n);
}
// exchange lemma: numbers mu on F, minus their sum on the tested pattern
void exchangeRule(Node& n, const vector<i64>& mu) {
  if (mu.size() != n.F.size()) bad("E: length");
  i64 S = 0;
  for (i64 x : mu) S += x;
  if (!S) bad("E: the new type has coefficient 0");
  i64 L[MAXC][64] = {};
  for (size_t i = 0; i < mu.size(); i++)
    for (int c = 0; c < s; c++) L[c][n.F[i].lab[c]] += mu[i] * n.F[i].v[c];
  size_t z = 0;
  for (auto& x : n.A) {
    bool kill = std::find(n.F.begin(), n.F.end(), x) == n.F.end();
    for (int c = 0; c < s && kill; c++) {
      i64 d = -S * x.v[c];
      if (x.lab[c] == STAR && d > 0) kill = false;
      for (int l = 0; l < n.u[c] && kill; l++)
        if (L[c][l] + (x.lab[c] == l ? d : 0) > 0) kill = false;
    }
    if (!kill) n.A[z++] = x;
  }
  n.A.resize(z);
}

long nq = 0;
struct Reader {
  std::istream& in;
  string cur;
  bool get() {
    while (true) {
      if (!std::getline(in, cur)) return false;
      if (cur[0] != 'Y') return true;
      std::istringstream f(cur);
      string w;
      f >> w >> w;
      i64 id = num(w, 0, 2000000000);
      auto Q = std::make_shared<Quad>();
      Node n0;
      for (int c = 0; c < s; c++) f >> w, n0.u[c] = Q->u[c] = (int)num(w, 1, 20);
      f >> w;
      Q->tau = num(w, 0, 100 * QD);
      f >> w;
      Q->q = num(w, 0, 4 * QD);
      for (int c = 0; c < s; c++) f >> w, Q->g[c] = num(w, 0, (1 << 21) - 1);
      while (f >> w) {
        if (w == "/") {
          if (!(f >> w)) bad("Y");
          Q->K.push_back({num(w, 0, 100 * QD), {}});
          continue;
        }
        if (Q->K.empty()) bad("Y");
        Card x = card(w, n0);
        if (!Q->cls.emplace(Quad::key(x), (int)Q->K.size() - 1).second) bad("pattern in two classes");
        Q->K.back().v.push_back(x);
      }
      Q->valid();
      if (!quads.emplace(id, Q).second) bad("V defined twice");
      nq++;
    }
  }
};
long nodes = 0, skipped = 0, ncl = 0;
string lastP;
bool haveP = false;
Node child(const Node& n, const Card& y) {
  Node k;
  for (int c = 0; c < s; c++) k.u[c] = n.u[c];
  k.F = n.F;
  Card t = y;
  bool nw[MAXC];
  for (int c = 0; c < s; c++) {
    nw[c] = y.lab[c] == STAR;
    if (nw[c]) {
      if (n.u[c] >= 60) bad("too many labels");
      t.lab[c] = n.u[c];
      k.u[c]++;
    }
  }
  k.F.push_back(t);
  for (auto& x : n.A)
    for (int m = 0; m < 1 << s; m++) {
      bool ok = true;
      Card z = x;
      for (int c = 0; c < s && ok; c++)
        if (m >> c & 1) {
          if (nw[c] && x.lab[c] == STAR) z.lab[c] = n.u[c];
          else ok = false;
        }
      if (ok && sure(z, t) && !paired(z, t)) k.A.push_back(z);
    }
  return k;
}
void skip(Reader& R) {
  int d = 1;
  while (d) {
    if (!R.get()) bad("file ends inside a node");
    char k = R.cur[0];
    if (k == 'B') d++, skipped++;
    else if (k == 'P') {
      lastP = R.cur;
      haveP = true;
      d--;
    } else if (k == 'X' || k == 'G') d--;
    else if (k == 'c' || k == 'C') nextid++;
    else if (!strchr("EWN", k)) bad("line");
  }
}
// images of y under all colour permutations with label maps that fix every type of F
vector<Card> orbit(const Node& n, const Card& y) {
  vector<Card> O{y};
  int P[MAXC];
  for (int c = 0; c < s; c++) P[c] = c;
  do {
    bool ok = true;
    std::map<int, int> mp[MAXC];
    for (int c = 0; c < s && ok; c++) {
      ok = n.u[c] == n.u[P[c]];
      set<int> im;
      for (auto& f : n.F)
        if (ok) {
          if (f.v[c] != f.v[P[c]]) ok = false;
          auto r = mp[c].emplace(f.lab[c], f.lab[P[c]]);
          if (!r.second && r.first->second != f.lab[P[c]]) ok = false;
        }
      for (auto& e : mp[c])
        if (!im.insert(e.second).second) ok = false;
      if ((int)mp[c].size() != n.u[c]) ok = false;
    }
    if (ok) {
      Card z;
      for (int c = 0; c < s; c++) {
        z.v[P[c]] = y.v[c];
        z.lab[P[c]] = y.lab[c] == STAR ? STAR : mp[c].at(y.lab[c]);
      }
      O.push_back(z);
    }
  } while (std::next_permutation(P, P + s));
  return O;
}
long total = 0;
string dir;
struct Shared {
  sem_t sem;
  long nodes, ncl, nq, skipped, files;
  time_t last;
  int fail;  // something was refused, the other processes can stop
};
Shared* SH;
vector<pid_t> kidp;
void node(Reader& R, Node& n);
void waitall() {
  bool ok = true;
  for (pid_t p : kidp) {
    int st;
    if (waitpid(p, &st, 0) != p || !WIFEXITED(st) || WEXITSTATUS(st)) ok = false;
  }
  kidp.clear();
  if (!ok) bad("a piece was refused");
}
void tally() {
  __sync_fetch_and_add(&SH->nodes, nodes);
  __sync_fetch_and_add(&SH->ncl, ncl);
  __sync_fetch_and_add(&SH->nq, nq);
  __sync_fetch_and_add(&SH->skipped, skipped);
  nodes = ncl = nq = skipped = 0;
}
void piecefile(const string& w, Node& m) {
  for (char c : w)
    if (c < '0' || c > '9') bad("piece name");
  auto q0 = std::move(quads);
  quads.clear();
  string lp = lastP;
  int ni = nextid;
  haveP = false;
  string cmd = "gzip -dc '" + dir + "/" + w + ".gz'";
  FILE* f = popen(cmd.c_str(), "r");
  if (!f) bad("no piece " + w);
  {
    __gnu_cxx::stdio_filebuf<char> fb(f, std::ios::in);
    std::istream is(&fb);
    Reader R2{is};
    node(R2, m);
    if (R2.get()) bad("text after the piece " + w);
  }
  if (pclose(f)) bad("gzip " + w);
  quads = std::move(q0);
  lastP = lp;
  haveP = false;
  nextid = ni;
  long k = __sync_add_and_fetch(&SH->files, 1);
  time_t now = time(nullptr);
  if (now >= SH->last + 20) {
    SH->last = now;
    printf("  %s: %ld/%ld files\n", dir.c_str(), k + 1, total);
    fflush(stdout);
  }
}
void piece(const string& w, Node& m) {
  if (!sem_trywait(&SH->sem)) {
    fflush(stdout);
    pid_t p = fork();
    if (p < 0) bad("fork");
    if (!p) {
      int rc = 0;
      kidp.clear();
      nodes = ncl = nq = skipped = 0;
      try {
        piecefile(w, m);
        tally();
        sem_post(&SH->sem);
        waitall();
      } catch (string& e) {
        SH->fail = 1;
        printf("REFUSED piece %s: %s\n", w.c_str(), e.c_str());
        fflush(stdout);
        rc = 1;
      }
      _exit(rc);
    }
    kidp.push_back(p);
    return;
  }
  piecefile(w, m);
}
void node(Reader& R, Node& n) {
  nodes++;
  if (SH->fail) bad("stopped, because another piece was refused");
  bool dead = false;
  size_t base = store.size();
  if (gone(n)) dead = true;
  while (true) {
    if (dead) {
      skip(R);
      break;
    }
    if (!R.get()) bad("file ends inside a node");
    std::istringstream in(R.cur);
    string w;
    in >> w;
    if (w.size() != 1) bad("line: " + R.cur);
    char k = w[0];
    if (k == 'E') {
      vector<i64> mu;
      while (in >> w) mu.push_back(num(w, -1000, 1000));
      exchangeRule(n, mu);
      dead = gone(n);
    } else if (k == 'W') {
      witness(n);
      dead = gone(n);
    } else if (k == 'N') {
      while (in >> w && !dead) {
        int id = (int)num(w, 0, 2000000000);
        auto it = std::lower_bound(sid.begin(), sid.end(), id);
        if (it == sid.end() || *it != id) bad("clause " + w + " is not one of this branch");
        dead = useclause(n, store[it - sid.begin()]);
      }
    } else if (k == 'C' || k == 'c') {
      Dual D;
      if (k == 'c') {
        if (!haveP) bad("c without P");
        std::istringstream p(lastP);
        p >> w;
        D.I = parse(p);
      } else D.I = parse(in);
      rowsok(n, D.I);
      for (auto& r : D.I)
        if (r.k == 'V') D.Q.push_back(quads.at(r.a));
      bool neg;
      level(D.I, D.need, neg);
      if (D.need < 1) D.need = 1;
      for (int c = 0; c < s; c++) D.u[c] = n.u[c];
      store.push_back(D);
      sid.push_back(nextid++);
      ncl++;
    } else if (k == 'B') {
      if (!(in >> w)) bad("B");
      Card y = card(w, n);
      auto it = std::find(n.A.begin(), n.A.end(), y);
      if (it == n.A.end()) {
        skipped++;
        skip(R);
      }  // already impossible: nothing to show
      else {
        if (std::find(n.F.begin(), n.F.end(), y) != n.F.end()) bad("branch on a type of F");
        {
          Node m = child(n, y);
          node(R, m);
        }
      }
      auto O = orbit(n, y);
      size_t z = 0;
      for (auto& x : n.A)
        if (std::find(O.begin(), O.end(), x) == O.end()) n.A[z++] = x;
        else if (std::find(n.F.begin(), n.F.end(), x) != n.F.end()) bad("orbit hits F");
      n.A.resize(z);
    } else if (k == 'P') {
      lastP = R.cur;
      haveP = true;
      vector<Ineq> I = parse(in);
      rowsok(n, I);
      i64 need;
      bool neg;
      level(I, need, neg);
      Table T(I);
      i64 mn = 1LL << 62;
      for (auto& x : n.A) mn = std::min(mn, T.at(x, n.u));
      if (!((mn >= 0 && neg) || (mn > 0 && mn >= need))) bad("certificate does not close the node");
      break;
    } else if (k == 'G') {
      in >> w;
      nodes--;
      piece(w, n);
      haveP = false;
      break;
    } else if (k == 'X') bad("node is not empty");
    else bad("line: " + R.cur);
  }
  store.resize(base);
  sid.resize(base);
}

void header(const string& l) {
  std::istringstream in(l);
  string w;
  in >> w;
  if (w != "H") bad("no H line");
  in >> w;
  if (w != "5") bad("5 colours expected");
  in >> w;
  if (w != "1") bad("header");
  for (int c = 0; c < s; c++) {
    in >> w;
    if (num(w, 1, 1000) != CAP) bad("capacity 100 expected");
  }
  in >> w;
  i64 b = num(w, 8 * CAP, 9 * CAP - 1);
  if (claim && b != claim) bad("other claim");
  claim = b;
  in >> w;
  if (w != "root") bad("header");
  in >> rootname;
  in >> w;
  if (w.size() != 1 || !strchr("NHOA", w[0])) bad("kind");
  kind = w[0];
  if ((int)rootname.size() != s) bad("root");
  root = Card();
  for (int c = 0; c < s; c++) {
    const char* p = strchr("0h1", rootname[c]);
    if (!p) bad("root");
    root.v[c] = p - "0h1";
  }
  excl.clear();
  while (in >> w) {
    if ((int)w.size() != s || w.find_first_not_of("0h1") != string::npos) bad("excluded profile");
    excl.insert(canon(w));
  }
  bool h = hub(root);
  int z = zeros(root);
  if (z == (1 << s) - 1) bad("root is zero");
  if (kind == 'N' ? (h || !z) : kind == 'A' ? (h || z) : (!h || !z)) bad("root kind");
  if (excl.count(canon(rootname))) bad("the root itself is excluded");
}
// the profiles that the lemmas allow: N without a hub, with zeros (Lemma 5), H with hubs and zeros (Lemma 7)
void profiles(vector<string>& N, vector<string>& H) {
  int P = 1;
  for (int i = 0; i < s; i++) P *= 3;
  for (int x = 0; x < P; x++) {
    Card t;
    int y = x;
    for (int c = 0; c < s; c++) t.v[c] = y % 3, y /= 3;
    int z = zeros(t);
    if (!z || z == (1 << s) - 1) continue;
    int h = 0;
    for (int c = 0; c < s; c++)
      if (t.v[c] == 2) h |= 1 << c;
    if (!h && possible(z)) N.push_back(canon(prof(t)));
    if (h && possible(h)) H.push_back(canon(prof(t)));
  }
}
struct Done {
  char kind;
  set<string> ex;
};
std::map<string, Done> done;
void file(std::istream& in) {
  Reader R{in};
  if (!R.get()) bad("empty file");
  header(R.cur);
  // the patterns that the lemmas and the assumptions of the root allow; for A only halves
  Node n;
  for (int c = 0; c < s; c++) n.u[c] = 1;
  n.F = {root};
  int P = 1;
  for (int i = 0; i < s; i++) P *= 6;
  for (int x = 0; x < P; x++) {
    Card t;
    int y = x;
    for (int c = 0; c < s; c++) {
      int e = y % 6;
      y /= 6;
      t.v[c] = e % 3;
      t.lab[c] = e < 3 ? 0 : STAR;
    }
    int z = zeros(t);
    if (z == (1 << s) - 1) continue;
    if (kind == 'A' && (z || hub(t))) continue;
    if (!hub(t) && z && !possible(z)) continue;
    if (excl.count(canon(prof(t)))) continue;
    if (!sure(t, root) || paired(t, root)) continue;
    n.A.push_back(t);
  }
  if (kind == 'O') {
    vector<string> N, H;
    profiles(N, H);
    for (auto& a : N)
      if (!excl.count(a)) bad("O root: " + a + " is not excluded");
    for (auto& a : H)
      if (a != canon(rootname) && !excl.count(a))
        bad("O root: " + a + " is not excluded, Lemma 7 may give another type");
  }
  store.clear();
  sid.clear();
  quads.clear();
  nextid = 0;
  haveP = false;
  node(R, n);
  waitall();
  if (!R.get() || R.cur != "END") bad("END expected");
  if (R.get() && R.cur.size()) bad("text after END");
}
// induction over the order: root r shows "no card of profile r in P" once all its exclusions are shown
void list() {
  vector<string> N, H;
  profiles(N, H);
  set<string> all(N.begin(), N.end());
  all.insert(H.begin(), H.end());
  set<string> shown;
  bool ch = true;
  while (ch) {
    ch = false;
    for (auto& d : done)
      if (d.second.kind != 'A' && !shown.count(d.first)) {
        bool ok = true;
        for (auto& e : d.second.ex)
          if (!shown.count(e) && !([&] {
                int z = 0, h = 0;
                for (int c = 0; c < s; c++) z |= (e[c] == '0') << c, h |= (e[c] == '1') << c;
                return !h && z && !possible(z);
              }()))
            ok = false;
        if (ok) shown.insert(d.first), ch = true;
      }
  }
  string miss;
  for (auto& a : all)
    if (!shown.count(a)) miss += " " + a;
  string A(s, 'h');
  if (!done.count(A) || done[A].kind != 'A') miss += " " + A;
  if (miss.size()) bad("roots missing or excluded without proof:" + miss);
  printf("all %zu roots are there\n", all.size() + 1);
}
int main(int ac, char** av) {
  if (ac < 3 || atoi(av[1]) < 1) {
    puts("usage: check JOBS FOLDER ...\nNOT PROVED");
    return 2;
  }
  SH = (Shared*)mmap(0, sizeof(Shared), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  int W = atoi(av[1]);
  sem_init(&SH->sem, 1, W - 1);
  bool err = false;
  for (int i = 2; i < ac; i++) {
    dir = av[i];
    SH->nodes = SH->ncl = SH->nq = SH->skipped = SH->files = 0;
    nodes = ncl = nq = skipped = 0;
    kidp.clear();
    total = 0;
    if (DIR* D = opendir(dir.c_str())) {
      while (dirent* e = readdir(D)) {
        string f = e->d_name;
        if (f.size() > 3 && f.substr(f.size() - 3) == ".gz") total++;
      }
      closedir(D);
    }
    try {
      for (char c : dir)
        if (c == '\'') bad("folder name");
      {
        std::ifstream f(dir + "/root.gz");
        if (!f) bad("no file root.gz");
      }
      FILE* f = popen(("gzip -dc '" + dir + "/root.gz'").c_str(), "r");
      if (!f) bad("gzip");
      {
        __gnu_cxx::stdio_filebuf<char> fb(f, std::ios::in);
        std::istream is(&fb);
        file(is);
      }
      if (pclose(f)) bad("gzip");
      tally();
      if (done.count(canon(rootname))) bad("root twice");
      done[canon(rootname)] = {kind, excl};
      printf("ACCEPTED root %s kind %c: nodes %ld, clauses %ld, rows V %ld, pieces %ld, skipped nodes %ld\n",
             rootname.c_str(), kind, SH->nodes, SH->ncl, SH->nq, SH->files, SH->skipped);
      fflush(stdout);
    } catch (string& m) {
      printf("REFUSED %s: %s\n", dir.c_str(), m.c_str());
      fflush(stdout);
      SH->fail = 1;
      try {
        waitall();
      } catch (string&) {
      }
      err = true;
      break;
    }
  }
  if (!err) {
    try {
      list();
      printf("PROVED M(5) <= %lld/%lld, given M(1), ..., M(4) and the part by hand\n", claim, CAP);
    } catch (string& m) {
      printf("%s\n", m.c_str());
      err = true;
    }
  }
  if (err) puts("NOT PROVED");
  return err;
}

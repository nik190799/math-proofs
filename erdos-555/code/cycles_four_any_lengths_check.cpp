// Checking program for the certificates of proof-cycles-four-any-lengths.md (Sections 6 and 7).
//
// Build:  g++ -O2 -std=c++17 -o check cycles_four_any_lengths_check.cpp
// Usage:  ./check -c REGION files...     REGION is one of C1, C2, E, M1, M2, T3
//         ./check files...               checks single files only, not the list of roots; this proves no region
//
// Only integers are used. All values 0, 1/2, 1 of a type are doubled. The region is the cone spanned by its
// rays, so an inequality that is linear in the capacities is tested at the rays. The last line is
// "PROVED region ..." and the exit code is 0 if every file is accepted and the list of roots is complete.
#include <cstdio>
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
const int STAR = -1, MAXC = 4;
struct Card {
  signed char lab[MAXC] = {0, 0, 0, 0}, v[MAXC] = {0, 0, 0, 0};
  bool operator==(const Card& o) const { return !memcmp(this, &o, sizeof(Card)); }
};  // v = 2*value
struct Ineq {
  char k;
  int a, b, c;
  i64 m;
};
int s;
vector<vector<i64>> ray;
vector<i64> claim;  // rays of the region; claim at each ray
Card root;
char kind;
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
// a fact about two different types of P
bool sure(const Card& x, const Card& y, int skip = -1) {
  for (int c = 0; c < s; c++)
    if (c != skip && x.lab[c] != STAR && x.lab[c] == y.lab[c] && x.v[c] + y.v[c] >= 2) return true;
  return false;
}  // certainly compatible
bool may(const Card& x, const Card& y) {
  for (int c = 0; c < s; c++)
    if (x.lab[c] == y.lab[c] && x.v[c] + y.v[c] >= 2) return true;
  return false;
}  // possibly compatible
bool above(const Card& x, const Card& y) {
  for (int c = 0; c < s; c++)
    if (y.v[c] && !(x.lab[c] != STAR && x.lab[c] == y.lab[c] && x.v[c] >= y.v[c])) return false;
  return true;
}  // x has at every label at least the values of y (exchange lemma, numbers -1, +1)
bool both(const Card& x, const Card& y) { return !above(x, y) && !above(y, x); }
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
i64 qminus(int mask, int j) {
  i64 S = 0, z = 0;
  for (int c = 0; c < s; c++) {
    S += ray[j][c];
    if (mask >> c & 1) z += ray[j][c];
  }
  return 2 * S - claim[j] - z;
}  // q - k(mask) at ray j
bool possible(int mask) {
  for (size_t j = 0; j < ray.size(); j++)
    if (qminus(mask, j) > 0) return true;
  return false;
}  // k(mask)<q somewhere in the region
string prof(const Card& x) {
  string r;
  for (int c = 0; c < s; c++) r += "0h1"[(int)x.v[c]];
  return r;
}

struct Dual {
  vector<Ineq> I;
  int u[MAXC];
  int nf;
  i64 need;
  bool ok;
};  // clause: some type of P has coefficient < need
struct Node {
  vector<Card> F, A;
  int u[MAXC];
};
vector<Dual> store;
vector<int> sid; /*ids of the clauses on the path*/
int nextid = 0;

void rowsok(const Node& n, const vector<Ineq>& I) {
  for (auto& r : I) {
    auto lab = [&](int l) {
      if (l < 0 || l >= n.u[r.a]) bad("label not named here");
    };
    if (r.k != 'O' && r.k != 'M' && r.k != 'Z' && (r.a < 0 || r.a >= s)) bad("colour");
    switch (r.k) {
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
      case 'Z': {
        bool h = false;
        for (auto& f : n.F) h |= !hub(f) && zeros(f) == r.a && r.a;
        if (kind == 'O') {
          int m = 0;
          for (int c = 0; c < s; c++)
            if (root.v[c] == 2) m |= 1 << c;
          h |= m == r.a;
        }
        if (!h) bad("Z: no type in F with these zeros");
        break;
      }
      case 'O':
        if (kind != 'O') bad("O not allowed in this root");
        break;
      default: bad("row kind");
    }
  }
}
// right side at ray j (inequality written with <=)
i64 right(const Ineq& r, int j) {
  const auto& k = ray[j];
  switch (r.k) {
    case 'L': return k[r.a];
    case 'Q':
    case 'U': return 0;
    case 'T': return -2 * k[r.a];
    case 'R': return -k[r.a];
    case 'Z': return qminus(r.a, j);
    case 'M': {
      i64 z = 0, m = 0;
      for (int c = 0; c < s; c++)
        if (!(r.a >> c & 1)) z += k[c], m = std::max(m, k[c]);
      return z + m;
    }
    case 'O': {
      i64 z = 0;
      for (int c = 0; c < s; c++) {
        if (root.v[c] == 0) z += 2 * k[c];
        if (root.v[c] == 2) z -= 2 * k[c];
      }
      return z;
    }
  }
  bad("row");
}
struct Table {
  i64 t[MAXC][64][3], z[16];
  int nl;  // twice the coefficient of a type, as a sum over colours plus a term for its zero set
  Table(const vector<Ineq>& I) {
    memset(t, 0, sizeof t);
    memset(z, 0, sizeof z);
    auto add = [&](i64& x, i64 y) {
      if (__builtin_add_overflow(x, y, &x)) bad("overflow");
    };
    for (auto& r : I) {
      i64 m = r.m;
      switch (r.k) {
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
          for (int y = 0; y < 16; y++)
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
        case 'Z': break;
      }
    }
    for (auto& a : t)
      for (auto& b : a)
        for (i64 x : b)
          if (x > (1LL << 59) || x < -(1LL << 59)) bad("overflow");
    for (i64 x : z)
      if (x > (1LL << 59) || x < -(1LL << 59)) bad("overflow");
  }
  i64 at(const Card& x, const int* u) const {
    i64 r = z[zeros(x)];
    for (int c = 0; c < s; c++) {
      int l = x.lab[c];
      if (l >= u[c]) l = STAR;
      r += t[c][l + 1][(int)x.v[c]];
    }
    return r;
  }
};
// need = least integer m with 2*right side <= m*claim at all rays ; neg = right side < 0 at every ray
void level(const vector<Ineq>& I, i64& need, bool& neg) {
  need = -(1LL << 60);
  neg = true;
  for (size_t j = 0; j < ray.size(); j++) {
    i128 t = 0;
    for (auto& r : I) t += (i128)r.m * right(r, j);
    if (t >= 0) neg = false;
    t *= 2;
    i128 q = t / claim[j];
    if (q * claim[j] < t) q++;
    if (q > (1LL << 59)) bad("overflow");
    if (q > need) need = (i64)q;
  }
}

vector<Ineq> parse(std::istringstream& in) {
  vector<Ineq> I;
  string w;
  while (in >> w) {
    Ineq r{w[0], 0, 0, 0, 0};
    size_t p = w.find(':');
    if (p == string::npos) bad("multiplier missing");
    r.m = num(w.substr(p + 1), 1, 1LL << 40);
    string a = w.substr(1, p - 1);
    vector<int> x;
    if (a.size()) {
      size_t i = 0;
      while (true) {
        size_t e = a.find(',', i);
        x.push_back((int)num(a.substr(i, e == string::npos ? e : e - i), 0, 60));
        if (e == string::npos) break;
        i = e + 1;
      }
    }
    size_t want = r.k == 'O' ? 0 : strchr("UMZ", r.k) ? 1 : r.k == 'R' ? 3 : 2;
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
  if ((int)w.size() != 2 * s) bad("type " + w);
  for (int c = 0; c < s; c++) {
    char l = w[2 * c], v = w[2 * c + 1];
    x.v[c] = v == '0' ? 0 : v == 'h' ? 1 : v == '1' ? 2 : (bad("value"), 0);
    if (l == '*')
      x.lab[c] = STAR;
    else if (l >= 'a' && l < 'a' + n.u[c])
      x.lab[c] = l - 'a';
    else
      bad("label " + w);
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
// clause: true if it empties the node
bool useclause(Node& n, const Dual& D) {
  if (!D.ok) bad("clause with invalid data");
  Table T(D.I);
  vector<Card> C;
  for (auto& f : n.F)
    if (T.at(f, D.u) < D.need) return false;  // satisfied by a type of F: says nothing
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
// exchange lemma: numbers mu on F, minus their sum on the tested type
void exchange(Node& n, const vector<i64>& mu) {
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

struct Reader {
  std::istream& in;
  long line = 0;
  string cur;
  bool back = false;
  bool get() {
    if (back) {
      back = false;
      return true;
    }
    line++;
    return (bool)std::getline(in, cur);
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
          if (nw[c] && x.lab[c] == STAR)
            z.lab[c] = n.u[c];
          else
            ok = false;
        }
      if (ok && sure(z, t)) k.A.push_back(z);
    }
  return k;
}
void skip(Reader& R) {
  int d = 1;
  while (d) {
    if (!R.get()) bad("file ends inside a node");
    char k = R.cur[0];
    if (k == 'B')
      d++, skipped++;
    else if (k == 'P') {
      lastP = R.cur;
      haveP = true;
      d--;
    } else if (k == 'X')
      d--;
    else if (k == 'c' || k == 'C')
      nextid++;
    else if (!strchr("EWN", k))
      bad("line");
  }
}
void node(Reader& R, Node& n) {
  nodes++;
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
      exchange(n, mu);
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
      } else
        D.I = parse(in);
      rowsok(n, D.I);
      bool neg;
      level(D.I, D.need, neg);
      if (D.need < 1) D.need = 1;
      for (int c = 0; c < s; c++) D.u[c] = n.u[c];
      D.nf = n.F.size();
      D.ok = true;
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
        n.A.erase(std::find(n.A.begin(), n.A.end(), y));
      }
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
    } else if (k == 'X')
      bad("node is not empty");
    else
      bad("line: " + R.cur);
  }
  store.resize(base);
  sid.resize(base);
}

typedef vector<vector<i64>> Rays;
struct Cone {
  int s;
  Rays r;
};
Cone cone(const string& n) {
  if (n == "C1") return {4, {{0, 0, 0, 1}, {0, 0, 1, 1}, {0, 1, 1, 1}, {1, 1, 1, 2}}};
  if (n == "C2") return {4, {{0, 0, 0, 1}, {0, 0, 1, 1}, {0, 1, 1, 1}, {1, 1, 1, 3}, {1, 1, 3, 3}}};
  if (n == "E") return {4, {{0, 1, 1, 1}, {1, 1, 1, 1}, {2, 2, 2, 3}, {2, 2, 3, 3}}};
  if (n == "M1") return {4, {{0, 1, 1, 1}, {1, 1, 1, 2}, {1, 1, 2, 2}, {1, 1, 2, 3}, {2, 2, 2, 3}}};
  if (n == "M2") return {4, {{0, 1, 1, 1}, {1, 1, 2, 2}, {1, 1, 2, 3}, {1, 1, 3, 3}}};
  if (n == "T3") return {3, {{0, 0, 1}, {0, 1, 1}, {1, 1, 1}}};
  bad("name of the region");
}
i64 G(const vector<i64>& k) {
  i64 S = 0;
  for (i64 x : k) S += x;
  if (k.size() == 3) return S + k[2];
  return S + std::max({k[3], k[0] + k[1], std::min({k[0] + k[2], 2 * k[0] + k[1], 2 * k[3] - k[1]})});
}

void header(const string& l) {
  std::istringstream in(l);
  string w;
  in >> w;
  if (w != "H") bad("no H line");
  in >> w;
  s = (int)num(w, 3, 4);
  in >> w;
  int J = (int)num(w, 1, 16);
  ray.assign(J, vector<i64>(s));
  claim.assign(J, 0);
  for (int j = 0; j < J; j++) {
    for (auto& x : ray[j]) in >> w, x = num(w, 0, 1000000);
    for (int c = 1; c < s; c++)
      if (ray[j][c] < ray[j][c - 1]) bad("capacities not sorted");
    in >> w;
    claim[j] = num(w, 1, 10000000);
  }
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
    excl.insert(w);
  }
  bool h = hub(root);
  int z = zeros(root);
  if (z == (1 << s) - 1) bad("root is zero");
  if (kind == 'N' ? (h || !z) : kind == 'A' ? (h || z) : (!h || !z)) bad("root kind");
  if (kind != 'A' && excl.count(rootname)) bad("the root itself is excluded");
}
// a line for each profile that Lemmas 4 and 8 allow somewhere in the region: 'N' hubless with zeros (Lemma 4), 'H' hubs and zeros (Lemma 8)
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
    if (!h && possible(z)) N.push_back(prof(t));
    if (h && possible(h)) H.push_back(prof(t));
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
  // which types may be in P. N: Lemma 4 and the exclusions. H, O: the same. A: only halves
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
    if (excl.count(prof(t))) continue;
    if (!sure(t, root)) continue;
    n.A.push_back(t);
  }
  if (kind == 'O') {
    vector<string> N, H;
    profiles(N, H);
    for (auto& a : N)
      if (!excl.count(a)) bad("O root: hubless " + a + " is not excluded");
    for (auto& a : H)
      if (a != rootname && !excl.count(a)) bad("O root: " + a + " is not excluded, Lemma 8 may give another type");
  }
  store.clear();
  sid.clear();
  nextid = 0;
  haveP = false;
  node(R, n);
  if (!R.get() || R.cur != "END") bad("END expected");
  if (R.get() && R.cur.size()) bad("text after END");
}
// induction over the order: root r shows "no type of profile r in P" once all its exclusions are shown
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
  printf("ROOT LIST COMPLETE: %zu + 1 roots\n", all.size());
}
int main(int ac, char** av) {
  string cn;
  Cone K;
  bool err = false;
  int first = 1;
  Rays R0;
  if (ac > 2 && string(av[1]) == "-c") {
    cn = av[2];
    first = 3;
    try {
      K = cone(cn);
    } catch (string& m) {
      puts(m.c_str());
      return 2;
    }
  }
  if (first >= ac) {
    puts("usage: check [-c region] files");
    return 2;
  }
  for (int i = first; i < ac; i++) {
    nodes = skipped = ncl = 0;
    string f = av[i];
    std::ifstream fi;
    if (f != "-") {
      fi.open(f);
      if (!fi) {
        printf("%s: cannot open\n", f.c_str());
        err = true;
        continue;
      }
    }
    try {
      std::istream& in = f == "-" ? std::cin : fi;
      file(in);
      if (cn.size()) {
        if (ray != K.r || s != K.s) bad("other rays than region " + cn);
        for (size_t j = 0; j < ray.size(); j++)
          if (claim[j] != G(ray[j])) bad("claim is not the formula");
        if (done.count(rootname)) bad("root twice");
        done[rootname] = {kind, excl};
      }
      printf("OK %s root %s kind %c nodes %ld skipped %ld clauses %ld\n", f.c_str(), rootname.c_str(), kind, nodes,
             skipped, ncl);
    } catch (string& m) {
      printf("REFUSED %s: %s\n", f.c_str(), m.c_str());
      err = true;
    }
  }
  if (cn.size() && !err) {
    try {
      list();
    } catch (string& m) {
      printf("REFUSED list: %s\n", m.c_str());
      err = true;
    }
  }
  puts(err ? "NOT PROVED" : cn.size() ? ("PROVED region " + cn).c_str() : "FILES OK (root list not checked)");
  return err;
}

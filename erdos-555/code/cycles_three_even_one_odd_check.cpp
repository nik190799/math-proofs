// Checking program for the certificates of proof-cycles-three-even-one-odd.md (Sections 6 and 7).
//
// Build:  g++ -O2 -std=c++17 -o check cycles_three_even_one_odd_check.cpp
// Usage:  ./check FILE...     one file for each root, in the order of the roots
//
// Only integers are used. All values 0, 1/2, 1 of a type are doubled, and so are all coefficients. The region is
// the cone spanned by its rays, so an inequality that is linear in the capacities is tested at the rays. The last
// line is "PROVED" and the exit code is 0 if every file is accepted and the list of roots is complete.
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdio>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using std::array;
using std::set;
using std::string;
using std::vector;
typedef long long i64;
typedef __int128 i128;

// Colours 0, 1, 2 are even with the capacities k_1, k_2, k_3; colour 3 is the odd one with the capacity theta = k_3.
const int COL = 4, ODD = 3, RAYS = 3, FREE = -1;
const i64 RAY[RAYS][COL] = {{0, 0, 1, 1}, {0, 1, 1, 1}, {1, 1, 1, 1}};
i64 claim(int j) { return RAY[j][0] + RAY[j][1] + 2 * RAY[j][2]; }

[[noreturn]] void bad(const string& m) { throw m; }

struct Type {  // or a pattern; label FREE means "no name yet"
  bool star = false;
  array<int, COL> lab, v;  // v is twice the value
  Type() {
    lab.fill(FREE);
    v.fill(0);
  }
  bool uses(int c) const { return c != ODD || star; }
  int weight() const { return star ? 1 : 2; }  // twice the value of a unit of weight
  bool operator==(const Type& o) const { return star == o.star && lab == o.lab && v == o.v; }
};
struct Row {
  char k;
  vector<int> a;
  i64 m;
};
struct Clause {
  int id;
  vector<Row> rows;
  array<int, COL> named;  // number of names when the clause was made
  i64 need;               // twice the number b
};
struct Node {
  vector<Type> F, A;
  array<int, COL> named;
};

// ---- types ----
bool meet(const Type& x, const Type& y, int c) {
  return x.uses(c) && y.uses(c) && x.lab[c] == y.lab[c] && x.v[c] + y.v[c] >= 2;
}
// compatible through a named label of a colour other than skip
bool sure(const Type& x, const Type& y, int skip = -1) {
  for (int c = 0; c < COL; c++)
    if (c != skip && meet(x, y, c) && x.lab[c] != FREE) return true;
  return false;
}
bool maybe(const Type& x, const Type& y) {
  for (int c = 0; c < COL; c++)
    if (meet(x, y, c)) return true;
  return false;
}
// Moving weight from x to y, with the same total value, lets no load grow. Then x and y are not both in P.
bool movable(const Type& x, const Type& y) {
  for (int c = 0; c < COL; c++)
    if (y.uses(c) && y.v[c]) {
      if (!x.uses(c) || x.lab[c] == FREE || x.lab[c] != y.lab[c]) return false;
      if (x.weight() * y.v[c] > y.weight() * x.v[c]) return false;
    }
  return true;
}
bool together(const Type& x, const Type& y) { return !movable(x, y) && !movable(y, x); }
bool allzero(const Type& x) { return x.v == array<int, COL>{}; }
bool hubless(const Type& x) { return std::count(x.v.begin(), x.v.end(), 2) == 0; }
int zeros(const Type& x) {  // as a set of colours; for a point type the odd colour counts as a zero
  int z = 0;
  for (int c = 0; c < COL; c++) z |= (x.v[c] == 0) << c;
  return z;
}
string profile(const Type& x) {
  string r;
  for (int c = 0; c < COL; c++) r += x.uses(c) ? "0h1"[x.v[c]] : 'p';
  return r;
}
i64 lemma4(int set, int j) {  // 2S - B - k(set) at ray j, for a set of even colours
  i64 q = -claim(j);
  for (int c = 0; c < ODD; c++) q += (set >> c & 1 ? 1 : 2) * RAY[j][c];
  return q;
}
bool allowed(const Type& x) {  // Lemma 4, for point types without a hub
  int z = zeros(x) & 7;
  if (x.star || !hubless(x) || !z) return true;
  for (int j = 0; j < RAYS; j++)
    if (lemma4(z, j) > 0) return true;
  return false;
}
bool has(const vector<Type>& A, const Type& x) { return std::find(A.begin(), A.end(), x) != A.end(); }
bool lost(const Node& n) {
  for (auto& f : n.F)
    if (!has(n.A, f)) return true;
  return false;
}

// ---- inequalities ----
i64 right(const Row& r, int j) {
  const i64* k = RAY[j];
  int c = r.a[0];
  switch (r.k) {
    case 'L': return k[c];
    case 'T': return -2 * k[c];
    case 'Q':
    case 'U': return 0;
    case 'R': return -k[c];
    case 'Z': return lemma4(c, j);
    case 'M': {
      i64 sum = 0, top = 0;
      for (int d = 0; d < COL; d++)
        if (!(c >> d & 1)) sum += k[d], top = std::max(top, k[d]);
      return c ? sum + top : 2 * sum;
    }
  }
  bad("unknown row");
}
void valid(const Node& n, const vector<Row>& R) {
  for (auto& r : R) {
    size_t w = r.k == 'M' || r.k == 'Z' || r.k == 'U' ? 1 : r.k == 'R' ? 3 : r.k == 'L' || r.k == 'T' || r.k == 'Q' ? 2 : 0;
    if (r.a.size() != w) bad("form of a row");
    int c = r.a[0];
    if (r.k == 'M') {
      if (c < 0 || c >= 15) bad("set in row M");
    } else if (r.k == 'Z') {
      bool ok = false;
      for (auto& f : n.F) ok |= !f.star && hubless(f) && c > 0 && (zeros(f) & 7) == c;
      if (!ok) bad("row Z");
    } else {
      if (c < 0 || c >= COL) bad("colour in a row");
      for (size_t i = 1; i < w; i++)
        if (r.a[i] < 0 || r.a[i] >= n.named[c]) bad("label in a row");
      if (r.k == 'R' && r.a[1] == r.a[2]) bad("row R");
      if (r.k == 'T') {
        bool ok = false;
        for (auto& f : n.F) ok |= f.uses(c) && f.lab[c] == r.a[1] && f.v[c] == 2;
        if (!ok) bad("row T without a hub");
      }
    }
  }
}
// Twice the coefficient of the value of the pattern x, that is, for a star type four times that of its weight.
i128 coefficient(const vector<Row>& R, const array<int, COL>& named, const Type& x) {
  i128 t = 0;
  for (auto& r : R) {
    int c = r.a[0], y = 0;
    if (r.k == 'Z') continue;
    if (r.k == 'M')
      y = (zeros(x) & c) == c ? 2 : 0;
    else if (x.uses(c)) {
      int l = x.lab[c] >= named[c] ? FREE : x.lab[c], v = x.v[c];
      switch (r.k) {
        case 'L': y = l == r.a[1] ? v : 0; break;
        case 'T': y = l == r.a[1] ? -2 : 0; break;
        case 'Q': y = l == r.a[1] ? 2 * (v - 1) : 0; break;
        case 'U': y = l == FREE ? 2 * (v - 1) : 0; break;
        case 'R': y = l == r.a[1] || l == r.a[2] ? -v : 0; break;
      }
    }
    t += (i128)y * r.m;
  }
  return x.star ? 2 * t : t;
}
// The least integer 2b with r(k) <= b*B(k) at all rays; negative = (r(k) < 0 at all rays).
i64 level(const vector<Row>& R, bool& negative) {
  i128 most = 0;
  negative = true;
  for (int j = 0; j < RAYS; j++) {
    i128 t = 0;
    for (auto& r : R) t += (i128)r.m * right(r, j);
    if (t >= 0) negative = false;
    i128 q = 2 * t / claim(j);
    if (q * claim(j) < 2 * t) q++;
    if (j == 0 || q > most) most = q;
  }
  if (most > (i128)1 << 62) bad("number too large");
  return most < 1 ? 1 : (i64)most;
}

// ---- reading ----
i64 number(const string& w) {
  size_t i = w.size() && w[0] == '-';
  if (i == w.size() || w.size() > 17) bad("number " + w);
  for (size_t j = i; j < w.size(); j++)
    if (!isdigit((unsigned char)w[j])) bad("number " + w);
  return std::stoll(w);
}
vector<Row> readrows(std::istringstream& in) {
  vector<Row> R;
  string w;
  while (in >> w) {
    size_t p = w.find(':');
    if (p == string::npos || p < 2) bad("row " + w);
    Row r{w[0], {}, number(w.substr(p + 1))};
    if (r.m < 1) bad("multiplier");
    std::istringstream q(w.substr(1, p - 1));
    string a;
    while (std::getline(q, a, ',')) {
      i64 x = number(a);
      if (x < 0 || x > 1000) bad("row " + w);
      r.a.push_back((int)x);
    }
    if (r.a.empty()) bad("row " + w);
    R.push_back(r);
  }
  return R;
}
Type readtype(const string& w, const Node& n) {
  if (w.size() != 2 * COL) bad("pattern " + w);
  Type x;
  x.star = w.substr(2 * ODD) != "t0";
  for (int c = 0; c < COL; c++)
    if (x.uses(c)) {
      char l = w[2 * c];
      size_t v = string("0h1").find(w[2 * c + 1]);
      if (v == string::npos) bad("pattern " + w);
      x.v[c] = (int)v;
      if (l != '*') {
        if (l < 'a' || l >= 'a' + n.named[c]) bad("label in " + w);
        x.lab[c] = l - 'a';
      }
    }
  return x;
}
struct Reader {
  std::ifstream f;
  string line;
  void next() {
    if (!std::getline(f, line) || line.empty()) bad("end of file");
  }
} file;

// ---- the tree ----
vector<Clause> clauses;  // those that are valid at the present node
int nextid;
vector<Row> lastrows;
bool havelast;
long nodes, skipped;

void skip() {  // the rest of this node, with everything below it
  for (int d = 1; d;) {
    file.next();
    char k = file.line[0];
    if (k == 'B') d++, skipped++;
    else if (k == 'P') {
      std::istringstream in(file.line);
      string w;
      in >> w;
      lastrows = readrows(in), havelast = true, d--;
    } else if (k == 'X') d--;
    else if (k == 'c' || k == 'C') nextid++;
    else if (k != 'E' && k != 'W' && k != 'N') bad("line " + file.line);
  }
}
void witnessrule(Node& n) {
  while (true) {
    vector<Type> keep;
    for (auto& x : n.A) {
      int positive = 0;
      for (int c = 0; c < COL; c++) positive += x.v[c] > 0;
      bool ok = true;
      for (int c = 0; c < COL && ok; c++) {
        if (!x.uses(c)) continue;
        bool needed = x.v[c] ? !(x.v[c] == 1 && positive == 1) : c == ODD;
        if (!needed) continue;
        ok = false;
        for (auto& y : n.A)
          if (y.uses(c) && y.lab[c] == x.lab[c] && y.v[c] == 2 - x.v[c] && !sure(x, y, c) && together(x, y)) {
            ok = true;
            break;
          }
      }
      if (ok) keep.push_back(x);
    }
    if (keep.size() == n.A.size()) return;
    n.A = keep;
  }
}
bool useclause(Node& n, const Clause& C) {  // true if the node is closed
  auto member = [&](const Type& x) { return coefficient(C.rows, C.named, x) < C.need; };
  for (auto& f : n.F)
    if (member(f)) return false;
  vector<Type> M, keep;
  for (auto& x : n.A)
    if (member(x)) M.push_back(x);
  if (M.empty()) return true;
  for (auto& x : n.A) {
    bool ok = member(x);
    for (size_t q = 0; q < M.size() && !ok; q++) ok = maybe(x, M[q]) && together(x, M[q]);
    if (ok) keep.push_back(x);
  }
  n.A = keep;
  return lost(n);
}
void exchange(Node& n, const vector<i64>& m) {  // weights m_i on F and a number on t with total value 0
  if (m.size() != n.F.size()) bad("line E");
  i64 sum = 0;
  for (size_t i = 0; i < m.size(); i++) {
    if (m[i] > 1000000 || m[i] < -1000000) bad("line E");
    sum += m[i] * n.F[i].weight();
  }
  if (!sum) bad("line E with sum 0");
  vector<Type> keep;
  for (auto& t : n.A) {
    bool forbidden = !has(n.F, t);
    if (forbidden) {  // weight()*m_i on the types of F, -sum on t
      std::map<std::pair<int, int>, i64> load;
      for (size_t i = 0; i < m.size(); i++)
        for (int c = 0; c < COL; c++)
          if (n.F[i].uses(c)) load[{c, n.F[i].lab[c]}] += t.weight() * m[i] * n.F[i].v[c];
      for (int c = 0; c < COL; c++)
        if (t.uses(c)) load[{c, t.lab[c]}] -= sum * t.v[c];
      for (auto& p : load) forbidden &= p.second <= 0;
    }
    if (!forbidden) keep.push_back(t);
  }
  n.A = keep;
}
Node branch(const Node& n, Type y) {
  Node k;
  k.named = n.named;
  k.F = n.F;
  array<bool, COL> fresh{};
  for (int c = 0; c < COL; c++)
    if (y.uses(c) && y.lab[c] == FREE) fresh[c] = true, y.lab[c] = k.named[c]++;
  for (int c = 0; c < COL; c++)
    if (k.named[c] > 18) bad("too many labels");
  k.F.push_back(y);
  for (auto& x : n.A) {
    vector<Type> L{x};
    for (int c = 0; c < COL; c++)
      if (fresh[c] && x.uses(c) && x.lab[c] == FREE)
        for (size_t i = 0, z = L.size(); i < z; i++) {
          Type t = L[i];
          t.lab[c] = n.named[c];
          L.push_back(t);
        }
    for (auto& t : L)
      if (sure(t, y)) k.A.push_back(t);
  }
  return k;
}
void close(const Node& n, const vector<Row>& R) {
  valid(n, R);
  bool negative;
  i64 need = level(R, negative);
  bool first = true, second = negative;
  for (auto& x : n.A) {
    i128 b = coefficient(R, n.named, x);
    first &= b >= need;
    second &= b >= 0;
  }
  if (!first && !second) bad("does not close: " + file.line);
}
void check(Node& n) {
  nodes++;
  size_t base = clauses.size();
  bool closed = lost(n);
  while (true) {
    if (closed) {
      skip();
      break;
    }
    file.next();
    std::istringstream in(file.line);
    string w;
    in >> w;
    if (w == "E") {
      vector<i64> m;
      while (in >> w) m.push_back(number(w));
      exchange(n, m);
      closed = lost(n);
    } else if (w == "W") {
      witnessrule(n);
      closed = lost(n);
    } else if (w == "N") {
      while (!closed && in >> w) {
        const Clause* c = nullptr;
        for (auto& x : clauses)
          if (x.id == number(w)) c = &x;
        if (!c) bad("clause " + w + " is not valid here");
        closed = useclause(n, *c);
      }
    } else if (w == "C" || w == "c") {
      if (w == "c" && !havelast) bad("line c");
      vector<Row> R = w == "c" ? lastrows : readrows(in);
      valid(n, R);
      bool negative;
      i64 need = level(R, negative);
      clauses.push_back({nextid++, R, n.named, need});
    } else if (w == "B") {
      if (!(in >> w)) bad("line B");
      Type y = readtype(w, n);
      if (!has(n.A, y)) {
        skipped++;
        skip();
      } else {
        if (has(n.F, y)) bad("branch for a type of F");
        Node k = branch(n, y);
        check(k);
        n.A.erase(std::find(n.A.begin(), n.A.end(), y));
      }
    } else if (w == "P") {
      lastrows = readrows(in), havelast = true;
      close(n, lastrows);
      break;
    } else
      bad(w == "X" ? "X at a node that is not closed" : "line " + file.line);
  }
  clauses.resize(base);
}

// ---- roots ----
vector<Type> pointprofiles() {  // all point types, with the names a, that Lemma 4 allows
  vector<Type> L;
  for (int z = 1; z < 27; z++) {
    Type t;
    t.v = {z % 3, z / 3 % 3, z / 9, 0};
    t.lab = {0, 0, 0, FREE};
    if (allowed(t)) L.push_back(t);
  }
  return L;
}
string checkfile(const char* path, const set<string>& done) {
  file.f.close();
  file.f.clear();
  file.f.open(path);
  file.next();
  std::istringstream in(file.line);
  string w, name;
  if (!(in >> w) || w != "H") bad("first line");
  for (int j = 0; j < RAYS; j++) {
    for (int c = 0; c < COL; c++)
      if (!(in >> w) || number(w) != RAY[j][c]) bad("other region");
    if (!(in >> w) || number(w) != claim(j)) bad("other claim");
  }
  if (!(in >> w >> name) || w != "root") bad("first line");
  set<string> before;
  while (in >> w) {
    if (!done.count(w)) bad("uses " + w + ", which was not shown before");
    before.insert(w);
  }
  Node n;
  for (auto& t : pointprofiles())
    if (profile(t) == name) n.F = {t};
  if (n.F.empty()) bad("no such root: " + name);
  n.named = {1, 1, 1, 0};
  for (int x = 0; x < 4 * 6 * 6 * 6; x++) {
    Type t;
    int y = x / 4, o = x % 4;
    t.star = o < 3;
    if (t.star) t.v[ODD] = o;
    for (int c = 0; c < ODD; c++, y /= 6) t.v[c] = y % 3, t.lab[c] = y % 6 < 3 ? 0 : FREE;
    if (!allzero(t) && allowed(t) && !before.count(profile(t)) && sure(t, n.F[0])) n.A.push_back(t);
  }
  nodes = skipped = nextid = 0;
  havelast = false;
  clauses.clear();
  check(n);
  file.next();
  if (file.line != "END") bad("no END");
  if (std::getline(file.f, w)) bad("lines after END");
  return name;
}
int main(int argc, char** argv) {
  bool ok = true;
  set<string> done;
  long total = 0;
  for (int i = 1; i < argc; i++) try {
      string name = checkfile(argv[i], done);
      done.insert(name);
      total += nodes + skipped;
      printf("OK %s nodes %ld\n", name.c_str(), nodes + skipped);
    } catch (const string& m) {
      printf("REFUSED %s: %s\n", argv[i], m.c_str());
      ok = false;
    }
  size_t count = 0;
  for (auto& t : pointprofiles()) {
    count++;
    if (!done.count(profile(t))) printf("no accepted file for the root %s\n", profile(t).c_str()), ok = false;
  }
  // without point types the value is at most k_1+k_2+k_3+theta
  for (int j = 0; j < RAYS; j++)
    if (RAY[j][0] + RAY[j][1] + RAY[j][2] + RAY[j][ODD] > claim(j)) puts("the last step fails"), ok = false;
  if (ok) printf("%zu roots, %ld nodes\nPROVED\n", count, total);
  else puts("NOT PROVED");
  return ok ? 0 : 1;
}

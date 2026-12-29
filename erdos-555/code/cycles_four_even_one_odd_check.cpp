// Checking program for the certificates of proof-cycles-four-even-one-odd.md (Sections 6 and 8).
//
// Build:  g++ -O2 -std=c++17 -o check cycles_four_even_one_odd_check.cpp
// Usage:  ./check FILE [K M D]     checks the certificate of one root; FILE may be - for the standard input
//
// With K M D it follows only those branches opened at a node with D types in the list F (D-1 levels below the root)
// whose running number is K modulo M, and takes the others for granted. So the M calls with K = 0, ..., M-1 and the
// same D check the whole file together. Everything above these branches is checked in every call. Without K M D the
// whole file is checked.
//
// If the file is accepted, the program prints a line "ACCEPTED ROOT part K of M depth D ... uses CLASS..." and the
// exit code is 0. This line is a statement about one root only: no minimal P has a type of the class ROOT and none
// of the classes after "uses". These classes must stand before ROOT in the list of Section 7. That all roots and all
// parts are there, and the end step of Section 6, is the matter of cycles_four_even_one_odd_collect.py.
//
// Only integers are used. All values 0, 1/2, 1 of a type are doubled.
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using std::array;
using std::string;
using std::vector;
typedef long long i64;
typedef __int128 i128;

// Colours 0 to 3 are even, colour 4 is the odd one. All capacities are 1 and the claim is T <= 6.
const int COL = 5, ODD = 4, CLAIM = 6;
const int WITHOUT[5] = {9, 6, 4, 3, 2};  // inequality (4): bound for the types with d given zeros
const int MOSTNAMES = 19;

const vector<string> ROOTS = {"hhh0p", "hhhhp", "1000p", "00001", "0000h", "h0000", "h000h", "hh000", "hhh00",
                              "hhhh0", "hh00h", "1100p", "1h00p", "1hh0p", "10000", "h0001", "hhh0h", "hhhhh",
                              "1hh01", "1h00h", "1hhhp", "11h0p", "11hhp", "1110p", "111hp", "1111p"};

[[noreturn]] void bad(const string& m) { throw m; }

// ---- types ----------------------------------------------------------------------------------------------------
// A type or a pattern. Byte c of "names" is the label in colour c: FREE for a label without a name (the sign *),
// 1, 2, ... for the names a, b, ... Byte c of "values" is twice the value. A point type has the label NOWHERE and the
// value 0 in the odd colour, so it is not compatible with anything there.
const int FREE = 0, NOWHERE = 127;
struct Type {
  uint64_t names = 0, values = 0;
  int name(int c) const { return names >> 8 * c & 255; }
  int v(int c) const { return values >> 8 * c & 255; }
  void setname(int c, int l) { names = (names & ~(uint64_t(255) << 8 * c)) | uint64_t(l) << 8 * c; }
  void setv(int c, int x) { values = (values & ~(uint64_t(255) << 8 * c)) | uint64_t(x) << 8 * c; }
  bool star() const { return name(ODD) != NOWHERE; }
  bool uses(int c) const { return c != ODD || star(); }
  int weight() const { return star() ? 1 : 2; }  // 2g
  bool operator==(const Type& o) const { return names == o.names && values == o.values; }
};
// The top bit of byte c of the result is set if x and y have the same label in colour c and values with a sum of at
// least 1. The other bits have no meaning. All bytes are smaller than 128, so no byte disturbs its neighbour.
const uint64_t ONES = 0x0101010101ULL, TOP = 0x80 * ONES;
inline uint64_t meeting(const Type& x, const Type& y) {
  return (TOP - (x.names ^ y.names)) & (x.values + y.values + 0x7e * ONES) & TOP;
}
inline uint64_t hasname(const Type& x) { return x.names + 0x7f * ONES; }  // top bit: the label has a name
// compatible through a named label
inline bool sure(const Type& x, const Type& y) { return meeting(x, y) & hasname(x); }
inline bool surebeside(const Type& x, const Type& y, int c) {  // through one of a colour other than c
  return meeting(x, y) & hasname(x) & ~(uint64_t(255) << 8 * c);
}
// could be compatible: the label may also be one without a name
inline bool maybe(const Type& x, const Type& y) { return meeting(x, y); }

// Weight can be moved from x to y with the same value T and without making a load larger.
bool movable(const Type& x, const Type& y) {
  for (int c = 0; c < COL; c++)
    if (y.v(c)) {
      if (x.name(c) == FREE || x.name(c) != y.name(c)) return false;
      if (x.weight() * y.v(c) > y.weight() * x.v(c)) return false;
    }
  return true;
}
// not: x and y exclude each other (special case of Lemma 8)
bool together(const Type& x, const Type& y) { return !movable(x, y) && !movable(y, x); }

int zeros(const Type& x) {  // the set of colours with value 0; the odd one counts for a point type
  int z = 0;
  for (int c = 0; c < COL; c++) z |= (x.v(c) == 0) << c;
  return z;
}
bool hub(const Type& x) {
  for (int c = 0; c < COL; c++)
    if (x.v(c) == 2) return true;
  return false;
}
string classof(const Type& x) {  // even values in the order 1, h, 0, then p or the value in o
  int count[3] = {0, 0, 0};
  for (int c = 0; c < ODD; c++) count[x.v(c)]++;
  return string(count[2], '1') + string(count[1], 'h') + string(count[0], '0') + (x.star() ? "0h1"[x.v(ODD)] : 'p');
}
bool allowed(const Type& x) {  // a positive value, and Lemma 4
  if (!x.values) return false;
  int z = __builtin_popcount(zeros(x) & 15);
  return x.star() || hub(x) || z <= 1;
}

struct Node {
  vector<Type> F, A;      // the types that are in P, and the patterns
  array<int, COL> named;  // number of names in each colour
};
bool has(const vector<Type>& A, const Type& x) { return std::find(A.begin(), A.end(), x) != A.end(); }
bool lost(const Node& n) {  // Rule X
  for (auto& f : n.F)
    if (!has(n.A, f)) return true;
  return false;
}

// ---- inequalities ---------------------------------------------------------------------------------------------
struct Row {
  char k;
  vector<int> a;  // as in the file; labels are counted from 0
  i64 m;
};
int right(const Row& r) {
  int set = r.a[0], d = __builtin_popcount(set);
  switch (r.k) {
    case 'L':
      return 1;
    case 'T':
      return -2;
    case 'Q':
    case 'U':
      return 0;
    case 'R':
      return -1;
    case 'M':
      return WITHOUT[d];
    case 'G':
      return ODD + 1 - d;  // (5)
    case 'Z':
      return 2 - d;
  }
  bad("unknown row");
}
void valid(const Node& n, const vector<Row>& R) {
  for (auto& r : R) {
    size_t w = string("MGZU").find(r.k) != string::npos  ? 1
               : string("LTQ").find(r.k) != string::npos ? 2
               : r.k == 'R'                              ? 3
                                                         : 0;
    if (r.a.size() != w) bad("form of a row");
    int c = r.a[0];
    if (r.k == 'M') {
      if (c >= 31) bad("set in row M");
    } else if (r.k == 'G') {
      if (c < 1 || c >= 15) bad("set in row G");
    } else if (r.k == 'Z') {
      bool ok = false;
      for (auto& f : n.F) ok |= !f.star() && !hub(f) && c > 0 && (zeros(f) & 15) == c;
      if (!ok) bad("row Z");
    } else {
      if (c >= COL) bad("colour in a row");
      for (size_t i = 1; i < w; i++)
        if (r.a[i] >= n.named[c]) bad("label in a row");
      if (r.k == 'R' && r.a[1] == r.a[2]) bad("row R");
      if (r.k == 'T') {
        bool ok = false;
        for (auto& f : n.F) ok |= f.name(c) == r.a[1] + 1 && f.v(c) == 2;
        if (!ok) bad("row T without a hub");
      }
    }
  }
}
// The numbers 2 b_j / g_j for the sum of the rows. A label that got its name later counts as one without a name.
struct Sum {
  i128 at[COL][MOSTNAMES + 1][3];  // colour, label, value: from the rows that look at one colour
  i128 m[32], g[32];               // set of zeros: from the rows M and G
  Sum(const vector<Row>& R, const array<int, COL>& named) {
    for (auto& a : at)
      for (auto& b : a)
        for (auto& c : b) c = 0;
    for (int z = 0; z < 32; z++) m[z] = g[z] = 0;
    for (auto& r : R) {
      int c = r.a[0];
      if (r.k == 'Z') continue;
      if (r.k == 'M' || r.k == 'G') {
        for (int z = 0; z < 32; z++)
          if ((z & c) == c) (r.k == 'M' ? m : g)[z] += 2 * (i128)r.m;
        continue;
      }
      for (int l = FREE; l <= MOSTNAMES; l++)
        for (int v = 0; v < 3; v++) {
          int old = l > named[c] ? FREE : l, y = 0;
          bool here = r.k != 'U' && old == r.a[1] + 1;
          switch (r.k) {
            case 'L':
              y = here ? v : 0;
              break;
            case 'T':
              y = here ? -2 : 0;
              break;
            case 'Q':
              y = here ? 2 * (v - 1) : 0;
              break;
            case 'U':
              y = old == FREE ? 2 * (v - 1) : 0;
              break;
            case 'R':
              y = here || old == r.a[2] + 1 ? -v : 0;
              break;
          }
          at[c][l][v] += (i128)y * r.m;
        }
    }
  }
  i128 operator()(const Type& x) const {
    int z = zeros(x);
    i128 t = m[z];
    for (int c = 0; c < ODD; c++) t += at[c][x.name(c)][x.v(c)];
    if (!x.star()) return t + g[z];
    return 2 * (t + at[ODD][x.name(ODD)][x.v(ODD)]) + g[z];  // in (5) the star types have the factor 1/2 already
  }
};
i128 rightsum(const vector<Row>& R) {
  i128 t = 0;
  for (auto& r : R) t += (i128)r.m * right(r);
  return t;
}
// the least integer 2b >= 1 with r <= 6b
i128 level(i128 r) {
  if (r <= 0) return 1;
  return (2 * r + CLAIM - 1) / CLAIM;
}
struct Clause {
  int id;
  Sum sum;
  i128 need;  // the patterns with a sum below this number are the members
};

// ---- reading --------------------------------------------------------------------------------------------------
i64 number(const string& w) {
  size_t i = w.size() && w[0] == '-';
  if (i == w.size() || w.size() > 17) bad("number " + w);
  for (size_t j = i; j < w.size(); j++)
    if (!isdigit((unsigned char)w[j])) bad("number " + w);
  return std::stoll(w);
}
vector<Row> readrows(const string& line) {  // after the first word
  std::istringstream in(line);
  vector<Row> R;
  string w;
  in >> w;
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
  for (int c = 0; c < COL; c++) {
    char l = w[2 * c];
    size_t v = string("0h1").find(w[2 * c + 1]);
    if (v == string::npos) bad("pattern " + w);
    x.setv(c, (int)v);
    if (c == ODD && l == 't' && v == 0)
      x.setname(c, NOWHERE);
    else if (l != '*') {
      if (l < 'a' || l >= 'a' + n.named[c]) bad("label in " + w);
      x.setname(c, l - 'a' + 1);
    }
  }
  return x;
}
std::istream* file;
string line;
void next() {
  if (!std::getline(*file, line) || line.empty()) bad("end of file");
}

// ---- the rules ------------------------------------------------------------------------------------------------
void exchange(Node& n, const vector<i64>& m) {  // Rule E
  if (m.size() != n.F.size()) bad("line E");
  i128 M = 0;  // doubled
  for (size_t i = 0; i < m.size(); i++) M += (i128)m[i] * n.F[i].weight();
  if (!M) bad("line E with sum 0");
  i128 load[COL][MOSTNAMES + 1] = {};
  for (size_t i = 0; i < m.size(); i++)
    for (int c = 0; c < COL; c++)
      if (n.F[i].uses(c)) load[c][n.F[i].name(c)] += (i128)m[i] * n.F[i].v(c);
  // All numbers are multiplied by 2g of the pattern t (2 for a point, 1 for a star), so that t gets -M.
  // fine: with this label and value of t no sum in this colour is positive.
  static bool fine[2][COL][MOSTNAMES + 1][3];
  bool finepoint = true;  // the odd colour, if t is a point type
  for (int l = 1; l <= n.named[ODD]; l++) finepoint &= load[ODD][l] <= 0;
  for (int star = 0; star < 2; star++)
    for (int c = 0; c < COL; c++)
      for (int l = FREE; l <= n.named[c]; l++)
        for (int v = 0; v < 3; v++) {
          bool ok = l != FREE || -M * v <= 0;
          for (int q = 1; q <= n.named[c]; q++) ok &= (star ? 1 : 2) * load[c][q] - (q == l ? M * v : 0) <= 0;
          fine[star][c][l][v] = ok;
        }
  auto forbidden = [&](const Type& t) {
    bool star = t.star();
    for (int c = 0; c < ODD; c++)
      if (!fine[star][c][t.name(c)][t.v(c)]) return false;
    return (star ? fine[star][ODD][t.name(ODD)][t.v(ODD)] : finepoint) && !has(n.F, t);
  };
  n.A.erase(std::remove_if(n.A.begin(), n.A.end(), forbidden), n.A.end());
}
void witnessrule(Node& n) {                        // Rule W
  static vector<int> list[COL][MOSTNAMES + 1][3];  // the patterns with this colour, label and value
  static size_t last[COL][MOSTNAMES + 1][3];       // place of the witness found last; it is tried first
  while (true) {
    for (auto& a : list)
      for (auto& b : a)
        for (auto& c : b) c.clear();
    for (size_t i = 0; i < n.A.size(); i++)
      for (int c = 0; c < COL; c++)
        if (n.A[i].uses(c)) list[c][n.A[i].name(c)][n.A[i].v(c)].push_back(i);
    vector<Type> keep;
    for (auto& y : n.A) {
      int positive = 0;
      for (int c = 0; c < COL; c++) positive += y.v(c) > 0;
      bool ok = true;
      for (int c = 0; c < COL && ok; c++) {
        if (!y.uses(c)) continue;
        bool needed = y.v(c) ? !(y.v(c) == 1 && positive == 1) : c == ODD;
        if (!needed) continue;
        auto& L = list[c][y.name(c)][2 - y.v(c)];
        size_t& hint = last[c][y.name(c)][2 - y.v(c)];
        auto witness = [&](size_t i) {
          const Type& z = n.A[L[i]];
          return !surebeside(y, z, c) && together(y, z);
        };
        ok = hint < L.size() && witness(hint);
        for (size_t i = 0; i < L.size() && !ok; i++)
          if (witness(i)) ok = true, hint = i;
      }
      if (ok) keep.push_back(y);
    }
    if (keep.size() == n.A.size()) return;
    n.A = keep;
  }
}
bool useclause(Node& n, const Clause& C) {  // Rule N; true if the node is closed
  auto member = [&](const Type& x) { return C.sum(x) < C.need; };
  for (auto& f : n.F)
    if (member(f)) return false;
  vector<Type> M, keep;
  vector<char> is;
  for (auto& x : n.A) {
    is.push_back(member(x));
    if (is.back()) M.push_back(x);
  }
  if (M.empty()) return true;
  for (size_t i = 0; i < n.A.size(); i++) {
    const Type& y = n.A[i];
    bool ok = is[i];
    for (size_t q = 0; q < M.size() && !ok; q++) ok = maybe(y, M[q]) && together(y, M[q]);
    if (ok) keep.push_back(y);
  }
  n.A = keep;
  return lost(n);
}
void close(const Node& n, const vector<Row>& R) {  // Rule P
  valid(n, R);
  Sum sum(R, n.named);
  i128 r = rightsum(R), need = level(r);
  bool first = true, second = r < 0;
  for (auto& x : n.A) {
    i128 b = sum(x);
    first &= b >= need;
    second &= b >= 0;
  }
  if (!first && !second) bad("does not close: " + line);
}
Node branch(const Node& n, Type y) {  // Rule B: the node in which P contains a type of the pattern y
  Node k;
  k.named = n.named;
  k.F = n.F;
  array<bool, COL> fresh{};
  for (int c = 0; c < COL; c++)
    if (y.name(c) == FREE) {
      fresh[c] = true;
      if (++k.named[c] > MOSTNAMES) bad("too many names");
      y.setname(c, k.named[c]);
    }
  k.F.push_back(y);
  for (auto& x : n.A) {
    vector<Type> L{x};
    for (int c = 0; c < COL; c++)
      if (fresh[c] && x.name(c) == FREE)
        for (size_t i = 0, z = L.size(); i < z; i++) {
          Type t = L[i];
          t.setname(c, k.named[c]);
          L.push_back(t);
        }
    for (auto& t : L)
      if (sure(t, y)) k.A.push_back(t);
  }
  return k;
}
// The images of y under the permutations of the even colours that take every type of F to itself, with a one-to-one
// renaming of the names.
vector<Type> images(const Node& n, const Type& y) {
  vector<Type> O{y};
  array<int, ODD> p = {0, 1, 2, 3};
  while (std::next_permutation(p.begin(), p.end())) {
    bool ok = true;
    Type z = y;
    for (int c = 0; c < ODD && ok; c++) {
      int d = p[c];  // colour c goes to colour d
      std::map<int, int> to, from;
      if (n.named[c] != n.named[d]) ok = false;
      for (auto& f : n.F) {
        if (f.v(c) != f.v(d)) ok = false;
        if (to.emplace(f.name(c), f.name(d)).first->second != f.name(d)) ok = false;
        if (from.emplace(f.name(d), f.name(c)).first->second != f.name(c)) ok = false;
      }
      if (!ok) break;
      z.setv(d, y.v(c));
      if (y.name(c) != FREE && !to.count(y.name(c))) bad("a name that no type of F has");
      z.setname(d, y.name(c) == FREE ? FREE : to[y.name(c)]);
    }
    if (ok) O.push_back(z);
  }
  return O;
}

// ---- the tree -------------------------------------------------------------------------------------------------
int part = 0, parts = 1, depth = 3;
long branches = 0, others = 0;  // opened at the depth of the parts; left to the other parts
// Nodes in all, and those of them that every part sees; the same for the nodes in skipped branches.
long nodes = 0, nodesabove = 0, skipped = 0, skippedabove = 0;
vector<Clause> clauses;  // those that are valid at the present node
int nextid = 0;
string lastP;  // the last line P in the file

long skip() {  // the rest of this node with everything below it; number of nodes below
  long below = 0;
  for (int d = 1; d;) {
    next();
    char k = line[0];
    if (k == 'B')
      d++, below++;
    else if (k == 'P')
      lastP = line, d--;
    else if (k == 'X')
      d--;
    else if (k == 'c' || k == 'C')
      nextid++;
    else if (k != 'E' && k != 'W' && k != 'N')
      bad("line " + line);
  }
  return below;
}
void check(Node& n) {
  bool above = (int)n.F.size() <= depth;
  nodes++, nodesabove += above;
  auto pass = [&](long k) { skipped += k, skippedabove += above ? k : 0; };
  size_t base = clauses.size();
  bool closed = lost(n);
  while (true) {
    if (closed) {
      pass(skip());
      break;
    }
    next();
    std::istringstream in(line);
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
        i64 id = number(w);
        const Clause* c = nullptr;
        for (auto& x : clauses)
          if (x.id == id) c = &x;
        if (!c) bad("clause " + w + " is not valid here");
        closed = useclause(n, *c);
      }
    } else if (w == "C" || w == "c") {  // Rule C
      if (w == "c" && lastP.empty()) bad("line c without a line P before");
      vector<Row> R = readrows(w == "c" ? lastP : line);
      valid(n, R);
      clauses.push_back({nextid++, Sum(R, n.named), level(rightsum(R))});
    } else if (w == "B") {
      if (!(in >> w)) bad("line B");
      Type y = readtype(w, n);
      if (!has(n.A, y)) {
        pass(1 + skip());
      } else {
        if (has(n.F, y)) bad("branch for a type of F");
        if ((int)n.F.size() == depth && branches++ % parts != part) {
          others++;
          skip();
        } else {
          Node k = branch(n, y);
          check(k);
        }
        vector<Type> O = images(n, y);
        n.A.erase(std::remove_if(n.A.begin(), n.A.end(), [&](const Type& x) { return has(O, x); }), n.A.end());
        closed = lost(n);
      }
    } else if (w == "P") {
      lastP = line;
      close(n, readrows(line));
      break;
    } else
      bad(w == "X" ? "X at a node that is not closed" : "line " + line);
  }
  clauses.erase(clauses.begin() + base, clauses.end());
}

// ---- the first line -------------------------------------------------------------------------------------------
Node rootnode(const string& root, const vector<string>& before) {
  Node n;
  Type r;
  for (int c = 0; c < COL; c++) {
    r.setname(c, root[c] == 'p' ? NOWHERE : 1);
    r.setv(c, root[c] == '1' ? 2 : root[c] == 'h' ? 1 : 0);
  }
  n.F = {r};
  n.named = {1, 1, 1, 1, r.star() ? 1 : 0};
  // all patterns of both kinds, with the labels a and *
  for (int x = 0; x < 7 * 6 * 6 * 6 * 6; x++) {
    Type t;
    int o = x % 7, y = x / 7;
    if (o < 6)
      t.setname(ODD, o < 3 ? FREE : 1), t.setv(ODD, o % 3);
    else
      t.setname(ODD, NOWHERE);
    if (!r.star() && o >= 3 && o < 6) continue;  // no name in the odd colour
    for (int c = 0; c < ODD; c++, y /= 6) t.setname(c, y % 6 < 3 ? 1 : FREE), t.setv(c, y % 3);
    if (!allowed(t) || !sure(t, r)) continue;
    if (std::find(before.begin(), before.end(), classof(t)) != before.end()) continue;
    n.A.push_back(t);
  }
  return n;
}
int main(int argc, char** argv) {
  if (argc != 2 && argc != 5) {
    puts("usage: check FILE [K M D]");
    return 2;
  }
  if (argc == 5) part = atoi(argv[2]), parts = atoi(argv[3]), depth = atoi(argv[4]);
  if (parts < 1 || part < 0 || part >= parts || depth < 1) {
    puts("wrong part");
    return 2;
  }
  std::ios::sync_with_stdio(false);
  std::ifstream f;
  if (string(argv[1]) == "-")
    file = &std::cin;
  else
    f.open(argv[1]), file = &f;
  string root = "?";
  try {
    next();
    std::istringstream in(line);
    const string problem = "H 5 1 1 1 1 1 1 6 root ";
    string w;
    if (line.compare(0, problem.size(), problem) != 0) bad("other problem");
    for (int i = 0; i < 10; i++) in >> w;
    in >> root >> w;  // the letter after the root is not used
    size_t place = std::find(ROOTS.begin(), ROOTS.end(), root) - ROOTS.begin();
    if (!in || place == ROOTS.size()) bad("no such root: " + root);
    vector<string> before;
    while (in >> w) {
      size_t p = std::find(ROOTS.begin(), ROOTS.end(), w) - ROOTS.begin();
      if (p >= place) bad("excludes " + w + ", which is not a root before " + root);
      before.push_back(w);
    }
    Node n = rootnode(root, before);
    check(n);
    next();
    if (line != "END") bad("no END");
    if (std::getline(*file, line)) bad("lines after END");
    printf(
        "ACCEPTED %s part %d of %d depth %d others %ld of %ld branches nodes %ld above %ld skipped %ld above %ld uses",
        root.c_str(), part, parts, depth, others, branches, nodes, nodesabove, skipped, skippedabove);
    for (auto& x : before) printf(" %s", x.c_str());
    puts("");
  } catch (const string& m) {
    printf("REFUSED %s: %s\n", root.c_str(), m.c_str());
    return 1;
  }
  return 0;
}

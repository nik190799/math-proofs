// Second checking program for the certificates of proof-cycles-three-even-one-odd.md. It was written from the text
// of the page and shares no code with the first one. Integers only.
//
// Build:  g++ -O2 -std=c++17 -o check2 cycles_three_even_one_odd_check2.cpp
// Usage:  ./check2 FILE...     one file for each root, in the order of the roots
//
// It works with the patterns as they are written in the files, for example "a0*ha1b0". A point type has "t0" in the
// odd colour: a value 0 at a label of its own, which meets nothing. Every file is first read completely as a tree of
// steps, and then the tree is followed with the lists A. The number b of a clause is kept as an exact fraction.
#include <cstdio>
#include <cstring>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <memory>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef __int128 big;
struct Error { string text; };
void demand(bool ok, const string& text) { if (!ok) throw Error{text}; }

// k_1, k_2, k_3, theta and the claim k_1+k_2+2k_3 at the three rays
const long K[3][4] = {{0, 0, 1, 1}, {0, 1, 1, 1}, {1, 1, 1, 1}}, B[3] = {2, 3, 4};

struct Pattern {
  char t[8];
  char label(int c) const { return t[2 * c]; }
  int value(int c) const { char v = t[2 * c + 1]; return v == '0' ? 0 : v == 'h' ? 1 : 2; }  // twice the value
  bool point() const { return t[6] == 't'; }
  bool operator==(const Pattern& o) const { return memcmp(t, o.t, 8) == 0; }
};
string profile(const Pattern& x) { return {x.t[1], x.t[3], x.t[5], x.point() ? 'p' : x.t[7]}; }
int zeroset(const Pattern& x, int colours) {
  int z = 0;
  for (int c = 0; c < colours; c++) if (x.value(c) == 0) z += 1 << c;
  return z;
}
bool hashub(const Pattern& x) { for (int c = 0; c < 4; c++) if (x.value(c) == 2) return true; return false; }

// bit 1: compatible through a named label; bit 2: through equal labels of any kind. Colour "without" is left out.
int touch(const Pattern& x, const Pattern& y, int without) {
  int r = 0;
  for (int c = 0; c < 4; c++)
    if (c != without && x.label(c) == y.label(c) && x.value(c) + y.value(c) >= 2) r |= x.label(c) == '*' ? 2 : 3;
  return r;
}
// Lemma 9 for two types: give away one unit of value at "from" and take it at "to". The loads change by the values
// of the types divided by 1 (point) or 1/2 (star). Forbidden if every positive entry of "to" is paid by "from".
bool replaceable(const Pattern& from, const Pattern& to) {
  int f = from.point() ? 1 : 2, g = to.point() ? 1 : 2;
  for (int c = 0; c < 4; c++) {
    int gain = g * to.value(c);
    if (!gain) continue;
    if (to.label(c) == '*' || from.label(c) != to.label(c) || f * from.value(c) < gain) return false;
  }
  return true;
}
bool exclude(const Pattern& x, const Pattern& y) { return replaceable(x, y) || replaceable(y, x); }

// Lemma 4: 2S-B-k(Z) at ray j; a hubless point type with the zeros Z needs a positive number at some ray
long slack(int Z, int j) {
  long q = -B[j];
  for (int c = 0; c < 3; c++) q += 2 * K[j][c] - ((Z >> c) & 1) * K[j][c];
  return q;
}
bool excludedbylemma4(const Pattern& x) {
  if (!x.point() || hashub(x)) return false;
  int Z = zeroset(x, 3);
  return Z && slack(Z, 0) <= 0 && slack(Z, 1) <= 0 && slack(Z, 2) <= 0;
}

// ---- the file as a tree ----
struct Row { char kind; int c = 0, l1 = 0, l2 = 0; long mult = 0; };
struct Step;
typedef vector<Step> Body;
struct Step {
  char kind;             // E W N C B P X
  vector<long> numbers;  // E: the numbers; N: the clauses; C: the number of the clause
  vector<Row> rows;      // C, P
  Pattern y;             // B
  unique_ptr<Body> body;
};
struct Text {
  vector<string> line;
  size_t at = 0;
  long nextclause = 0, nodes = 0;
  vector<Row> lastP;
  bool anyP = false;
};
long integer(const string& w) {
  size_t used = 0;
  long x = 0;
  try { x = stol(w, &used); } catch (...) { throw Error{"number " + w}; }
  demand(used == w.size() && x <= 100000000000000000L && x >= -100000000000000000L, "number " + w);
  return x;
}
vector<Row> parserows(istringstream& in) {
  vector<Row> R;
  for (string w; in >> w;) {
    Row r;
    r.kind = w[0];
    size_t colon = w.find(':');
    demand(colon != string::npos && strchr("LTQURMZ", r.kind), "row " + w);
    r.mult = integer(w.substr(colon + 1));
    demand(r.mult > 0, "multiplier in " + w);
    vector<int> a;
    istringstream q(w.substr(1, colon - 1));
    for (string x; getline(q, x, ',');) { long v = integer(x); demand(v >= 0 && v < 100, "row " + w); a.push_back(v); }
    size_t expected = strchr("UMZ", r.kind) ? 1 : r.kind == 'R' ? 3 : 2;
    demand(a.size() == expected, "row " + w);
    r.c = a[0];
    if (expected > 1) r.l1 = a[1];
    if (expected > 2) r.l2 = a[2];
    if (strchr("LTQUR", r.kind)) demand(r.c < 4, "colour in " + w);
    R.push_back(r);
  }
  return R;
}
Body parsebody(Text& T) {  // up to the P or X of this node
  T.nodes++;
  Body b;
  while (true) {
    demand(T.at < T.line.size(), "the file ends too early");
    istringstream in(T.line[T.at++]);
    string w;
    in >> w;
    demand(w.size() == 1 && strchr("EWNCcBPX", w[0]), "line " + w);
    Step s;
    s.kind = w[0];
    if (w == "E" || w == "N") { for (string x; in >> x;) s.numbers.push_back(integer(x)); }
    if (w == "C") s.rows = parserows(in);
    if (w == "c") { demand(T.anyP, "c without P"); s.kind = 'C'; s.rows = T.lastP; }
    if (s.kind == 'C') s.numbers = {T.nextclause++};
    if (w == "P") { s.rows = T.lastP = parserows(in); T.anyP = true; }
    if (w == "B") {
      string p;
      in >> p;
      demand(p.size() == 8, "pattern " + p);
      for (int c = 0; c < 4; c++) demand((p[2 * c] == '*' || (p[2 * c] >= 'a' && p[2 * c] <= 'r') || (c == 3 && p.substr(6) == "t0")) && strchr("0h1", p[2 * c + 1]), "pattern " + p);
      memcpy(s.y.t, p.data(), 8);
    }
    if (w == "B") s.body = make_unique<Body>(parsebody(T));
    bool end = s.kind == 'P' || s.kind == 'X';
    b.push_back(move(s));
    if (end) return b;
  }
}

// ---- combinations of inequalities ----
struct Node { vector<Pattern> A, F; int names[4]; };
struct Combination {  // four times the coefficients of the weights, by colour, label (0 = no name) and value; and by zero set
  big by[4][21][3], zero[16], right[3];
  int names[4];
  int column(const Pattern& x, int c) const {
    char l = x.label(c);
    if (l == '*') return 0;
    int i = l - 'a' + 1;
    return i > names[c] ? 0 : i;
  }
  big operator()(const Pattern& x) const {
    big z = zero[zeroset(x, 4)];
    for (int c = 0; c < 4; c++) if (x.label(c) != 't') z += by[c][column(x, c)][x.value(c)];
    return z;
  }
  int ray() const {  // the ray with the largest r(k)/B(k)
    int m = 0;
    for (int j = 1; j < 3; j++) if (right[j] * B[m] > right[m] * B[j]) m = j;
    return m;
  }
  // Is the coefficient of x at least b times its value per weight, where b = max r(k)/B(k)? If this is not
  // positive, b may be any small positive number, and the coefficient has to be positive.
  bool enough(const Pattern& x, int m) const {
    big a = (*this)(x);
    return right[m] <= 0 ? a > 0 : a * B[m] * (x.point() ? 1 : 2) >= 4 * right[m];
  }
};
Combination combine(const vector<Row>& R, const Node& n) {
  Combination S;
  memset(&S, 0, sizeof S);
  memcpy(S.names, n.names, sizeof S.names);
  for (auto& r : R) {
    big m = r.mult;
    if (strchr("LTQR", r.kind)) demand(r.l1 < n.names[r.c], "label in a row");
    auto col = [&](int l, long v0, long vh, long v1) { S.by[r.c][l][0] += v0 * m, S.by[r.c][l][1] += vh * m, S.by[r.c][l][2] += v1 * m; };
    auto rhs = [&](auto f) { for (int j = 0; j < 3; j++) S.right[j] += m * (big)f(j); };
    switch (r.kind) {
      case 'L': col(r.l1 + 1, 0, 2, 4); rhs([&](int j) { return K[j][r.c]; }); break;
      case 'T': {
        bool hub = false;
        for (auto& f : n.F) hub |= f.label(r.c) == 'a' + r.l1 && f.value(r.c) == 2;
        demand(hub, "T at a label without a hub");
        col(r.l1 + 1, -4, -4, -4);
        rhs([&](int j) { return -2 * K[j][r.c]; });
        break;
      }
      case 'Q': col(r.l1 + 1, -4, 0, 4); break;
      case 'U': col(0, -4, 0, 4); break;
      case 'R':
        demand(r.l2 < n.names[r.c] && r.l2 != r.l1, "labels of R");
        col(r.l1 + 1, 0, -2, -4), col(r.l2 + 1, 0, -2, -4);
        rhs([&](int j) { return -K[j][r.c]; });
        break;
      case 'M':
        demand(r.c < 15, "set of M");
        for (int z = 0; z < 16; z++) if ((r.c & ~z) == 0) S.zero[z] += 4 * m;
        rhs([&](int j) {
          long sum = 0, largest = 0;
          for (int c = 0; c < 4; c++) if (!(r.c >> c & 1)) sum += K[j][c], largest = max(largest, K[j][c]);
          return r.c == 0 ? 2 * sum : sum + largest;
        });
        break;
      case 'Z': {
        bool ok = false;
        for (auto& f : n.F) ok |= f.point() && !hashub(f) && zeroset(f, 3) == r.c;
        demand(ok && r.c, "Z without a type");
        rhs([&](int j) { return slack(r.c, j); });
      }
    }
  }
  return S;
}

// ---- following the tree ----
struct Clause { long id; Combination S; int m; };
vector<Clause> path;
bool contains(const vector<Pattern>& L, const Pattern& x) { return find(L.begin(), L.end(), x) != L.end(); }
bool broken(const Node& n) { for (auto& f : n.F) if (!contains(n.A, f)) return true; return false; }

void witnesses(Node& n) {
  for (bool again = true; again;) {
    vector<Pattern> L;
    for (auto& x : n.A) {
      int positive = 4 - __builtin_popcount(zeroset(x, 4));
      bool good = true;
      for (int c = 0; good && c < 4; c++) {
        char l = x.label(c);
        int v = x.value(c);
        if (v == 1 && positive == 1) continue;                // the only positive entry is a half
        if (v == 0 && (c < 3 || x.point())) continue;         // a zero needs a witness only in the odd colour
        good = any_of(n.A.begin(), n.A.end(), [&](const Pattern& y) {
          return y.label(c) == l && y.value(c) + v == 2 && !(touch(x, y, c) & 1) && !exclude(x, y);
        });
      }
      if (good) L.push_back(x);
    }
    again = L.size() < n.A.size();
    n.A.swap(L);
  }
}
void exchange(Node& n, const vector<long>& m) {
  demand(m.size() == n.F.size(), "E: wrong length");
  // weights 2*m_i on x_i and y on t, where the values add up to 0: sum 2*m_i*g_i + y*g_t = 0
  long value2 = 0;  // sum of 2*m_i*g_i
  for (size_t i = 0; i < m.size(); i++) { demand(labs(m[i]) <= 1000, "E: number too large"); value2 += m[i] * (n.F[i].point() ? 2 : 1); }
  demand(value2 != 0, "E: sum 0");
  auto forbidden = [&](const Pattern& t) {
    long y = t.point() ? -value2 : -2 * value2;
    for (int c = 0; c < 4; c++) {
      if (t.label(c) == '*' && y * t.value(c) > 0) return false;
      for (int l = 0; l < n.names[c]; l++) {
        long load = t.label(c) == 'a' + l ? y * t.value(c) : 0;
        for (size_t i = 0; i < m.size(); i++) if (n.F[i].label(c) == 'a' + l) load += 2 * m[i] * n.F[i].value(c);
        if (load > 0) return false;
      }
    }
    return true;
  };
  vector<Pattern> L;
  for (auto& t : n.A) if (contains(n.F, t) || !forbidden(t)) L.push_back(t);
  n.A.swap(L);
}
bool applyclause(Node& n, const Clause& C) {  // true: no type can satisfy the clause
  for (auto& f : n.F) if (!C.S.enough(f, C.m)) return false;
  vector<Pattern> members, L;
  for (auto& x : n.A) if (!C.S.enough(x, C.m)) members.push_back(x);
  for (auto& x : n.A)
    if (!C.S.enough(x, C.m) || any_of(members.begin(), members.end(), [&](const Pattern& z) { return touch(x, z, -1) && !exclude(x, z); })) L.push_back(x);
  n.A.swap(L);
  return members.empty();
}
Node enter(const Node& n, const Pattern& y) {
  Node k;
  memcpy(k.names, n.names, sizeof k.names);
  Pattern full = y;
  for (int c = 0; c < 4; c++) if (y.label(c) == '*') { demand(k.names[c] < 18, "too many labels"); full.t[2 * c] = 'a' + k.names[c]++; }
  k.F = n.F;
  k.F.push_back(full);
  for (auto& x : n.A)
    for (int choice = 0; choice < 16; choice++) {  // the colours in which x gets the new name
      Pattern z = x;
      bool possible = true;
      for (int c = 0; c < 4; c++) if (choice >> c & 1) {
        if (y.label(c) != '*' || x.label(c) != '*') possible = false;
        else z.t[2 * c] = full.t[2 * c];
      }
      if (possible && (touch(z, full, -1) & 1)) k.A.push_back(z);
    }
  return k;
}
void follow(Node n, const Body& body) {
  size_t before = path.size();
  bool closed = broken(n);
  for (auto& s : body) {
    if (closed) break;
    switch (s.kind) {
      case 'E': exchange(n, s.numbers); closed = broken(n); break;
      case 'W': witnesses(n); closed = broken(n); break;
      case 'N':
        for (long id : s.numbers) {
          auto c = find_if(path.begin(), path.end(), [&](const Clause& q) { return q.id == id; });
          demand(c != path.end(), "clause " + to_string(id) + " is not valid here");
          closed = applyclause(n, *c) || broken(n);
          if (closed) break;
        }
        break;
      case 'C': {
        Combination S = combine(s.rows, n);
        path.push_back({s.numbers[0], S, S.ray()});
        break;
      }
      case 'B': {
        auto it = find(n.A.begin(), n.A.end(), s.y);
        if (it == n.A.end()) break;
        demand(!contains(n.F, s.y), "branch for a type of F");
        n.A.erase(it);
        Node with = n;
        with.A.push_back(s.y);
        follow(enter(with, s.y), *s.body);
        break;
      }
      case 'P': {
        Combination S = combine(s.rows, n);
        int m = S.ray();
        bool one = all_of(n.A.begin(), n.A.end(), [&](const Pattern& x) { return S.enough(x, m); });
        bool two = S.right[m] < 0 && all_of(n.A.begin(), n.A.end(), [&](const Pattern& x) { return S(x) >= 0; });
        demand(one || two, "a certificate does not close its node");
        closed = true;
        break;
      }
      case 'X': demand(false, "X at a node that is not closed");
    }
  }
  demand(closed, "node not closed");
  path.resize(before, path.empty() ? Clause{} : path[0]);
}

vector<Pattern> all() {  // every pattern with the names a only
  vector<Pattern> L;
  const string even[6] = {"a0", "ah", "a1", "*0", "*h", "*1"}, odd[4] = {"*0", "*h", "*1", "t0"};
  for (auto& p : even) for (auto& q : even) for (auto& r : even) for (auto& o : odd) {
    Pattern x;
    memcpy(x.t, (p + q + r + o).data(), 8);
    if (zeroset(x, 4) != 15 && !excludedbylemma4(x)) L.push_back(x);
  }
  return L;
}
int main(int argc, char** argv) {
  bool good = true;
  long total = 0;
  set<string> shown;
  for (int i = 1; i < argc; i++) try {
    Text T;
    ifstream f(argv[i]);
    for (string l; getline(f, l);) T.line.push_back(l);
    demand(T.line.size() > 2 && T.line.back() == "END", "no END");
    T.line.pop_back();
    istringstream h(T.line[T.at++]);
    string expected = "H", w, first, name;
    for (int j = 0; j < 3; j++) { for (int c = 0; c < 4; c++) expected += " " + to_string(K[j][c]); expected += " " + to_string(B[j]); }
    for (int q = 0; q < 16; q++) { h >> w; first += (q ? " " : "") + w; }
    demand(first == expected, "first line");
    h >> w >> name;
    demand(w == "root", "first line");
    set<string> gone;
    while (h >> w) { demand(shown.count(w), "assumes that " + w + " was shown before"); gone.insert(w); }
    Node n{{}, {}, {1, 1, 1, 0}};
    for (auto& x : all()) if (x.point() && profile(x) == name && x.t[0] == 'a' && x.t[2] == 'a' && x.t[4] == 'a') n.F = {x};
    demand(n.F.size() == 1, "root " + name);
    for (auto& x : all()) if (!(x.point() && gone.count(profile(x))) && (touch(x, n.F[0], -1) & 1)) n.A.push_back(x);
    Body b = parsebody(T);
    demand(T.at == T.line.size(), "lines after the tree");
    path.clear();
    follow(n, b);
    shown.insert(name);
    total += T.nodes;
    printf("OK %s nodes %ld\n", name.c_str(), T.nodes);
  } catch (const Error& e) { printf("REFUSED %s: %s\n", argv[i], e.text.c_str()), good = false; }
  set<string> roots;
  for (auto& x : all()) if (x.point()) roots.insert(profile(x));
  for (auto& r : roots) if (!shown.count(r)) printf("missing root: %s\n", r.c_str()), good = false;
  // the last step: without point types the value is at most k_1+k_2+k_3+theta
  for (int j = 0; j < 3; j++) if (K[j][0] + K[j][1] + K[j][2] + K[j][3] > B[j]) good = false;
  if (good) printf("%zu roots, %ld nodes\n", roots.size(), total);
  puts(good ? "PROVED" : "NOT PROVED");
  return good ? 0 : 1;
}

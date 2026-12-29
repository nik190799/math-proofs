// Second checking program for the certificates of proof-cycles-four-even-one-odd.md. It was written from Sections 5, 6
// and 8 of the page and shares no code with the first one. Integers only.
//
// Build:  g++ -O2 -std=c++17 -o check2 cycles_four_even_one_odd_check2.cpp
// Usage:  ./check2 [K M [D]] < FILE
//
// Part K of M (0 <= K < M) follows the branches opened at depth D (1 = the root, default 2) whose running number is
// K modulo M, and takes the others for granted. All M parts together check the whole file.
//
// If the file is accepted, the last line begins with "ACCEPTED ROOT" and the exit code is 0. The classes after "uses"
// are those that the file assumes not to occur. That they stand before the root in the list, that all parts and all
// roots are there, and the end step are checked by cycles_four_even_one_odd_collect.py.
//
// A pattern is one 64-bit number. Byte c is 4*label + twice the value; the label is 0 for *, 1 for a, 2 for b, ...
// Byte 4 is 255 for a point pattern. The rules W and N work with bit sets over the list A.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t P;  // pattern
typedef int64_t I;   // numbers of the file are at most 2^40 and a line has at most 2000 rows: no overflow
static long lineno = 0;
static string line;
[[noreturn]] void bad(const string& s) {
  printf("REFUSED line %ld: %s | %.200s\n", lineno, s.c_str(), line.c_str());
  exit(1);
}
static inline int by(P p, int c) { return (p >> (8 * c)) & 255; }
static inline bool pt(P p) { return by(p, 4) == 255; }
static inline int lab(P p, int c) { return by(p, c) >> 2; }
static inline int val(P p, int c) { return by(p, c) & 3; }
static inline P setb(P p, int c, int b) { return (p & ~((P)255 << (8 * c))) | ((P)b << (8 * c)); }
static inline int G(P p) { return pt(p) ? 2 : 1; }  // 2g
static inline int V(P p, int c) { return c == 4 && pt(p) ? 0 : val(p, c); }
// x can take over the weight of y (special case of Lemma 8): every positive value of y is at a named label that x has
// too, and g_x y_i <= g_y x_i
static bool dom(P x, P y) {
  int gx = G(x), gy = G(y);
  for (int c = 0; c < 5; c++) {
    int v = V(y, c);
    if (!v) continue;
    int l = lab(y, c);
    if (!l) return false;
    if (c == 4 && pt(x)) return false;
    if (lab(x, c) != l) return false;
    if (gx * v > gy * val(x, c)) return false;
  }
  return true;
}
// x and y exclude each other
static bool excl(P x, P y) { return dom(x, y) || dom(y, x); }
// compatible through a named label
static bool compNamed(P x, P y) {
  for (int c = 0; c < 5; c++) {
    if (c == 4 && (pt(x) || pt(y))) break;
    if (lab(x, c) && lab(x, c) == lab(y, c) && val(x, c) + val(y, c) >= 2) return true;
  }
  return false;
}

// ---------- input ----------
static char ibuf[1 << 20];
static size_t ip = 0, il = 0;
static bool rd() {  // the next line
  line.clear();
  for (;;) {
    if (ip == il) {
      il = fread(ibuf, 1, sizeof ibuf, stdin);
      ip = 0;
      if (!il) {
        if (line.empty()) return false;
        lineno++;
        return true;
      }
    }
    char* q = (char*)memchr(ibuf + ip, '\n', il - ip);
    if (q) {
      line.append(ibuf + ip, q - (ibuf + ip));
      ip = q - ibuf + 1;
      lineno++;
      return true;
    }
    line.append(ibuf + ip, il - ip);
    ip = il;
  }
}
static vector<string> toks(const string& s) {  // the words of a line
  vector<string> r;
  size_t i = 0;
  while (i < s.size()) {
    while (i < s.size() && s[i] == ' ') i++;
    size_t j = i;
    while (j < s.size() && s[j] != ' ') j++;
    if (j > i) r.push_back(s.substr(i, j - i));
    i = j;
  }
  return r;
}
static bool pint(const char*& s, I& v) {  // reads a number
  bool n = false;
  if (*s == '-') {
    n = true;
    s++;
  }
  if (*s < '0' || *s > '9') return false;
  v = 0;
  while (*s >= '0' && *s <= '9') {
    v = v * 10 + (*s - '0');
    if (v > ((I)1 << 40)) bad("number too large");
    s++;
  }
  if (n) v = -v;
  return true;
}
// ---------- nodes and inequalities ----------
struct Node {
  vector<P> phi;      // the types that are in P
  int nn[5];          // number of names in each colour
  vector<P> A;        // the patterns that are left
  bool dead = false;  // closed by a clause without a member
};
struct Lin {       // sum of inequalities; coefficients doubled
  vector<I> t[5];  // for each colour, by the byte of the pattern
  I z[32][2];      // by the set of zeros; star, point
  I r;             // right side
  int nn[5];       // number of names when the sum was made
  I twob;          // for a clause: 2b
};
// adds the rows in the line s, from the character pos on, and checks that they are valid at the node N
static void addrows(Lin& L, const Node& N, const string& s, size_t pos) {
  for (int c = 0; c < 5; c++) {
    L.nn[c] = N.nn[c];
    L.t[c].assign(4 * (N.nn[c] + 1), 0);
  }
  memset(L.z, 0, sizeof L.z);
  L.r = 0;
  int rows = 0;
  const char* p = s.c_str() + pos;
  auto num = [&](I& v) {
    if (!pint(p, v) || v < 0) bad("row syntax");
  };
  for (;;) {
    while (*p == ' ') p++;
    if (!*p) break;
    char k = *p++;
    I a[3] = {0, 0, 0};
    int na = 0;
    num(a[na++]);
    while (*p == ',') {
      p++;
      if (na == 3) bad("row syntax");
      num(a[na++]);
    }
    if (*p != ':') bad("row syntax");
    p++;
    I m;
    num(m);
    if (m <= 0) bad("multiplier not positive");
    if (*p && *p != ' ') bad("row syntax");
    if (++rows > 2000) bad("too many rows");
    auto lbl = [&](int idx, int need) {
      if (na != need) bad("row args");
      if (a[0] > 4) bad("colour");
      if (a[idx] >= N.nn[a[0]]) bad("label not named here");
      return (int)a[idx] + 1;
    };
    int c = a[0];
    if (k == 'L') {
      int l = lbl(1, 2);
      L.t[c][4 * l + 1] += m;
      L.t[c][4 * l + 2] += 2 * m;
      L.r += m;
    } else if (k == 'T') {
      int l = lbl(1, 2);
      bool h = false;
      for (P x : N.phi)
        if (!(c == 4 && pt(x)) && lab(x, c) == l && val(x, c) == 2) h = true;
      if (!h) bad("T row without hub");
      for (int v = 0; v < 3; v++) L.t[c][4 * l + v] -= 2 * m;
      L.r -= 2 * m;
    } else if (k == 'Q') {
      int l = lbl(1, 2);
      L.t[c][4 * l + 2] += 2 * m;
      L.t[c][4 * l] -= 2 * m;
    } else if (k == 'U') {
      if (na != 1 || a[0] > 4) bad("U row");
      L.t[c][2] += 2 * m;
      L.t[c][0] -= 2 * m;
    } else if (k == 'R') {
      int l = lbl(1, 3), l2 = lbl(2, 3);
      if (l == l2) bad("R row same label");
      for (int q : {l, l2}) {
        L.t[c][4 * q + 1] -= m;
        L.t[c][4 * q + 2] -= 2 * m;
      }
      L.r -= m;
    } else if (k == 'M') {
      if (na != 1 || a[0] > 31 || a[0] == 31) bad("M set");
      int d = __builtin_popcount(a[0]);
      static const int F[5] = {9, 6, 4, 3, 2};  // (4)
      for (int z = 0; z < 32; z++)
        if ((z & a[0]) == a[0]) {
          L.z[z][0] += 2 * m;
          L.z[z][1] += 2 * m;
        }
      L.r += F[d] * m;
    } else if (k == 'G') {
      if (na != 1 || a[0] > 14 || a[0] < 1) bad("G set");
      int d = __builtin_popcount(a[0]);
      for (int z = 0; z < 32; z++)
        if ((z & a[0]) == a[0]) {
          L.z[z][0] += m;
          L.z[z][1] += 2 * m;
        }
      L.r += (5 - d) * m;  // (5)
    } else if (k == 'Z') {
      if (na != 1 || a[0] > 15 || a[0] < 1) bad("Z set");
      bool ok = false;
      for (P x : N.phi)
        if (pt(x)) {
          bool hub = false, sup = true;
          for (int e = 0; e < 4; e++) {
            if (val(x, e) == 2) hub = true;
            if ((a[0] >> e & 1) && val(x, e)) sup = false;
          }
          if (!hub && sup) ok = true;
        }
      if (!ok) bad("Z row not valid");
      L.r += (2 - __builtin_popcount(a[0])) * m;
    } else
      bad("unknown row");
  }
}
struct Ev {
  I t[4][256];
  I o[256];
  I z[32][2];
};  // tables for a sum with the present names; a label named after the sum was made counts as *
static Ev ev;
static void mkev(const Lin& L, const int* nn) {
  for (int c = 0; c < 5; c++) {
    I* d = c < 4 ? ev.t[c] : ev.o;
    for (int l = 0; l <= nn[c]; l++) {
      int s = l > L.nn[c] ? 0 : l;
      for (int v = 0; v < 3; v++) d[4 * l + v] = L.t[c][4 * s + v];
    }
  }
  ev.o[255] = 0;
  memcpy(ev.z, L.z, sizeof L.z);
}
static inline int zm(P p) {  // the set of zeros; o counts for a point pattern
  int m = 0;
  for (int c = 0; c < 4; c++) m |= ((by(p, c) & 3) == 0) << c;
  int o = by(p, 4);
  m |= (o == 255 || (o & 3) == 0) << 4;
  return m;
}
static inline I evalp(P p) {  // twice the coefficient of the pattern
  return ev.t[0][by(p, 0)] + ev.t[1][by(p, 1)] + ev.t[2][by(p, 2)] + ev.t[3][by(p, 3)] + ev.o[by(p, 4)] +
         ev.z[zm(p)][by(p, 4) == 255];
}
// ---------- bit sets over A ----------
typedef uint64_t W;
static vector<W> bs,
    cu;         // for each colour and byte: the patterns with this byte; those with this label and at least this value
static int nw;  // number of words of a set
static int base[5];
static void mkbits(const Node& N) {
  int n = N.A.size();
  nw = (n + 63) / 64;
  int tot = 0;
  for (int c = 0; c < 5; c++) {
    base[c] = tot;
    tot += 4 * (N.nn[c] + 1);
  }
  bs.assign((size_t)tot * nw, 0);
  for (int i = 0; i < n; i++) {
    P p = N.A[i];
    W b = (W)1 << (i & 63);
    for (int c = 0; c < 5; c++) {
      if (c == 4 && pt(p)) break;
      bs[(size_t)(base[c] + by(p, c)) * nw + (i >> 6)] |= b;
    }
  }
  cu = bs;
  for (int l = 0; l < tot; l += 4)
    for (int u = 1; u >= 0; u--) {
      W *a = &cu[(size_t)(l + u) * nw], *b = a + nw;
      for (int q = 0; q < nw; q++) a[q] |= b[q];
    }
}
static inline W* cum(int c, int code) { return &cu[(size_t)(base[c] + code) * nw]; }
static inline W* row(int c, int code) { return &bs[(size_t)(base[c] + code) * nw]; }
// keeps the patterns in the set al
static void compact(vector<P>& A, const vector<W>& al) {
  size_t k = 0;
  for (size_t i = 0; i < A.size(); i++)
    if (al[i >> 6] >> (i & 63) & 1) A[k++] = A[i];
  A.resize(k);
}
static void ruleW(Node& N) {
  int n = N.A.size();
  if (!n) return;
  mkbits(N);
  vector<W> al(nw, 0);
  for (int i = 0; i < n; i++) al[i >> 6] |= (W)1 << (i & 63);
  static vector<int> wit;
  wit.assign((size_t)n * 5, -1);  // the witness of each entry, -1 if none is known
  bool ch = true;
  while (ch) {
    ch = false;
    for (int i = 0; i < n; i++) {
      if (!(al[i >> 6] >> (i & 63) & 1)) continue;
      P y = N.A[i];
      int pos = 0;
      for (int c = 0; c < 5; c++) pos += V(y, c) > 0;
      bool star = !pt(y);
      for (int c = 0; c < 5; c++) {
        if (c == 4 && !star) break;
        int v = val(y, c);
        if (v == 0 && c != 4) continue;
        if (v == 1 && pos == 1) continue;
        int& w = wit[i * 5 + c];
        if (w >= 0 && (al[w >> 6] >> (w & 63) & 1)) continue;
        w = -1;
        W* b = row(c, 4 * lab(y, c) + 2 - v);
        W* r[5];
        int nr = 0;
        for (int e = 0; e < 5; e++) {
          if (e == c) continue;
          if (e == 4 && !star) break;
          int l = lab(y, e);
          if (l) r[nr++] = cum(e, 4 * l + 2 - val(y, e));
        }
        for (int q = 0; q < nw && w < 0; q++) {
          W x = b[q] & al[q];
          if (!x) continue;
          for (int e = 0; e < nr; e++) x &= ~r[e][q];
          while (x) {
            int j = q * 64 + __builtin_ctzll(x);
            x &= x - 1;
            if (!excl(y, N.A[j])) {
              w = j;
              break;
            }
          }
        }
        if (w < 0) {
          al[i >> 6] &= ~((W)1 << (i & 63));
          ch = true;
          break;
        }
      }
    }
  }
  compact(N.A, al);
}
static bool inphi(const Node& N, P p) {
  for (P x : N.phi)
    if (x == p) return true;
  return false;
}
static void ruleN(Node& N, const Lin& L) {
  mkev(L, N.nn);
  for (P x : N.phi)
    if (2 * evalp(x) < L.twob * G(x)) return;
  int n = N.A.size();
  if (!n) return;
  static vector<W> mb;
  static vector<char> ism;
  ism.assign(n, 0);
  bool any = false;
  for (int i = 0; i < n; i++)
    if (2 * evalp(N.A[i]) < L.twob * G(N.A[i])) {
      ism[i] = 1;
      any = true;
    }
  if (!any) {
    N.dead = true;
    return;
  }
  mkbits(N);
  mb.assign(nw, 0);
  for (int i = 0; i < n; i++)
    if (ism[i]) mb[i >> 6] |= (W)1 << (i & 63);
  static vector<int> nz;
  nz.clear();
  for (int q = 0; q < nw; q++)
    if (mb[q]) nz.push_back(q);
  vector<W> al(nw, 0);
  for (int i = 0; i < n; i++) {
    bool keep = ism[i];
    if (!keep) {
      P y = N.A[i];
      W* r[5];
      int nr = 0;
      for (int c = 0; c < 5; c++) {
        if (c == 4 && pt(y)) break;
        r[nr++] = cum(c, 4 * lab(y, c) + 2 - val(y, c));
      }
      for (int q : nz) {
        if (keep) break;
        W x = 0;
        for (int c = 0; c < nr; c++) x |= r[c][q];
        x &= mb[q];
        while (x) {
          int j = q * 64 + __builtin_ctzll(x);
          x &= x - 1;
          if (!excl(y, N.A[j])) {
            keep = true;
            break;
          }
        }
      }
    }
    if (keep) al[i >> 6] |= (W)1 << (i & 63);
  }
  compact(N.A, al);
}
static void ruleE(Node& N, const string& s) {
  const char* p = s.c_str() + 1;
  vector<I> m;
  for (;;) {
    while (*p == ' ') p++;
    if (!*p) break;
    I v;
    if (!pint(p, v) || (*p && *p != ' ')) bad("E syntax");
    m.push_back(v);
  }
  if (m.size() != N.phi.size()) bad("E: wrong number of multipliers");
  I S = 0;
  vector<I> ld[5];
  for (int c = 0; c < 5; c++) ld[c].assign(N.nn[c] + 1, 0);
  for (size_t j = 0; j < m.size(); j++) {
    P x = N.phi[j];
    S += m[j] * G(x);
    for (int c = 0; c < 5; c++) {
      if (c == 4 && pt(x)) break;
      ld[c][lab(x, c)] += 2 * m[j] * val(x, c);
    }
  }
  if (S == 0) bad("E: M=0");
  int pos = 0;
  for (int c = 0; c < 5; c++)
    for (int l = 1; l <= N.nn[c]; l++)
      if (ld[c][l] > 0) pos++;
  // The pattern t gets the number that makes the sum 0. For its kind, each colour and each byte: 1000 if the sum at
  // this label is positive, else 1 if t makes a positive sum of Phi at this label at most 0, else 0. The pattern can
  // go if these numbers add up to the number of labels where Phi has a positive sum.
  static int tb[2][5][256];
  for (int g = 0; g < 2; g++) {
    I mt = g ? -S : -2 * S;
    for (int c = 0; c < 5; c++)
      for (int l = 0; l <= N.nn[c]; l++)
        for (int v = 0; v < 3; v++) {
          I z = (l ? ld[c][l] : 0) + mt * v;
          tb[g][c][4 * l + v] = z > 0 ? 1000 : (l && ld[c][l] > 0);
        }
    tb[g][4][255] = 0;
  }
  size_t k = 0;
  for (P t : N.A) {
    int g = by(t, 4) == 255;
    int f = tb[g][0][by(t, 0)] + tb[g][1][by(t, 1)] + tb[g][2][by(t, 2)] + tb[g][3][by(t, 3)] + tb[g][4][by(t, 4)];
    N.A[k] = t;
    k += !(f == pos && !inphi(N, t));
  }
  N.A.resize(k);
}
// the pattern in a line B
static P parsey(const Node& N, const string& s) {
  if (s.size() != 12 || s[0] != 'B' || s[1] != ' ') bad("B syntax");
  P p = 0;
  for (int c = 0; c < 5; c++) {
    char a = s[2 + 2 * c], b = s[3 + 2 * c];
    if (a == 't') {
      if (c != 4 || b != '0') bad("pattern");
      p = setb(p, 4, 255);
      continue;
    }
    int l;
    if (a == '*')
      l = 0;
    else if (a >= 'a' && a <= 's') {
      l = a - 'a' + 1;
      if (l > N.nn[c]) bad("pattern: label has no name yet");
    } else
      bad("pattern");
    int v = b == '0' ? 0 : b == 'h' ? 1 : b == '1' ? 2 : -1;
    if (v < 0) bad("pattern");
    p = setb(p, c, 4 * l + v);
  }
  return p;
}
// the branch in which P contains a type of the pattern y
static void child(const Node& N, P y, Node& C) {
  C.phi = N.phi;
  memcpy(C.nn, N.nn, sizeof C.nn);
  int nc[5], k = 0;
  P t = y;
  for (int c = 0; c < 5; c++) {
    if (c == 4 && pt(y)) break;
    if (!lab(y, c)) {
      C.nn[c]++;
      if (C.nn[c] > 60) bad("too many names");
      t = setb(t, c, 4 * C.nn[c] + val(y, c));
      nc[k++] = c;
    }
  }
  C.phi.push_back(t);
  C.A.clear();
  C.A.reserve(N.A.size() * 2);
  for (P p : N.A) {
    int st[5], q = 0;
    bool old = compNamed(p, t);  // labels of p are old names or *, so this sees only old names
    for (int i = 0; i < k; i++) {
      int c = nc[i];
      if (c == 4 && pt(p)) continue;
      if (!lab(p, c)) st[q++] = c;
    }
    for (int m = 0; m < (1 << q); m++) {
      P r = p;
      bool ok = old;
      for (int i = 0; i < q; i++)
        if (m >> i & 1) {
          int c = st[i];
          r = setb(r, c, 4 * C.nn[c] + val(p, c));
          if (val(p, c) + val(t, c) >= 2) ok = true;
        }
      if (ok) C.A.push_back(r);
    }
  }
}
// the permutations of the even colours that take every type of Phi to itself
static vector<array<int, 4>> stab(const Node& N) {
  vector<array<int, 4>> r;
  array<int, 4> s = {0, 1, 2, 3};
  do {
    bool ok = true;  // names are given in the order of the types, so a renaming exists iff the indices agree
    for (P x : N.phi)
      for (int c = 0; c < 4 && ok; c++)
        if (by(x, c) != by(x, s[c])) ok = false;
    if (ok) r.push_back(s);
  } while (next_permutation(s.begin(), s.end()));
  return r;
}
// ---------- the tree ----------
struct Cl {
  long id;
  Lin L;
};
static deque<Cl> cls;
static long ncl = 0;
static string lastP;
static long nodes = 0, skipped = 0;
static int KK = 0, MM = 1, DD = 2;    // the part
static long bcount = 0, assumed = 0;  // branches opened at this depth; those left to the other parts
static void skipbranch() {            // lines P and clauses inside are still counted
  int d = 1;
  while (d) {
    if (!rd()) bad("end of file inside a branch");
    char k = line.empty() ? '?' : line[0];
    if (k == 'B')
      d++;
    else if (k == 'X')
      d--;
    else if (k == 'P') {
      d--;
      lastP = line;
    } else if (k == 'C' || k == 'c')
      ncl++;
    else if (k != 'E' && k != 'W' && k != 'N')
      bad("unknown line");
  }
}
static void run(Node& N, int depth) {
  nodes++;
  size_t c0 = cls.size();
  vector<array<int, 4>> st;
  bool hs = false;
  for (;;) {
    if (!rd()) bad("end of file inside a node");
    char k = line.empty() ? '?' : line[0];
    if (line.size() > 1 && line[1] != ' ') bad("syntax");
    if (k == 'E')
      ruleE(N, line);
    else if (k == 'W') {
      if (line != "W") bad("syntax");
      ruleW(N);
    } else if (k == 'C' || k == 'c') {
      if (k == 'c' && line != "c") bad("syntax");
      if (k == 'c' && lastP.empty()) bad("c without P");
      cls.emplace_back();
      Cl& x = cls.back();
      x.id = ncl++;
      addrows(x.L, N, k == 'C' ? line : lastP, 1);
      I r = x.L.r;
      x.L.twob = r <= 3 ? 1 : (r + 2) / 3;  // the least 2b >= 1 with r <= 6b
    } else if (k == 'N') {
      const char* p = line.c_str() + 1;
      int q = 0;
      for (;;) {
        while (*p == ' ') p++;
        if (!*p) break;
        I v;
        if (!pint(p, v) || (*p && *p != ' ')) bad("N syntax");
        auto it = lower_bound(cls.begin(), cls.end(), (long)v, [](const Cl& a, long b) { return a.id < b; });
        if (it == cls.end() || it->id != v) bad("clause not available");
        if (!N.dead) ruleN(N, it->L);
        q++;
      }
      if (!q) bad("N syntax");
    } else if (k == 'B') {
      P y = parsey(N, line);
      if (inphi(N, y)) bad("B with a type of Phi");
      if (find(N.A.begin(), N.A.end(), y) == N.A.end()) {
        skipbranch();
        skipped++;
        continue;
      }
      bool mine = true;
      if (depth + 1 == DD) mine = bcount++ % MM == KK;
      if (mine) {
        Node C;
        child(N, y, C);
        C.dead = N.dead;
        run(C, depth + 1);
      } else {
        skipbranch();
        assumed++;
      }
      if (!hs) {
        st = stab(N);
        hs = true;
      }
      P im[24];
      int q = 0;
      for (auto& s : st) {
        P z = y;
        for (int c = 0; c < 4; c++) z = setb(z, s[c], by(y, c));
        im[q++] = z;
      }
      size_t w = 0;
      for (P p : N.A) {
        bool d = false;
        for (int i = 0; i < q; i++) d |= p == im[i];
        if (!d) N.A[w++] = p;
      }
      N.A.resize(w);
    } else if (k == 'P') {
      lastP = line;
      if (N.dead) break;  // already closed by a clause without a member
      static Lin L;
      addrows(L, N, line, 1);
      mkev(L, N.nn);
      bool a = true, b = L.r < 0;
      for (P p : N.A) {
        I B = evalp(p);
        if (B <= 0 || (__int128)L.r * G(p) > (__int128)6 * B) a = false;
        if (B < 0) b = false;
        if (!a && !b) bad("P does not close the node (depth " + to_string(depth) + ")");
      }
      break;
    } else if (k == 'X') {
      if (line != "X") bad("syntax");
      if (!N.dead) {
        bool miss = false;
        for (P x : N.phi)
          if (find(N.A.begin(), N.A.end(), x) == N.A.end()) miss = true;
        if (!miss) bad("X: nothing closes the node");
      }
      break;
    } else
      bad("unknown line");
  }
  while (cls.size() > c0) cls.pop_back();
}
// the name of a class; kind 3 = point, otherwise twice the value in o
static string cname(int* v, int kind) {
  int a[4] = {v[0], v[1], v[2], v[3]};
  sort(a, a + 4, greater<int>());
  string s;
  for (int i = 0; i < 4; i++) s += "0h1"[a[i]];
  s += kind == 3 ? 'p' : "0h1"[kind];
  return s;
}
int main(int ac, char** av) {
  if (ac >= 3) {
    KK = atoi(av[1]);
    MM = atoi(av[2]);
  }
  if (ac >= 4) DD = atoi(av[3]);
  if (MM < 1 || KK < 0 || KK >= MM || DD < 1) {
    puts("usage: check2 [K M [D]] < FILE");
    return 2;
  }
  // the 14 classes of point types and the 44 of star types
  vector<string> all;
  for (int i = 0; i < 81; i++)
    for (int k = 0; k < 4; k++) {
      int v[4] = {i % 3, i / 3 % 3, i / 9 % 3, i / 27};
      if (i == 0 && (k == 0 || k == 3)) continue;
      string s = cname(v, k);
      if (find(all.begin(), all.end(), s) == all.end()) all.push_back(s);
    }
  if (all.size() != 58) bad("internal");
  if (!rd()) bad("empty");
  auto t = toks(line);
  const char* hd[] = {"H", "5", "1", "1", "1", "1", "1", "1", "6", "root"};
  if (t.size() < 12) bad("header");
  for (int i = 0; i < 10; i++)
    if (t[i] != hd[i]) bad("header");
  string R = t[10];
  auto isc = [&](const string& s) { return find(all.begin(), all.end(), s) != all.end(); };
  if (!isc(R)) bad("root is not a class name");
  vector<string> ex(t.begin() + 12, t.end());
  for (auto& s : ex) {
    if (!isc(s)) bad("excluded name is not a class: " + s);
    if (s == R) bad("root excludes itself");
  }
  if (t[11].size() != 1) bad("header");
  Node N;
  P x = 0;
  for (int c = 0; c < 5; c++) {
    char h = R[c];
    N.nn[c] = 1;
    if (h == 'p') {
      x = setb(x, 4, 255);
      N.nn[4] = 0;
    } else
      x = setb(x, c, 4 + (h == '1' ? 2 : h == 'h' ? 1 : 0));
  }
  N.phi = {x};
  // all patterns that are allowed and compatible with the root through a named label
  for (int k = 0; k < 4; k++)
    for (int i = 0; i < 81; i++) {
      int v[4] = {i % 3, i / 3 % 3, i / 9 % 3, i / 27};
      if (i == 0 && (k == 0 || k == 3)) continue;
      int hubs = 0, z = 0;
      for (int c = 0; c < 4; c++) {
        hubs += v[c] == 2;
        z += v[c] == 0;
      }
      if (k == 3 && !hubs && z >= 2) continue;
      if (find(ex.begin(), ex.end(), cname(v, k)) != ex.end()) continue;
      for (int m = 0; m < 32; m++) {
        if ((m >> 4 & 1) && (k == 3 || N.nn[4] == 0)) continue;
        P p = 0;
        for (int c = 0; c < 4; c++) p = setb(p, c, 4 * (m >> c & 1) + v[c]);
        p = setb(p, 4, k == 3 ? 255 : 4 * (m >> 4 & 1) + k);
        if (compNamed(p, x)) N.A.push_back(p);
      }
    }
  run(N, 0);
  if (!rd() || line != "END") bad("END expected");
  if (rd()) bad("text after END");
  printf("ACCEPTED %s part %d of %d depth %d others %ld of %ld branches nodes %ld skipped branches %ld uses", R.c_str(),
         KK, MM, DD, assumed, bcount, nodes, skipped);
  for (auto& e : ex) printf(" %s", e.c_str());
  puts("");
  return 0;
}

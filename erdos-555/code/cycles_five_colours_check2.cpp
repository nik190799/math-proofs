// Second checking program for proof-cycles-five-colours-2.md. Integers only. Written separately from the first one; the
// two programs share no code.
//
// Build:  g++ -O2 -std=c++17 -o check2 cycles_five_colours_check2.cpp -lz
// Usage:  ./check2 JOBS FOLDER FOLDER ...
//
// Each FOLDER holds the certificate of one root: root.gz and the pieces NUMBER.gz. JOBS is the number of processes.
// A folder may only use the assumption that a profile does not occur if a folder before it has shown this.
// The last line is "PROVED ..." and the exit code is 0 only if all six roots are accepted. The program stops at the
// first error, with a line "REFUSED ..." and the exit code 1.
// The program needs zlib and Linux (fork, shared memory).
#include <bits/stdc++.h>
#include <zlib.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include <atomic>
using namespace std;
typedef __int128 I;
typedef long long ll;
typedef uint64_t Pt;
// colours; the label "*"; the unit 1024 of the quadratic rows; capacity 1, written in hundredths
const int S = 5, STAR = 31;
const ll D = 1024, D2 = D * D;
const int CAP = 100;
const ll Mb[5] = {0, 200, 300, 400, 600};      // 100*M(1), ..., 100*M(4)
const ll SQ[5] = {0, 1024, 1448, 1773, 2048};  // <= 1024*sqrt(n)
// a pattern: byte c = label<<2 | value, value in halves
inline int by(Pt p, int c) { return (p >> (8 * c)) & 255; }
inline int lab(Pt p, int c) { return by(p, c) >> 2; }
inline int val(Pt p, int c) { return by(p, c) & 3; }
inline Pt setb(Pt p, int c, int l, int v) { return (p & ~((Pt)255 << (8 * c))) | ((Pt)(l << 2 | v) << (8 * c)); }
struct Shared {
  atomic<int> fail, slots;
  atomic<ll> nodes, P, X, skip, cl, cvoid, files, neg, early, vr, last;
};
Shared* sh;
string curfile;
int curline = 0;
pid_t mainpid;
ll total = 0;
[[noreturn]] void die(const string& m) {
  printf("REFUSED %s line %d: %s\n", curfile.c_str(), curline, m.c_str());
  if (getpid() == mainpid) puts("NOT PROVED");
  fflush(stdout);
  sh->fail = 1;
  _exit(1);
}
string show(Pt p) {
  string s;
  for (int c = 0; c < S; c++) {
    int l = lab(p, c);
    s += l == STAR ? '*' : char('a' + l);
    s += "0h1"[val(p, c)];
  }
  return s;
}
Pt parse(const string& s, const int* n, bool strict) {  // label < n[c] or '*'
  if (s.size() != 2 * S) die("bad pattern " + s);
  Pt p = 0;
  for (int c = 0; c < S; c++) {
    char a = s[2 * c], b = s[2 * c + 1];
    int l, v;
    if (a == '*') l = STAR;
    else {
      l = a - 'a';
      if (l < 0 || l >= n[c]) die("unknown label in " + s);
    }
    v = b == '0' ? 0 : b == 'h' ? 1 : b == '1' ? 2 : -1;
    if (v < 0) die("bad value " + s);
    if (strict && l == STAR && v) die("pattern in a class has a positive value at an unnamed label: " + s);
    p = setb(p, c, l, v);
  }
  return p;
}
// x sure to be <= y in every load
inline bool dom(Pt x, Pt y) {
  for (int c = 0; c < S; c++) {
    int v = val(x, c);
    if (v) {
      if (lab(x, c) != lab(y, c) || lab(x, c) == STAR || val(y, c) < v) return false;
    }
  }
  return true;
}
ll claimB = 0;  // the claim, in hundredths
// The pair rule: true if types of these two (different) patterns cannot both be in P. We look for a colour e in which the
// labels are surely different and such that no value outside e is 1. Every type z of P misses the label in e of one of the
// two, so z is compatible with that one outside e. With weight 1 on the labels of zeros and weight 2 on the labels of
// halves every z gets at least 1. So T is at most the sum of these weights.
bool never(Pt x, Pt y) {
  int ones = 0, onec = -1;
  for (int c = 0; c < S; c++)
    if (val(x, c) == 2 || val(y, c) == 2) ones++, onec = c;
  if (ones > 1) return false;
  for (int e = 0; e < S; e++) {
    if (ones && e != onec) continue;
    if (lab(x, e) == lab(y, e)) continue;  // the same name, or two labels without a name that may be equal
    ll sum = 0;
    for (int c = 0; c < S; c++) {
      if (c == e) continue;
      ll a = val(x, c) + 1, b = val(y, c) + 1;  // 1 for a zero, 2 for a half
      sum += a + b;
      if (lab(x, c) != STAR && lab(x, c) == lab(y, c)) sum -= min(a, b);
    }
    if (CAP * sum <= claimB) return true;
  }
  return false;
}
// a quadratic row, inequality (V) of the page, with its classes
struct VR {
  int u[5];
  ll t, q;
  int g[5];
  vector<pair<ll, vector<Pt>>> cls;
  unordered_map<Pt, int> in;
};
// labels that have no name yet in the list n are read as "*"
inline Pt rd(Pt p, const int* n) {
  for (int c = 0; c < S; c++) {
    int l = lab(p, c);
    if (l != STAR && l >= n[c]) p = setb(p, c, STAR, val(p, c));
  }
  return p;
}
// a sum of rows with multipliers; coef = coefficient of a pattern, times 2 (and times 1024^2 if there is a row V)
struct Comb {
  int n[5];
  I one[5] = {0, 0, 0, 0, 0};  // rows S
  I cst = 0, R = 0, tab[5][32][3];
  vector<pair<int, I>> Ms;
  vector<pair<shared_ptr<VR>, I>> Vs;
  ll m = 0;
  I coef(Pt p) const {
    p = rd(p, n);
    I s = cst;
    int z = 0, pos = 0;
    for (int c = 0; c < S; c++) {
      int v = val(p, c);
      s += tab[c][lab(p, c)][v];
      if (!v) z |= 1 << c;
      else pos++;
    }
    for (auto& x : Ms)
      if ((z & x.first) == x.first) s += 2 * x.second;
    int hb = 0, hc = 0;
    for (int c = 0; c < S; c++)
      if (val(p, c) == 2) hb++, hc = c;
    if (hb == 1 && pos <= 2) s += 2 * one[hc];
    ll a = SQ[pos - 1];
    for (auto& x : Vs) {
      const VR& v = *x.first;
      auto it = v.in.find(rd(p, v.u));
      ll k = it != v.in.end() ? 4 * a * v.cls[it->second].first : (pos == 1 ? 2 * v.q * v.q : 4 * a * v.q);
      s += x.second * k;
    }
    return s;
  }
};
struct Cl {  // a clause: some type of P has a coefficient < m
  shared_ptr<Comb> c;
  int depth;
};
struct Hd {  // from the first line: the claim, and whether the inequality O may be used
  ll B;
  bool O;
};
Hd hd;
struct St {
  vector<Pt> A, F;
  int n[5];
  bool closed = false;
};
struct Row {
  string nm;
  ll m;
};
typedef map<int, shared_ptr<VR>> VM;
bool hasHub(const St& s, int c, int l) {
  for (Pt f : s.F)
    if (lab(f, c) == l && val(f, c) == 2) return true;
  return false;
}
// builds the combination at node s. returns "" or reason why a row is not valid here
string build(const St& s, const vector<Row>& rows, VM& vm, Comb& C) {
  memcpy(C.n, s.n, sizeof C.n);
  memset(C.tab, 0, sizeof C.tab);
  if (rows.empty()) return "no rows";
  for (auto& r : rows) {
    I m = r.m;
    char k = r.nm[0];
    vector<int> a;
    {
      string t = r.nm.substr(1);
      stringstream q(t);
      string w;
      while (getline(q, w, ',')) {
        if (w.empty() || w.size() > 9 || w.find_first_not_of("0123456789") != string::npos) die("bad row " + r.nm);
        a.push_back(stoi(w));
      }
    }
    auto need = [&](size_t z) {
      if (a.size() != z) die("bad row " + r.nm);
    };
    if (k == 'L' || k == 'T' || k == 'Q' || k == 'R' || k == 'U') {
      need(k == 'U' ? 1 : k == 'R' ? 3 : 2);
      if (a[0] >= S) die("colour");
      for (size_t i = 1; i < a.size(); i++)
        if (a[i] >= s.n[a[0]]) return "label without a name: " + r.nm;
    }
    if (k == 'L') {
      C.tab[a[0]][a[1]][2] += 2 * m;
      C.tab[a[0]][a[1]][1] += m;
      C.R += CAP * m;
    } else if (k == 'T') {
      if (!hasHub(s, a[0], a[1])) return "no hub: " + r.nm;
      for (int v = 0; v < 3; v++) C.tab[a[0]][a[1]][v] -= 2 * m;
      C.R -= 2 * CAP * m;
    } else if (k == 'Q') {
      C.tab[a[0]][a[1]][2] += 2 * m;
      C.tab[a[0]][a[1]][0] -= 2 * m;
    } else if (k == 'U') {
      C.tab[a[0]][STAR][2] += 2 * m;
      C.tab[a[0]][STAR][0] -= 2 * m;
    } else if (k == 'R') {
      if (a[1] == a[2]) die("R with one label");
      for (int i = 1; i < 3; i++) {
        C.tab[a[0]][a[i]][2] -= 2 * m;
        C.tab[a[0]][a[i]][1] -= m;
      }
      C.R -= CAP * m;
    } else if (k == 'M') {
      need(1);
      if (a[0] <= 0 || a[0] >= 31) die("bad M");
      C.Ms.push_back({a[0], m});
      C.R += Mb[S - __builtin_popcount(a[0])] * m;
    } else if (k == 'S') {  // types with exactly one hub, in this colour, and at most one half: weight <= 1
      need(1);
      if (a[0] < 0 || a[0] >= S) die("bad S");
      if (hd.B < 800) die("row S needs a claim >= 8");
      C.one[a[0]] += m;
      C.R += CAP * m;
    } else if (k == 'O') {
      need(0);
      if (!hd.O) die("row O not allowed");
      Pt f = s.F[0];  // sum over hubs (I-2H+2) <= sum over zeros (2-H)
      for (int c = 0; c < S; c++) {
        int l = lab(f, c);
        if (val(f, c) == 2) {
          C.tab[c][l][0] += 2 * m;
          C.tab[c][l][2] -= 4 * m;
          C.R -= 2 * CAP * m;
        } else if (val(f, c) == 0) {
          C.tab[c][l][2] += 2 * m;
          C.R += 2 * CAP * m;
        }
      }
    } else if (k == 'V') {
      need(1);
      auto it = vm.find(a[0]);
      if (it == vm.end()) die("unknown V row");
      auto& v = *it->second;
      sh->vr++;
      C.cst += m * (4 * v.t * D - 20 * D2);
      for (int c = 0; c < S; c++)
        for (int l = 0; l < 32; l++) {
          if (l != STAR && l >= s.n[c]) continue;
          int bit = (l != STAR && l < v.u[c]) ? l : 20;
          bool g = v.g[c] >> bit & 1;
          C.tab[c][l][2] += m * (2 * D2 - 2 * v.q * v.q - (g ? 24 * D2 : 0));
          C.tab[c][l][1] -= m * (v.q * v.q);
          if (g) C.tab[c][l][0] += m * 4 * D2;
        }
      I K = (I)v.t * v.t;
      vector<char> fo(v.cls.size(), 0);
      for (Pt f : s.F) {
        auto j = v.in.find(rd(f, v.u));
        if (j != v.in.end()) fo[j->second] = 1;
      }
      for (size_t i = 0; i < v.cls.size(); i++) {
        ll d = v.cls[i].first * v.cls[i].first - v.q * v.q;
        K += fo[i] ? d : max(0LL, d);
      }
      C.R += m * CAP * K;
      C.Vs.push_back({it->second, m});
    } else die("unknown row " + r.nm);
  }
  return "";
}
// the exchange rule
void exchRule(St& s, const vector<ll>& mu) {
  if (mu.size() != s.F.size()) die("E: wrong length");
  ll M = 0;
  int nz = 0;
  for (ll x : mu) {
    M += x;
    nz += x != 0;
  }
  if (!M) die("E: sum 0");
  ll ld[5][32];
  memset(ld, 0, sizeof ld);
  for (size_t i = 0; i < mu.size(); i++)
    for (int c = 0; c < S; c++) ld[c][lab(s.F[i], c)] += mu[i] * val(s.F[i], c);
  bool ok[5][32][3];
  for (int c = 0; c < S; c++) {
    int pc = 0;
    for (int l = 0; l < 32; l++) pc += ld[c][l] > 0;
    for (int l = 0; l < 32; l++)
      for (int v = 0; v < 3; v++) ok[c][l][v] = pc - (ld[c][l] > 0) == 0 && ld[c][l] - M * v <= 0;
  }
  vector<Pt> B;
  for (Pt p : s.A) {
    bool k = true;
    for (int c = 0; c < S && k; c++) k = ok[c][lab(p, c)][val(p, c)];
    if (!k) {
      B.push_back(p);
      continue;
    }
    int fi = -1;
    for (size_t i = 0; i < s.F.size(); i++)
      if (s.F[i] == p) fi = i;
    if (fi >= 0) {
      if (nz == 1 && mu[fi]) {
        B.push_back(p);
        continue;
      }
      s.closed = true;
    }
  }  // a type of F: the numbers cancel, or they contradict the exchange lemma
  s.A.swap(B);
}
// the witness rule, repeated until nothing changes
void witness(St& s) {
  size_t N = s.A.size();
  vector<char> al(N, 1);
  static thread_local vector<int> ix[5][32][3];
  for (auto& a : ix)
    for (auto& b : a)
      for (auto& c : b) c.clear();
  for (size_t i = 0; i < N; i++)
    for (int c = 0; c < S; c++) ix[c][lab(s.A[i], c)][val(s.A[i], c)].push_back(i);
  vector<array<int, 5>> w(N);
  for (auto& x : w) x.fill(-1);
  auto good = [&](Pt y, Pt z, int c) {
    for (int d = 0; d < S; d++)
      if (d != c && lab(y, d) == lab(z, d) && lab(y, d) != STAR && val(y, d) + val(z, d) >= 2) return false;
    // exchange +1,-1 ; in colour c the labels are the same label even if unnamed
    bool a = true, b = true;
    for (int d = 0; d < S; d++) {
      int v = val(y, d), u = val(z, d);
      bool same = d == c || (lab(y, d) == lab(z, d) && lab(y, d) != STAR);
      if (v && !(same && u >= v)) a = false;
      if (u && !(same && v >= u)) b = false;
    }
    return !a && !b && !never(y, z);
  };
  for (bool ch = true; ch;) {
    ch = false;
    for (size_t i = 0; i < N; i++)
      if (al[i]) {
        Pt y = s.A[i];
        for (int c = 0; c < S; c++) {
          int v = val(y, c);
          if (!v) continue;
          if (v == 1) {
            int o = 0;
            for (int d = 0; d < S; d++) o += d != c && val(y, d);
            if (!o) continue;
          }
          int& j = w[i][c];
          if (j >= 0 && al[j]) continue;
          j = -1;
          for (int k : ix[c][lab(y, c)][2 - v])
            if (al[k] && good(y, s.A[k], c)) {
              j = k;
              break;
            }
          if (j < 0) {
            al[i] = 0;
            ch = true;
            break;
          }
        }
      }
  }
  vector<Pt> B;
  for (size_t i = 0; i < N; i++)
    if (al[i]) B.push_back(s.A[i]);
    else if (find(s.F.begin(), s.F.end(), s.A[i]) != s.F.end()) s.closed = true;
  s.A.swap(B);
}
// uses a clause
void useClause(St& s, const Comb& C) {
  vector<Pt> mem, oth;
  vector<char> is(s.A.size());
  for (size_t i = 0; i < s.A.size(); i++) {
    is[i] = C.coef(s.A[i]) < C.m;
    if (is[i]) mem.push_back(s.A[i]);
  }
  if (mem.empty()) {
    s.closed = true;
    return;
  }
  auto can = [&](Pt y, Pt z) {
    bool k = false;
    for (int d = 0; d < S && !k; d++) k = lab(y, d) == lab(z, d) && val(y, d) + val(z, d) >= 2;
    return k && !dom(y, z) && !dom(z, y) && !never(y, z);
  };
  vector<Pt> B;
  for (size_t i = 0; i < s.A.size(); i++) {
    Pt y = s.A[i];
    bool k = is[i];
    for (size_t j = 0; j < mem.size() && !k; j++) k = can(y, mem[j]);
    if (k) B.push_back(y);
    else if (find(s.F.begin(), s.F.end(), y) != s.F.end()) s.closed = true;
  }
  s.A.swap(B);
}
// the node below in which P contains a type of the pattern y
St child(const St& s, Pt y) {
  St r;
  r.F = s.F;
  memcpy(r.n, s.n, sizeof r.n);
  bool nw[5];
  Pt f = y;
  for (int c = 0; c < S; c++) {
    nw[c] = lab(y, c) == STAR;
    if (nw[c]) {
      if (s.n[c] >= 20) die("too many names");
      f = setb(f, c, s.n[c], val(y, c));
      r.n[c]++;
    }
  }
  r.F.push_back(f);
  r.A.reserve(s.A.size() * 2);
  for (Pt p : s.A) {
    int k[5], K = 0;
    for (int c = 0; c < S; c++)
      if (nw[c] && lab(p, c) == STAR) k[K++] = c;
    for (int b = 0; b < 1 << K; b++) {
      Pt x = p;
      for (int i = 0; i < K; i++)
        if (b >> i & 1) x = setb(x, k[i], s.n[k[i]], val(p, k[i]));
      bool ok = false;
      for (int c = 0; c < S && !ok; c++) ok = lab(x, c) == lab(f, c) && val(x, c) + val(f, c) >= 2;
      if (ok && !never(x, f)) r.A.push_back(x);
    }
  }
  return r;
}
// deletes y and its images under the symmetries that fix F
void delOrbit(St& s, Pt y) {
  int pi[5] = {0, 1, 2, 3, 4};
  unordered_set<Pt> del;
  do {
    bool ok = true;
    int mp[5][32], inv[5][32];
    memset(mp, -1, sizeof mp);
    memset(inv, -1, sizeof inv);
    for (int c = 0; c < S && ok; c++) {
      int e = pi[c];
      if (s.n[c] != s.n[e]) {
        ok = false;
        break;
      }
      for (Pt f : s.F) {
        if (val(f, c) != val(f, e)) {
          ok = false;
          break;
        }
        int a = lab(f, c), b = lab(f, e);
        if (mp[c][a] == -1 && inv[c][b] == -1) mp[c][a] = b, inv[c][b] = a;
        else if (mp[c][a] != b || inv[c][b] != a) {
          ok = false;
          break;
        }
      }
    }
    if (!ok) continue;
    Pt q = 0;
    for (int c = 0; c < S; c++) {
      int l = lab(y, c);
      if (l != STAR) {
        l = mp[c][l];
        if (l < 0) die("internal: unused name");
      }
      q = setb(q, pi[c], l, val(y, c));
    }
    del.insert(q);
  } while (next_permutation(pi, pi + 5));
  vector<Pt> B;
  for (Pt p : s.A)
    if (!del.count(p)) B.push_back(p);
    else if (find(s.F.begin(), s.F.end(), p) != s.F.end()) s.closed = true;
  s.A.swap(B);
}
// a whole file, as lines
vector<string> readf(const string& fn) {
  gzFile f = gzopen(fn.c_str(), "rb");
  if (!f) die("cannot open " + fn);
  string d;
  static char buf[1 << 20];
  int k;
  while ((k = gzread(f, buf, sizeof buf)) > 0) d.append(buf, k);
  int e;
  gzerror(f, &e);
  if (k < 0 || (e != Z_OK && e != Z_STREAM_END)) die("damaged " + fn);
  if (gzclose(f) != Z_OK) die("cut " + fn);
  if (d.empty()) die("empty file " + fn);
  if (d.back() != '\n') die("last line cut in " + fn);
  vector<string> L;
  size_t a = 0;
  while (a < d.size()) {
    size_t b = d.find('\n', a);
    L.push_back(d.substr(a, b - a));
    a = b + 1;
  }
  return L;
}
ll num(const string& w) {
  size_t i = w[0] == '-';
  if (w.size() == i || w.size() - i > 15 || w.find_first_not_of("0123456789", i) != string::npos)
    die("bad number " + w);
  return stoll(w);
}
string dir;
vector<pid_t> kids;
void waitkids() {
  for (pid_t p : kids) {
    int st;
    if (waitpid(p, &st, 0) < 0 || !WIFEXITED(st) || WEXITSTATUS(st)) {
      sh->fail = 1;
    }
  }
  kids.clear();
}
struct File {
  vector<string> L;
  size_t i = 0;
  VM vm;
  vector<Row> lastP;
  bool hasP = false;
};
vector<Row> rowsOf(stringstream& q) {
  vector<Row> r;
  string w;
  while (q >> w) {
    size_t k = w.rfind(':');
    if (k == string::npos || k == 0) die("bad row " + w);
    ll m = num(w.substr(k + 1));
    if (m < 1) die("multiplier < 1");
    r.push_back({w.substr(0, k), m});
  }
  return r;
}
void node(File& f, St s, vector<Cl>& cl, int depth, bool newfile);
// a line Y: definition of a quadratic row, with the test of its classes
void addV(File& f, stringstream& q) {
  auto v = make_shared<VR>();
  string w;
  auto nx = [&]() {
    if (!(q >> w)) die("Y cut");
    return num(w);
  };
  int id = nx();
  for (int c = 0; c < S; c++) {
    v->u[c] = nx();
    if (v->u[c] < 1 || v->u[c] > 20) die("Y names");
  }
  v->t = nx();
  v->q = nx();
  if (llabs(v->t) > 1 << 20 || llabs(v->q) > 1 << 20) die("Y size");
  for (int c = 0; c < S; c++) {
    v->g[c] = nx();
    if (v->g[c] < 0 || v->g[c] >= 1 << 21) die("Y group");
  }
  while (q >> w) {
    if (w == "/") {
      ll U = nx();
      if (llabs(U) > 1 << 20) die("Y size");
      v->cls.push_back({U, {}});
    } else {
      if (v->cls.empty()) die("Y: pattern without a class");
      Pt p = parse(w, v->u, true);
      int pos = 0;
      for (int c = 0; c < S; c++) pos += val(p, c) > 0;
      if (!pos) die("Y: pattern with zeros only");
      if (!v->in.insert({p, (int)v->cls.size() - 1}).second) die("Y: pattern twice");
      v->cls.back().second.push_back(p);
    }
  }
  for (auto& C : v->cls) {
    auto& X = C.second;
    for (size_t i = 0; i < X.size(); i++)
      for (size_t j = 0; j < i; j++) {
        Pt x = X[i], y = X[j];
        int m = 0, a = -1, b = -1;
        for (int c = 0; c < S; c++) {
          m += lab(x, c) == lab(y, c) && lab(x, c) != STAR && val(x, c) + val(y, c) >= 2;
          a += val(x, c) > 0;
          b += val(y, c) > 0;
        }
        if (m == 0 || dom(x, y) || dom(y, x) || never(x, y)) continue;
        if ((m - 1) * D2 < SQ[a] * SQ[b]) die("Y class not allowed: " + show(x) + " " + show(y));
      }
  }
  if (f.vm.count(id)) die("Y number twice");
  f.vm[id] = v;
}
void piece(const string& nm, St s, vector<Cl> cl, int depth) {
  string of = curfile;
  int ol = curline;
  curfile = dir + "/" + nm + ".gz";
  curline = 0;
  {
    ll k = ++sh->files, now = time(nullptr);
    if (now >= sh->last + 20) {
      sh->last = now;
      printf("  %s: %lld/%lld files\n", dir.c_str(), k, total);
      fflush(stdout);
    }
  }
  File g;
  g.L = readf(curfile);
  node(g, move(s), cl, depth, true);
  if (g.i != g.L.size()) die("text after the end of the piece");
  curfile = of;
  curline = ol;
}
bool nextl(File& f, string& k, stringstream& q) {
  if (f.i >= f.L.size()) die("file ends too early");
  curline = f.i + 1;
  q = stringstream(f.L[f.i++]);
  if (!(q >> k)) die("empty line");
  return true;
}
// skip the rest of a node that is already closed
void skipRest(File& f, vector<Cl>& cl) {
  int d = 1;
  string k;
  while (d) {
    stringstream q;
    nextl(f, k, q);
    if (k == "B") d++;
    else if (k == "X" || k == "G") d--;
    else if (k == "P") {
      f.lastP = rowsOf(q);
      f.hasP = true;
      d--;
    } else if (k == "C" || k == "c") cl.push_back({nullptr, 1 << 30});
    else if (k == "Y") addV(f, q);
    else if (k != "E" && k != "W" && k != "N") die("unknown line " + k);
  }
}
void node(File& f, St s, vector<Cl>& cl, int depth, bool newfile) {
  if (!newfile) sh->nodes++;  // the first node of a piece is counted where the piece is named
  string k, w;
  if (sh->fail) _exit(1);
  for (;;) {
    if (s.closed) {
      int a = f.i;
      skipRest(f, cl);
      string z = f.L[f.i - 1].substr(0, 1);
      if ((int)f.i - a == 1 && z == "X") sh->X++;
      else sh->early++;
      return;
    }
    stringstream q;
    nextl(f, k, q);
    if (k == "Y") addV(f, q);
    else if (k == "E") {
      vector<ll> mu;
      while (q >> w) {
        ll x = num(w);
        if (llabs(x) > 1000000) die("E too large");
        mu.push_back(x);
      }
      exchRule(s, mu);
    } else if (k == "W") witness(s);
    else if (k == "C" || k == "c") {
      vector<Row> r;
      if (k == "C") r = rowsOf(q);
      else {
        if (!f.hasP) die("c without P");
        r = f.lastP;
      }
      auto C = make_shared<Comb>();
      string e = build(s, r, f.vm, *C);
      Cl x{nullptr, depth};
      if (e.empty()) {
        I R = 2 * C->R;
        I m = R <= 0 ? 1 : (R + hd.B - 1) / hd.B;
        if (m < 1) m = 1;
        if (m > ((I)1 << 62)) e = "too large";
        else {
          C->m = (ll)m;
          x.c = C;
          sh->cl++;
        }
      }
      if (!e.empty()) {
        if (k == "C") die("clause: " + e);
        sh->cvoid++;
      }
      cl.push_back(x);
    } else if (k == "N") {
      int c = 0;
      while (q >> w) {
        ll i = num(w);
        if (i < 0 || i >= (ll)cl.size()) die("unknown clause " + w);
        if (cl[i].depth > depth) die("clause of a closed branch " + w);
        if (!cl[i].c) die("clause without valid rows " + w);
        useClause(s, *cl[i].c);
        c++;
        if (s.closed) break;
      }
      if (!c) die("empty N");
    } else if (k == "B") {
      q >> w;
      Pt y = parse(w, s.n, false);
      if (find(s.F.begin(), s.F.end(), y) != s.F.end()) die("branch on a type of F");
      if (find(s.A.begin(), s.A.end(), y) == s.A.end()) {
        sh->skip++;
        skipRest(f, cl);
      } else {
        St c = child(s, y);
        node(f, move(c), cl, depth + 1, false);
      }
      for (auto& x : cl)
        if (x.depth > depth) {
          x.c = nullptr;
          x.depth = 1 << 30;
        }
      delOrbit(s, y);
    } else if (k == "P") {
      auto r = rowsOf(q);
      Comb C;
      string e = build(s, r, f.vm, C);
      if (!e.empty()) die("P: " + e);
      f.lastP = r;
      f.hasP = true;
      bool first = true;
      I mn = 0;
      for (Pt p : s.A) {
        I c = C.coef(p);
        if (first || c < mn) mn = c;
        first = false;
      }
      if (mn >= 0 && C.R < 0) {
        sh->neg++;
        sh->P++;
        return;
      }
      if (first || mn <= 0 || 2 * C.R > mn * hd.B) {
        string m = "P: not closed";
        if (!first)
          m += " (least coefficient " + to_string((double)mn) + ", right " + to_string((double)(2 * C.R) / hd.B) + ")";
        die(m);
      }
      sh->P++;
      return;
    } else if (k == "X") die("X but the node is open, " + to_string(s.A.size()) + " patterns");
    else if (k == "G") {
      q >> w;
      if (w.empty() || w.find_first_not_of("0123456789") != string::npos) die("bad piece name");
      int z = sh->slots.load();
      bool got = false;
      while (z > 0 && !(got = sh->slots.compare_exchange_weak(z, z - 1)));
      if (got) {
        fflush(stdout);
        pid_t p = fork();
        if (p < 0) die("fork");
        if (!p) {
          kids.clear();
          piece(w, move(s), cl, depth);
          sh->slots++;
          waitkids();
          _exit(sh->fail ? 1 : 0);
        }
        kids.push_back(p);
      } else piece(w, move(s), cl, depth);
      return;
    } else die("unknown line " + k);
  }
}
string srt(string s) {
  sort(s.begin(), s.end());
  return s;
}
int main(int ac, char** av) {
  sh = (Shared*)mmap(0, sizeof(Shared), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  new (sh) Shared();
  mainpid = getpid();
  if (ac < 3 || atoi(av[1]) < 1) {
    puts("usage: check2 JOBS FOLDER ...\nNOT PROVED");
    return 2;
  }
  int W = atoi(av[1]);
  set<string> done;
  ll B0 = -1;
  ll tot = 0;
  for (int a = 2; a < ac; a++) {
    dir = av[a];
    total = 0;
    {
      error_code e;
      for (auto& x : filesystem::directory_iterator(dir, e)) total += x.path().extension() == ".gz";
    }
    curfile = dir + "/root.gz";
    curline = 0;
    sh->nodes = 0;
    sh->P = 0;
    sh->X = 0;
    sh->skip = 0;
    sh->cl = 0;
    sh->cvoid = 0;
    sh->files = 1;
    sh->neg = 0;
    sh->early = 0;
    sh->vr = 0;
    sh->slots = W - 1;
    File f;
    f.L = readf(curfile);
    string k, w, kind;
    stringstream q;
    nextl(f, k, q);
    if (k != "H") die("no H line");
    ll h[7];
    for (int i = 0; i < 2; i++) {
      q >> w;
      h[i] = num(w);
    }
    if (h[0] != 5 || h[1] != 1) die("H: not 5 colours, 1 ray");
    for (int i = 0; i < 5; i++) {
      q >> w;
      if (num(w) != CAP) die("H: capacity");
    }
    if (!(q >> w)) die("H cut");
    hd.B = num(w);
    claimB = hd.B;
    string root;
    q >> w >> root >> kind;
    if (w != "root") die("H: no root");
    ll qq = 1000 - hd.B;
    if (qq <= 100 || qq > 200) die("the claim must be between 8 and 9");
    if (B0 < 0) B0 = hd.B;
    if (B0 != hd.B) die("different claims");
    set<string> ex;
    while (q >> w) {
      if (w.size() != 5 || w.find_first_not_of("0h1") != string::npos) die("bad profile");
      if (!done.count(srt(w))) die("excluded profile " + w + " was not shown before");
      ex.insert(srt(w));
    }
    static const map<string, string> ok = {{"hhhh0", "N"},  {"10000", "HO"}, {"1h000", "HO"},
                                           {"1hh00", "HO"}, {"1hhh0", "HO"}, {"hhhhh", "A"}};
    if (!ok.count(root) || kind.size() != 1 || ok.at(root).find(kind) == string::npos) die("root/kind");
    vector<string> hubs = {"10000", "1h000", "1hh00", "1hhh0"};
    if (kind == "O") {
      if (!ex.count(srt("hhhh0"))) die("O without hhhh0");
      for (auto& x : hubs)
        if (x != root && !ex.count(srt(x))) die("O without exclusion of " + x);
    }
    if (ex.count(srt(root))) die("root excludes itself");
    if (kind == "A") {
      if (!done.count(srt("hhhh0"))) die("hhhhh too early");
      for (auto& x : hubs)
        if (!done.count(srt(x))) die("hhhhh before " + x);
    }
    hd.O = kind == "O";
    St s;
    Pt r = 0;
    for (int c = 0; c < S; c++) {
      s.n[c] = 1;
      r = setb(r, c, 0, root[c] == '1' ? 2 : root[c] == 'h');
    }
    s.F = {r};
    for (int e = 0; e < 7776; e++) {
      int x = e;
      Pt p = 0;
      string pr;
      int hub = 0, ze = 0;
      bool co = false;
      for (int c = 0; c < S; c++) {
        int v = x % 6;
        x /= 6;
        int l = v / 3 ? STAR : 0;
        v %= 3;
        p = setb(p, c, l, v);
        pr += "0h1"[v];
        hub += v == 2;
        ze += !v;
        co |= l == 0 && v + val(r, c) >= 2;
      }
      if (!co || ze == 5) continue;
      if (!hub && ze * CAP >= qq) continue;
      if (never(p, r)) continue;
      if (kind == "A" && pr != "hhhhh") continue;
      if (ex.count(srt(pr))) continue;
      s.A.push_back(p);
    }
    vector<Cl> cl;
    node(f, move(s), cl, 0, false);
    nextl(f, k, q);
    if (k != "END") die("no END");
    if (f.i != f.L.size()) die("text after END");
    sh->slots++;
    waitkids();
    if (sh->fail) {
      printf("REFUSED %s\nNOT PROVED\n", dir.c_str());
      return 1;
    }
    done.insert(srt(root));
    tot += sh->nodes;
    printf(
        "ACCEPTED root %s kind %s: nodes %lld, clauses %lld, uses of rows V %lld, pieces %lld, skipped branches %lld\n",
        root.c_str(), kind.c_str(), (ll)sh->nodes, (ll)sh->cl, (ll)sh->vr, (ll)sh->files - 1, (ll)sh->skip);
    fflush(stdout);
  }
  if (done.size() != 6) {
    printf("only %zu of 6 roots\nNOT PROVED\n", done.size());
    return 1;
  }
  printf("all 6 roots are there, %lld nodes\nPROVED M(5) <= %lld/100, given M(1), ..., M(4) and the part by hand\n",
         tot, B0);
  return 0;
}

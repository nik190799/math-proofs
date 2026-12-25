// cycles_four_lengths_check.cpp
//
// Checks the certificates for the page proof-cycles-four-lengths.md. Integers only. Nothing is taken from the files
// except which pattern is branched on, the hints W, and the multipliers: the lists of patterns, their refinement,
// the symmetries, the witness rule and the inequalities are rebuilt here from the rules of Section 5 of the page.
//
//   build:  g++ -O3 -std=c++17 -o check cycles_four_lengths_check.cpp
//   usage:  ./check [--parts I3,I4,II3,II4,III4] [--list] file...
//
// file:     a certificate file, plain text or .gz (read through "gzip -dc"). One file may hold several pieces, one
//           after the other; every piece starts with its header line H.
// --parts   check only that the named parts are complete (default: all five).
// --list    also print one line for every piece.
//
// The program checks (1) every piece, and (2) the combination: for every part all roots are there with exactly the
// right list of excluded types, one piece of every root closes the root node, the lists of branches of the other
// pieces of this root are beginnings of its list, and every branch is really worked out in some accepted piece.
//
// Exit code: 0 everything asked for is proved; 1 a piece fails or something is missing; 2 wrong usage.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <sys/wait.h>

using std::string;
using std::vector;
typedef long long i64;
typedef __int128 big;

static void need(bool ok, const string& message) { if (!ok) throw std::runtime_error(message); }

// ---------------------------------------------------------------------------------------------------------------
// The five parts. The first s-1 colours have capacity a0+a1*t, the last colour L has capacity b0+b1*t, and t runs
// from 0 to e/d. The claim is T <= A+B*t. All inequalities are linear in t, so they are checked at the two ends;
// everything at the right end is multiplied by d.
struct Part {
    const char* name; const char* text;
    int tag, threshold;             // the two numbers after H in a header
    int s, a0, a1, b0, b1, e, d, A, B;
    vector<string> impossible;      // types that Lemma 4 forbids but which the headers list as excluded
    vector<string> zeroRoots;       // roots without hub and with a zero, in this order
    vector<string> hubRoots;        // roots with a hub
    int twoZeros;                   // types without hub and with two zeros: 0 none, 1 only {i,L}, 2 only {i,j}
};
static const vector<Part> PARTS = {
    {"I3",   "F(1,1,x) <= 3+x, 0<=x<=1",     3, 30000, 3, 1,0, 0,1, 1,1, 3,1, {}, {"hh0","h0h"},
             {"100","1h0","10h","001","h01"}, 0},
    {"I4",   "F(1,1,1,x) <= 4+2x, 0<=x<=1",  4, 40000, 4, 1,0, 0,1, 1,1, 4,2, {}, {"hh00","hhh0","hh0h"},
             {"1000","1h00","1hh0","100h","1h0h","0001","h001","hh01","1001","1h01"}, 1},
    {"II3",  "F(1,1,x) <= 2+2x, x>=1",       4, 20000, 3, 0,1, 1,0, 1,1, 2,2, {}, {"hh0","h0h"},
             {"100","1h0","10h","001","h01"}, 0},
    {"II4",  "F(1,1,1,x) <= 5+x, 1<=x<=2",   9, 60000, 4, 1,0, 1,1, 1,1, 6,1, {"hh00"}, {"h00h","hhh0","hh0h"},
             {"1000","1h00","1hh0","100h","1h0h","0001","h001","hh01","1100","110h","11h0"}, 2},
    {"III4", "F(1,1,1,x) <= 3+2x, x>=2",     8, 20000, 4, 0,1, 1,0, 1,2, 2,3, {"hh00"}, {"h00h","hhh0","hh0h"},
             {"1000","1h00","1hh0","100h","1h0h","0001","h001","hh01","1100","110h","11h0"}, 2},
};

// ---------------------------------------------------------------------------------------------------------------
// Patterns. Values are doubled: 0, 1, 2 stand for 0, 1/2, 1. Named labels are 0, 1, 2, ...; STAR is "a label
// without a name".
const int STAR = 39, LABELS = 40;
struct Pattern {
    unsigned char label[4], value[4];
    bool operator==(const Pattern& o) const { return !memcmp(this, &o, 8); }
};
struct Node { vector<Pattern> A, F; int used[4]; };   // possible patterns; chosen types; number of names per colour

static const Part* P;      // the part of the piece that is being checked
static int S, L;           // number of colours, last colour
static Pattern Root;
static bool rootRow;       // may the inequality O be used

// compatible in colour c for certain: the same named label, and values with sum >= 1
static inline bool joined(const Pattern& x, const Pattern& y, int c) {
    return x.label[c] == y.label[c] && x.label[c] != STAR && x.value[c] + y.value[c] >= 2;
}
static bool compatible(const Pattern& x, const Pattern& y) {
    for (int c = 0; c < S; c++) if (joined(x, y, c)) return true;
    return false;
}
// does the entry c of x need a witness (Lemma 5)
static inline bool needsWitness(const Pattern& x, int c) {
    if (x.value[c] == 0) return false;
    if (x.value[c] == 2) return true;
    for (int d = 0; d < S; d++) if (d != c && x.value[d]) return true;
    return false;
}
static inline bool canWitness(const Pattern& x, int c, const Pattern& y) {
    if (y.label[c] != x.label[c] || y.value[c] != 2 - x.value[c]) return false;
    for (int d = 0; d < S; d++) if (d != c && joined(x, y, d)) return false;
    return true;
}

// Index of the patterns by (colour, label, value), used to look for witnesses.
struct Index {
    vector<int> start, item;
    static int code(int c, int l, int v) { return (c * LABELS + l) * 3 + v; }
    void build(const vector<Pattern>& A) {
        const int K = 4 * LABELS * 3;
        start.assign(K + 1, 0); item.resize(A.size() * S);
        for (auto& p : A) for (int c = 0; c < S; c++) start[code(c, p.label[c], p.value[c]) + 1]++;
        for (int k = 0; k < K; k++) start[k + 1] += start[k];
        vector<int> pos(start.begin(), start.end());
        for (size_t j = 0; j < A.size(); j++) for (int c = 0; c < S; c++)
            item[pos[code(c, A[j].label[c], A[j].value[c])]++] = (int)j;
    }
    // has every entry of x that needs a witness a possible one among the patterns that are still alive
    bool good(const Pattern& x, const vector<Pattern>& A, const vector<char>& alive) const {
        for (int c = 0; c < S; c++) if (needsWitness(x, c)) {
            bool found = false; int k = code(c, x.label[c], 2 - x.value[c]);
            for (int q = start[k]; q < start[k + 1] && !found; q++)
                found = alive[item[q]] && canWitness(x, c, A[item[q]]);
            if (!found) return false;
        }
        return true;
    }
};

// The witness rule: delete patterns without a possible witness as long as there are any. Returns false if a type of
// F has an entry without a possible witness; then the node is closed.
static bool witnessRule(Node& n) {
    static Index ix; static vector<char> alive;
    while (true) {
        ix.build(n.A); alive.assign(n.A.size(), 1);
        for (auto& f : n.F) if (!ix.good(f, n.A, alive)) return false;
        vector<Pattern> keep;
        for (auto& p : n.A) if (ix.good(p, n.A, alive)) keep.push_back(p);
        if (keep.size() == n.A.size()) return true;
        n.A.swap(keep);
    }
}
// Can all patterns in the list 'bad' be deleted by the witness rule, if only these are ever deleted?
static bool canDeleteAll(const Node& n, vector<int> bad) {
    static Index ix; static vector<char> alive;
    ix.build(n.A); alive.assign(n.A.size(), 1);
    while (true) {
        vector<int> left;
        for (int j : bad) if (ix.good(n.A[j], n.A, alive)) left.push_back(j); else alive[j] = 0;
        if (left.empty()) return true;
        if (left.size() == bad.size()) return false;
        bad.swap(left);
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Numbers in the files: digits only.
static i64 number(const string& t) {
    need(!t.empty() && t.size() <= 13, "number"); i64 v = 0;
    for (char c : t) { need(c >= '0' && c <= '9', "number"); v = 10 * v + (c - '0'); }
    return v;
}

// A certificate: the inequalities with their multipliers are added; is the sum a proof of T <= A+B*t for all t?
// All coefficients and right sides are doubled, because the values are.
static bool certificate(Node& n, const vector<string>& w) {
    static i64 coef[4][LABELS][3]; memset(coef, 0, sizeof coef);
    i64 mask[16] = {0};                         // multipliers of the inequalities M
    big r0 = 0, r1 = 0;                         // right side at t=0, and d times the right side at t=e/d
    const int cap0[2] = {P->a0, P->b0}, cap1[2] = {P->a0 * P->d + P->a1 * P->e, P->b0 * P->d + P->b1 * P->e};
    need(w.size() < 10000, "too many inequalities");
    for (size_t q = 1; q < w.size(); q++) {
        size_t z = w[q].find(':'); need(z != string::npos && z > 0, "inequality");
        i64 p = number(w[q].substr(z + 1)); need(p > 0 && p < (1LL << 40), "multiplier");
        char kind = w[q][0];
        if (kind == 'V') continue;              // "t <= e/d": not needed at the two ends
        vector<i64> a;
        if (z > 1) { std::istringstream in(w[q].substr(1, z - 1)); string x; while (getline(in, x, ',')) a.push_back(number(x)); }
        auto capacity = [&](int c, i64 times) { r0 += (big)p * 2 * times * cap0[c == L]; r1 += (big)p * 2 * times * cap1[c == L]; };
        if (kind == 'O') {                      // sum over hubs of (I-2H+2cap) <= sum over zeros of (2cap-H)
            need(rootRow && a.empty(), "O is not allowed here");
            for (int c = 0; c < S; c++) {
                if (Root.value[c] == 2) { coef[c][0][0] += 2 * p; coef[c][0][2] -= 4 * p; capacity(c, -2); }
                if (Root.value[c] == 0) { coef[c][0][2] += 2 * p; capacity(c, 2); }
            }
            continue;
        }
        need(!a.empty(), "index of an inequality");
        if (kind == 'M') {                      // weight of the types that are 0 in all colours of C
            need(a.size() == 1 && a[0] > 0 && a[0] < (1 << S) - 1, "set of colours");
            mask[a[0]] += 2 * p; int m0 = 0, m1 = 0;
            for (int c = 0; c < S; c++) if (!(a[0] >> c & 1)) {   // bound: sum of the other capacities + the largest one
                capacity(c, 1); m0 = std::max(m0, cap0[c == L]); m1 = std::max(m1, cap1[c == L]);
            }
            r0 += (big)p * 2 * m0; r1 += (big)p * 2 * m1; continue;
        }
        need(a[0] < S, "colour"); int c = (int)a[0];
        if (kind == 'U') { need(a.size() == 1, "U"); coef[c][STAR][2] += 2 * p; coef[c][STAR][0] -= 2 * p; continue; }
        need(a.size() >= 2 && a[1] < n.used[c], "label"); int l = (int)a[1];
        if (kind == 'L') { need(a.size() == 2, "L"); coef[c][l][1] += p; coef[c][l][2] += 2 * p; capacity(c, 1); }
        else if (kind == 'T') {
            bool hub = false; for (auto& f : n.F) hub |= f.label[c] == l && f.value[c] == 2;
            need(a.size() == 2 && hub, "T needs a hub");
            for (int v = 0; v < 3; v++) coef[c][l][v] -= 2 * p;
            capacity(c, -2);
        }
        else if (kind == 'Q') { need(a.size() == 2, "Q"); coef[c][l][2] += 2 * p; coef[c][l][0] -= 2 * p; }
        else if (kind == 'R') {
            need(a.size() == 3 && a[2] < n.used[c] && a[2] != l, "R");
            for (int m : {l, (int)a[2]}) { coef[c][m][1] -= p; coef[c][m][2] -= 2 * p; }
            capacity(c, -1);
        }
        else need(false, "unknown inequality");
    }
    i64 zeroCoef[16];
    for (int z = 0; z < 16; z++) { zeroCoef[z] = 0; for (int m = 1; m < 16; m++) if ((m & z) == m) zeroCoef[z] += mask[m]; }
    auto total = [&](const Pattern& p) {
        i64 v = 0; int z = 0;
        for (int c = 0; c < S; c++) { v += coef[c][p.label[c]][p.value[c]]; if (!p.value[c]) z |= 1 << c; }
        return v + zeroCoef[z];
    };
    const int c0 = P->A, c1 = P->A * P->d + P->B * P->e;   // the claim at the ends (times d at the right end)
    for (int round = 0; round < 2; round++) {
        if (n.A.empty()) return true;
        i64 m = INT64_MAX; for (auto& p : n.A) m = std::min(m, total(p));
        if (m >= 0 && r0 < 0 && r1 < 0) return true;
        if (m > 0 && r0 <= (big)m * c0 && r1 <= (big)m * c1) return true;
        if (round) break;
        // The certificate may need the witness rule first. Try the patterns with a too small coefficient alone,
        // then the full rule.
        i64 want = 0;
        if (!(r0 < 0 && r1 < 0)) {
            want = 1;
            if (r0 > 0) want = std::max(want, (i64)((r0 + c0 - 1) / c0));
            if (r1 > 0) want = std::max(want, (i64)((r1 + c1 - 1) / c1));
        }
        vector<int> bad; for (size_t j = 0; j < n.A.size(); j++) if (total(n.A[j]) < want) bad.push_back((int)j);
        if (canDeleteAll(n, bad)) return true;
        if (!witnessRule(n)) return true;
    }
    return false;
}

// ---------------------------------------------------------------------------------------------------------------
// The images of y under the permutations of the colours of equal capacity (all but L), together with a renaming of
// the named labels, that fix every type of F.
static vector<Pattern> images(const Node& n, const Pattern& y) {
    vector<Pattern> out{y}; int q[4] = {0, 1, 2, 3};
    do {
        signed char to[4][LABELS]; memset(to, -1, sizeof to); bool ok = true;
        for (int c = 0; c < S && ok; c++) {
            int d = q[c]; if (n.used[c] != n.used[d]) { ok = false; break; }
            for (auto& f : n.F) {
                signed char& x = to[c][f.label[c]];
                if (f.value[c] != f.value[d] || (x >= 0 && x != f.label[d])) { ok = false; break; }
                x = (signed char)f.label[d];
            }
            std::set<int> seen;
            for (int l = 0; l < n.used[c] && ok; l++) if (to[c][l] < 0 || !seen.insert(to[c][l]).second) ok = false;
        }
        if (!ok) continue;
        Pattern z; memset(&z, 0, 8);
        for (int c = 0; c < S; c++) {
            z.label[q[c]] = y.label[c] == STAR ? STAR : (unsigned char)to[c][y.label[c]];
            z.value[q[c]] = y.value[c];
        }
        out.push_back(z);
    } while (std::next_permutation(q, q + S - 1));
    return out;
}
// The node of the branch in which a type of the pattern y is in P.
static Node branch(const Node& n, const Pattern& y) {
    Node k; k.F = n.F; Pattern g = y; int fresh[4], m = 0;
    for (int c = 0; c < 4; c++) k.used[c] = n.used[c];
    for (int c = 0; c < S; c++) if (y.label[c] == STAR) {
        fresh[m++] = c; g.label[c] = (unsigned char)n.used[c]; need(++k.used[c] < 30, "too many labels");
    }
    k.F.push_back(g);
    for (auto& p : n.A) {                      // refine: a star may be the new name or still a label without a name
        int at[4], j = 0;
        for (int i = 0; i < m; i++) if (p.label[fresh[i]] == STAR) at[j++] = fresh[i];
        for (int b = 0; b < 1 << j; b++) {
            Pattern z = p;
            for (int i = 0; i < j; i++) if (b >> i & 1) z.label[at[i]] = g.label[at[i]];
            if (compatible(z, g)) k.A.push_back(z);
        }
    }
    return k;
}

// ---------------------------------------------------------------------------------------------------------------
// Reading lines.
struct Reader {
    FILE* f = nullptr; bool pipe = false; char* buf = nullptr; size_t size = 0; long line = 0;
    void open(const string& name) {
        line = 0; FILE* t = fopen(name.c_str(), "rb"); need(t, "cannot open the file");
        pipe = name.size() > 3 && name.compare(name.size() - 3, 3, ".gz") == 0;
        if (!pipe) { f = t; return; }
        fclose(t); need(name.find('\'') == string::npos, "file name with a quote");
        f = popen(("gzip -dc -- '" + name + "'").c_str(), "r"); need(f, "cannot start gzip");
    }
    bool close() { if (!f) return true; bool ok = !ferror(f); int st = pipe ? pclose(f) : fclose(f); f = nullptr; return ok && st == 0; }
    bool next(vector<string>& w) {             // false at the end of the file
        if (getline(&buf, &size, f) <= 0) return false;
        line++; w.clear(); std::istringstream in(buf); string x; while (in >> x) w.push_back(x);
        need(!w.empty(), "empty line"); return true;
    }
    vector<string> words() { vector<string> w; need(next(w), "the file ends too early"); return w; }
} In;

static Pattern readPattern(const string& t, const Node& n) {
    need((int)t.size() == 2 * S, "length of a pattern"); Pattern p; memset(&p, 0, 8);
    for (int c = 0; c < S; c++) {
        char l = t[2 * c], v = t[2 * c + 1];
        if (l == '*') p.label[c] = STAR;
        else { need(l >= 'a' && l - 'a' < n.used[c], "label without a name"); p.label[c] = (unsigned char)(l - 'a'); }
        need(v == '0' || v == 'h' || v == '1', "value"); p.value[c] = v == '1' ? 2 : v == 'h' ? 1 : 0;
    }
    return p;
}

// ---------------------------------------------------------------------------------------------------------------
// One piece.
struct Piece { string file, root; const Part* part; int kind; std::set<string> excluded; bool closed; vector<string> list; std::set<size_t> done; long nodes, certs; };
static Piece* Now;

// Checks the node n and everything below it. Returns true if the node is closed, false at the line END.
static bool walk(Node& n, int depth) {
    Now->nodes++; int wi = -1, wc = -1;        // the hint W: branches are possible witnesses for entry wc of type wi
    while (true) {
        vector<string> w = In.words(); const string& a = w[0];
        if (a == "P") { Now->certs++; need(certificate(n, w), "the certificate fails"); return true; }
        if (a == "W") {
            need(wi < 0 && w.size() == 3, "W"); i64 a1 = number(w[1]), a2 = number(w[2]); need(a1 < (i64)n.F.size() && a2 < S, "W: no such entry"); wi = (int)a1; wc = (int)a2;
            need(needsWitness(n.F[wi], wc), "W: no such entry");
            for (auto& f : n.F) need(!canWitness(n.F[wi], wc, f), "W: F already has a witness");
        } else if (a == "X") {
            need(w.size() == 1, "X");
            auto none = [&] { if (wi < 0) return false; for (auto& p : n.A) if (canWitness(n.F[wi], wc, p)) return false; return true; };
            need(none() || !witnessRule(n) || none(), "X without a reason"); return true;
        } else if (a == "B" || a == "S") {
            need(w.size() == 2, "branch"); need(a == "B" || depth == 0, "S below the root");
            Pattern y = readPattern(w[1], n);
            if (a == "B") { Node k = branch(n, y); need(walk(k, depth + 1), "END inside a branch"); }
            if (depth == 0) { if (a == "B") Now->done.insert(Now->list.size()); Now->list.push_back(w[1]); }
            vector<Pattern> im = images(n, y), keep;
            for (auto& p : n.A) if (std::find(im.begin(), im.end(), p) == im.end()) keep.push_back(p);
            n.A.swap(keep);
        } else if (a == "END") { need(depth == 0 && w.size() == 1, "END inside a branch"); return false; }
        else need(false, "unknown line " + a.substr(0, 20));
    }
}

// kind 0: P contains a type without hub and with a zero (the root); kind 1: all entries of all types are halves;
// kind 2: P contains a type with a hub that satisfies the inequality O.
static void checkPiece(const vector<string>& h, Piece& piece) {
    need(h.size() >= 5 && h[0] == "H", "header"); Now = &piece; P = nullptr;
    for (auto& p : PARTS) if (number(h[1]) == p.tag && number(h[2]) == p.threshold) P = &p;
    need(P, "header: no such part"); piece.part = P; S = P->s; L = S - 1;
    piece.root = h[3]; need(h[4].size() == 1, "kind"); piece.kind = (int)number(h[4]);
    for (size_t i = 5; i < h.size(); i++) piece.excluded.insert(h[i]);
    // the root, its kind and the exact list of excluded types
    std::set<string> all(P->impossible.begin(), P->impossible.end()), right; bool found = false;
    for (auto& r : P->zeroRoots) { if (r == h[3]) { found = true; right = all; need(piece.kind == 0, "kind"); } all.insert(r); }
    for (auto& r : P->hubRoots) if (r == h[3]) { found = true; right = all; need(piece.kind == 2, "kind"); }
    if (h[3] == string(S, 'h')) { found = true; need(piece.kind == 1, "kind"); right = piece.excluded; }
    need(found, "header: no such root"); need(piece.excluded == right, "header: wrong list of excluded types");
    rootRow = piece.kind == 2;
    Node n; for (int c = 0; c < 4; c++) n.used[c] = 1;
    memset(&Root, 0, 8); for (int c = 0; c < S; c++) Root.value[c] = h[3][c] == '1' ? 2 : h[3][c] == 'h' ? 1 : 0;
    n.F = {Root};
    // all patterns that the root allows
    int count = 1; for (int c = 0; c < S; c++) count *= 6;
    for (int q = 0; q < count; q++) {
        Pattern p; memset(&p, 0, 8); int x = q, hubs = 0, zeros = 0;
        for (int c = 0; c < S; c++) {
            p.value[c] = x % 3; x /= 3; p.label[c] = x % 2 ? STAR : 0; x /= 2; hubs += p.value[c] == 2; zeros += p.value[c] == 0;
        }
        if (zeros == S || !compatible(p, Root)) continue;
        if (piece.kind == 1 && (hubs || zeros)) continue;
        if (!hubs && zeros >= 2) {             // Lemma 4
            if (zeros > 2 || P->twoZeros == 0) continue;
            if ((p.value[L] == 0) != (P->twoZeros == 1)) continue;
        }
        if (!hubs && zeros) {                  // excluded earlier? (order of the colours of equal capacity: halves first)
            int k = 0; for (int c = 0; c < L; c++) k += p.value[c] == 1;
            string t = string(k, 'h') + string(L - k, '0') + (p.value[L] ? 'h' : '0');
            if (piece.excluded.count(t)) continue;
        }
        n.A.push_back(p);
    }
    piece.closed = walk(n, 0);
}

int main(int argc, char** argv) {
    std::set<string> parts; for (auto& p : PARTS) parts.insert(p.name);
    vector<string> files; bool list = false, some = false; std::set<string> all = parts;
    auto usage = [&] { fprintf(stderr, "usage: %s [--parts I3,I4,II3,II4,III4] [--list] file...\n", argv[0]); return 2; };
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--list") list = true;
        else if (a == "--parts") {
            if (++i >= argc) return usage();
            some = true; parts.clear(); std::istringstream in(argv[i]); string x;
            while (getline(in, x, ',')) { if (!all.count(x)) return usage(); parts.insert(x); }
            if (parts.empty()) return usage();
        }
        else if (a.size() > 1 && a[0] == '-') return usage();
        else files.push_back(a);
    }
    if (files.empty()) return usage();

    std::map<std::pair<string, string>, vector<Piece>> have; vector<string> problems; long pieces = 0;
    for (auto& name : files) {
        try {
            In.open(name); vector<string> h; bool any = false;
            while (In.next(h)) {
                any = true; Piece p; p.file = name; p.nodes = p.certs = 0; p.closed = false; p.part = nullptr; checkPiece(h, p); pieces++;
                if (list) printf("%s %s %s nodes %ld certificates %ld %s\n", name.c_str(), P->name, p.root.c_str(), p.nodes, p.certs, p.closed ? "closes the root" : "piece");
                have[{P->name, p.root}].push_back(p);
            }
            need(any, "empty file"); need(In.close(), "the file could not be read to its end");
        } catch (std::exception& e) {
            problems.push_back("REJECTED " + name + ", line " + std::to_string(In.line) + ": " + e.what()); In.close();
        }
        fflush(stdout);
    }

    printf("%-5s %-5s %7s %9s %10s %12s  %s\n", "part", "root", "pieces", "branches", "nodes", "certificates", "result");
    for (auto& part : PARTS) if (parts.count(part.name)) {
        long nodes = 0, certs = 0, count = 0; bool complete = true;
        vector<string> roots = part.zeroRoots; roots.insert(roots.end(), part.hubRoots.begin(), part.hubRoots.end()); roots.push_back(string(part.s, 'h'));
        for (auto& r : roots) {
            auto& v = have[{part.name, r}]; const Piece* full = nullptr; string bad; long a = 0, b = 0;
            for (auto& p : v) { a += p.nodes; b += p.certs; if (p.closed && !full) full = &p; }
            if (v.empty()) bad = "root is missing";
            else if (!full) bad = "no piece closes the root";
            else {
                std::set<size_t> done;
                for (auto& p : v) {
                    bool same = p.list.size() <= full->list.size() && std::equal(p.list.begin(), p.list.end(), full->list.begin()) && (!p.closed || p.list.size() == full->list.size());
                    if (!same) { bad = "different lists of branches: " + p.file; break; }
                    done.insert(p.done.begin(), p.done.end());
                }
                if (bad.empty()) for (size_t i = 0; i < full->list.size(); i++) if (!done.count(i)) bad += (bad.empty() ? "missing branches:" : "") + (" " + full->list[i]);
            }
            printf("%-5s %-5s %7zu %9zu %10ld %12ld  %s\n", part.name, r.c_str(), v.size(), full ? full->list.size() : 0, a, b, bad.empty() ? "closed" : "OPEN");
            if (!bad.empty()) { problems.push_back(string("part ") + part.name + ", root " + r + ": " + bad); complete = false; }
            nodes += a; certs += b; count += (long)v.size();
        }
        printf("%-5s all   %7ld %9s %10ld %12ld  %s%s\n", part.name, count, "", nodes, certs, part.text, complete ? "  PROVED (with the parts it uses)" : "  not proved");
    }
    if (!problems.empty()) { puts("NOT COMPLETE:"); for (auto& p : problems) puts(("  " + p).c_str()); return 1; }
    if (some && parts != all) printf("THE PARTS ASKED FOR PASSED (%ld pieces); the other parts were not asked for\n", pieces);
    else printf("ALL CHECKS PASSED (%ld pieces)\n", pieces);
    return 0;
}

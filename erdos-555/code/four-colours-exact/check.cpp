// Checks the certificates of Theorem 2 (the list of the optimal decks for four colours),
// page proof-cycles-four-colours-exact-2.md. The rules are in Section 3 of that page.
//
// Build:  g++ -O3 -o check check.cpp
// Usage:  ./check FOLDER      with the unpacked files hhhh, hhh0, 1000, 1h00 and 1hh0
//
// The program takes from the files only the patterns that are branched on and the multipliers,
// and it rebuilds everything else. Integers only. The exit code is 0 if all five roots are closed
// and every deck found is on the list, otherwise 1.
//
// Values are doubled: 0, 1, 2 stand for 0, 1/2, 1. Coefficients are doubled too.
// Right sides are multiplied by 10000 and not doubled. A card of the page is called a type.

#include <algorithm>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using ll = long long;
using wide = __int128;

const int UNNAMED = 31; // the label * : some label without a name

struct Entry {
    signed char label, value;
    bool operator==(const Entry &o) const { return label == o.label && value == o.value; }
};

struct Type {
    Entry e[4];
};

struct Rejected {
    std::string message;
};

void need(bool condition, const std::string &message) {
    if (!condition) throw Rejected{message};
}

// ---- the case that is being checked -------------------------------------------------------------

const int S = 4;              // number of colours
const ll threshold = 60000;   // 10000 times the weight 6
Type root;                    // the root, all its labels have the name 0
bool rootRow;                 // may the inequality O (Lemma 8) be used?

struct Count {
    long nodes = 0, bounds = 0, partnerless = 0, equalities = 0, decks = 0;
    void add(const Count &o) {
        nodes += o.nodes, bounds += o.bounds, partnerless += o.partnerless;
        equalities += o.equalities, decks += o.decks;
    }
} counted;
std::vector<std::string> deckNames;

// ---- types and patterns -------------------------------------------------------------------------

bool equal(const Type &a, const Type &b) {
    for (int c = 0; c < S; c++)
        if (!(a.e[c] == b.e[c])) return false;
    return true;
}

unsigned key(const Type &a) {
    unsigned k = 0;
    for (int c = 0; c < S; c++) k = k * 128 + a.e[c].label * 3 + a.e[c].value;
    return k;
}

// Surely compatible through colour c: the same named label, and the values add up to at least 1.
inline bool sure(const Type &a, const Type &b, int c) {
    return a.e[c].label == b.e[c].label && a.e[c].label != UNNAMED &&
           a.e[c].value + b.e[c].value >= 2;
}

bool surelyCompatible(const Type &a, const Type &b) {
    for (int c = 0; c < S; c++)
        if (sure(a, b, c)) return true;
    return false;
}

Type parsePattern(const std::string &text) {
    need((int)text.size() == 2 * S, "pattern of the wrong length: " + text);
    Type t{};
    for (int c = 0; c < S; c++) {
        char x = text[2 * c], y = text[2 * c + 1];
        need(x == '*' || (x >= 'a' && x <= 'z'), "unknown label in a pattern");
        need(y == '0' || y == 'h' || y == '1', "unknown value in a pattern");
        t.e[c].label = x == '*' ? UNNAMED : x - 'a';
        t.e[c].value = y == '0' ? 0 : y == 'h' ? 1 : 2;
    }
    return t;
}

struct Node {
    std::vector<Type> A; // patterns that are still possible
    std::vector<Type> F; // types assumed to be in P, the root first
    int names[4];        // number of named labels in every colour
};

// ---- input --------------------------------------------------------------------------------------

struct Reader {
    std::ifstream file;
    long line = 0;
    explicit Reader(const std::string &path) : file(path) { need(file.good(), "the file cannot be opened"); }
    bool get(std::string &out) {
        if (!std::getline(file, out)) return false;
        line++;
        return true;
    }
};

// ---- Lemma 5: patterns without a possible partner are deleted ------------------------------------

// Can y be a partner for the entry c of x?
inline bool canBePartner(const Type &x, int c, const Type &y) {
    if (y.e[c].label != x.e[c].label || y.e[c].value != 2 - x.e[c].value) return false;
    for (int d = 0; d < S; d++)
        if (d != c && sure(x, y, d)) return false;
    return true;
}

bool onlyPositiveEntry(const Type &x, int c) {
    for (int d = 0; d < S; d++)
        if (d != c && x.e[d].value) return false;
    return true;
}

// Repeats the rule until nothing changes. Returns false if a card of F is deleted.
bool partnerRule(Node &n) {
    while (true) {
        std::vector<const Type *> bucket[4][32][3];
        for (auto &t : n.A)
            for (int c = 0; c < S; c++)
                bucket[c][(int)t.e[c].label][(int)t.e[c].value].push_back(&t);

        std::vector<char> remove(n.A.size(), 0);
        bool any = false;
        for (size_t i = 0; i < n.A.size(); i++) {
            const Type &t = n.A[i];
            for (int c = 0; c < S && !remove[i]; c++) {
                int v = t.e[c].value;
                if (v == 0) continue;
                if (v == 1 && onlyPositiveEntry(t, c)) continue;
                bool found = false;
                for (const Type *y : bucket[c][(int)t.e[c].label][2 - v])
                    if (canBePartner(t, c, *y)) {
                        found = true;
                        break;
                    }
                if (!found) {
                    remove[i] = 1;
                    any = true;
                }
            }
        }
        if (!any) return true;

        std::vector<Type> rest;
        for (size_t i = 0; i < n.A.size(); i++) {
            if (!remove[i]) {
                rest.push_back(n.A[i]);
                continue;
            }
            for (auto &f : n.F)
                if (equal(f, n.A[i])) return false;
        }
        n.A.swap(rest);
    }
}

// ---- symmetries ---------------------------------------------------------------------------------

// Keys of all images of y under a permutation of the colours together with a renaming of labels
// that fixes every card of F.
std::set<unsigned> orbit(const Node &n, const Type &y) {
    std::set<unsigned> images;
    int p[4] = {0, 1, 2, 3}; // colour c goes to colour p[c]
    do {
        int to[4][32]; // to[c][label]: the new label, or -1
        bool ok = true;
        for (int c = 0; c < S && ok; c++) {
            std::fill(to[c], to[c] + 32, -1);
            bool used[32] = {};
            for (auto &f : n.F) {
                Entry a = f.e[c], b = f.e[p[c]];
                int &target = to[c][(int)a.label];
                if (a.value != b.value) {
                    ok = false;
                } else if (target == -1) {
                    if (used[(int)b.label]) ok = false;
                    target = b.label;
                    used[(int)b.label] = true;
                } else if (target != b.label) {
                    ok = false;
                }
                if (!ok) break;
            }
            if (n.names[c] != n.names[p[c]]) ok = false;
            to[c][UNNAMED] = UNNAMED;
        }
        if (!ok) continue;
        Type z{};
        for (int c = 0; c < S; c++) {
            int label = to[c][(int)y.e[c].label];
            need(label >= 0, "a label without a name in a symmetry");
            z.e[p[c]].label = label;
            z.e[p[c]].value = y.e[c].value;
        }
        images.insert(key(z));
    } while (std::next_permutation(p, p + S));
    return images;
}

// ---- inequalities and certificates --------------------------------------------------------------

struct Row {
    char kind;
    int a = 0, b = 0, c = 0; // colour and labels; for M the set of colours as a bit mask
    ll multiplier = 0;
};

// The doubled coefficient of the pattern t.
int coefficient(const Row &r, const Type &t) {
    const Entry &e = t.e[r.a & 3]; // the entry in colour r.a; not used for M and O
    int hubMinusZero = e.value == 2 ? 2 : e.value == 0 ? -2 : 0;
    switch (r.kind) {
    case 'L': // the load of a label is at most 1
        return e.label == r.b ? e.value : 0;
    case 'T': // Lemma 2: H + Q + I >= 2
        return e.label == r.b ? -2 : 0;
    case 'Q': // Lemma 2: H - I <= 0
        return e.label == r.b ? hubMinusZero : 0;
    case 'U': // the same, added over all labels without a name
        return e.label == UNNAMED ? hubMinusZero : 0;
    case 'R': // Lemma 3: two loads add up to at least 1
        return e.label == r.b || e.label == r.c ? -e.value : 0;
    case 'M': // (14): types with the value 0 in all colours of the set
        for (int c = 0; c < S; c++)
            if ((r.a >> c & 1) && t.e[c].value) return 0;
        return 2;
    case 'O': { // Lemma 8 for the root
        int sum = 0;
        for (int c = 0; c < S; c++) {
            if (t.e[c].label != 0) continue;
            int x = root.e[c].value, v = t.e[c].value;
            if (x + v >= 2) sum += 2;                       // t(x, y)
            if (x == 1 && v >= 1) sum -= 2;                 // -(H_L + Q_L)
            if (x == 2) sum -= v == 2 ? 6 : v == 1 ? 2 : 0; // -3 H_K - Q_K
        }
        return sum;
    }
    }
    throw Rejected{"unknown inequality"};
}

// 10000 M(k): M(1) = 2, M(2) <= 3, M(3) <= 4 are quoted on the page.
ll boundM(int k) {
    need(k >= 1 && k <= 3, "wrong set of colours");
    return k == 1 ? 20000 : k == 2 ? 30000 : 40000;
}

ll rightSide(const Row &r) {
    switch (r.kind) {
    case 'L': return 10000;
    case 'T': return -20000;
    case 'Q': return 0;
    case 'U': return 0;
    case 'R': return -10000;
    case 'M': return boundM(S - __builtin_popcount(r.a));
    case 'O': {
        int halves = 0;
        for (int c = 0; c < S; c++) halves += root.e[c].value == 1;
        return 10000LL * (2 * S - 4 - 2 * halves);
    }
    }
    throw Rejected{"unknown inequality"};
}

// Reads one entry such as L0,1:3 and checks that this inequality is allowed at the node.
class RowParser {
  public:
    RowParser(const std::string &word, const Node &node) : word(word), node(node) {}

    Row parse() {
        Row r;
        r.kind = word[0];
        switch (r.kind) {
        case 'L':
        case 'Q':
        case 'T':
            r.a = colour();
            skip(',');
            r.b = label(r.a);
            break;
        case 'U': r.a = colour(); break;
        case 'R':
            r.a = colour();
            skip(',');
            r.b = label(r.a);
            skip(',');
            r.c = label(r.a);
            need(r.b != r.c, "R needs two labels");
            break;
        case 'M': {
            ll set = number();
            need(set > 0 && set < (1 << S) - 1, "wrong set of colours");
            r.a = set;
            break;
        }
        case 'O': need(rootRow, "O is not allowed for this root"); break;
        default: throw Rejected{"unknown inequality " + word};
        }
        if (r.kind == 'T') {
            bool hub = false;
            for (auto &f : node.F) hub |= f.e[r.a].label == r.b && f.e[r.a].value == 2;
            need(hub, "T for a label without a hub in F");
        }
        skip(':');
        r.multiplier = number();
        need(i == word.size(), "text after a multiplier");
        return r;
    }

  private:
    ll number() {
        need(i < word.size() && isdigit((unsigned char)word[i]), "a number is missing in " + word);
        wide v = 0;
        while (i < word.size() && isdigit((unsigned char)word[i])) {
            v = v * 10 + (word[i++] - '0');
            need(v < ((wide)1 << 62), "a number is too large");
        }
        return (ll)v;
    }
    void skip(char x) {
        need(i < word.size() && word[i] == x, "syntax error in " + word);
        i++;
    }
    int colour() {
        ll c = number();
        need(c < S, "wrong colour");
        return (int)c;
    }
    int label(int c) {
        ll l = number();
        need(l < node.names[c], "an inequality uses a label without a name");
        return (int)l;
    }

    const std::string &word;
    const Node &node;
    size_t i = 1;
};

std::vector<Row> parseCertificate(const std::string &line, const Node &n) {
    std::vector<Row> rows;
    std::istringstream words(line.substr(1));
    std::string word;
    while (words >> word) rows.push_back(RowParser(word, n).parse());
    need(rows.size() < 2000, "too many multipliers");
    return rows;
}

// Linear programming duality. If every pattern gets at least m > 0, then m T <= right side.
// If every pattern gets at least 0 and the right side is negative, then there is no such P.
bool certificateHolds(const std::vector<Row> &rows, const Node &n) {
    if (n.A.empty()) return true;
    wide total = 0;
    for (auto &r : rows) total += (wide)r.multiplier * rightSide(r);
    wide least = (wide)1 << 120;
    for (auto &t : n.A) {
        wide sum = 0;
        for (auto &r : rows) sum += (wide)r.multiplier * coefficient(r, t);
        least = std::min(least, sum);
    }
    bool strict = false; // Lemma 2 (label with a hub in P) and Lemma 3 are strict inequalities
    for (auto &r : rows)
        if (r.multiplier > 0) {
            if (r.kind == 'T' || r.kind == 'R') strict = true;
            if (r.kind == 'Q')
                for (auto &f : n.F) strict |= f.e[r.a].label == r.b && f.e[r.a].value == 2;
        }
    if (least >= 0 && (total < 0 || (total == 0 && strict))) return true;
    wide l = 2 * total, q = (wide)threshold * least; // the coefficients are doubled
    return least > 0 && (l < q || (l == q && strict));
}

// Weight 6 forces the weight 0 on every pattern whose coefficient is above the least one.
// Returns false if a card of F is deleted.
bool applyEquality(const std::vector<Row> &rows, Node &n) {
    wide total = 0, least = (wide)1 << 120;
    for (auto &r : rows) total += (wide)r.multiplier * rightSide(r);
    std::vector<wide> co;
    for (auto &t : n.A) {
        wide sum = 0;
        for (auto &r : rows) sum += (wide)r.multiplier * coefficient(r, t);
        co.push_back(sum);
        least = std::min(least, sum);
    }
    need(least > 0 && 2 * total <= (wide)threshold * least, "an equality certificate fails");
    std::vector<Type> rest;
    bool ok = true;
    for (size_t i = 0; i < n.A.size(); i++) {
        if (co[i] == least) {
            rest.push_back(n.A[i]);
            continue;
        }
        for (auto &f : n.F)
            if (equal(f, n.A[i])) ok = false;
    }
    n.A.swap(rest);
    return ok;
}

// Is F one of the decks of the list? Any two cards must meet in exactly one colour, and
// (plane) F has nine cards, all entries are halves, every label has three cards, or
// (stars) F has six cards, one colour joins them in three pairs with the values 1/2, 1/2 or 1, 0,
// and each other colour i has two labels, each with one hub and two zeros, where the two hubs are
// a pair and the two zeros come from the two other pairs, one from each.
std::string listed(const std::vector<Type> &F) {
    int N = F.size();
    for (int i = 0; i < N; i++)
        for (int j = 0; j < i; j++) {
            int meet = 0;
            for (int c = 0; c < S; c++) meet += sure(F[i], F[j], c);
            if (meet != 1) return "";
        }
    std::map<int, std::vector<int>> at[4]; // the cards at every label
    for (int c = 0; c < S; c++)
        for (int i = 0; i < N; i++) at[c][F[i].e[c].label].push_back(i);
    if (N == 9) {
        for (int c = 0; c < S; c++) {
            for (auto &l : at[c])
                if (l.second.size() != 3) return "";
            for (auto &f : F)
                if (f.e[c].value != 1) return "";
        }
        return "plane";
    }
    if (N != 6) return "";
    for (int k = 0; k < S; k++) {
        if (at[k].size() != 3) continue;
        std::vector<int> pair(N, -1);
        bool ok = true;
        int number = 0, hubPairs = 0;
        for (auto &l : at[k]) {
            if (l.second.size() != 2) { ok = false; break; }
            int a = F[l.second[0]].e[k].value, b = F[l.second[1]].e[k].value;
            if (a + b != 2) ok = false;
            hubPairs += a != b;
            pair[l.second[0]] = pair[l.second[1]] = number++;
        }
        std::set<int> hubPairOf; // which pair gives the hubs of each other colour
        for (int c = 0; c < S && ok; c++) {
            if (c == k) continue;
            if (at[c].size() != 2) { ok = false; break; }
            std::set<int> hubs;
            for (auto &l : at[c]) {
                std::set<int> pairs;
                int hub = 0;
                for (int i : l.second) {
                    int v = F[i].e[c].value;
                    if (v == 1) ok = false;
                    if (v == 2) hub++, hubs.insert(pair[i]);
                    pairs.insert(pair[i]);
                }
                if (hub != 1 || l.second.size() != 3 || pairs.size() != 3) ok = false;
            }
            if (hubs.size() != 1) ok = false;
            hubPairOf.insert(hubs.begin(), hubs.end());
        }
        if (ok && hubPairOf.size() == 3) return "paired stars with " + std::to_string(hubPairs) + " hub+zero pairs";
    }
    return "";
}

// The end K: F is a legal set of weight 6 with equal weights 6/|F|, and it is on the list.
bool isListedDeck(const Node &n) {
    int N = n.F.size();
    for (int i = 0; i < N; i++)
        for (int j = 0; j <= i; j++)
            if (!surelyCompatible(n.F[i], n.F[j])) return false;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < i; j++)
            if (equal(n.F[i], n.F[j])) return false;
    for (int c = 0; c < S; c++)
        for (int l = 0; l < 26; l++) {
            ll z = 0;
            for (auto &f : n.F)
                if (f.e[c].label == l) z += f.e[c].value;
            if (z * threshold > 20000LL * N) return false; // z/2 * 6/N <= 1
        }
    std::string name = listed(n.F);
    if (name.empty()) return false;
    std::string o = name + ":";
    for (auto &f : n.F) {
        o += ' ';
        for (int c = 0; c < S; c++) {
            o += char('a' + f.e[c].label);
            o += "0h1"[(int)f.e[c].value];
        }
    }
    deckNames.push_back(o);
    return true;
}

// ---- the tree -----------------------------------------------------------------------------------

// The first branch: a type of the pattern y joins F, and its labels without a name get names.
Node makeChild(const Node &n, const Type &y) {
    Node k;
    Type z = y;
    int fresh = 0; // colours in which z gets a new name
    for (int c = 0; c < 4; c++) k.names[c] = n.names[c];
    for (int c = 0; c < std::min(S, 4); c++)
        if (y.e[c].label == UNNAMED) {
            z.e[c].label = k.names[c]++;
            fresh |= 1 << c;
            need(k.names[c] <= 26, "too many names");
        }
    k.F = n.F;
    k.F.push_back(z);
    for (auto &a : n.A) {
        int open = 0; // here the pattern may have the new name or still another label
        for (int c = 0; c < S; c++)
            if ((fresh >> c & 1) && a.e[c].label == UNNAMED) open |= 1 << c;
        for (int subset = open;; subset = (subset - 1) & open) {
            Type b = a;
            for (int c = 0; c < S; c++)
                if (subset >> c & 1) b.e[c].label = z.e[c].label;
            if (surelyCompatible(b, z)) k.A.push_back(b);
            if (!subset) break;
        }
    }
    return k;
}

// Checks the node n and everything below it.
void checkNode(Reader &in, Node &n) {
    counted.nodes++;
    std::string line;
    bool dead = false; // a card of F was deleted: the node is closed
    while (true) {
        bool alive = !dead && partnerRule(n);
        need(in.get(line), "the file ends early");
        need(!line.empty(), "empty line");

        if (line[0] == 'P') {
            auto rows = parseCertificate(line, n);
            need(!alive || certificateHolds(rows, n), "a certificate fails");
            counted.bounds++;
            return;
        }
        if (line == "X") {
            need(!alive, "X, but every entry of F has a possible partner");
            counted.partnerless++;
            return;
        }
        if (line[0] == 'E') {
            auto rows = parseCertificate(line, n);
            if (alive && !applyEquality(rows, n)) dead = true;
            counted.equalities++;
            continue;
        }
        if (line == "K") {
            need(alive && isListedDeck(n), "K, but F is not a deck of the list");
            counted.decks++;
            return;
        }
        need(line[0] == 'B' && line.size() > 2 && line[1] == ' ', "unknown line " + line.substr(0, 40));
        Type y = parsePattern(line.substr(2));
        for (int c = 0; c < S; c++)
            need(y.e[c].label == UNNAMED || y.e[c].label < n.names[c],
                 "a pattern uses a label without a name");
        bool possible = false;
        for (auto &t : n.A) possible |= equal(t, y);
        need(possible || !alive, "branch on a pattern that is not in the list");
        Node k = makeChild(n, y);
        checkNode(in, k);

        // The branch is closed: delete the pattern and its images.
        auto images = orbit(n, y);
        for (auto &f : n.F) need(!images.count(key(f)), "a card of F would be deleted");
        std::vector<Type> rest;
        for (auto &t : n.A)
            if (!images.count(key(t))) rest.push_back(t);
        n.A.swap(rest);
    }
}

// Reads the first line and builds the list of patterns at the root.
Node makeRoot(const std::string &line, const std::string &name) {
    need(line == "H " + name, "the first line does not name this root");
    rootRow = name[0] == '1';
    Node n;
    int hubs = 0;
    root = Type{};
    for (int c = 0; c < S; c++) {
        size_t v = std::string("0h1").find(name[c]);
        need(v < 3, "unknown value in the root");
        root.e[c].value = v;
        hubs += v == 2;
    }
    need(hubs == (rootRow ? 1 : 0), "wrong root");
    n.F = {root};
    for (int c = 0; c < 4; c++) n.names[c] = 1;

    int count = 1;
    for (int c = 0; c < S; c++) count *= 6;
    for (int q = 0; q < count; q++) {
        Type t{};
        int z = q, hub = 0, zero = 0;
        for (int c = 0; c < S; c++) {
            t.e[c].label = z % 2 ? UNNAMED : 0;
            z /= 2;
            t.e[c].value = z % 3;
            z /= 3;
            hub += t.e[c].value == 2;
            zero += t.e[c].value == 0;
        }
        if (zero == S) continue;                              // a positive value is needed
        if (!hub && zero >= 2) continue;            // Lemma 6
        if (!hub && zero == 1 && rootRow) continue; // the case: no card hhh0
        if (name == "hhhh" && (hub || zero)) continue; // the case: only halves
        if (surelyCompatible(t, root)) n.A.push_back(t);
    }
    return n;
}

// Checks one file. Returns an empty string or the reason for the rejection.
std::string checkFile(const std::string &folder, const std::string &name) {
    long line = 0;
    try {
        Reader in(folder + "/" + name);
        try {
            std::string text;
            need(in.get(text), "the file is empty");
            Node n = makeRoot(text, name);
            checkNode(in, n);
            need(!in.get(text), "text after the end");
        } catch (Rejected &) {
            line = in.line;
            throw;
        }
    } catch (Rejected &r) {
        return "line " + std::to_string(line) + ": " + r.message;
    }
    return "";
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fputs("usage: check FOLDER\n", stderr);
        return 1;
    }
    bool good = true;
    Count all;
    printf("%-6s %8s %9s %11s %11s %6s\n", "root", "nodes", "bounds P", "partners X", "equality E", "decks");
    for (const char *name : {"hhhh", "hhh0", "1000", "1h00", "1hh0"}) {
        counted = Count();
        std::string problem = checkFile(argv[1], name);
        if (problem.empty()) {
            printf("%-6s %8ld %9ld %11ld %11ld %6ld\n", name, counted.nodes, counted.bounds,
                   counted.partnerless, counted.equalities, counted.decks);
            all.add(counted);
        } else {
            printf("%-6s REJECTED, %s\n", name, problem.c_str());
            good = false;
        }
        fflush(stdout);
    }
    if (!good) {
        puts("check.cpp: NOT PROVED");
        return 1;
    }
    for (auto &d : deckNames) puts(d.c_str());
    printf("check.cpp: all 5 roots closed, %ld nodes. Every deck found is on the list.\n", all.nodes);
    return 0;
}

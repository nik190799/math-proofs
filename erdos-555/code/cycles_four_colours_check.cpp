// Checks the certificates for M(3) <= 4 and M(4) <= 6 (Theorem 3 of proof-cycles-four-colours.md).
//
// Build:  g++ -O3 -o check cycles_four_colours_check.cpp
// Usage:  ./check FILE [FILE ...]        (plain text or .gz; .gz files are read through gzip -dc)
//
// Every file is one piece of the search tree below a root type. The rules are in Section 4 of the
// page, the file format is in Section 5. The program takes from the files only the patterns that
// are branched on and the multipliers, and it rebuilds everything else. Integers only.
// The exit code is 0 if every file is accepted and all seven roots are closed, otherwise 1.
//
// Values are doubled: 0, 1, 2 stand for 0, 1/2, 1. Coefficients are doubled too.
// Right sides are multiplied by 10000 and not doubled.

#include <algorithm>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <fcntl.h>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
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

int S;        // number of colours
ll threshold; // 10000 t
Type root;    // the root type, all its labels have the name 0
bool rootRow; // may the inequality O (Lemma 8) be used?

struct Piece {
    std::string header;                // the case, as in the first line of the file
    std::vector<std::string> branches; // patterns branched on at the root
    std::vector<long> size;            // nodes in this branch, or -1 if it is in another piece
    bool complete = false;             // does the piece reach the closing line of the root?
    long nodes = 0;
} piece;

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

// Reads lines from a text file or, for .gz, from "gzip -dc" with the file as its standard input.
// No shell is started, and the file name is not passed on.
class Reader {
  public:
    explicit Reader(const std::string &path) {
        int in = open(path.c_str(), O_RDONLY);
        need(in >= 0, "the file cannot be opened");
        bool packed = path.size() > 3 && path.compare(path.size() - 3, 3, ".gz") == 0;
        if (packed) {
            int ends[2];
            if (pipe(ends) != 0) {
                close(in);
                throw Rejected{"no pipe"};
            }
            child = fork();
            if (child == 0) {
                dup2(in, 0);
                dup2(ends[1], 1);
                close(in);
                close(ends[0]);
                close(ends[1]);
                execlp("gzip", "gzip", "-dc", (char *)nullptr);
                _exit(127);
            }
            close(in);
            close(ends[1]);
            in = ends[0];
            if (child < 0) {
                close(in);
                throw Rejected{"gzip cannot be started"};
            }
        }
        file = fdopen(in, "r");
        need(file != nullptr, "the file cannot be read");
    }
    ~Reader() {
        if (file) fclose(file);
        if (child > 0) waitpid(child, nullptr, 0);
        free(buffer);
    }
    Reader(const Reader &) = delete;
    Reader &operator=(const Reader &) = delete;

    bool get(std::string &out) {
        ssize_t n = getline(&buffer, &capacity, file);
        if (n < 0) return false;
        while (n && (buffer[n - 1] == '\n' || buffer[n - 1] == '\r')) n--;
        out.assign(buffer, n);
        line++;
        return true;
    }

    // To be called at the end of the file: was it read and unpacked without an error?
    void finish() {
        need(!ferror(file), "read error");
        if (child > 0) {
            int status = 0;
            pid_t done = waitpid(child, &status, 0);
            child = -1;
            need(done > 0 && WIFEXITED(status) && WEXITSTATUS(status) == 0,
                 "gzip reports an error");
        }
    }

    long line = 0;

  private:
    FILE *file = nullptr;
    pid_t child = -1;
    char *buffer = nullptr;
    size_t capacity = 0;
};

// ---- Lemma 4: patterns without a possible witness are deleted -----------------------------------

// Can y be a witness for the entry c of x?
inline bool canWitness(const Type &x, int c, const Type &y) {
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

// Repeats the rule until nothing changes. Returns false if a type of F is deleted.
bool witnessRule(Node &n) {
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
                    if (canWitness(t, c, *y)) {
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
// that fixes every type of F.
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
    case 'M': // (1): types with the value 0 in all colours of the set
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

// 10000 M(k): M(1) = 2 and M(2) <= 3 by hand, M(3) <= 4 by the files with s = 3.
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
    if (least >= 0 && total < 0) return true;
    return least > 0 && 2 * total <= (wide)threshold * least; // the coefficients are doubled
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

// Checks the node n and everything below it. Returns false if the piece stops here with END.
bool checkNode(Reader &in, Node &n, int depth) {
    piece.nodes++;
    std::string line;
    while (true) {
        bool alive = witnessRule(n);
        need(in.get(line), "the file ends early");
        need(!line.empty(), "empty line");

        if (line[0] == 'P') {
            auto rows = parseCertificate(line, n);
            need(!alive || certificateHolds(rows, n), "a certificate fails");
            return true;
        }
        if (line == "X") {
            need(!alive, "X, but every entry of F has a possible witness");
            return true;
        }
        if (line == "END") {
            need(depth == 1, "END below the root");
            return false;
        }
        if (line[0] == 'W') continue; // only a hint, nothing is concluded from it

        need((line[0] == 'B' || line[0] == 'S') && line.size() > 2 && line[1] == ' ',
             "unknown line " + line.substr(0, 40));
        bool here = line[0] == 'B';
        need(here || depth == 1, "a branch below the root is left out");
        std::string text = line.substr(2);
        Type y = parsePattern(text);
        for (int c = 0; c < S; c++)
            need(y.e[c].label == UNNAMED || y.e[c].label < n.names[c],
                 "a pattern uses a label without a name");

        long before = piece.nodes;
        if (here) {
            bool possible = false;
            for (auto &t : n.A) possible |= equal(t, y);
            need(possible || !alive, "branch on a pattern that is not in the list");
            Node k = makeChild(n, y);
            checkNode(in, k, depth + 1);
        }
        if (depth == 1) {
            piece.branches.push_back(text);
            piece.size.push_back(here ? piece.nodes - before : -1);
        }

        // The branch is closed: delete the pattern and its images.
        auto images = orbit(n, y);
        for (auto &f : n.F) need(!images.count(key(f)), "a type of F would be deleted");
        std::vector<Type> rest;
        for (auto &t : n.A)
            if (!images.count(key(t))) rest.push_back(t);
        n.A.swap(rest);
    }
}

// Reads the first line and builds the list of patterns at the root.
Node makeRoot(const std::string &line) {
    std::istringstream words(line);
    std::string h, name, excluded, more;
    int row = -1;
    words >> h >> S >> threshold >> name >> row;
    need(h == "H" && !words.fail(), "the first line is not a header");
    words >> excluded >> more;
    need(more.empty(), "text after the header");
    need(S == 3 || S == 4, "s must be 3 or 4");
    need(threshold == 10000 * (2 * S - 2), "the threshold must be 2s-2");
    need((int)name.size() == S, "the root has the wrong length");
    need(row == 0 || row == 2, "the header has an unknown row number");
    rootRow = row == 2;
    std::string oneZero(S - 1, 'h'); // the profile hh0 or hhh0
    oneZero += '0';
    need(excluded.empty() || excluded == oneZero, "unknown excluded profile");

    Node n;
    int hubs = 0;
    root = Type{};
    for (int c = 0; c < S; c++) {
        size_t v = std::string("0h1").find(name[c]);
        need(v < 3, "unknown value in the root");
        root.e[c].value = v;
        hubs += v == 2;
    }
    need(!rootRow || hubs == 1, "O needs a root with one hub");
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
        if (!hub && zero >= 2) continue;                      // Lemma 5
        if (!hub && zero == 1 && !excluded.empty()) continue; // the case
        if (surelyCompatible(t, root)) n.A.push_back(t);
    }
    piece.header = std::to_string(S) + " " + std::to_string(threshold) + " " + name + " " +
                   std::to_string(row) + (excluded.empty() ? "" : " " + excluded);
    return n;
}

// Checks one file. Returns an empty string or the reason for the rejection.
std::string checkFile(const std::string &path) {
    piece = Piece();
    long line = 0;
    try {
        Reader in(path);
        try {
            std::string text;
            need(in.get(text), "the file is empty");
            Node n = makeRoot(text);
            piece.complete = checkNode(in, n, 1);
            need(!in.get(text), "text after the end");
            in.finish();
        } catch (Rejected &) {
            line = in.line;
            throw;
        }
    } catch (Rejected &r) {
        return "line " + std::to_string(line) + ": " + r.message;
    }
    return "";
}

// ---- putting the pieces together ----------------------------------------------------------------

struct Combined {
    std::vector<std::string> branches;
    std::vector<long> size;
    bool closed = false;    // some piece reaches the closing line
    size_t closedAfter = 0; // the number of branches before it
    bool conflict = false;

    void add(const Piece &p) {
        for (size_t i = 0; i < p.branches.size(); i++) {
            if (i == branches.size()) {
                branches.push_back(p.branches[i]);
                size.push_back(p.size[i]);
            } else {
                if (branches[i] != p.branches[i]) conflict = true;
                if (size[i] < 0) size[i] = p.size[i];
            }
        }
        if (p.complete) {
            if (closed && closedAfter != p.branches.size()) conflict = true;
            closed = true;
            closedAfter = p.branches.size();
        }
    }
};

int main(int argc, char **argv) {
    std::set<std::string> files(argv + 1, argv + argc);
    std::map<std::string, Combined> found;
    std::vector<std::string> missing;

    for (auto &path : files) {
        std::string problem = checkFile(path);
        std::string name = path.substr(path.rfind('/') + 1);
        if (problem.empty()) {
            printf("%s: accepted, %ld nodes\n", name.c_str(), piece.nodes);
            found[piece.header].add(piece);
        } else {
            printf("%s: REJECTED, %s\n", name.c_str(), problem.c_str());
            missing.push_back(name + ": " + problem);
        }
        fflush(stdout);
    }

    // The roots with a hub need the inequality of Lemma 8 and come after the root hh0 or hhh0.
    const char *cases[7] = {"3 40000 hh0 0",      "3 40000 100 2 hh0",   "3 40000 1h0 2 hh0",
                            "4 60000 hhh0 0",     "4 60000 1000 2 hhh0", "4 60000 1h00 2 hhh0",
                            "4 60000 1hh0 2 hhh0"};
    printf("\n%-3s %-3s %-6s %9s %9s  %s\n", "s", "t", "root", "branches", "nodes", "closed");
    for (const char *header : cases) {
        std::istringstream words(header);
        std::string s, t, name;
        words >> s >> t >> name;
        const Combined q = found[header];
        std::vector<std::string> problems;
        std::string open;
        long nodes = q.branches.empty() && !q.closed ? 0 : 1; // the root itself
        for (size_t i = 0; i < q.size.size(); i++) {
            if (q.size[i] < 0)
                open += " " + std::to_string(i);
            else
                nodes += q.size[i];
        }
        if (nodes == 0)
            problems.push_back("no accepted file for this root");
        else if (!q.closed)
            problems.push_back("no piece closes the root after its branches");
        if (q.conflict || (q.closed && q.closedAfter != q.branches.size()))
            problems.push_back("the pieces list different branches");
        if (!open.empty()) problems.push_back("branches without a check (counted from 0):" + open);
        printf("%-3s %-3s %-6s %9zu %9ld  %s\n", s.c_str(), t.substr(0, 1).c_str(), name.c_str(),
               q.branches.size(), nodes, problems.empty() ? "yes" : "no");
        for (auto &p : problems) missing.push_back("root " + name + ": " + p);
    }

    if (!missing.empty()) {
        puts("NOT PROVED");
        for (auto &m : missing) printf("  %s\n", m.c_str());
        return 1;
    }
    puts("ALL CHECKS PASSED");
    return 0;
}

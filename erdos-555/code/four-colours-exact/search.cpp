// Search for the certificates of Theorem 2 (the list of the optimal decks for four colours),
// page proof-cycles-four-colours-exact-2.md, Section 3.
//
// Build:  g++ -O3 -ffast-math -march=native -o search search.cpp
// Usage:  ./search ROOT OUTPUT        ROOT is hhhh, hhh0, 1000, 1h00 or 1hh0
//
// The proof does not depend on this program. The certificates that it found are stored in the
// file certificates.tar.xz, and check.cpp and check2.py test them in integers. The linear programs are solved
// here in floating point. So another processor or compiler can give another tree, which is just
// as good if the checking programs accept it (they then need the new check sums in run.py).
//
// Method: at every node a linear program bounds the total weight. If the bound is below 6, or is
// 6 and a strict inequality is used, the dual solution is rounded to integers and written (P). If
// the bound is exactly 6 and no strict inequality is used, it is written as an equality (E), and
// all patterns with too large a coefficient are deleted. Otherwise the program picks an entry of
// a card of F without a partner in F and branches on its possible partners.
//
// In the names of this program a type is a card of the page, and a witness is a partner.

#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

const int UNNAMED = 20;        // the label * : some label without a name
const int CAP = 192;           // largest number of rows of a linear program
const double PENALTY = 60;     // cost of artificial variables and of deleted patterns
const int TRIED = 8;           // number of entries that are compared before branching
const double BOUND_SCORE = 20; // weight of the bound against the number of witnesses there

typedef array<signed char, 4> Type; // for every colour 3 * label + doubled value

int s;         // number of colours
ll limitInt;   // 10000 t
double limitT; // t
Type root;
bool stopped = false;
long nodes = 0;
FILE *out = nullptr;

inline int label(int e) { return e / 3; }
inline int value(int e) { return e % 3; }

// 2: surely compatible, 1: compatible if the two unnamed labels are the same, 0: not compatible
static unsigned char table[64][64];
inline int compatible(const Type &a, const Type &b, int colours) {
    int r = 0;
    for (int c = 0; c < 4; c++) r |= table[(int)a[c]][(int)b[c]] & -(colours >> c & 1);
    return r & 2 ? 2 : r;
}

string text(const Type &t) {
    string r;
    for (int c = 0; c < s; c++) {
        r += label(t[c]) == UNNAMED ? '*' : char('a' + label(t[c]));
        r += "0h1"[value(t[c])];
    }
    return r;
}

// An inequality: L c l | T c l | Q c l | U c | R c l l2 | M set | O
struct Row {
    char kind;
    int a, b, c;
};

struct Node {
    vector<Type> A;      // patterns
    vector<char> alive;  // 0: deleted
    vector<Type> F;      // cards assumed to be in P
    array<int, 4> names; // number of named labels
    vector<Row> rows;
    vector<double> M; // half of the coefficients, one block of CAP numbers for every pattern
    int m = 0;        // number of rows
    vector<double> rhs, x, p; // right sides, values of the basic variables, dual solution
    vector<ll> rhsInt;        // right sides times 10000
    vector<int> basis; // >= 0: pattern, -1-i: slack of row i, -1000-i: artificial variable of row i
    vector<double> inverse; // inverse of the basis matrix, rows of length CAP
};

// ---- inequalities -------------------------------------------------------------------------------

const double DELTA=1e-3;
// Lemma 2 and 3 are strict
bool strictRow(const Node &n,const Row &r){
    if(r.kind=='T'||r.kind=='R')return true;
    if(r.kind=='Q'){for(auto&f:n.F)if(f[r.a]==r.b*3+2)return true;}
    return false;
}
ll boundM(int k) { return k == 1 ? 20000 : k == 2 ? 30000 : 40000; }

// doubled coefficient of the pattern t
int coefficient(const Row &r, const Type &t) {
    switch (r.kind) {
    case 'L': return label(t[r.a]) == r.b ? value(t[r.a]) : 0;
    case 'T': return label(t[r.a]) == r.b ? -2 : 0;
    case 'Q':
    case 'U': {
        if (label(t[r.a]) != (r.kind == 'U' ? UNNAMED : r.b)) return 0;
        int v = value(t[r.a]);
        return v == 2 ? 2 : v == 0 ? -2 : 0;
    }
    case 'R': return (label(t[r.a]) == r.b || label(t[r.a]) == r.c) ? -value(t[r.a]) : 0;
    case 'M':
        for (int c = 0; c < s; c++)
            if ((r.a >> c & 1) && value(t[c])) return 0;
        return 2;
    case 'O': {
        int common = 0, atHalves = 0, atHub = 0;
        for (int c = 0; c < s; c++)
            if (label(t[c]) == 0) {
                int v = value(t[c]), x = value(root[c]);
                if (v + x >= 2) common++;
                if (x == 1 && v >= 1) atHalves++;
                if (x == 2) atHub = v;
            }
        return 2 * (common - atHalves - (atHub == 2 ? 3 : atHub == 1 ? 1 : 0));
    }
    }
    return 0;
}

// right side times 10000
ll rightSide(const Row &r) {
    switch (r.kind) {
    case 'L': return 10000;
    case 'T': return -20000;
    case 'R': return -10000;
    case 'M': return boundM(s - __builtin_popcount(r.a));
    case 'O': {
        int halves = 0;
        for (int c = 0; c < s; c++) halves += value(root[c]) == 1;
        return 10000LL * (2 * s - 4 - 2 * halves);
    }
    }
    return 0;
}

// ---- linear program: primal simplex method with an explicit inverse -----------------------------

double cost(const Node &n, int e) {
    return e >= 0 ? (n.alive[e] ? 1 : -PENALTY) : e <= -1000 ? -PENALTY : 0;
}

// Adds a row and extends the basis by its slack or, if the row is violated, by an artificial one.
void addRow(Node &n, const Row &r) {
    int i = n.m, N = n.A.size();
    if (i >= CAP) {
        fputs("too many rows, increase CAP\n", stderr);
        exit(1);
    }
    n.rows.push_back(r);
    n.rhsInt.push_back(rightSide(r));
    for (int j = 0; j < N; j++) n.M[(size_t)j * CAP + i] = coefficient(r, n.A[j]) * .5;
    // a small perturbation against cycling; it does not enter the certificates
    double b = rightSide(r) * 1e-4 + 1e-7 * ((i * 37) % 23 + 1) - (strictRow(n,r)?DELTA:0);
    n.rhs.push_back(b);
    n.inverse.resize((i + 1) * CAP, 0.0);
    double ax = 0;
    vector<double> g(CAP, 0.0);
    for (int k = 0; k < i; k++)
        if (n.basis[k] >= 0) {
            double a = n.M[(size_t)n.basis[k] * CAP + i];
            if (a) {
                ax += a * n.x[k];
                for (int q = 0; q < i; q++) g[q] += a * n.inverse[k * CAP + q];
            }
        }
    for (int k = 0; k <= i; k++) n.inverse[k * CAP + i] = 0;
    double *z = &n.inverse[i * CAP];
    if (b - ax >= 0) {
        for (int q = 0; q < i; q++) z[q] = -g[q];
        z[i] = 1;
        n.basis.push_back(-1 - i);
        n.x.push_back(b - ax);
        n.p.push_back(0);
    } else {
        for (int q = 0; q < i; q++) z[q] = g[q];
        z[i] = -1;
        n.basis.push_back(-1000 - i);
        n.x.push_back(ax - b);
        n.p.push_back(PENALTY);
        for (int q = 0; q < i; q++) n.p[q] -= PENALTY * g[q];
    }
    n.m++;
}

// Computes the dual solution from the basis.
void refreshDual(Node &n) {
    int m = n.m;
    for (int q = 0; q < m; q++) n.p[q] = 0;
    for (int k = 0; k < m; k++) {
        double c = cost(n, n.basis[k]);
        if (c)
            for (int q = 0; q < m; q++) n.p[q] += c * n.inverse[k * CAP + q];
    }
}

// Starts the linear program again from the slack basis.
void coldStart(Node &n) {
    auto rows = n.rows;
    n.rows.clear();
    n.rhsInt.clear();
    n.rhs.clear();
    n.x.clear();
    n.p.clear();
    n.basis.clear();
    n.inverse.clear();
    n.m = 0;
    for (auto &r : rows) addRow(n, r);
}

// Upper bound for the total weight from the present dual solution.
double dualBound(const Node &n) {
    int m = n.m, N = n.A.size();
    double tot = 0, mn = 1;
    alignas(64) double pp[CAP];
    for (int i = 0; i < m; i++) {
        pp[i] = max(0.0, n.p[i]);
        tot += pp[i] * n.rhs[i];
    }
    for (int j = 0; j < N; j++)
        if (n.alive[j]) {
            double r = 0;
            const double *q = &n.M[(size_t)j * CAP];
            for (int i = 0; i < m; i++) r += pp[i] * q[i];
            if (r < mn) mn = r;
        }
    if (mn < 1e-3) return 1e9;
    return tot / mn;
}

double simplex(Node &n) {
    int N = n.A.size();
    alignas(64) double d[CAP];
    double res = 1e9;
    for (int it = 0; it < 4000; it++) {
        int m = n.m;
        int e = INT_MIN;
        double be = 1e-8;
        const double *p = n.p.data();
        for (int j = 0; j < N; j++)
            if (n.alive[j]) {
                double r = 0;
                const double *q = &n.M[(size_t)j * CAP];
                for (int i = 0; i < m; i++) r += p[i] * q[i];
                r = 1 - r;
                if (r > be) {
                    be = r;
                    e = j;
                }
            }
        for (int i = 0; i < m; i++)
            if (-p[i] > be) {
                be = -p[i];
                e = -1 - i;
            }
        if (e == INT_MIN) break;
        if (it % 4 == 3 && be < .5) {
            res = dualBound(n);
            if (res <= limitT - 2e-5) return res;
        }
        if (e >= 0) {
            const double *q = &n.M[(size_t)e * CAP];
            for (int i = 0; i < m; i++) {
                double z = 0;
                const double *b = &n.inverse[i * CAP];
                for (int k = 0; k < m; k++) z += b[k] * q[k];
                d[i] = z;
            }
        } else
            for (int i = 0; i < m; i++) d[i] = n.inverse[i * CAP - 1 - e];
        int r = -1;
        double q = 1e18;
        for (int i = 0; i < m; i++)
            if (d[i] > 1e-9) {
                double z = n.x[i] / d[i];
                if (z < q - 1e-13 || (z < q + 1e-13 && d[i] > d[r])) {
                    q = z;
                    r = i;
                }
            }
        if (r < 0) break;
        double dr = 1 / d[r];
        double *br = &n.inverse[r * CAP];
        for (int j = 0; j < m; j++) br[j] *= dr;
        n.x[r] *= dr;
        if (n.x[r] < 0) n.x[r] = 0;
        for (int i = 0; i < m; i++)
            if (i != r && fabs(d[i]) > 1e-13) {
                double f = d[i];
                double *b = &n.inverse[i * CAP];
                for (int j = 0; j < m; j++) b[j] -= f * br[j];
                n.x[i] -= f * n.x[r];
            }
        for (int j = 0; j < m; j++) n.p[j] += be * br[j];
        n.basis[r] = e;
    }
    return dualBound(n);
}

double solve(Node &n) {
    double v = simplex(n);
    if (v > limitT - 2e-5) {
        double o = 0;
        for (int k = 0; k < n.m; k++) o += cost(n, n.basis[k]) * n.x[k];
        if (fabs(o - v) > 1e-3 && v > -1) {
            coldStart(n);
            v = simplex(n);
        }
    }
    return v;
}

// The weights of the patterns in the present solution.
void getWeights(const Node &n, vector<double> &w) {
    w.assign(n.A.size(), 0);
    for (int k = 0; k < n.m; k++)
        if (n.basis[k] >= 0 && n.alive[n.basis[k]]) w[n.basis[k]] = n.x[k];
}

// Adds the inequalities of the kinds U, Q, R, M that the present solution violates.
int addViolated(Node &n, const vector<double> &w) {
    int N = n.A.size(), add = 0;
    vector<Row> P;
    for (int c = 0; c < s; c++) {
        P.push_back({'U', c, 0, 0});
        for (int l = 0; l < n.names[c]; l++) {
            P.push_back({'Q', c, l, 0});
            for (int k = 0; k < l; k++) P.push_back({'R', c, l, k});
        }
    }
    for (int set = 1; set < (1 << s) - 1; set++) P.push_back({'M', set, 0, 0});
    for (auto &r : P) {
        double z = 0;
        for (int j = 0; j < N; j++)
            if (w[j] > 0) z += w[j] * coefficient(r, n.A[j]) * .5;
        if (z > rightSide(r) * 1e-4 + 2e-5 - (strictRow(n,r)?DELTA:0)) {
            bool present = false;
            for (auto &q : n.rows)
                if (q.kind == r.kind && q.a == r.a && q.b == r.b && q.c == r.c) present = true;
            if (!present) {
                addRow(n, r);
                add++;
            }
        }
    }
    return add;
}

double bound(Node &n, vector<double> &w) {
    double v = solve(n);
    while (v > limitT - 2e-5) {
        getWeights(n, w);
        if (!addViolated(n, w)) break;
        v = solve(n);
    }
    return v;
}

// ---- integer certificate ------------------------------------------------------------------------

// Rounds the dual solution p to integers and tests it with integers. First small
// multiples of p are tried, up to 2^22 p, then D p is rounded to the nearest integers for small common denominators D.
// mode 0 closes the node (weight < 6). mode 1: weight <= 6, and patterns with a larger coefficient get weight 0.
bool certificate(const Node &n, string &line, int mode, vector<int>*kill=nullptr) {
    int m = n.m, N = n.A.size();
    vector<ll> P(m), co(N);
    bool ok = false;
    for (int D = (mode ? 1 : -30); D <= 5000 && !ok; D++) {
        ll tot = 0; bool strict=false;
        if (D <= 0) {
            // to the nearest integer for the small scales, upwards for the large ones
            static const double scales[] = {4194304, 262144, 32768, 8192, 2048, 1024, 512, 256, 128, 64,
                                            60, 48, 40, 32, 30, 24, 20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1};
            double scale = scales[-D];
            for (int i = 0; i < m; i++)
                P[i] = n.p[i] <= 1e-7 ? 0 : scale > 60 ? (ll)ceil(n.p[i] * scale) : llround(n.p[i] * scale);
        } else {
            bool good = true;
            for (int i = 0; i < m && good; i++) {
                double z = max(0.0, n.p[i]) * D;
                P[i] = llround(z);
                if (fabs(z - P[i]) > 1e-5 * D + 1e-7 || fabs(z - P[i]) > .01) good = false;
            }
            if (!good) continue;
        }
        for (int i = 0; i < m; i++) {tot += P[i] * n.rhsInt[i]; if(P[i]&&strictRow(n,n.rows[i]))strict=true;}
        ll mn = LLONG_MAX;
        for (int j = 0; j < N; j++)
            if (n.alive[j]) {
                ll r = 0;
                const double *q = &n.M[(size_t)j * CAP];
                for (int i = 0; i < m; i++)
                    if (P[i]) r += P[i] * (ll)llround(q[i] * 2);
                co[j]=r;
                mn = min(mn, r);
            }
        __int128 l=2*(__int128)tot, r=(__int128)limitInt*mn;
        if(mode==0) ok = (mn >= 0 && (tot < 0||(tot==0&&strict))) || (mn > 0 && (l<r||(l==r&&strict)));
        else { ok = mn>0 && l==r;
            if(ok){kill->clear();for(int j=0;j<N;j++)if(n.alive[j]&&co[j]>mn)kill->push_back(j);}
        }
    }
    if (!ok) return false;
    line = mode?"E":"P";
    for (int i = 0; i < m; i++)
        if (P[i]) {
            auto &r = n.rows[i];
            line += string(" ") + r.kind;
            if (r.kind != 'O') line += to_string(r.a);
            if (r.kind != 'O' && r.kind != 'U' && r.kind != 'M') line += "," + to_string(r.b);
            if (r.kind == 'R') line += "," + to_string(r.c);
            line += ":" + to_string(P[i]);
        }
    line += "\n";
    return true;
}

// does the legal set F itself carry weight 6?  (max sum w, loads <= 1)
double ownValue(const Node&n){
    int N=n.F.size(); vector<pair<int,int>> L;
    for(int c=0;c<s;c++)for(int l=0;l<n.names[c];l++)L.push_back({c,l});
    int m=L.size();
    vector<vector<double>> t(m+1,vector<double>(N+m+1,0));
    for(int i=0;i<m;i++){for(int j=0;j<N;j++)if(label(n.F[j][L[i].first])==L[i].second)t[i][j]=value(n.F[j][L[i].first])*.5;t[i][N+i]=1;t[i][N+m]=1+1e-7*(i+1);}
    for(int j=0;j<N;j++)t[m][j]=-1;
    for(int it=0;it<500;it++){
        int e=-1;double b=-1e-9;for(int j=0;j<N+m;j++)if(t[m][j]<b){b=t[m][j];e=j;}
        if(e<0)break;
        int r=-1;double q=1e18;for(int i=0;i<m;i++)if(t[i][e]>1e-9&&t[i][N+m]/t[i][e]<q){q=t[i][N+m]/t[i][e];r=i;}
        if(r<0)break;
        double d=t[r][e];for(auto&x:t[r])x/=d;
        for(int i=0;i<=m;i++)if(i!=r&&t[i][e]){double f=t[i][e];for(int j=0;j<=N+m;j++)t[i][j]-=f*t[r][j];}
    }
    return t[m][N+m];
}
long decks=0,eqs=0;

// ---- witnesses (Lemma 5) ------------------------------------------------------------------------

// Is the entry c a half and the only positive entry? Then it needs no witness.
inline bool onlyHalf(const Type &t, int c) {
    if (value(t[c]) != 1) return false;
    for (int d = 0; d < s; d++)
        if (d != c && value(t[d])) return false;
    return true;
}

inline bool isWitness(const Type &t, int c, const Type &y) {
    int v = value(t[c]);
    if (label(t[c]) != label(y[c]) || value(y[c]) != (v == 2 ? 0 : 1)) return false;
    return compatible(t, y, ((1 << s) - 1) & ~(1 << c)) < 2;
}

bool contains(const vector<Type> &F, const Type &t) {
    return find(F.begin(), F.end(), t) != F.end();
}

// Deletes patterns without a possible witness. Returns false if a card of F is deleted.
bool witnessRule(Node &n) {
    int N = n.A.size();
    static vector<int> bucket[4][UNNAMED + 1][3];
    bool changed = true;
    while (changed) {
        changed = false;
        for (int c = 0; c < s; c++)
            for (auto &x : bucket[c])
                for (auto &y : x) y.clear();
        for (int j = 0; j < N; j++)
            if (n.alive[j])
                for (int c = 0; c < s; c++)
                    bucket[c][label(n.A[j][c])][value(n.A[j][c])].push_back(j);
        for (int i = 0; i < N; i++)
            if (n.alive[i]) {
                const Type &t = n.A[i];
                bool ok = true;
                for (int c = 0; c < s && ok; c++)
                    if (value(t[c]) && !onlyHalf(t, c)) {
                        bool found = false;
                        int others = ((1 << s) - 1) & ~(1 << c);
                        for (int j : bucket[c][label(t[c])][value(t[c]) == 2 ? 0 : 1])
                            if (n.alive[j] && compatible(t, n.A[j], others) < 2) {
                                found = true;
                                break;
                            }
                        ok = found;
                    }
                if (!ok) {
                    n.alive[i] = 0;
                    changed = true;
                    if (contains(n.F, t)) return false;
                }
            }
    }
    return true;
}

// ---- symmetries ---------------------------------------------------------------------------------

// All images of t under a permutation P of the colours with a renaming of labels that fixes F.
void orbit(const vector<Type> &F, const array<int, 4> &names, const Type &t, set<Type> &images) {
    images.insert(t);
    int P[4] = {0, 1, 2, 3};
    do {
        bool ok = true;
        int to[4][UNNAMED + 1];
        memset(to, -1, sizeof to);
        for (int c = 0; c < s && ok; c++) {
            if (names[c] != names[P[c]]) ok = false;
            for (auto &f : F)
                if (ok) {
                    if (value(f[c]) != value(f[P[c]])) {
                        ok = false;
                        break;
                    }
                    int a = label(f[c]), b = label(f[P[c]]);
                    if (to[c][a] == -1)
                        to[c][a] = b;
                    else if (to[c][a] != b)
                        ok = false;
                }
            for (int a = 0; a < names[c] && ok; a++)
                for (int b = 0; b < a; b++)
                    if (to[c][a] == to[c][b]) ok = false;
        }
        if (ok) {
            Type y{};
            for (int c = 0; c < s; c++) {
                int l = label(t[c]);
                y[P[c]] = (l == UNNAMED ? UNNAMED : to[c][l]) * 3 + value(t[c]);
            }
            images.insert(y);
        }
    } while (next_permutation(P, P + s));
}

// ---- the tree -----------------------------------------------------------------------------------

// Rows L and T for labels that do not have them yet.
void addBasicRows(Node &n, const array<int, 4> &namesBefore) {
    for (int c = 0; c < s; c++)
        for (int l = 0; l < n.names[c]; l++) {
            if (l >= namesBefore[c]) addRow(n, {'L', c, l, 0});
            bool hub = false;
            for (auto &f : n.F) hub |= f[c] == l * 3 + 2;
            if (hub) {
                bool present = false;
                for (auto &r : n.rows)
                    if (r.kind == 'T' && r.a == c && r.b == l) present = true;
                if (!present) addRow(n, {'T', c, l, 0});
            }
        }
}

// The branch in which P contains a type of the pattern t. The basis of n is used again.
void makeChild(const Node &n, const Type &t, Node &k) {
    Type named = t;
    k.names = n.names;
    for (int c = 0; c < min(s, 4); c++)
        if (label(t[c]) == UNNAMED) {
            named[c] = n.names[c] * 3 + value(t[c]);
            k.names[c]++;
        }
    k.F = n.F;
    k.F.push_back(named);

    // refine the patterns; basic patterns that disappear stay as deleted ones
    int N = n.A.size();
    vector<int> place(N, -1);
    vector<char> basic(N, 0);
    for (int e : n.basis)
        if (e >= 0) basic[e] = 1;
    for (int j = 0; j < N; j++) {
        bool got = false;
        if (n.alive[j]) {
            const Type &a = n.A[j];
            vector<Type> L{a};
            for (int c = 0; c < s; c++)
                if (label(t[c]) == UNNAMED && label(a[c]) == UNNAMED) {
                    int z = L.size();
                    for (int i = 0; i < z; i++) {
                        Type b = L[i];
                        b[c] = n.names[c] * 3 + value(a[c]);
                        L.push_back(b);
                    }
                }
            for (size_t q = 0; q < L.size(); q++)
                if (compatible(L[q], named, 15) == 2) {
                    if (q == 0) {
                        got = true;
                        place[j] = k.A.size();
                    }
                    k.A.push_back(L[q]);
                    k.alive.push_back(1);
                }
        }
        if (!got && basic[j]) {
            place[j] = k.A.size();
            k.A.push_back(n.A[j]);
            k.alive.push_back(0);
        }
    }

    // drop rows of the kinds R, M, Q, U whose slack is in the basis
    vector<char> dropBasic(n.m, 0), dropRow(n.m, 0);
    for (int r = 0; r < n.m; r++) {
        int e = n.basis[r];
        if (e < 0 && e > -1000) {
            int i = -1 - e;
            char kind = n.rows[i].kind;
            if (kind == 'R' || kind == 'M' || kind == 'Q' || kind == 'U') {
                dropBasic[r] = 1;
                dropRow[i] = 1;
            }
        }
    }
    vector<int> newIndex(n.m, -1);
    int m = 0;
    for (int i = 0; i < n.m; i++)
        if (!dropRow[i]) newIndex[i] = m++;
    k.m = m;
    int K = k.A.size();
    k.M.assign((size_t)K * CAP, 0.0);
    k.inverse.assign(m * CAP, 0.0);
    for (int i = 0; i < n.m; i++)
        if (!dropRow[i]) {
            Row r = n.rows[i];
            k.rows.push_back(r);
            k.rhs.push_back(n.rhs[i]);
            k.rhsInt.push_back(n.rhsInt[i]);
            k.p.push_back(n.p[i]);
            for (int j = 0; j < K; j++)
                k.M[(size_t)j * CAP + newIndex[i]] = coefficient(r, k.A[j]) * .5;
        }
    int z = 0;
    for (int r = 0; r < n.m; r++)
        if (!dropBasic[r]) {
            int e = n.basis[r];
            k.basis.push_back(e >= 0       ? place[e]
                              : e <= -1000 ? -1000 - newIndex[-1000 - e]
                                           : -1 - newIndex[-1 - e]);
            k.x.push_back(n.x[r]);
            for (int i = 0; i < n.m; i++)
                if (!dropRow[i]) k.inverse[z * CAP + newIndex[i]] = n.inverse[r * CAP + i];
            z++;
        }
    refreshDual(k);
    addBasicRows(k, n.names);
}

// Chooses an entry of a card of F without a witness in F. W marks its possible witnesses.
// Few witnesses and a small bound without them are good. Returns false if there is no entry.
bool chooseEntry(Node &n, vector<char> &W) {
    int N = n.A.size();
    vector<vector<char>> C;
    vector<int> count;
    vector<pair<int, int>> id;
    for (int f = 0; f < (int)n.F.size(); f++)
        for (int c = 0; c < s; c++) {
            const Type &t = n.F[f];
            if (!value(t[c]) || onlyHalf(t, c)) continue;
            bool have = false;
            for (auto &y : n.F)
                if (isWitness(t, c, y)) have = true;
            if (have) continue;
            vector<char> X(N, 0);
            int k = 0;
            for (int j = 0; j < N; j++)
                if (n.alive[j] && !contains(n.F, n.A[j]) && isWitness(t, c, n.A[j])) {
                    X[j] = 1;
                    k++;
                }
            C.push_back(X);
            count.push_back(k);
            id.push_back({f, c});
        }
    if (C.empty()) return false;
    vector<int> order(C.size());
    iota(order.begin(), order.end(), 0);
    stable_sort(order.begin(), order.end(), [&](int a, int b) { return count[a] < count[b]; });
    int best = order[0];
    if (count[best] && C.size() > 1) {
        double bestScore = 1e18;
        vector<char> alive = n.alive;
        auto basis = n.basis;
        auto x = n.x, p = n.p, inverse = n.inverse;
        for (int q = 0; q < (int)order.size() && q < TRIED; q++) {
            int k = order[q];
            for (int j = 0; j < N; j++) n.alive[j] = alive[j] && !C[k][j];
            refreshDual(n);
            double z = max(limitT, simplex(n));
            if (z > 8) z = 8;
            z = z * BOUND_SCORE + log(count[k]);
            if (z < bestScore) {
                bestScore = z;
                best = k;
            }
            n.alive = alive;
            n.basis = basis;
            n.x = x;
            n.p = p;
            n.inverse = inverse;
        }
    }
    W = C[best];
    return true;
}

// Chooses the next possible witness: small sum of values first, then large weight.
int chooseWitness(const Node &n, const vector<char> &W, const vector<double> &w) {
    int pick = -1;
    double best = -1;
    for (int j = 0; j < (int)n.A.size(); j++)
        if (W[j] && n.alive[j]) {
            int sum = 0;
            for (int c = 0; c < s; c++) sum += value(n.A[j][c]);
            double g = w[j] + (8 - sum) * 10;
            if (g > best) {
                best = g;
                pick = j;
            }
        }
    return pick;
}

// If all entries of F have witnesses: chooses a pattern in conflict with much weight.
int chooseConflict(const Node &n, const vector<double> &w) {
    int N = n.A.size(), pick = -1;
    double best = -1;
    for (int i = 0; i < N; i++)
        if (w[i] > 1e-7 && !contains(n.F, n.A[i])) {
            double z = 0;
            for (int j = 0; j < N; j++)
                if (j != i && w[j] > 1e-7) {
                    int q = compatible(n.A[i], n.A[j], 15);
                    if (q < 2) z += min(w[i], w[j]) * (q ? .3 : 1);
                }
            if (z > best) {
                best = z;
                pick = i;
            }
        }
    return pick;
}

void search(Node &n) {
    if (stopped) return;
    nodes++; if(nodes%20000==0){fprintf(stderr,"%ld nodes, depth %zu, %ld decks\n",nodes,n.F.size(),decks);}
    vector<double> w;
    vector<char> W;
    bool have = false;
    while (true) {
        if (!witnessRule(n)) {
            fputs("X\n", out);
            return;
        }
        refreshDual(n);
        double v = bound(n, w);
        if (v <= limitT - 1e-5) {
            string line;
            bool ok = certificate(n, line,0);
            if (!ok) { coldStart(n); simplex(n); ok = certificate(n, line,0); }
            if (ok) { fputs(line.c_str(), out); return; }
        }
        if (v<=limitT+1e-4) {
            if (ownValue(n)>limitT-1e-5) {
                decks++; fputs("K",out); string z="DECK";
                for(auto&f:n.F)z+=" "+text(f);
                fputs("\n",out); puts(z.c_str()); fflush(stdout);
                return;
            }
            string line; vector<int> kill;
            if(certificate(n,line,0)){fputs(line.c_str(),out);return;}
            if(certificate(n,line,1,&kill)&&!kill.empty()){
                eqs++; fputs(line.c_str(),out);
                for(int j:kill)n.alive[j]=0;
                bool bad=false; for(int j:kill)if(contains(n.F,n.A[j]))bad=true;
                if(bad){fputs("X\n",out);return;}
                continue;
            }
        }
        getWeights(n, w);
        if (!have) have = chooseEntry(n, W);
        int pick;
        if (have) {
            pick = chooseWitness(n, W, w);
            if (pick < 0) {
                fputs("X\n", out);
                return;
            }
        } else {
            pick = chooseConflict(n, w);
            if (pick < 0) for(int j=0;j<(int)n.A.size();j++) if(w[j]>1e-7&&!contains(n.F,n.A[j])&&(pick<0||w[j]>w[pick])) pick=j;
            if (pick < 0) {
                printf("not closed, value %.5f with the types\n", v);
                for (auto &f : n.F) puts(text(f).c_str());
                stopped = true;
                return;
            }
        }
        Type t = n.A[pick];
        fprintf(out, "B %s\n", text(t).c_str());
        Node k;
        makeChild(n, t, k);
        search(k);
        if (stopped) return;
        set<Type> images;
        orbit(n.F, n.names, t, images);
        for (int j = 0; j < (int)n.A.size(); j++)
            if (n.alive[j] && images.count(n.A[j])) n.alive[j] = 0;
    }
}

int main(int argc, char **argv) {
    const set<string> roots = {"hhhh", "hhh0", "1000", "1h00", "1hh0"};
    if (argc != 3 || !roots.count(argv[1])) {
        fputs("usage: search ROOT OUTPUT, ROOT is one of hhhh hhh0 1000 1h00 1hh0\n", stderr);
        return 1;
    }
    string name = argv[1];
    s = name.size();
    limitInt = 10000 * (2 * s - 2);
    limitT = limitInt * 1e-4;
    bool hasHub = name[0] == '1'; // then the inequality O is used and hhh0 is excluded
    out = fopen(argv[2], "w");
    if (!out) {
        fputs("the output file cannot be opened\n", stderr);
        return 1;
    }
    fprintf(out, "H %s\n", name.c_str());

    for (int a = 0; a < 63; a++)
        for (int b = 0; b < 63; b++)
            table[a][b] = (a / 3 == b / 3 && a % 3 + b % 3 >= 2) ? (a / 3 == UNNAMED ? 1 : 2) : 0;
    root = Type{};
    for (int c = 0; c < s; c++) root[c] = string("0h1").find(name[c]);

    // the patterns at the root
    Node n;
    n.names = {1, 1, 1, 1};
    int count = 1;
    for (int c = 0; c < s; c++) count *= 6;
    for (int q = 0; q < count; q++) {
        Type t{};
        int z = q, hubs = 0, zeros = 0;
        for (int c = 0; c < s; c++) {
            int y = z % 6;
            z /= 6;
            t[c] = (y / 3 ? UNNAMED : 0) * 3 + y % 3;
            hubs += y % 3 == 2;
            zeros += y % 3 == 0;
        }
        if (zeros == s || (hubs == 0 && zeros >= 2)) continue;
        if (hasHub && hubs == 0 && zeros == 1) continue;
        if (name==string(s,'h') && (hubs||zeros)) continue;
        if (compatible(t, root, 15) < 2) continue;
        n.A.push_back(t);
        n.alive.push_back(1);
    }
    n.F = {root};
    n.M.assign(n.A.size() * CAP, 0.0);
    addBasicRows(n, {0, 0, 0, 0});
    if (hasHub) addRow(n, {'O', 0, 0, 0});

    search(n);
    fclose(out);
    printf("root %s: %s, %ld nodes, %ld deck ends, %ld equality certificates\n", name.c_str(), stopped ? "NOT CLOSED" : "done", nodes,decks,eqs);
    return stopped ? 1 : 0;
}

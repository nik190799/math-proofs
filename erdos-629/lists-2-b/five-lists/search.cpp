// Exhaustive search for the proof in five-lists.md, Section 4.
// A state is (types P, graph on P, excluded types X) with the list of its admissible extensions (T,S).
// Build: g++ -O2 -std=c++17 -pthread search.cpp -o search
// Usage: ./search N num den [lemma5 0/1] [rule 0/1]   closes every state on which 2Q >= num/den is forced, and branches on the
// others.
//        ./search 5 1 1 proves Q >= 1/2 for N = 5;  ./search 3 3 2  and  ./search 4 1 1  are the cases N = 3, 4.
//        lemma5 = 1 also uses Lemma 5; rule chooses the branching type (the result does not depend on it).
// Floating point only proposes a basis and the branching type; every certificate is recomputed and checked in exact integers,
// and positive definiteness is decided by fraction-free elimination. Overflow in a 128-bit multiplication aborts the program.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;
typedef long long ll;
typedef __int128 LL;
int N, F, CUT, NT, RULE;
ll tn, td;
vector<vector<int>> pmap;
struct Ch {
  unsigned char T;
  unsigned short S;
};
struct St {
  int n;
  int P[16];
  int adj[16];
  unsigned ex;
  vector<Ch> ch;
};
atomic<ll> nodes(0), closed(0), dropped(0), leaves(0), maxP(0), unver(0);
mutex mu;
map<string, int> lm;
static inline LL mul(LL a, LL b) {
  LL r;
  if (__builtin_mul_overflow(a, b, &r)) {
    fprintf(stderr, "overflow\n");
    abort();
  }
  return r;
}
bool pd(int n, const int* P, const int* adj) {
  ll A[6][16];
  for (int i = 0; i < N; i++)
    for (int j = 0; j < n; j++) A[i][j] = P[j] >> i & 1;
  int piv[6], r = 0;
  ll d = 1;
  int isp = 0;
  for (int c = 0; c < n && r < N; c++) {
    int k = r;
    while (k < N && !A[k][c]) k++;
    if (k == N) continue;
    if (k != r)
      for (int j = 0; j < n; j++) swap(A[k][j], A[r][j]);
    ll p = A[r][c];
    for (int i = 0; i < N; i++)
      if (i != r) {
        ll q = A[i][c];
        for (int j = 0; j < n; j++) A[i][j] = (A[i][j] * p - q * A[r][j]) / d;
      }
    d = p;
    piv[r] = c;
    isp |= 1 << c;
    r++;
  }
  ll Z[16][16];
  int m = 0;
  for (int c = 0; c < n; c++)
    if (!(isp >> c & 1)) {
      ll* z = Z[m++];
      for (int j = 0; j < n; j++) z[j] = 0;
      z[c] = d;
      for (int i = 0; i < r; i++) z[piv[i]] = -A[i][c];
      ll g = 0;
      for (int j = 0; j < n; j++) g = __gcd(g, llabs(z[j]));
      for (int j = 0; j < n; j++) z[j] /= g;
      for (int i = 0; i < N; i++) {
        ll s = 0;
        for (int j = 0; j < n; j++)
          if (P[j] >> i & 1) s += z[j];
        if (s) abort();
      }
    }
  LL M[16][16];
  for (int a = 0; a < m; a++) {
    ll w[16];
    for (int i = 0; i < n; i++) {
      w[i] = 0;
      for (int j = 0; j < n; j++)
        if (adj[i] >> j & 1) w[i] += Z[a][j];
    }
    for (int b = 0; b < m; b++) {
      ll s = 0;
      for (int i = 0; i < n; i++) s += w[i] * Z[b][i];
      M[a][b] = s;
    }
  }
  LL prev = 1;
  for (int k = 0; k < m; k++) {
    if (M[k][k] <= 0) return false;
    for (int i = k + 1; i < m; i++)
      for (int j = k + 1; j < m; j++) M[i][j] = (mul(M[i][j], M[k][k]) - mul(M[i][k], M[k][j])) / prev;
    prev = M[k][k];
  }
  return true;
}
bool admissible(const St& s, int T, int S) {
  int n = s.n;
  for (int i = 0; i < n; i++)
    if ((s.P[i] | T) == F && !(S >> i & 1)) return false;
  // independent set through T with full union
  int stk[4096][3], top = 0;
  stk[top][0] = 0;
  stk[top][1] = T;
  stk[top++][2] = S;  // next index, union, blocked
  while (top) {
    top--;
    int a = stk[top][0], u = stk[top][1], b = stk[top][2];
    if (u == F) return false;
    for (int k = a; k < n; k++)
      if (!(b >> k & 1)) {
        stk[top][0] = k + 1;
        stk[top][1] = u | s.P[k];
        stk[top++][2] = b | s.adj[k];
        if (top > 4000) abort();
      }
  }
  int P[16], adj[16];
  for (int i = 0; i < n; i++) {
    P[i] = s.P[i];
    adj[i] = s.adj[i] | ((S >> i & 1) << n);
  }
  P[n] = T;
  adj[n] = S;
  if (CUT)
    for (int i = 0; i <= n; i++)
      for (int j = 0; j < i; j++)
        if (!(P[i] & P[j]) && !(adj[i] >> j & 1) && (adj[i] & adj[j])) return false;
  return pd(n + 1, P, adj);
}
// min sum lambda over columns: lambda_i, x_p, x_(T,S); equalities. Float simplex proposes basis; dual recomputed and checked
// exactly.
bool closes(const St& s, vector<double>& wT, double& own) {
  int n = s.n, m = N + n, nc = N + n + s.ch.size();
  auto col = [&](int j, int* c) {
    for (int i = 0; i < m; i++) c[i] = 0;
    if (j < N) {
      for (int p = 0; p < n; p++)
        if (s.P[p] >> j & 1) c[N + p] = -1;
    } else {
      int T, S;
      if (j < N + n) {
        T = s.P[j - N];
        S = s.adj[j - N];
      } else {
        T = s.ch[j - N - n].T;
        S = s.ch[j - N - n].S;
      }
      for (int i = 0; i < N; i++) c[i] = T >> i & 1;
      for (int p = 0; p < n; p++) c[N + p] = S >> p & 1;
    }
  };
  int W = nc + m + 1;
  vector<double> T((m + 1) * W, 0);
  auto t = [&](int i, int j) -> double& { return T[(size_t)i * W + j]; };
  int c[32];
  const int BM = 64;
  vector<int> B(m);
  for (int j = 0; j < nc; j++) {
    col(j, c);
    for (int i = 0; i < m; i++) {
      t(i, j) = c[i];
      t(m, j) -= BM * c[i];
    }
    if (j < N) t(m, j) += 1;
  }
  for (int i = 0; i < m; i++) {
    t(i, nc + i) = 1;
    t(i, W - 1) = (i < N ? 1 : 0) + 1e-7 * (1 + (i * 37 % 11) * 0.31);
    t(m, W - 1) -= BM * t(i, W - 1);
    B[i] = nc + i;
  }
  int it = 0;
  for (; it < 3000; it++) {
    int e = -1;
    double b = -1e-9;
    double* rm = &t(m, 0);
    for (int j = 0; j < nc; j++)
      if (rm[j] < b) {
        b = rm[j];
        e = j;
      }
    if (e < 0) break;
    int l = -1;
    double br = 1e100;
    for (int i = 0; i < m; i++)
      if (t(i, e) > 1e-9) {
        double q = t(i, W - 1) / t(i, e);
        if (q < br) {
          br = q;
          l = i;
        }
      }
    if (l < 0) break;
    double pv = t(l, e);
    double* rl = &t(l, 0);
    for (int j = 0; j < W; j++) rl[j] /= pv;
    for (int i = 0; i <= m; i++)
      if (i != l && t(i, e) != 0) {
        double q = t(i, e);
        double* ri = &t(i, 0);
        for (int j = 0; j < W; j++) ri[j] -= q * rl[j];
      }
    B[l] = e;
  }
  if (-t(m, W - 1) >= (double)tn / td - 1e-5) {  // exact: B^T y = c_B
    vector<vector<LL>> K(m, vector<LL>(m + 1));
    for (int i = 0; i < m; i++) {
      if (B[i] >= nc) {
        K[i][B[i] - nc] = 1;
        K[i][m] = BM;
      } else {
        col(B[i], c);
        for (int r = 0; r < m; r++) K[i][r] = c[r];
        K[i][m] = B[i] < N;
      }
    }
    LL pr = 1;
    bool ok = true;
    for (int k = 0; k < m && ok; k++) {
      int q = k;
      while (q < m && K[q][k] == 0) q++;
      if (q == m) {
        ok = false;
        break;
      }
      swap(K[q], K[k]);
      for (int i = 0; i < m; i++)
        if (i != k) {
          LL f = K[i][k];
          for (int j = 0; j <= m; j++) K[i][j] = (mul(K[i][j], K[k][k]) - mul(f, K[k][j])) / pr;
        }
      pr = K[k][k];
    }
    if (ok) {
      LL den = pr;
      vector<LL> y(m);
      for (int i = 0; i < m; i++) y[i] = K[i][m];
      if (den < 0) {
        den = -den;
        for (auto& v : y) v = -v;
      }
      LL ob = 0;
      for (int i = 0; i < N; i++) ob += y[i];
      bool g = mul(ob, td) >= mul(den, tn);
      for (int j = 0; j < nc && g; j++) {
        col(j, c);
        LL z = 0;
        for (int i = 0; i < m; i++) z += c[i] * y[i];
        if (z > (j < N ? den : 0)) g = false;
      }
      if (g) return true;
    }
    unver++;
  }
  wT.assign(F + 1, 0);
  own = 0;
  for (int i = 0; i < m; i++)
    if (B[i] >= N + n && B[i] < nc)
      wT[s.ch[B[i] - N - n].T] += t(i, W - 1);
    else if (B[i] >= nc && t(i, W - 1) > 1e-4)
      own = 1;
  return false;
}
void process(const St& s, vector<St>& out) {
  nodes++;
  ll mx = maxP;
  while (s.n > mx && !maxP.compare_exchange_weak(mx, s.n));
  vector<double> w;
  double art;
  if (closes(s, w, art)) {
    closed++;
    return;
  }
  vector<int> cnt(F + 1, 0);
  for (auto& c : s.ch) cnt[c.T]++;
  int T = -1;
  double best = 0;
  for (int t = 1; t < F; t++)
    if (cnt[t] && w[t] > 1e-5) {
      double v = RULE ? w[t] / (1 + cnt[t]) : w[t];
      if (v > best) {
        best = v;
        T = t;
      }
    }
  if (T < 0 && art > 0) {
    for (int t = 1; t < F; t++)
      if (cnt[t]) {
        T = t;
        break;
      }
  }
  if (T < 0) {
    leaves++;
    lock_guard<mutex> g(mu);
    string z;
    char b[40];
    for (int i = 0; i < s.n; i++) {
      sprintf(b, "%d:%d ", s.P[i], s.adj[i]);
      z += b;
    }
    lm[z]++;
    return;
  }
  St a = s;
  for (auto& m : pmap) {
    bool ok = true;
    int im[16];
    for (int i = 0; i < s.n && ok; i++) {
      im[i] = -1;
      for (int j = 0; j < s.n; j++)
        if (s.P[j] == m[s.P[i]]) im[i] = j;
      if (im[i] < 0) ok = false;
    }
    for (int i = 0; i < s.n && ok; i++)
      for (int j = 0; j < i; j++)
        if ((s.adj[i] >> j & 1) != (s.adj[im[i]] >> im[j] & 1)) ok = false;
    for (int t = 1; t < F && ok; t++)
      if ((s.ex >> t & 1) != (s.ex >> m[t] & 1)) ok = false;
    if (ok) a.ex |= 1u << m[T];
  }
  a.ch.clear();
  for (auto& c : s.ch)
    if (!(a.ex >> c.T & 1)) a.ch.push_back(c);
  out.push_back(a);
  for (auto& c : s.ch)
    if (c.T == T) {
      St q;
      q.n = s.n + 1;
      if (q.n > 15) abort();
      for (int i = 0; i < s.n; i++) {
        q.P[i] = s.P[i];
        q.adj[i] = s.adj[i] | ((c.S >> i & 1) << s.n);
      }
      q.P[s.n] = T;
      q.adj[s.n] = c.S;
      q.ex = s.ex;
      for (auto& d : s.ch)
        if (d.T != T)
          for (int e = 0; e < 2; e++) {
            int S = d.S | (e << s.n);
            if (admissible(q, d.T, S))
              q.ch.push_back({d.T, (unsigned short)S});
            else
              dropped++;
          }
      out.push_back(move(q));
    }
}
int main(int c, char** v) {
  if (c < 4) {
    fprintf(stderr, "usage: search N num den [lemma5 0/1] [rule 0/1]\n");
    return 2;
  }
  N = atoi(v[1]);
  tn = atoll(v[2]);
  td = atoll(v[3]);
  CUT = c > 4 ? atoi(v[4]) : 0;
  RULE = c > 5 ? atoi(v[5]) : 1;
  NT = max(1u, thread::hardware_concurrency());
  F = (1 << N) - 1;
  vector<int> p(N);
  iota(p.begin(), p.end(), 0);
  do {
    vector<int> m(F + 1, 0);
    for (int t = 0; t <= F; t++)
      for (int i = 0; i < N; i++)
        if (t >> i & 1) m[t] |= 1 << p[i];
    pmap.push_back(m);
  } while (next_permutation(p.begin(), p.end()));
  St r;
  r.n = 0;
  r.ex = 0;
  for (int t = 1; t < F; t++) r.ch.push_back({(unsigned char)t, 0});
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  vector<St> q{r};
  while (!q.empty() && q.size() < 3000) {
    vector<St> o;
    for (auto& s : q) process(s, o);
    q.swap(o);
  }
  atomic<size_t> ix(0);
  vector<thread> th;
  for (int t = 0; t < NT; t++)
    th.emplace_back([&] {
      for (;;) {
        size_t i = ix++;
        if (i >= q.size()) return;
        vector<St> st{q[i]};
        while (!st.empty()) {
          St s = move(st.back());
          st.pop_back();
          process(s, st);
        }
      }
    });
  for (auto& t : th) t.join();
  printf(
      "N=%d, 2Q >= %lld/%lld, Lemma 5 %s: states %lld, closed by certificate %lld, most types in a state %lld, failed exact "
      "checks %lld, open %lld, %.1f s\n",
      N, tn, td, CUT ? "used" : "not used", (ll)nodes, (ll)closed, (ll)maxP, (ll)unver, (ll)leaves, el());
  int k = 0;
  for (auto& l : lm)
    if (k++ < 8) printf("  open state (type:neighbour mask) %s\n", l.first.c_str());
  printf(leaves ? "NOT PROVED\n" : "CLOSED\n");
  return leaves ? 1 : 0;
}

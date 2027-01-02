// real.cpp STATE n seed: sets A+Q with no good five points, Q from the crossings of the live places and of the paid lines. With goal |A+Q|-1 the elimination must not remove a point of Q, at any step.
// The paid lines cost what they cost in the program; the crossings on them are in Q, but not in the list of live places
#include "common.h"
int main(int c, char **v) {
  if (!load(v[1])) {
    puts("bad input");
    return 2;
  }
  int n = atoi(v[2]);
  mt19937 g(c > 3 ? atoi(v[3]) : 1);
  // as in the program: a crossing on a paid line is no live place; it is counted with the line
  auto onPaid = [&](const Item &t) {
    for (int s : LCU)
      if (!SCV[s].t && t.kind == 1 && mkq(SCV[s].c2, 2) == t.X) return true;
    return false;
  };
  for (auto &e : E) e.J = 0;
  NT = 1;
  NX0.assign(1, 0);
  NYV.push_back({0, {}});
  NID.assign(E.size(), 0);
  NV.clear();
  vector<LE> L;
  for (size_t i = 0; i < E.size(); i++)
    for (int s : {1, -1}) L.push_back({&E[i].t, s, (int)i, -1, 0, E[i].w});
  vector<int> cr;
  for (size_t i = 0; i < L.size(); i++)
    if (L[i].t->kind == 1) cr.push_back(i);
  int bad = 0, tests = 0;
  map<int, int> H, G;
  vector<LE> L1;
  for (auto &l : L)
    if (l.t->kind == 1 && !onPaid(*l.t)) L1.push_back(l);
  long npl = 0;
  for (int it = 0; it < n; it++) {
    vector<PL> S;
    for (int i = 0; i < 5; i++) S.push_back({(LD)A[i], 0});
    vector<int> q;
    shuffle(cr.begin(), cr.end(), g);
    if (it % 2) stable_partition(cr.begin() + 1, cr.end(), [&](int i) { return onPaid(*L[i].t); }); /* many points on the paid lines */
    for (int i : cr) {
      const Item &t = *L[i].t;
      PL z = {(LD)t.X.n / t.X.d, L[i].s * sqrtl((LD)t.H.n / t.H.d)};
      int m = S.size();
      bool ok = true;
      PL w[5];
      w[4] = z;
      for (int a = 0; a < m && ok; a++)
        for (int b = 0; b < a && ok; b++)
          for (int d = 0; d < b && ok; d++)
            for (int e = 0; e < d; e++) {
              w[0] = S[a];
              w[1] = S[b];
              w[2] = S[d];
              w[3] = S[e];
              if (gd5(w)) {
                ok = false;
                break;
              }
            }
      if (ok) {
        S.push_back(z);
        q.push_back(i);
      }
    }
    H[S.size()]++;
    auto inQ = [&](const LE &l) {
      for (int i : q)
        if (L[i].t == l.t && L[i].s == l.s) return true;
      return false;
    };
    // the live set: Q and 150 other crossings; paid lines count as in the program
    int den = vector<int>{1000000, 40, 15, 6, 3}[it % 5];
    vector<LE> K;
    for (auto &l : L1)
      if (inQ(l) || g() % den == 0) K.push_back(l);
    TRK.clear();
    vector<int> q1; /* the points of Q that are live places */
    for (int i : q)
      if (!onPaid(*L[i].t)) q1.push_back(i), TRK.push_back({L[i].t, L[i].s});
    npl += q.size() - q1.size();
    for (int r = 0; r < 2 && r < (int)q1.size(); r++) {
      vector<LE> X = {L[q1[g() % q1.size()]]};
      tests++;
      if (nested(X, K, (int)S.size() - 1, 2)) {
        bad++;
        printf("DROPPED: set of %zu points, y (%.5f,%.5f)\n", S.size(), X[0].t->x.c, X[0].t->y.c);
      }
    }
  }
  printf("real sets A %lld%lld%lld%lld%lld: %d tests, %d wrongly dropped; set sizes", A[0], A[1], A[2], A[3], A[4], tests, bad);
  for (auto &x : H) printf(" %d:%d", x.first, x.second);
  printf("; points on paid lines %ld; places of a real set removed: %ld\n", npl, TRKBAD);
  return bad > 0 || TRKBAD > 0;
}

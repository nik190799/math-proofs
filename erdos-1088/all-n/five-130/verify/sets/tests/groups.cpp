// groups.cpp STATE NX n seed: brute force for Lemma 20: admissible sets in the groups of the paid circles never have more points than the bound
#include "common.h"
int main(int c, char **v) {
  if (!load(v[1]) || !loadNX(v[2])) {
    puts("bad input");
    return 2;
  }
  int n = atoi(v[3]);
  mt19937_64 g(c > 4 ? atoi(v[4]) : 1);
  vector<PL> P0;
  for (int i = 0; i < 5; i++) P0.push_back({(LD)A[i], 0});
  RDP.assign(XP.size(), DLG);
  vector<char> dead(E.size(), 0);
  capCircles(dead, 4);
  auto good5 = [&](vector<PL> w) { return gd(w, 1e-13L); };
  setA();
  GEN = true;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) gc[i][j] = (int)llabs(A[i] - A[j]);
  NB = 5;
  baseTR();
  // all groups (circle s, crossing b) of Lemma C on circles with a cap of Lemma K
  vector<pair<int, int>> GR;
  map<int, int> CC;
  for (auto &x : CAPK)
    for (size_t b = 0; b < XP.size(); b++)
      if (cf2(x.first, b) < 1e-9) {
        int k = capC(x.first, b, DLG);
        if (k < 100) {
          int key = b + 1000 * (x.first + 1);
          GR.push_back({x.first, (int)b});
          CC[key] = k;
          EI e;
          e.pb = key;
          e.cap = k;
          E.push_back(e);
        }
      }
  PIX.clear();
  buildXPX();
  printf("circles with a cap %zu, groups %zu\n", CAPK.size(), GR.size());
  // all z with no good five T4+z, T4 a good four of P (first four fours give the candidates)
  auto places = [&](const vector<PL> &P, vector<CL> extra) {
    vector<array<int, 4>> F4;
    int N = P.size();
    for (int a = 0; a < N; a++)
      for (int b = 0; b < a; b++)
        for (int d = 0; d < b; d++)
          for (int e = 0; e < d; e++)
            if (gd({P[a], P[b], P[d], P[e]}, 1e-9L)) F4.push_back({a, b, d, e});
    vector<PL> Z;
    if (F4.empty()) return Z;
    auto crv = [&](array<int, 4> f) {
      vector<CL> o;
      for (int a = 0; a < 4; a++)
        for (int e = 0; e < a; e++) {
          PL p = P[f[a]], q = P[f[e]];
          LD A_ = q.x - p.x, B_ = q.y - p.y;
          o.push_back({0, A_, B_, (A_ * (q.x + p.x) + B_ * (q.y + p.y)) / 2});
          for (int z = 0; z < 4; z++) o.push_back({1, P[f[z]].x, P[f[z]].y, d2(p, q)});
        }
      return o;
    };
    for (size_t k = 0; k < F4.size() && k < 12; k++) {
      auto C = crv(F4[k]);
      for (auto &p : extra)
        for (auto &q : C) {
          PL o[2];
          int m = XX(p, q, o);
          for (int e = 0; e < m; e++) {
            PL z = o[e];
            if (fabsl(z.y) < 1e-6L) continue;
            bool ok = true;
            for (auto &r : P)
              if (d2(r, z) < 1e-14L) ok = false;
            for (auto &h : F4)
              if (ok && good5({P[h[0]], P[h[1]], P[h[2]], P[h[3]], z})) ok = false;
            for (auto &r : Z)
              if (d2(r, z) < 1e-20L) ok = false;
            if (ok) Z.push_back(z);
          }
        }
    }
    return Z;
  };
  long kn = 0, bad = 0, eq = 0;
  map<int, int> H;
  vector<CL> ex;
  for (auto &x : CAPK) {
    const SC_ &K = SCV[x.first];
    ex.push_back({1, K.c2 / 2.L, 0, (LD)K.r * K.r});
  }
  auto group = [&](PL z, int &key) -> bool {
    auto o = onSp(z);
    if (o.size() != 1 || !CAPK.count(o[0])) return false;
    for (size_t b = 0; b < XP.size(); b++)
      if (cf2(o[0], b) < 1e-9 && hypotl(z.x - XP[b][0], fabsl(z.y) - XP[b][1]) <= (LD)DLG) {
        key = b + 1000 * (o[0] + 1);
        return CC.count(key) > 0;
      }
    return false;
  };
  for (int it = 0; it < n; it++) {
    auto q = GR[g() % GR.size()];
    const SC_ &K = SCV[q.first];
    LD f = atan2l(XP[q.second][1], XP[q.second][0] - K.c2 / 2.L), h = (2 * U01(g) - 1) * DLG * .99L / K.r * (g() % 2 ? 1 : .1L);
    PL y = {K.c2 / 2.L + K.r * cosl(f + h), K.r * sinl(f + h)};
    int k0;
    if (!group(y, k0)) continue;
    vector<PL> P = P0;
    P.push_back(y);
    auto Z = places(P, ex);
    vector<PL> Q;
    vector<int> key;
    for (auto &z : Z) {
      int k;
      if (group(z, k)) {
        Q.push_back(z);
        key.push_back(k);
      }
    }
    auto fits = [&](const vector<PL> &S, PL z) {
      int m = S.size();
      for (int a = 0; a < m; a++)
        for (int b = 0; b < a; b++)
          for (int d = 0; d < b; d++)
            for (int e = 0; e < d; e++)
              if (good5({S[a], S[b], S[d], S[e], z})) return false;
      return true;
    };
    int best = 0;
    vector<int> I;
    function<void(vector<PL> &, size_t)> go = [&](vector<PL> &S, size_t i) {
      int m = S.size() - 5;
      set<array<int, 3>> G{{k0, 1, CC[k0]}};
      for (int j : I) G.insert({key[j], Q[j].y > 0 ? 1 : -1, CC[key[j]]});
      int p = pgroups(G);
#ifdef DAMAGE_P
      p -= DAMAGE_P;
#endif
      kn++;
      if (m > p) {
        bad++;
        if (bad < 4) printf("PGROUPS FAILS: %d points, bound %d\n", m, p);
      }
      eq += m == p;
      best = max(best, m);
      for (size_t j = i; j < Q.size(); j++)
        if (fits(S, Q[j])) {
          S.push_back(Q[j]);
          I.push_back(j);
          go(S, j + 1);
          I.pop_back();
          S.pop_back();
        }
    };
    vector<PL> S = P;
    if (Q.size() < 40) go(S, 0);
    H[best]++;
  }
  printf("pgroups: %ld admissible sets, %ld above the bound, %ld equal; largest sets:", kn, bad, eq);
  for (auto &x : H) printf(" %d:%d", x.first, x.second);
  puts("");
  return bad > 0;
}

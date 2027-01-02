// paid.cpp STATE NX n seed: brute force for Lemma 18 (K: largest sets on a paid circle), Lemma 19 (W: no place lost in the cut pieces), Lemma 9 (G: forbidden sets of half integers) and the number J(Y) (J: no admissible choice above it)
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
  map<int, vector<int>> by;
  for (size_t i = 0; i < E.size(); i++)
    if (E[i].w) by[E[i].t.cu].push_back(i);
  vector<int> cu;
  for (auto &x : by) cu.push_back(x.first);
  map<int, vector<const Item *>> pc;
  for (auto &e : E)
    if (e.w) pc[e.t.cu].push_back(&e.t);
  auto good5 = [&](vector<PL> w) { return gd(w, 1e-13L); };
  auto inP = [&](PL z, int s) {
    for (auto p : pc[s]) {
      LD y = fabsl(z.y);
      if (z.x >= p->x.l && z.x <= p->x.h && y >= p->y.l && y <= p->y.h) return true;
    }
    return false;
  };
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
  auto nogood = [&](const vector<PL> &S, PL z) {
    int m = S.size();
    for (int a = 0; a < m; a++)
      for (int b = 0; b < a; b++)
        for (int d = 0; d < b; d++)
          for (int e = 0; e < d; e++)
            if (good5({S[a], S[b], S[d], S[e], z})) return false;
    return true;
  };
  long kn = 0, kbad = 0, wn = 0, wbad = 0;
  map<int, int> H;
  int sharp = 0;
  for (int it = 0; it < n; it++) {
    int s = cu[g() % cu.size()], id = by[s][g() % by[s].size()];
    LE z{&E[id].t, 1, id, -1, 0, true};
    if (g() % 2)
      for (int k = 0; k < 9; k++) {
        vector<LE> h;
        halves(z, h);
        z = h[g() % 2];
      } /* a leaf */
    PL y;
    LD e0, e1;
    if (g() % 3 == 0) { /* near a crossing of K */
    }
    if (!rndPt(*z.t, g, y, e0, e1)) {
      POOL.clear();
      continue;
    }
    const SC_ &K = SCV[s];
    vector<PL> P = P0;
    P.push_back(y);
    auto Z = places(P, {{1, K.c2 / 2.L, 0, (LD)K.r * K.r}});
    vector<PL> Q;
    for (auto &q : Z)
      if (onSp(q).size() == 1 && inP(q, s)) Q.push_back(q);
    // exact largest extension
    size_t best = 1;
    function<void(vector<PL> &, size_t)> go = [&](vector<PL> &S, size_t i) {
      best = max(best, S.size() - 5);
      for (size_t j = i; j < Q.size(); j++)
        if (nogood(S, Q[j])) {
          S.push_back(Q[j]);
          go(S, j + 1);
          S.pop_back();
        }
    };
    vector<PL> S = P;
    if (Q.size() < 26) go(S, 0);
    kn++;
    H[best]++;
    int cap = CAPK.count(s) ? CAPK[s] : wcost(s), b = capAt(z, pc[s], 0);
    if ((int)best > cap || (int)best > b) {
      kbad++;
      printf("LEMMA K FAILS circle %d y (%.9Lg,%.9Lg): %zu points, cap %d leaf %d\n", s, y.x, y.y, best, cap, b);
    }
    sharp += (int)best == b;
    POOL.clear();
  }
  printf("K: %ld points, %ld failures, largest sets found:", kn, kbad);
  for (auto &x : H) printf(" %d:%d", x.first, x.second);
  printf("; equal to the leaf bound %d times\n", sharp);
  {
    for (auto &e : E) e.J = 0;
    vector<LE> L;
    for (size_t i = 0; i < E.size(); i++)
      if (E[i].w)
        for (int s : {1, -1}) L.push_back({&E[i].t, s, (int)i, -1, 0, true});
    long cut = 0, all = 0;
    for (int it = 0; it < n; it++) {
      int id = g() % 5 == 0 ? -1 : by[cu[g() % cu.size()]][0];
      if (id < 0) {
        do id = g() % E.size();
        while (E[id].t.kind != 1);
      } else
        id = by[E[id].t.cu][g() % by[E[id].t.cu].size()];
      LE y{&E[id].t, 1, id, -1, 0, E[id].w};
      PL q;
      LD a, b;
      if (!rndPt(*y.t, g, q, a, b)) continue;
      vector<LE> al;
      NT = 1;
      bound3({y}, L, &al, 100000);
      vector<PL> P = P0;
      P.push_back(q);
      all += L.size();
      cut += al.size();
      for (int s : cu) {
        const SC_ &K = SCV[s];
        for (auto &z : places(P, {{1, K.c2 / 2.L, 0, (LD)K.r * K.r}})) {
          if (onSp(z).size() != 1 || !inP(z, s)) continue;
          wn++;
          bool f = false;
          for (auto &l : al)
            if (l.t->cu == s && (l.s > 0) == (z.y > 0)) {
              LD yy = fabsl(z.y);
              if (z.x >= l.t->x.l - 1e-13L && z.x <= l.t->x.h + 1e-13L && yy >= l.t->y.l - 1e-13L && yy <= l.t->y.h + 1e-13L) {
                f = true;
                break;
              }
            }
#ifdef DAMAGE_W
          if (wn % 50 == 0) f = false;
#endif
          if (!f) {
            wbad++;
            if (wbad < 5) printf("CUT PIECE LOST circle %d z (%.9Lg,%.9Lg) y (%.9Lg,%.9Lg)\n", s, z.x, z.y, q.x, q.y);
          }
        }
      }
      POOL.clear();
    }
    printf("W: %ld places on paid circles, %ld lost; pieces kept %ld of %ld\n", wn, wbad, cut, all);
  }
  long gn = 0, gbad = 0;
  for (int it = 0; it < n; it++) {
    vector<int> hs;
    PL y{0, 0};
    int k = g() % 3;
    if (k) {
      int id = g() % E.size();
      while (E[id].t.kind != 1 && g() % 4) id = g() % E.size();
      LD a, b;
      if (!rndPt(E[id].t, g, y, a, b)) continue;
      hs.push_back(hid(id));
    }
    auto &F = gol(hs);
    if (F.empty()) continue;
    U32 m = F[g() % F.size()];
    vector<PL> S = P0;
    if (k) S.push_back(y);
    int base = S.size();
    for (size_t q = 0; q < GM.size() && q < 32; q++)
      if (m >> q & 1) {
        LD a = 6.283185307179586L * U01(g), r = g() % 3 ? .125L : .125L * U01(g);
        S.push_back({GM[q] / 2.L + r * cosl(a), r * sinl(a)});
      }
    gn++;
    bool f = false;
    int N = S.size();
    for (int a = 0; a < N && !f; a++)
      for (int b = 0; b < a && !f; b++)
        for (int d = 0; d < b && !f; d++)
          for (int e = 0; e < d && !f; e++)
            for (int h = 0; h < e && !f; h++)
              if (a >= base && gd({S[a], S[b], S[d], S[e], S[h]}, 1e-12L)) f = true;
    if (!f) {
      gbad++;
      if (gbad < 5) printf("LEMMA G FAILS sites %x\n", m);
    }
  }
  printf("G: %ld random sets, %ld without a good five\n", gn, gbad);
  long jn = 0, jbad = 0, jeq = 0;
  for (int it = 0; it < n / 10 + 1; it++) {
    int id = g() % E.size();
    vector<int> ids{id};
    if (g() % 2) {
      int j = g() % E.size();
      ids.push_back(j);
    }
    int J = nearJ(ids);
    set<int> hs;
    for (int i : ids) hs.insert(hid(i));
    vector<U32> bad = gol({});
    for (int h : hs) {
      auto &x = gol({h});
      bad.insert(bad.end(), x.begin(), x.end());
    }
    vector<int> hv(hs.begin(), hs.end());
    if (hv.size() == 2) {
      auto &x = gol(hv);
      bad.insert(bad.end(), x.begin(), x.end());
    }
    M128 K = 0;
    vector<M128> X = NX0;
    for (int i : ids) {
      const NY &y = NYV[NID[i]];
      K |= y.kill;
      for (auto &p : y.p) X[p.first] |= (M128)1 << p.second, X[p.second] |= (M128)1 << p.first;
    }
    int top = 0;
    for (int r = 0; r < 400; r++) {
      vector<int> o;
      for (size_t i = 0; i < NV.size(); i++)
        if (!(NV[i].m & K)) o.push_back(i);
      shuffle(o.begin(), o.end(), g);
      if (r % 2) stable_sort(o.begin(), o.end(), [&](int a, int b) { return NV[a].k > NV[b].k; });
      M128 F = 0, M = 0;
      U32 G_ = 0;
      set<int> gr;
      int w = 0;
      for (int i : o) {
        if (gr.count(NV[i].g) || (NV[i].m & F)) continue;
        U32 q = GM[NV[i].g] != 999 ? G_ | 1u << NV[i].g : G_;
        bool b = false;
        for (U32 x : bad)
          if (!(x & ~q)) {
            b = true;
            break;
          }
        if (b) continue;
        gr.insert(NV[i].g);
        G_ = q;
        w += NV[i].k;
        for (int a = 0; a < NT; a++)
          if (NV[i].m >> a & 1) F |= X[a];
      }
      top = max(top, w);
    }
    jn++;
    if (top > J) {
      jbad++;
      printf("J WRONG %d > %d\n", top, J);
    }
    jeq += top == J;
  }
  printf("J: %ld cases, %ld above the bound, reached by random search %ld times\n", jn, jbad, jeq);
  return kbad || wbad || gbad || jbad;
}

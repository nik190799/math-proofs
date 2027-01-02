// base.cpp STATE n seed k: base A + k (2 or 3) further points at random exact places. (1) Good sets of the base are good. (2) Every place of a live item is found alive, and every place on a paid curve is counted. (3) Compatible places are never called incompatible. Exit 1 on any mistake.
#include "common.h"
int main(int c, char **v) {
  if (!load(v[1])) {
    puts("bad input");
    return 2;
  }
  int n = atoi(v[2]);
  mt19937_64 g(c > 3 ? atoi(v[3]) : 1);
  int ne = c > 4 ? atoi(v[4]) : 2;
  vector<int> by[4];
  for (size_t i = 0; i < E.size(); i++) by[E[i].w ? 3 : E[i].t.kind].push_back(i);
  long ny = 0, nz = 0, inl = 0, mis = 0, wl = 0, wm = 0, cp = 0, wr = 0, un = 0, ng = 0, ns = 0, nb = 0, bd = 0, wx = 0;
  for (int it = 0; it < n; it++) {
    vector<LE> X;
    vector<PL> P;
    for (int i = 0; i < 5; i++) P.push_back({(LD)A[i], 0});
    LD ev[3] = {0, 0, 0};
    int sy = 0;
    bool ok = true;
    string ks;
    for (int e = 0; e < ne; e++) {
      int k = g() % 3 ? 1 : g() % 4;
      if (by[k].empty()) k = 1;
      int id = by[k][g() % by[k].size()];
      if (e && g() % 2 && !by[3].empty()) id = by[3][g() % by[3].size()];
      LE x{&E[id].t, g() % 2 ? 1 : -1, id, -1, 0, E[id].w};
      if (e && x.t->kind == 0 && g() % 2) {
        vector<LE> h;
        halves(x, h);
        x = h[g() % 2];
      }
      PL y;
      LD e0, e1;
      if (!rndPt(*x.t, g, y, e0, e1)) {
        ok = false;
        break;
      }
      bool sp = false;
      if (e && x.t->kind == 0 && SCV[x.t->cu].t &&
          g() % 3) { /* z on its circle with |z t'|=|y t| exactly (y an earlier extra point), in any live cell of this circle */
        int t = g() % 5, w = g() % 5;
        PL f = P[5 + g() % e];
        const SC_ &K = SCV[x.t->cu];
        CL q = {1, (LD)A[w], 0, d2(f, P[t])};
        if (g() % 3 == 0) q = {1, f.x, x.s * f.y, (LD)(A[t] - A[w]) * (A[t] - A[w])};
        PL o[2];
        int nn = XX({1, K.c2 / 2.L, 0, (LD)K.r * K.r}, q, o);
        if (nn == 2)
          for (int z = 0; z < 2 && !sp; z++)
            if (o[z].y > 1e-3L) {
              LD c0 = (o[z].x - K.c2 / 2.L) / K.r;
              LD u1 = c0 >= 0 ? o[z].y / K.r / (1 + c0) : 2 - o[z].y / K.r / (1 - c0), u2 = o[z].y / K.r / (1 + c0);
              for (size_t i = 0; i < E.size(); i++) {
                const Item &T = E[i].t;
                if (T.kind != 0 || T.cu != x.t->cu) continue;
                LD h = hiU(T), u = h != T.u1 ? u2 : u1;
                if (u <= T.u0 || u >= h) continue;
                if (onSp(o[z]).size() != 1) break;
                x.t = &T;
                x.id = i;
                x.w = E[i].w;
                y = o[z];
                e0 = (u - (T.u0 + h) / 2) / ((h - (LD)T.u0) / 2);
                sp = true;
                ns++;
                break;
              }
            }
        if (!sp && nn < 0) ok = false;
      }
      if (x.s < 0) y.y = -y.y;
      if (x.t->kind == 0) {
        if (sy < 3) ev[sy] = e0;
        sy++;
      } else if (x.t->kind == 2 && sy < 2) {
        ev[sy] = e0;
        ev[sy + 1] = e1;
        sy += 2;
      }
      for (auto &q : P)
        if (d2(q, y) < 1e-16L) ok = false;
      X.push_back(x);
      P.push_back(y);
      ks += to_string(x.t->kind);
    }
    if (!ok) continue;
    mkBase(X);
    int N = P.size();
    ny++;
    nb += F.size();
    for (auto &f : F) {
      ng++;
      if (!gd({P[f.v[0]], P[f.v[1]], P[f.v[2]], P[f.v[3]]}, 1e-14L)) bd++;
    }
    for (auto &t : TR) {
      ng++;
      if (!gd({P[t.v[0]], P[t.v[1]], P[t.v[2]]}, 1e-14L)) bd++;
    }
    if (F.size() < 2) continue;
    vector<vector<CL>> CC;
    for (auto &f : F) {
      vector<CL> o;
      for (int a = 0; a < 4; a++)
        for (int e = 0; e < a; e++) {
          PL p = P[f.v[a]], q = P[f.v[e]];
          LD A_ = q.x - p.x, B_ = q.y - p.y;
          o.push_back({0, A_, B_, (A_ * (q.x + p.x) + B_ * (q.y + p.y)) / 2});
          for (int z = 0; z < 4; z++) o.push_back({1, P[f.v[z]].x, P[f.v[z]].y, d2(p, q)});
        }
      CC.push_back(o);
    }
    vector<PL> Z;
    auto addz = [&](PL z) {
      if (fabsl(z.y) < 1e-6L) return;
      for (auto &r : P)
        if (d2(r, z) < 1e-14L) return;
      for (auto &h : F)
        if (gd({P[h.v[0]], P[h.v[1]], P[h.v[2]], P[h.v[3]], z}, 1e-13L)) return;
      for (auto &r : Z)
        if (d2(r, z) < 1e-20L) return;
      for (auto &K : SCV) {
        LD f = fabsl(K.t ? d2(z, {K.c2 / 2.L, 0}) / ((LD)K.r * K.r) - 1 : z.x - K.c2 / 2.L);
        if (f > 1e-16L && f < 1e-9L) return;
      } /* too close to a special curve to tell if it lies on it */
      Z.push_back(z);
    };
    for (size_t f = 1; f < CC.size() && f < 4; f++)
      for (auto &p : CC[0])
        for (auto &q : CC[f]) {
          PL o[2];
          int m = XX(p, q, o);
          for (int e = 0; e < m; e++) addz(o[e]);
        }
    for (int i : by[1])
      for (int s : {1, -1}) addz({(LD)E[i].t.X.n / E[i].t.X.d, s * sqrtl((LD)E[i].t.H.n / E[i].t.H.d)});
    vector<It> wv;
    vector<int> wc;
    map<int, bool> full;
    map<int, vector<const Item *>> pc;
    for (auto &e : E)
      if (e.w) pc[e.t.cu].push_back(&e.t);
    map<int, int> unres;
    for (int s : LCU) {
      size_t a = wv.size();
      int r = wallCount(s, pc[s], wv, wc);
      full[s] = wv.size() == a && r >= min(wcost(s), endCost(s, pc[s])) && r > 0;
      unres[s] = r;
    }
    auto in = [&](const It &q, PL z) {
      LD m = 1e-13L * (1 + fabsl(z.x) + fabsl(z.y));
      if (!(z.x >= q.y.x.l - m && z.x <= q.y.x.h + m && z.y >= q.y.y.l - m && z.y <= q.y.y.h + m)) return false;
      auto J = [&](LD x, const I &a) { return fabsl(x - (a.c + a.g[0] * ev[0] + a.g[1] * ev[1] + a.g[2] * ev[2])) <= a.r + 1e-12L * (1 + fabsl(x)); };
      if (!J(z.x, q.y.x) || !J(z.y, q.y.y)) return false;
      for (int k = 0; k < N; k++) {
        LD e = d2(z, P[k]);
        if (!J(e, q.d[k])) return false;
        if (e < q.d[k].l - 1e-12L * (1 + e) || e > q.d[k].h + 1e-12L * (1 + e)) return false;
        if (q.k[k] >= 0) {
          bool some = false;
          for (int a = 0; a < N; a++)
            for (int b = 0; b < a; b++)
              if (gc[a][b] == q.k[k] && fabsl(d2(P[a], P[b]) - e) <= 1e-12L * (e + 1)) some = true;
          if (!some) return false;
        }
      }
      return true;
    };
    vector<vector<pair<It, int>>> W(Z.size());
    for (size_t i = 0; i < Z.size(); i++) {
      PL z = Z[i];
      nz++;
      auto S = onSp(z);
      int s = z.y > 0 ? 1 : -1;
      PL za = {z.x, fabsl(z.y)};
      for (auto &e : E) {
        const Item &u = e.t;
        if (u.kind == 1) {
          if (fabsl((LD)u.X.n / u.X.d - z.x) > 1e-14L || fabsl(sqrtl((LD)u.H.n / u.H.d) - za.y) > 1e-14L) continue;
        } else {
          if (za.x < u.x.l || za.x > u.x.h || za.y < u.y.l || za.y > u.y.h) continue;
          if (u.kind == 0 ? (S.size() != 1 || S[0] != u.cu) : S.size() != 0) continue;
        }
        inl++;
        It q;
        if (!aliveItem(u, s, q)) {
          mis++;
          if (mis < 5) printf("MISSING item kind %d cu %d z (%.9Lg,%.9Lg) base %s\n", u.kind, u.cu, z.x, z.y, ks.c_str());
        } else
          W[i].push_back({q, u.kind == 0 ? u.cu * 2 + (s > 0) : -1});
      }
      for (int c0 : S) { /* a point that lies on a second special curve too is a live place of its own on a circle, but not on a line: there it must be counted with the line */
        if ((S.size() > 1 && SCV[c0].t) || !full.count(c0) || full[c0]) continue;
        if (S.size() > 1) wx++;
        if (SCV[c0].t) {
          bool p = false;
          for (auto &x : pc[c0]) p |= za.x >= x->x.l && za.x <= x->x.h && za.y >= x->y.l && za.y <= x->y.h;
          if (!p) continue;
        }
        wl++;
        bool f = false;
        for (size_t j = 0; j < wv.size(); j++)
          if (in(wv[j], z) && (wc[j] < 0 || wc[j] / 2 == c0)) f = true, W[i].push_back({wv[j], wc[j]});
        if (!f) {
          if (unres[c0] > 0) {
            un++;
            unres[c0]--;
          } else {
            wm++;
            if (getenv("DBG")) {
              printf("base");
              for (auto &q : P) printf(" (%.18Lg,%.18Lg)", q.x, q.y);
              puts("");
              for (size_t j = 0; j < wv.size(); j++)
                if (wc[j] < 0 || wc[j] / 2 == c0) {
                  const It &q = wv[j];
                  LD dx = q.y.x.c - z.x, dy = q.y.y.c - z.y;
                  if (hypotl(dx, dy) < 1e-2L) {
                    printf("  near item d %.3Lg %.3Lg width %.3g %.3g k", dx, dy, q.y.x.h - q.y.x.l, q.y.y.h - q.y.y.l);
                    for (int a = 0; a < N; a++)
                      printf(" %d:%d/%.3Lg", q.k[a], (int)(d2(z, P[a]) >= q.d[a].l && d2(z, P[a]) <= q.d[a].h), d2(z, P[a]) - q.d[a].c);
                    puts("");
                  }
                }
            }
            if (wm < 5) printf("MISSING on paid curve %d z (%.9Lg,%.9Lg) base %s\n", c0, z.x, z.y, ks.c_str());
          }
        }
      }
    }
    auto gg = [&](const It &q) {
      unsigned long long g = 0;
      for (size_t k = 0; k < TR.size(); k++)
        if (tgood(q, TR[k])) g |= 1ull << k;
      return g;
    };
    for (size_t i = 0; i < Z.size(); i++)
      for (size_t j = 0; j < i; j++) {
        if (W[i].empty() || W[j].empty()) continue;
        bool co = true;
        for (int a = 0; a < N && co; a++)
          for (int b = 0; b < a && co; b++)
            for (int d = 0; d < b; d++)
              if (gd({P[a], P[b], P[d], Z[i], Z[j]}, 1e-13L)) {
                co = false;
                break;
              }
        if (!co) continue;
        cp++;
        bool bad = false;
        for (auto &a : W[i])
          for (auto &b : W[j]) bad |= incS(a.first, b.first, gg(a.first), gg(b.first), a.second, b.second);
        if (bad) {
          wr++;
          if (wr < 5) printf("WRONG z (%.9Lg,%.9Lg) w (%.9Lg,%.9Lg) base %s\n", Z[i].x, Z[i].y, Z[j].x, Z[j].y, ks.c_str());
        }
      }
    MULTI = false;
  }
  printf("base A %lld%lld%lld%lld%lld + %d points: bases %ld (%ld with an exact coincidence), good triples/fours %ld false %ld, places %ld, in live "
         "items %ld missing %ld, on paid curves %ld (%ld of them crossings on lines) missing %ld (unresolved %ld), compatible couples %ld wrongly excluded %ld\n",
         A[0], A[1], A[2], A[3], A[4], ne, ny, ns, ng, bd, nz, inl, mis, wl, wx, wm, un, cp, wr);
  return mis || wm || wr || bd;
}

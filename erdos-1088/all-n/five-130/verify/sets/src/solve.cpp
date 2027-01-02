// solve FILE GOAL: FILE = options (lines "O group weight k elements..") and forbidden sets ("F k elements.."). Chooses at most one option per group, so that no forbidden set is contained in the chosen elements; proves that the weight is < GOAL, or prints a choice that reaches GOAL. Integers only.
// Branch and bound. Bound: the groups are put into bundles; for a bundle the joint maximum is found by enumeration, using the forbidden pairs only; the bundle maxima are added.
#include <bits/stdc++.h>
using namespace std;
struct Op {
  int g, w;
  vector<int> e;
};
static vector<Op> O;
static vector<vector<int>> F;
static vector<vector<int>> FE, GO;
static vector<vector<char>> PC;
static vector<int> cnt, sum_, kl, chosen;
static int GOAL;
static long nodes = 0;
static vector<int> sol;
int main(int c, char **v) {
  ifstream f(v[1]);
  GOAL = atoi(v[2]);
  string l;
  map<int, int> gi;
  int ne = 0;
  while (getline(f, l)) {
    stringstream q(l);
    string a;
    q >> a;
    int k, x;
    if (a == "O") {
      Op o;
      q >> o.g >> o.w >> k;
      while (k--) {
        q >> x;
        o.e.push_back(x);
        ne = max(ne, x + 1);
      }
      if (!gi.count(o.g)) {
        int z = gi.size();
        gi[o.g] = z;
      }
      o.g = gi[o.g];
      O.push_back(o);
    } else {
      vector<int> s;
      q >> k;
      while (k--) {
        q >> x;
        s.push_back(x);
        ne = max(ne, x + 1);
      }
      F.push_back(s);
    }
  }
  { // every element belongs to one group, and a forbidden set has at most one element of each group: used in add()
    vector<int> eg(ne, -1);
    for (auto &o : O)
      for (int x : o.e) {
        if (eg[x] >= 0 && eg[x] != o.g) {
          puts("bad input");
          return 2;
        }
        eg[x] = o.g;
      }
    for (auto &s : F) {
      set<int> k;
      for (int x : s)
        if (eg[x] >= 0 && !k.insert(eg[x]).second) {
          puts("bad input");
          return 2;
        }
    }
  }
  int G = gi.size(), n = O.size();
  FE.resize(ne);
  for (size_t i = 0; i < F.size(); i++)
    for (int x : F[i]) FE[x].push_back(i);
  GO.resize(G);
  for (int i = 0; i < n; i++) GO[O[i].g].push_back(i);
  for (auto &g : GO) stable_sort(g.begin(), g.end(), [](int a, int b) { return O[a].w > O[b].w; });
  {
    set<pair<int, int>> P;
    for (auto &s : F)
      if (s.size() == 2) P.insert({s[0], s[1]}), P.insert({s[1], s[0]});
    PC.assign(n, vector<char>(n, 0));
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        if (O[i].g != O[j].g)
          for (int a : O[i].e)
            for (int b : O[j].e)
              if (P.count({a, b})) PC[i][j] = 1;
  }
  cnt.assign(F.size(), 0);
  kl.assign(ne, 0);
  vector<char> el(ne, 0);
  vector<char> done(G, 0);
  // choose element x: every forbidden set with all but one element chosen kills the last one
  auto add = [&](int x, vector<int> &K) {
    el[x] = 1;
    for (int i : FE[x]) {
      cnt[i]++;
      if (cnt[i] == (int)F[i].size() - 1)
        for (int y : F[i])
          if (!el[y]) {
            kl[y]++;
            K.push_back(y);
          }
    }
  };
  auto rem = [&](int x, vector<int> &K) {
    for (int y : K) kl[y]--;
    K.clear();
    for (int i : FE[x]) cnt[i]--;
    el[x] = 0;
  };
  auto av = [&](int i) {
    for (int a : O[i].e)
      if (kl[a]) return false;
    return true;
  };
  auto t0 = clock();
  function<bool(int)> go = [&](int w) -> bool {
    nodes++;
    if (w >= GOAL) {
      sol = chosen;
      return true;
    }
    vector<vector<int>> A(G);
    vector<int> gs;
    int s = 0;
    for (int g = 0; g < G; g++)
      if (!done[g]) {
        for (int i : GO[g])
          if (av(i)) A[g].push_back(i);
        if (A[g].size()) {
          gs.push_back(g);
          s += O[A[g][0]].w;
        }
      }
    if (w + s < GOAL) return false;
    // bundles: groups merged greedily while the joint maximum is smaller than the sum; joint states = list of (weight, chosen options) pruned to all combinations (cap 4000)
    stable_sort(gs.begin(), gs.end(), [&](int a, int b) { return O[A[a][0]].w > O[A[b][0]].w; });
    vector<char> us(G, 0);
    int b = 0;
    for (size_t x = 0; x < gs.size(); x++) {
      int g = gs[x];
      if (us[g]) continue;
      us[g] = 1;
      struct St {
        int w;
        vector<int> o;
      };
      vector<St> S;
      S.push_back({0, {}});
      for (int i : A[g]) S.push_back({O[i].w, {i}});
      int cur = O[A[g][0]].w;
      for (int r = 0; r < 6; r++) {
        int bg = -1, bs = 0;
        int bm = 0;
        for (size_t y = x + 1; y < gs.size(); y++) {
          int h = gs[y];
          if (us[h]) continue;
          int hm = O[A[h][0]].w, m = 0;
          for (auto &z : S) {
            if (z.w + hm <= m) continue;
            int t = 0;
            for (int j : A[h]) {
              bool ok = true;
              for (int k : z.o)
                if (PC[k][j]) {
                  ok = false;
                  break;
                }
              if (ok) {
                t = O[j].w;
                break;
              }
            }
            m = max(m, z.w + t);
          }
          int sv = cur + hm - m;
          if (sv > bs) bs = sv, bg = h, bm = m;
        }
        if (bg < 0 || S.size() * (A[bg].size() + 1) > 20000) break;
        us[bg] = 1;
        vector<St> N;
        for (auto &z : S) {
          N.push_back(z);
          for (int j : A[bg]) {
            bool ok = true;
            for (int k : z.o)
              if (PC[k][j]) {
                ok = false;
                break;
              }
            if (ok) {
              St q = z;
              q.w += O[j].w;
              q.o.push_back(j);
              N.push_back(q);
            }
          }
        }
        S.swap(N);
        cur = bm;
      }
      b += cur;
    }
    if (w + b < GOAL) return false;
    int g = -1;
    double bv = -1;
    for (int x : gs) {
      double q = 0;
      int tot = 0;
      for (int i : A[x]) {
        int k = 0;
        for (int y : gs)
          if (y != x) {
            int a = 0;
            for (int j : A[y])
              if (!PC[i][j]) {
                a = O[j].w;
                break;
              }
            k += O[A[y][0]].w - a;
          }
        q += k;
        tot++;
      }
      q = q / tot * O[A[x][0]].w;
      if (q > bv) bv = q, g = x;
    }
    done[g] = 1;
    for (int i : A[g]) {
      vector<vector<int>> K(O[i].e.size());
      bool ok = true;
      for (size_t a = 0; a < O[i].e.size(); a++) add(O[i].e[a], K[a]);
      chosen.push_back(i);
      bool r = go(w + O[i].w);
      chosen.pop_back();
      for (int a = (int)O[i].e.size() - 1; a >= 0; a--) rem(O[i].e[a], K[a]);
      if (r) return true;
    }
    bool r = go(w);
    done[g] = 0;
    return r;
  };
  bool r = go(0);
  printf("goal %d: %s, nodes %ld, %.1f s\n", GOAL, r ? "REACHED" : "not reachable", nodes, (double)(clock() - t0) / CLOCKS_PER_SEC);
  if (r)
    for (int i : sol) {
      printf("  w %d:", O[i].w);
      for (int a : O[i].e) printf(" %d", a);
      puts("");
    }
  return 0;
}

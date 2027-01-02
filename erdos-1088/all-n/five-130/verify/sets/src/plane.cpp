// nonspecial y (on none of the special curves of A): boxes with |S|<=CAP by A+y. plane sweep out depth cap r0 R a0..a4 (integers)
#include "core.h"
typedef double D;
static D A[5];
static void gen() {
  GEN = true;
  NA = 5;
  NB = 6;
  NAx = 5;
  memset(LF, 0, sizeof LF);
  for (int i = 0; i < 5; i++) LF[i][0] = (int)A[i], gx[i] = A[i], gy[i] = 0;
  gx[5] = A[0] + .7137719312 * (A[4] - A[0]);
  gy[5] = .5391270177 * (A[4] - A[0]);
  gensample();
}
static int bnd(D x0, D x1, D y0, D y1) {
  for (int i = 0; i < 5; i++) B[i] = {I(A[i]), I(0)};
  B[5] = {par(x0, x1, 0), par(y0, y1, 1)};
  B[5].x.cut(x0, x1);
  B[5].y.cut(y0, y1);
  return boundBox();
}
int main(int c, char **v) {
  string m = v[1];
  if (m ==
      "sweep") { // units: squares of side w/4 (|x-mid|<R w, 0<y<R w; for r>w sides grow), resumable. out: lines "U id closed|open n left time", cells appended to out.cells
    string out = v[2];
    CAP = 129;
    D R = atof(v[3]), TL = atof(v[4]);
    for (int i = 0; i < 5; i++) A[i] = atof(v[5 + i]);
    gen();
    D w = A[4] - A[0], mi = (A[0] + A[4]) / 2;
    D ra = .25;
    bool sym = true;
    for (int i = 0; i < 5; i++) sym &= A[i] + A[4 - i] == 2 * mi;
    set<string> done;
    {
      ifstream f(out);
      string l;
      while (getline(f, l)) {
        stringstream q(l);
        string a, b;
        q >> a >> b;
        done.insert(b);
      }
    }
    struct U {
      D x, y, s;
    };
    vector<U> us; // ring k: squares with side w/8*2^k ; region max(|x-mid|,y) in [w 2^(k-1), w 2^k), k=0: [0,w)
    for (int k = 0; (1 << k) <= R; k++) {
      D s = w / 8 * (1 << k), o = w * (1 << k);
      for (D x = -o; x < o; x += s)
        for (D y = 0; y < o; y += s) {
          if (k && max(max(-x, x + s), y + s) <= o / 2) continue;
          if (sym && x < 0) continue;
          us.push_back({mi + x, y, s});
        }
    }
    D t0 = clock();
    int nd = 0, cl = 0;
    FILE *f = fopen(out.c_str(), "a"), *fc = fopen((out + ".cells").c_str(), "a");
    shuffle(us.begin(), us.end(), mt19937(3));
    for (auto &u : us) {
      char id[99];
      snprintf(id, 99, "%g,%g,%g", u.x, u.y, u.s);
      if (done.count(id)) {
        nd++;
        continue;
      }
      if ((clock() - t0) / CLOCKS_PER_SEC > TL) break;
      D t1 = clock();
      long n = 0, left = 0;
      vector<array<D, 4>> lf;
      function<void(D, D, D)> rec = [&](D x, D y, D s) { // square
        for (int i = 0; i < 5; i++) {
          D a = max(fabs(x - A[i]), fabs(x + s - A[i])), b = y + s;
          if (a * a + b * b < ra * ra) return;
        }
        n++;
        if (s <= u.s / 4.5 && bnd(x, x + s, y, y + s) <= CAP) return;
        if (s <= u.s / (u.s >= 2 ? 1600 : 200)) {
          left++;
          lf.push_back({x, x + s, y, y + s});
          return;
        }
        s /= 2;
        for (int i = 0; i < 4; i++) rec(x + (i & 1) * s, y + (i >> 1) * s, s);
      };
      rec(u.x, u.y, u.s);
      for (auto &c : lf) fprintf(fc, "%s %.17g %.17g %.17g %.17g\n", id, c[0], c[1], c[2], c[3]);
      fflush(fc);
      fprintf(f, "U %s boxes %ld left %ld time %.1f\n", id, n, left, (clock() - t1) / CLOCKS_PER_SEC);
      fflush(f);
      nd++;
      cl += !left;
    }
    printf("units %zu done %d (closed now %d) %.0f s\n", us.size(), nd, cl, (clock() - t0) / CLOCKS_PER_SEC);
    return 0;
  }
  return 1;
}

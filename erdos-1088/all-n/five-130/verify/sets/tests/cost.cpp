// cost.cpp n a0..a4: the curves that are paid in full in step E (charts.h). y on one special circle near its end, parameters as in mode `cur` of charts.cpp; the cost must not be below 20 (circle) or 6 (line) less the points of A+y on the curve. Exit 1 on a mistake.
#define main charts_main
#include "charts.cpp"
#undef main
int main(int c, char **v) {
  int n = atoi(v[1]);
  for (int i = 0; i < 5; i++) A[i] = atoi(v[2 + i]);
  mt19937_64 g(3);
  auto U = [&] { return (D)(g() >> 11) / (D)(1ull << 53); };
  auto d2 = [](PtL p, PtL q) { return (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y); };
  long bx = 0, nf = 0, ny = 0, low = 0;
  for (int k = 0; k < 5; k++)
    for (int i0 = 0; i0 < 5; i0++)
      for (int j0 = 0; j0 < i0; j0++)
        for (int e = 0; e < 2; e++)
          for (int it = 0; it < n; it++) {
            long r = A[i0] - A[j0], m2 = 2 * A[k] + (e ? -2 * r : 2 * r);
            CH = GEN = true;
            NA = NAx = 5;
            NB = 6;
            memset(LF, 0, sizeof LF);
            for (int i = 0; i < 6; i++) ZX[i] = ZY[i] = ZP();
            for (int i = 0; i < 5; i++) LF[i][0] = A[i], ZX[i].c[0][0] = ZX[i].c[2][0] = 2 * A[i] - m2;
            ZX[5].c[2][0] = e ? 4 * r : -4 * r;
            ZY[5].c[1][0] = 4 * r;
            CLU = true;
            VERT = false;
            gensampleZ();
            D b = .25 * pow(10, -3 * U()), a = b * (1 - .01 * U());
            SS = par(a, b, 0);
            SS.cut(a, b);
            BSV[0] = I(1);
            for (int i = 1; i < 5; i++) BSV[i] = I(0);
            CC_ = SN_ = I(0);
            for (int i = 0; i < 6; i++) B[i] = {evz(ZX[i], 0), evz(ZY[i], 0)};
            NR = TRIES = 2;
            CAP = 5000;
            if (boundBox() >= 999) continue;
            bx++;
            LD s = a + (b - (LD)a) * U();
            PtL P[6];
            for (int i = 0; i < 6; i++) P[i] = {ZX[i].c[0][0] + s * s * ZX[i].c[2][0], s * ZY[i].c[1][0]};
            int need = 0;
            for (auto &u : lastFull) {
              int on = 0;
              for (int i = 0; i < 6; i++) {
                LD l = d2(P[i], P[u.i]), q = u.t ? d2(P[u.j], P[u.k]) : d2(P[i], P[u.j]);
                if (!(u.t && i == u.i) && fabsl(l - q) < 1e-13L * (l + q)) on++, ny += i == 5 && u.t;
              }
              need += (u.t ? 20 : 6) - on;
            }
            nf += lastFull.size();
            if (dbg[1] < need && ++low < 4) printf("COST %d below %d: circle about %ld, radius %ld, s %.6Lg\n", dbg[1], need, A[k], r, s);
          }
  printf("cost of curves paid in full: boxes %ld curves %ld (circles through y: %ld), too low %ld\n", bx, nf, ny, low);
  return low > 0;
}

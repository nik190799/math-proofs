/* Upper bounds psi(d), d = 0..N, for Section 3 of ../note.md.   Arguments: N M mu   (mu on the scale M*2^62)
   Output: integers Q[d] with psi(d) <= Q[d]/(M*2^62).
   stdin: for each cell [i/M,(i+1)/M] two integers: floor(2^62 * average of 1-t^(k-1)) and
   ceil(2^62 * average of (t(1-t))^(k-1)).
   On a cell the first factor of H increases and the second decreases, so the integral of H is at most the length times the
   product of the two averages (Chebyshev), and the average of u^l is at least (average of u)^l (Jensen).
   min(H, s*w) <= x*H + (1-x)*s*w with one x in [0,1] for each cell; the sum is linear in s, so s = 0 and s = l*r are enough.
   Floating point is used only to choose the x. All other steps are integers, rounded upwards. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef __int128 I;
static u64 *lo[4000], U[20000], W[20000], H[20000]; static int ix[20000]; static double rt[20000];
static int cmp(const void *a, const void *b) { double x = rt[*(const int*)a], y = rt[*(const int*)b]; return x < y ? 1 : x > y ? -1 : 0; }
static void print(I x) { char b[60]; int n = 0; if (!x) { puts("0"); return; } while (x) { b[n++] = '0' + (int)(x % 10); x /= 10; } while (n) putchar(b[--n]); putchar('\n'); }
int main(int c, char **v) {
  if (c != 4) return 1;
  int N = atoi(v[1]), M = atoi(v[2]); I mu = 0; const u64 S = 1ULL << 62;
  for (char *p = v[3]; *p; p++) { if (*p < '0' || *p > '9') return 1; mu = mu * 10 + (*p - '0'); }
  if (N < 1 || N >= 4000 || M < 1 || M >= 20000) return 1;
  for (int i = 0; i < M; i++) if (scanf("%llu %llu", U + i, W + i) != 2 || U[i] > S || W[i] == 0 || W[i] > S) return 1;
  for (int l = 0; l <= N; l++) {
    lo[l] = malloc(8 * (size_t)M); if (!lo[l]) return 1;
    for (int i = 0; i < M; i++) lo[l][i] = l ? (u64)(((I)lo[l-1][i] * U[i]) >> 62) : S;
  }
  for (int d = 0; d <= N; d++) {
    I best = 0;
    for (int l = 0; 2 * l <= d; l++) {
      int r = d - l, j = 0; I cap = (I)l * r, sl = 0, tot = 0;
      if (!cap) continue;
      for (int i = 0; i < M; i++) {
        I p = (I)(S - lo[l][i]) * (S - lo[r][M-1-i]);
        H[i] = (u64)((p + (S - 1)) >> 62); rt[i] = (double)H[i] / W[i]; ix[i] = i;
      }
      qsort(ix, M, sizeof(int), cmp);
      /* cells with x = 0 first; sl = sum of their W */
      while (j < M && H[ix[j]] && sl + W[ix[j]] <= mu) { sl += W[ix[j]]; j++; }
      if (j < M && rt[ix[j]] > (double)l * r) {
        while (j < M && rt[ix[j]] > (double)l * r) { sl += W[ix[j]]; j++; }
        if (sl > mu) tot += (sl - mu) * cap;
      } else if (j < M && H[ix[j]] && mu > sl) {          /* split one cell so that the slope in s is exactly mu */
        I ww = W[ix[j]], w1 = mu - sl;
        if (w1 >= ww) return 1;
        tot += ((I)H[ix[j]] * (ww - w1) + ww - 1) / ww; j++;
      }
      for (; j < M; j++) tot += H[ix[j]];
      if (tot > best) best = tot;
    }
    print(best);
  }
  return 0;
}

// exact check of the shape ±{θ,3θ,9θ} for n = 26, 28 (27 ≡ ±1 mod n), r = n..n+3.
// enumerate every profile with b_n = 1, labels only in the shape (residues and rho+n, rho <= m), labels < n with b >= 2;
// keep connected (H with top edges), no BCP, minimal; certify by cover (FORCEN = n) or exact mintop.
#include "cx_base.cpp"
int main(int argc, char **argv) {
  int n = atoi(argv[1]), r = atoi(argv[2]), th = atoi(argv[3]); int m = r - n; FORCEN = n;
  set<int> res; for (int s : {1, -1}) for (int j : {1, 3, 9}) res.insert((((long)s * j * th) % n + n) % n);
  vector<int> labs; for (int x : res) { labs.push_back(x); if (x <= m && x + n <= r) labs.push_back(x + n); }
  sort(labs.begin(), labs.end());
  int K = labs.size(); vector<int> lo(K), hi(K); for (int i = 0; i < K; i++) { lo[i] = labs[i] < n ? 2 : 1; hi[i] = r + 1 - labs[i]; }
  printf("n=%d r=%d theta=%d labels:", n, r, th); for (int d : labs) printf(" %d", d); printf("\n");
  vector<int> idx(K, 0); // 0 = absent, else lo+idx-1
  long long tot = 0, conn = 0, mins = 0, cert = 0, exact = 0; int worst = 1 << 29; string ws; int T1 = Tval(r) - 1;
  while (true) {
    Prof P; memset(P.b, 0, sizeof(P.b)); P.b[n] = 1; bool ok = true;
    for (int i = 0; i < K; i++) if (idx[i]) { int b = lo[i] + idx[i] - 1; if (b > hi[i]) { ok = false; break; } P.b[labs[i]] = b; }
    if (ok) { tot++;
      if (connectedH(P, r)) { conn++;
        if (!hasBCP(P, r) && isMinimal(P, r)) { mins++;
          int v = solve(P, r, 1, T1 + 1);  // cover value W; W <= T-1 => mintop <= T-1
          int marg;
          if (v <= T1) { cert++; marg = T1 - v; }
          else { exact++; int u = solve(P, r, 0, T1 + 400); marg = T1 - u; }
          if (marg < worst) { worst = marg; ws = profStr(P, r); }
        } } }
    int i = 0; while (i < K) { idx[i]++; if (lo[i] + idx[i] - 1 <= hi[i]) break; idx[i] = 0; i++; } if (i == K) break;
  }
  printf("  profiles %lld connected %lld minimal-noBCP %lld (cover-certified %lld, exact %lld)  worst margin (T-1 - value) %d at %s\n", tot, conn, mins, cert, exact, worst, ws.c_str());
}

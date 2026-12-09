# Erdős #677, k = 3: proof written in the trial run (2026-12-08)

**Goal (one sentence):** show there are no n ≥ 0, m ≥ n+3 with lcm(n+1,n+2,n+3) = lcm(m+1,m+2,m+3).

## Proof
1. For a ≥ 1, L(a) := lcm(a,a+1,a+2) = a(a+1)(a+2) if a is odd, and a(a+1)(a+2)/2 if a is even
   (a+1 is coprime to a and a+2; gcd(a,a+2) is 1 or 2). [checked: elementary]
2. P(t) = t(t+1)(t+2) is strictly increasing, so L(a) = L(b) with a < b forces a odd, b even and P(b) = 2P(a).
   With x = b+1, y = a+1 this is x³ − x = 2(y³ − y). [checked: elementary]
3. Let d = gcd(x,y), x = dp, y = dq, gcd(p,q) = 1. Then d²(p³ − 2q³) = p − 2q, so N := p³ − 2q³ divides p − 2q.
   Mod N: p ≡ 2q, so 2q³ ≡ p³ ≡ 8q³, i.e. N | 6q³. Since gcd(N,q) = gcd(p³,q) = 1, N | 6. [checked: elementary]
4. So p³ − 2q³ ∈ {±1, ±2, ±3, ±6}. These Thue equations have only the solutions listed by thue.py
   (PARI/GP thue with thueinit(t^3-2, 1), the certified unconditional mode). [checked by computer, one program]
   c = ±1 independently matches K. Conrad's proof that x³ − 2y³ = 1 has only (1,0), (−1,−1). [source read]
5. Rebuilding x = dp, y = dq gives all integer points: (0,0), (±1,0), (0,±1), (±1,±1), ±(5,4).
   The only one with y ≥ 2 is (5,4), i.e. a = 3, b = 4: lcm(3,4,5) = lcm(4,5,6) = 60, which overlaps (b < a+3). ∎

## Cross-checks
- brute.py: direct lcm search for all blocks starting below 3,000,000: only collision is 3 vs 4 (k=3), none for k=2.
- chords.py: chord/tangent generation of ~100 rational points on the curve (heights to 10^60) finds exactly the same 11 integer points.
- ec.py: the curve is elliptic, conductor 216, rank 1, so there are infinitely many rational points and no "rank 0" shortcut.

## Still assumed
- Correctness of PARI's certified Thue solver for c = ±2, ±3, ±6 (only one program used; no second solver run).
- Not found in the literature in a quick search; the fan site states k = 3 is closed but gives no argument.

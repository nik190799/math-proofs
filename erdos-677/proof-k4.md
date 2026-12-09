# Erdős #677, k = 4: proof (2026-12-08)

**Goal:** no n ≥ 0, m ≥ n+4 with lcm(n+1..n+4) = lcm(m+1..m+4).

1. For a ≥ 1, L(a) = lcm(a..a+3) = P(a)/6 if 3 | a, else P(a)/2, where P(t) = t(t+1)(t+2)(t+3).
   (2: the two evens share exactly one factor 2; 3: shared only by a and a+3 when 3 | a.) [checked: proof + computer to 10^5]
2. P is increasing, so a collision a < b needs 3 | b, 3 ∤ a and P(b) = 3P(a). [checked: elementary]
3. P(t) = V² − 1 with V = t² + 3t + 1, and 4V + 5 = (2t+3)². With Y = 2a+3, V_a = (Y² − 5)/4 and U² = 3V_a² − 2 (U = b² + 3b + 1):
   W² = 3Y⁴ − 30Y² + 43 (W = 4U). Setting x = 3Y², y = 3WY gives an integer point on E_A: y² = x³ − 30x² + 129x.
   Likewise for b, X = 2b+3: E_B: y² = x³ − 30x² + 513x with x = 3X². [checked: algebra, spot-checked numerically]
4. Sage `integral_points()` (rigorous, elliptic logarithms; run on SageMathCell) lists all integer points of E_A and E_B.
   x = 3·(odd)², with block start ≥ 1: E_A gives a ∈ {2, 5}; E_B gives b ∈ {1, 3, 7}. [checked by Sage; filtering in k4finish.py]
5. Pairs with P(b) = 3P(a): (2,3) — blocks 2–5, 3–6 overlap (lcm 60); (5,7) — lcm 840 vs 2520, wrong strands. So no collision. ∎

Independent checks: E_A and E_B give the same answer separately; direct search of all blocks starting below 3,000,000 finds only 2–5 vs 3–6.
Second solver (2026-12-08): Magma V2.30 `IntegralQuarticPoints` applied directly to the two quartics
W² = 3Y⁴ − 30Y² + 43 and W² = 3X⁴ − 30X² + 171 returns Y ∈ {±1, ±3, ±7, ±13} and X ∈ {±1, ±3, ±5, ±9, ±17},
i.e. a ∈ {2, 5} and b ∈ {1, 3, 7}: the same answer as Sage, by a different program and without the Weierstrass map.
Assumed: correctness of Sage's `integral_points` and Magma's `IntegralQuarticPoints` (two independent programs agree).
Literature: ratio-2 versions solved by Cohn 1971, Jeyaratnam 1975, Akbik 2002; no paper for ratio 3 found.
Dead ends: rank of the half-curves is 2, 2, and 3 for the third quotient (no rank-0 shortcut); a mod-p sieve on the Pell ladder leaves "mirror" classes.

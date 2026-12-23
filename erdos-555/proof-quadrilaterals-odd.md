# R_k(C₄) ≤ k²+k for every odd k ≥ 5

R_k(C₄) is the least N such that every colouring of the edges of K_N with k colours has a one-coloured 4-cycle C₄.  
Previous upper bounds known to us: k²+k+1 for every k ≥ 2 (Chung 1974, Irving 1974), and k²+k-1 for even k ≥ 6  
(T. Li, Q. Lin, Acta Math. Appl. Sin. Engl. Ser. 41 (2025), 286-294).  

For odd k ≥ 7 the stronger bound k²+k-1 is proved in [proof-quadrilaterals-odd-7.md](proof-quadrilaterals-odd-7.md).  

**Theorem.** Let k ≥ 5 be odd and G a C₄-free graph on n = k²+k points with e edges. Then 2e < (k+1)(k²+k-1).  
**Corollary.** R_k(C₄) ≤ k²+k for odd k ≥ 5 (every k-colouring of the edges of K_n has a one-coloured C₄).  
*Proof of the corollary.* The k colours have k(k+1)(k²+k-1) edge-ends in total, so some colour has 2e ≥ (k+1)(k²+k-1), and by the Theorem it contains a C₄.  

## Notation
δ(v) = k+1-d(v), which may be negative. L, F, H = points with δ > 0, = 0, < 0 ("low", "full", "high").  
P = sum of δ over L; Q = sum of |δ| over H; S(v) = sum of δ over N(v).  
M(v) = the points w ≠ v with no common neighbour with v (w may be adjacent to v); m(v) = |M(v)|. M is a symmetric relation. Any two points have 0 or 1 common neighbours.  
Sum of all δ = n(k+1)-2e, so 2e ≥ (k+1)(n-1) means exactly P-Q ≤ k+1. **Suppose this holds**, and write P-Q = k+1-b with b ≥ 0.  

## Identities
**T1.** m(v) = k δ(v) + S(v) - 1. *Proof.* The points having a common neighbour with v number Σ_{w in N(v)} (d(w)-1) = k d(v) - S(v), without repetition. So m(v) = (n-1) - k(k+1) + k δ(v) + S(v), and n-1 = k(k+1)-1.  

**T2.** If u ≠ v are not adjacent, |N(v) ∩ M(u)| - |N(u) ∩ M(v)| = δ(u)-δ(v). *Proof.* Count walks v-x-y-u. By the first step x: x ≠ u, so there is 1 walk if x is not in M(u) and 0 otherwise; total d(v)-|N(v) ∩ M(u)|.  
By the last step: d(u)-|N(u) ∩ M(v)|. Equate. (If u, v are adjacent, each total gains the same d(u)+d(v)-1 in place of d(v), d(u), so the left side is 0; this is not needed.)  

**T3.** Let B = sum of m over F and H, S_LL = sum over u in L of the δ's of its low neighbours, f(h) = number of non-low neighbours of h in H. Then  
B + S_LL + Σ_L (δ²-1) + Σ_H |δ(h)| f(h) = P - kb.  
*Proof.* Σ_V S = sum δ(v)d(v) = (k+1)(P-Q) - Σ_V δ². By T1, Σ_V m = (2k+1)(P-Q) - Σ_V δ² - n and Σ_L m = kP + Σ_L S - |L|.  
A high h has k+1+|δ(h)|-f(h) low neighbours, so Σ_L S = S_LL - (k+1)Q - Σ_H δ² + Σ_H |δ|f. Subtracting,  
B + S_LL + Σ_L(δ²-1) + Σ_H|δ|f = (k+1)P - kQ - n = P + k(P-Q) - k(k+1) = P - kb.  

## Step 1. Parity
In a C₄-free graph N(u) spans a graph of maximum degree ≤ 1. If u is low with δ(u) odd then d(u) is odd (k+1 is even), so some x in N(u) has no neighbour in N(u): x is in M(u).  
If x is low, u contributes ≥ 1 to S_LL; if not, the ordered pair (x,u) contributes 1 to B. Different u use different contributions, so B + S_LL ≥ #{u in L : δ(u) odd}. By T3  
Σ_L ([δ odd] + δ² - 1) ≤ P - kb - Σ_H |δ| f.  
For an integer δ ≥ 1 the summand is ≥ δ, with equality only for δ = 1, so the left side is ≥ P. Hence everything is tight:  
(i) b = 0; (ii) δ = 1 on L, so |L| = P = k+1+Q; (iii) f = 0: a high point has only low neighbours; (iv) B + S_LL = |L|, so there is no pair of M inside F ∪ H, and for every u in L  
(†) #(M(u) minus L) + #(low neighbours of u) = 1.  

## Step 2. There is no high point
Let δ(h) = -j, j ≥ 1. By (iii) S(h) = d(h) = k+1+j, so 0 ≤ m(h) = k + j - kj. For j ≥ 2 this is ≤ 2-k < 0. So j = 1, d(h) = k+2, and with r = |H|, |L| = k+1+r.  
By (iv) two high points have exactly one common neighbour, and by (iii) it is low. Let x(u) be the number of high neighbours of u in L. Then sum x = r(k+2), sum x(x-1) = r(r-1), and Cauchy-Schwarz gives  
r²(k+2)² ≤ (k+1+r) * r(k+1+r). For r ≥ 1 this is (√r - 1)(√r - (k+1)) ≥ 0, so r = 1 or r ≥ (k+1)² > n. So r ≤ 1.  
If r = 1, |L| = k+2 = d(h), so N(h) = L. Then any two low points have the common neighbour h, so M(u) is outside L for u in L. Let c be the number of low neighbours of u. S(u) = c-1, so T1 gives m(u) = k-2+c, while (†) gives m(u) = 1-c. So k = 3-2c ≤ 3, contradiction. Hence H is empty.  

## Step 3. L is a perfect matching
Now |L| = k+1, S(v) = number of low neighbours of v, and no two full points are in relation M. For full x, m(x) = S(x)-1, so S(x) ≥ 1. For u in L, m(u) = k-1+S(u). By (†) there are two types.  
*Type I:* S(u) = 0, exactly one full point w(u) in M(u), m(u) = k-1; so M(u) contains k-2 of the k other low points, and exactly 2 low points have a common neighbour with u.  
*Type II:* S(u) = 1, M(u) inside L, m(u) = k; so M(u) = L minus u.  
Let T be the number of type I points. Pairs (full x, partner) in M all have a low partner, so sum over full x of (S(x)-1) = T.  
The number of pairs of low points with a common neighbour is 2T/2 = T; the common neighbour has ≥ 2 low neighbours, so it is full. Hence sum over full x of S(x)(S(x)-1)/2 = T.  
Subtract: sum (S-1)(S-2)/2 = 0 over full x, so S(x) is 1 or 2 for all full x.  
**Suppose T > 0.** Let u be type I and l a low point having a common neighbour with u; l is type I too (type II points have a common neighbour with no low point). All k neighbours of l are full, and sum of S(v)-1 over them is 2, so k-2 of them have S(v) = 1.  
For such v: m(v) = 0 and l is its only low neighbour, so v is not adjacent to u. T2 gives |N(v) ∩ M(u)| = δ(u)-δ(v)+0 = 1.  
But M(u) = {w(u)} plus low points other than l, so v is adjacent to w(u). (w(u) is full, so w(u) ≠ l; v ≠ w(u) because m(v) = 0.) So l and w(u) have at least k-2 ≥ 2 common neighbours, contradiction (this uses only k ≥ 4).  
So T = 0: every full point has m = 0 and exactly one low neighbour; every low point has exactly one low neighbour and M(u) = L minus u.  

## Step 4. Finish
Add a point z joined to all of L. The new graph has N = k²+k+1 points, all of degree k+1 (low k+1, full k+1, z has |L| = k+1). Every two points have exactly one common neighbour:  
two low points: none before, now z; z and u in L: the low neighbour of u; z and full v: the low neighbour of v; low and full, or two full: exactly one before (not in relation M), and z is not a new one since z is not adjacent to full points.  
So its adjacency matrix has A² = kI + J, trace A = 0. On the all-ones vector A has eigenvalue k+1 (once); the others are √k or -√k. So k+1 = s √k for an integer s. Then √k is rational, hence an integer q, and q divides q²+1, so q = 1, k = 1. Contradiction. QED  

This is a proof by hand; no computer check is needed. Not peer reviewed. Not formalised in Lean.  

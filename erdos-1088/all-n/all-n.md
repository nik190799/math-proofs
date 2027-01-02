# Points in the plane with all distances different: bounds for f₂(n)

## Abstract

Let f₂(n) be the least m such that any m distinct points of the plane contain n points whose C(n,2) pairwise distances are all different. We prove f₂(n) ≥ n² − n + 1 for every n ≥ 3. This is an equality for n = 3 and n = 4, but not for n = 5, …, 15. We give sets that show f₂(5) ≥ 26, f₂(8) ≥ 85, f₂(9) ≥ 122, f₂(10) ≥ 163, f₂(11) ≥ 212, f₂(12) ≥ 254, f₂(13) ≥ 272, f₂(14) ≥ 314 and f₂(15) ≥ 350; for n = 6 and 7 this follows from sets of Beltran. In the other direction we prove f₂(5) ≤ 122, in [a separate text](five-122/five-122.md), and f₂(n) ≤ 8.8·n^3.75 for every n ≥ 5, with better values for 6 ≤ n ≤ 15, among them f₂(6) ≤ 507, f₂(7) ≤ 1855 and f₂(8) ≤ 6055. For large n the bound f₂(n) ≤ 240·n³·ln n is better; it also holds for every n ≥ 5 and is proved in [a separate text](cubic.md). The sets for the lower bounds are checked by computer in exact arithmetic. The upper bounds are computer-assisted, too, in exact arithmetic or with bounds for the rounding errors; some programs use ordinary floating point numbers with a safety margin, and three of these assume that the C library is accurate: one needs cos, arccos and atan2 with an error below 10⁻¹³, the other two cos and sin with an error below 10⁻¹³. The programs are in the folder [verify](verify/), those for f₂(5) ≤ 122 in [five-122/verify](five-122/verify/).

## 1. Results and earlier work

All point sets are finite sets of distinct points. A set is *good* if all its pairwise distances are different. A set is *n-free* if it has no good subset of n points. So f₂(n) − 1 is the largest size of an n-free set in the plane. Every subset of an n-free set is n-free.

**Theorem 1.** f₂(n) ≥ n² − n + 1 for every n ≥ 3.

**Theorem 2** (computer-assisted). f₂(5) ≥ 26, f₂(8) ≥ 85, f₂(9) ≥ 122, f₂(10) ≥ 163, f₂(11) ≥ 212, f₂(12) ≥ 254, f₂(13) ≥ 272, f₂(14) ≥ 314, f₂(15) ≥ 350.

**Theorem 3** (computer-assisted for n ≤ 1000). f₂(n) ≤ 8.8·n^3.75 for every n ≥ 5. For 6 ≤ n ≤ 15 the better values in the table hold.

**Theorem C** (computer-assisted). f₂(n) ≤ 240·n³·ln n for every n ≥ 5.

For n ≤ 1099 Theorem C is weaker than Theorem 3 and follows from it. From n = 1100 on it is better, for example by a factor 4 at n = 10,000. The proof for n ≥ 1100 is in the separate text [cubic.md](cubic.md); it uses parts of Section 4. Nothing in the present text depends on Theorem C.

**Theorem 4** (computer-assisted). f₂(5) ≤ 122.

The proof is in the separate text [five-122.md](five-122/five-122.md); it does not use the present text. In Section 5 we prove the weaker bound f₂(5) ≤ 140 in a different way, because parts of that proof, Sections 5.1 and 5.4 to 5.8, are used in Section 6. The separate text [five-130.md](five-130/five-130.md) carries the same method on to f₂(5) ≤ 130; it is a proof independent of that of Theorem 4. Nothing in Sections 2 to 6 depends on the bounds 122 and 130.

It is not known whether there is a set of more than 25 points in which any five points have two equal distances. If there is one, it has no rotation symmetry of order 5 or more; this is proved, computer-assisted, in the separate text [symmetric.md](symmetric/symmetric.md).

| n | n² − n + 1 | f₂(n) ≥ | f₂(n) ≤ | formula of Shmalo |
|---|---|---|---|---|
| 3 | 7 | 7 | 7 | 18 |
| 4 | 13 | 13 | 13 | 280 |
| 5 | 21 | **26** | **122** | 1765 |
| 6 | 31 | 38 (Beltran) | **507** | 7101 |
| 7 | 43 | 62 (Beltran) | **1855** | 21826 |
| 8 | 57 | **85** | **6055** | 56008 |
| 9 | 73 | **122** | **15137** | 126225 |
| 10 | 91 | **163** | **26155** | 257905 |
| 11 | 111 | **212** | **42573** | 488026 |
| 12 | 133 | **254** | **66046** | 868176 |
| 13 | 157 | **272** | **98528** | 1467973 |
| 14 | 183 | **314** | **142335** | 2378845 |
| 15 | 211 | **350** | **200017** | 3718170 |

Bold entries are proved here. The value f₂(3) = 7 is due to Erdős, and f₂(4) = 13 is proved in [another text of this repository](../proof-13.md); neither is used below.

Let f₁(n) be the corresponding number for points on a line. On the way we show f₁(6) = 18, a value that has been reported by others before, f₁(7) = 26 and f₁(8) ≤ 44 (Section 6).

**Earlier work.**

- Yitzchak Shmalo (*Structural bounds and exact cube certificates for rainbow distances*, Zenodo record 24733737) proved, for every dimension d, a bound that for d = 2 reads f₂(n) ≤ 2K² − q² + 1 with q = C(n−1,2) and K = nq. The last column evaluates it. Another explicit bound for all d and n, in a note by Kandipati (Zenodo record 25771665), is weaker for d = 2 and n = 5: it gives 20929.
- Mandrilsquad1441 (Beltran), repository github.com/Mandrilsquad1441/erdos-resultados, folder erdos1088, gave f₂(5) ≥ 25, f₂(6) ≥ 38 and f₂(7) ≥ 62 with sets in the triangular lattice, and also considered regular polygons with their centre for small n.
- For large n more is known, without explicit constants. Clemen, Führer and Roche-Newton (arXiv 2606.05841) prove that every N points of the plane contain a good subset of size at least cN^(1/3), so f₂(n) ≤ Cn³; earlier, Lefmann and Thiele (*Point sets with distinct distances*, 1995) had cN^(1/4), and Charalambides (arXiv 1211.1776) cN^(1/3)/log N. These results give no value of c or C. So the exponent 3.75 of Theorem 3 is smaller than the 4 that follows from Lefmann and Thiele, but larger than the 3 of Clemen, Führer and Roche-Newton; what Theorem 3 adds is an explicit constant, valid for every n ≥ 5. Theorem C has the exponent 3, but with an additional factor ln n. So for large n it is weaker than the bound f₂(n) ≤ Cn³, which is due to Clemen, Führer and Roche-Newton; again only the explicit constant is new, and the order n³·ln n was known before, too (see cubic.md). In the other direction, Lee, Pohoata and Zhu (arXiv 2607.05374) announce sets which imply f₂(n) ≥ n^(2+ε) for some ε > 0 and all large n. If so, no formula that grows like n² can be right for all n.
- I could read only the abstract of the paper by Lefmann and Thiele. I could not consult Erdős's 1975 paper, MathSciNet or zbMATH.

## 2. Lower bounds

**Proof of Theorem 1.** Let m = n(n−1) − 1. This number is odd and at least 5. Take the regular m-gon with its centre, n(n−1) points in all. The vertices determine only (m−1)/2 = C(n,2) − 1 different distances, so no n vertices form a good set. A good set that contains the centre contains at most one vertex, because any two vertices have the same distance from the centre. So it has at most two points. As n ≥ 3, there is no good subset of n points. ∎

**Proof of Theorem 2.** The following sets are n-free. Each check is an exhaustive search in exact arithmetic.

- *n = 5, 25 points.* Let ζ = e^(2πi/12). The set consists of 0, the twelve points ζᵏ, and the twelve points ζᵏ(ζ − 1). It is a centre with two regular 12-gons, with radii 1 and 2 sin 15°, turned by 15° against each other. It has 12 different distances, and none of its 53,130 subsets of five points is good (`ring25.py`, computing in ℤ[ζ]).
- *n = 8, 84 points.* In the triangular lattice {a + bω}, ω = e^(2πi/6), take the points whose squared distance from the centre of a lattice triangle is at most 73/3 and is not 67/3 (`lattice.cpp`).
- *n = 9, 121 points.* In the same lattice take the points whose squared distance from a fixed lattice point is at most 31 (`lattice.cpp`).
- *n = 10, 162 points.* In the same lattice take the points whose squared distance from the centre (1 + ω)/3 of the triangle 0, 1, ω is at most 133/3. These are 168 points, and 12 of them have the distance 133/3. Leave out six of these, the points a + bω where a and b are two different ones of the numbers 2, 6, −7 (`patch.cpp`).
- *n = 11, …, 15.* In the same lattice take the points whose squared distance from a fixed lattice point is at most R, with R from the following table (`patch.cpp`).

| n | R | points | different distances | C(n,2) |
|---|---|---|---|---|
| 10 | (see above) | 162 | 57 | 45 |
| 11 | 57 | 211 | 72 | 55 |
| 12 | 67 | 253 | 84 | 66 |
| 13 | 75 | 271 | 92 | 78 |
| 14 | 84 | 313 | 103 | 91 |
| 15 | 93 | 349 | 114 | 105 |

*The search in `patch.cpp`.* The program computes with whole numbers: lengths are multiplied by 3, so that all coordinates and squared distances are whole. It builds up a good set point by point. At each step let P be the set of the k points chosen so far, and Q the set of all points that can be added to P one at a time and that are not excluded by earlier steps. A distance is *live* if it does not occur in P and has not been ruled out. The search continues in one of two ways; it takes the one that seems to need less work, and both lose nothing.

- *By distances.* Suppose that L live distances still occur between two points of Q or between P and Q. A good n-set that contains P needs r = C(n,2) − C(k,2) of them. So it leaves at most L − r of them unused, and among any L − r + 1 of them it uses at least one. The program takes the L − r + 1 distances that occur least often (roughly; the choice has no influence on the correctness), goes through them in a fixed order, and tries for each of them all pairs of points with this distance that lie in Q or join P and Q. After that the distance is ruled out for the rest of this step. If L < r, there is nothing to find.
- *By circles.* Let p be a chosen point. The n − k missing points have different distances from p. If the points of Q lie on m circles with centre p, then the missing points leave at most m − (n − k) of the circles unused. So one of the missing points lies on one of the m − (n − k) + 1 circles with the fewest points of Q. The program tries all points of these circles, one circle after the other; after that the points of the circle are removed from Q.

*Symmetry.* The first step is always by distances, with P empty and Q the whole set X. Let G be the group of those of the 12 linear isometries of the lattice (about the centre of X) that take X into itself. The program checks that every element of G is a permutation of X that keeps all distances. G has 12 elements for n = 11, …, 15 and 6 for n = 10. For each distance d the program tries only one pair from each orbit of G on the pairs of points of X with distance d. This is enough: let S ⊂ X be a good n-set, and let d be the first of the L − r + 1 distances that S uses. Then S contains a pair {a,b} with distance d. Let {a',b'} be the pair that the program tries for the orbit of {a,b}, and let g ∈ G take {a,b} to {a',b'}. The set g(S) lies in X, is good, and has the same distances as S. So it contains {a',b'}, d is also the first of the distances that g(S) uses, and none of the distances ruled out before d occurs in g(S). So the search finds g(S), or another good n-set, when it tries {a',b'}. Symmetry is not used in later steps.

These first pairs, one from each orbit, are numbered, and part k of m tries those with a number congruent to k modulo m. The parts together try all of them. No part finds a good set. As a test that the search does find good sets, it is also run on three sets that are not free: the points with squared distance at most 36 from a lattice point (127 points, n = 9), the 168 points above (n = 10), and the points with squared distance at most 49 from a lattice point (187 points, n = 10). In each of them it finds a good subset of n points, and the distances of this subset are then computed again from the coordinates.

The programs `lattice.cpp` and `patch.cpp` also confirm Beltran's sets of 37 and 61 points for n = 6 and 7, the lattice points with squared distance at most 9 and at most 16 from a lattice point, and `patch.cpp` confirms the sets for n = 8 and 9 again. ∎

I do not know whether any of these sets is largest possible.

## 3. Counting equal distances

Let P be a set of N ≥ 5 points of the plane. Let T be the number of pairs (a, {b,c}) with a, b, c ∈ P, b ≠ c and |ab| = |ac|. Let Q be the number of four-point subsets of P that contain two disjoint pairs with equal distances.

**Lemma 5.** Let h = ⌊N/2⌋ and M₀ = C(N,2)/h, which is N or N − 1. Let g be a concave function with the property that any M ≥ 0 lines have at most g(M) incidences with P. Then T ≤ h·g(M₀). Such functions are:

- (a) g(M) = LM, if no line contains more than L points of P;
- (b) g(M) = M/2 + √(M²/4 + MN(N−1));
- (c) g(M) = I₀ + s(M − M₀), if s > 1, I₀ − sM₀ ≥ N and G(M, g(M)) > 0 for all M ≥ 0, where
 G(M,I) = (I−M)³/(29N²) − 35N/29 − M(M−1)/2 + I(I/N − 1)/2.

*Proof.* T is the sum over all pairs {b,c} of the number of points of P on the perpendicular bisector of bc. Pairs with the same bisector are disjoint, so a line is the bisector of at most h pairs. For 1 ≤ i ≤ h let M_i be the number of lines that are bisectors of at least i pairs, and I_i the number of incidences of these lines with P. Then ΣM_i = C(N,2) and T = ΣI_i ≤ Σg(M_i) ≤ h·g(M₀) by concavity.

(a) is clear. For (b), two points lie on at most one line, so if the lines contain r₁, …, r_M points, then Σr_j(r_j − 1) ≤ N(N−1). By Cauchy, I²/M − I ≤ N(N−1) for I = Σr_j.

For (c) we use a theorem of Ackerman (*On topological graphs with at most four crossings per edge*, arXiv 1509.01932, Theorem 6): a simple graph with N vertices and E edges has crossing number at least E³/(29N²) − 35N/29. Join any two points of P that are consecutive on one of the M lines. This is a simple graph with E ≥ I − M edges. Two edges cross only if their lines meet outside P. The number of pairs of lines that meet in a point of P is Σ_p C(r_p,2) ≥ I(I/N − 1)/2, where r_p is the number of lines through p. So the number of crossings is at most M(M−1)/2 − I(I/N−1)/2.

Now suppose I > g(M). As g(M) ≥ N + sM > M, we have I > M, and the theorem gives G(M,I) ≤ 0. But G increases in I for I ≥ N, and I > g(M) ≥ N, so G(M,I) > G(M,g(M)) > 0, a contradiction. ∎

Part (c) is used in Section 6.10, and parts (b) and (c) are used for the table for n ≥ 9 (Section 6.11). Part (a) is stated for comparison and is not used below. For Theorem 3 there is a better bound for T in Section 4.2.

**Lemma 6.** Q ≤ N(2T + N(N−1))/8 − N(N−1)/4 − T. The right side increases with T.

*Proof.* Let e_d be the number of pairs at distance d, and n_a(d) the number of points of P at distance d from a. Two different pairs at the same distance share a point or are disjoint, so Σ_d C(e_d,2) ≥ T + Q. By Cauchy, (2e_d)² = (Σ_a n_a(d))² ≤ N·Σ_a n_a(d)². Also Σ_a Σ_d n_a(d)² = 2T + N(N−1). So Σe_d² ≤ N(2T + N(N−1))/4, and Q ≤ (Σe_d² − C(N,2))/2 − T. ∎

## 4. Proof of Theorem 3

Let P be a set of N points, and T and Q as in Section 3. In Section 4.1 we show how a good n-set is found if T is not too large. This is used for the table for n ≥ 9, too. In Section 4.2 we bound T by counting circles that contain many points of P. Sections 4.3 and 4.4 combine the two for n > 1000 and for n ≤ 1000.

### 4.1 From few equal distances to a good set

Let G_k be the family of good k-subsets of P. We write A + v for A ∪ {v}, and in the same way A + B for A ∪ B. For A ∈ G_k let κ(A) be the number of points v ∈ P∖A for which A + v is not good. Let b(A) be the number of v ∈ P∖A such that A + v contains two disjoint pairs with equal distance, one of which contains v. So b(A) ≤ κ(A). If v is counted by κ(A) but not by b(A), then A + v contains an isosceles triple with v. Let κ_k and b_k be the averages of κ(A) and b(A) over G_k. If κ_k < N − k, then some good k-set extends to a good (k+1)-set. So:

(1) *if κ_k < N − k for k = 2, …, n − 1, then P contains a good n-set.*

**Lemma 7.** Suppose the families that occur are not empty.

- κ₂ ≤ 3T/C(N,2). If T < C(N,3), then b₃ ≤ 4Q/(C(N,3) − T) and κ₃ ≤ 3κ₂ + b₃.
- Let k ≥ 4 and D = N − k + 1, and suppose κ_{k−1} < D. Then
 b_k ≤ (k/(k−3))·b_{k−1}(D − b_{k−1})/(D − κ_{k−1}), (k−2)κ_k ≤ kκ_{k−1} + b_k and κ_k ≤ (k/(k−3))·κ_{k−1}.

*Proof.* The sum of κ over the pairs is three times the number of isosceles triples, which is at most T. There are at least C(N,3) − T good triples, and the sum of b over them is at most 4Q.

Let A ∈ G_k with k ≥ 3, and let v be counted by κ(A). If A + v contains an isosceles triple {v,x,y}, then v is counted by κ(A − u) for the k − 2 points u of A other than x, y. If v is counted by b(A), with the four points v, x, y, z, then v is counted by b(A − u) for at least k − 3 points u. So Σ_u κ(A−u) ≥ (k−2)κ(A) − b(A), Σ_u κ(A−u) ≥ (k−3)κ(A) and Σ_u b(A−u) ≥ (k−3)b(A), where u runs through A.

Now sum over A. A set C ∈ G_{k−1} is of the form A − u for D − κ(C) sets A, where D = N − k + 1. So k|G_k| = |G_{k−1}|(D − κ_{k−1}), and by Jensen for the concave function x(D−x)

Σ_A Σ_u κ(A−u) = Σ_C (D − κ(C))κ(C) ≤ |G_{k−1}|·κ_{k−1}(D − κ_{k−1}),

Σ_A Σ_u b(A−u) = Σ_C (D − κ(C))b(C) ≤ Σ_C (D − b(C))b(C) ≤ |G_{k−1}|·b_{k−1}(D − b_{k−1}).

Divide by |G_k|. For k = 3 the first of the three inequalities gives κ₃ ≤ 3κ₂ + b₃. ∎

The right sides may be evaluated with upper bounds in place of the averages, with D²/4 in place of b(D − b) if the bound for b exceeds D/2. The next lemma does not throw away the variance. It is used for the table for n ≥ 9 and for some of the n ≤ 1000 in Section 4.4.

**Lemma 8.** Let k ≥ 4 and D = N − k + 1. Let X = κ(C) and Y = b(C) for a random C ∈ G_{k−1}, with means μ < D and ν. Let s² be the variance of X and x = −Cov(X,Y). Then

b_k ≤ (k/(k−3))·(ν + x/(D−μ)), κ_k ≤ (k/(k−3))·(μ − s²/(D−μ)), (k−2)κ_k ≤ k(μ − s²/(D−μ)) + b_k,

and x² ≤ s²(ν(μ−ν) − x).

*Proof.* The proof of Lemma 7 gives the first three inequalities, now with the exact values E[(D−X)Y] = (D−μ)ν + x and E[(D−X)X] = (D−μ)μ − s². As 0 ≤ Y ≤ X, E[Y²] ≤ E[XY] = μν − x, so Var Y ≤ ν(μ−ν) − x. Cauchy's inequality gives the last claim. ∎

*How the program uses Lemma 8.* Say that a pair (K,B) covers (μ,ν) if μ ≤ K and ν ≤ B. The program `rec.cpp` keeps a finite list of pairs, one of which covers (κ_{k−1}, b_{k−1}). For a pair (K,B) of the list put V = B(K−B) if B ≤ K/2 and V = K²/4 otherwise. Then ν(μ−ν) ≤ V, and x ≤ 2sV/(s + √(s²+4V)) ≤ V, an expression that increases with s. The half-line s ≥ 0 is cut into cells. In each cell x is estimated at the right end, and s²/(D−μ) from below at the left end; there s is replaced by D − K if it is larger, since μ − t²/(D−μ) increases with μ as long as t ≤ D − μ. Each cell gives a pair that covers (κ_k, b_k) if s lies in the cell. To keep the list short, neighbouring pairs are replaced by the pair of their maxima. All roundings go upwards.

### 4.2 Circles with many points

In Sections 4.2 to 4.5 ρ and σ are two numbers with the following property.

(R) *If a simple graph with v vertices and e edges has a drawing with x crossings, then e ≤ (ρv²x)^(1/3) + σv.*

We take ρ = 29 and σ = 3.2711. By the theorem of Ackerman quoted in Section 3, x ≥ e³/(29v²) − 35v/29, so e³ ≤ 29v²x + 35v³, and (R) follows because 35^(1/3) < 3.2711. If more than two edges pass through a point, or if two edges touch, we move them a little, so that x is at most the number of pairs of edges that meet, each counted once for every common point that is not a vertex. For fixed v the right side of (R) is a concave function of x. So for a random graph on a fixed set of v vertices, with a random drawing, the mean values satisfy E[e] ≤ (ρv²·E[x])^(1/3) + σv.

Put a = 2ρ/27, so a = 58/27. We write z⁺ for max(z,0). Two times we use that for u, w > 0 the maximum of uL^(2/3) − wL over all L ≥ 0 is 4u³/(27w²).

**Lemma R1.** Let X be a finite set of points and k > 1 a real number. Then

Σ_ℓ (|ℓ∩X| − k)⁺ ≤ a|X|²/(k−1)² + σ|X|,

where ℓ runs through all lines.

*Proof.* Let L be the number of lines with more than k points of X. On each of them join consecutive points of X. This is a simple graph with E = Σ(|ℓ∩X| − 1) edges, the sum over the L lines, and two edges cross only where two of the lines meet, so there are at most L²/2 crossings. The left side of the lemma is E − (k−1)L. By (R) it is at most (ρ|X|²/2)^(1/3)·L^(2/3) − (k−1)L + σ|X|, and the maximum over L gives the claim. ∎

From now on a *circle* is a circle with centre in P that contains at least one point of P. It is given by its centre and its radius. Let j be the number of points of P on it. For whole numbers J ≥ 1 let c_J be the number of circles with j ≥ J, and

X_J = Σ (j − J)⁺ = Σ_{i>J} c_i,

where the first sum is over all circles. Both numbers decrease when J increases.

**Lemma R2.** Let J ≥ 3 and k > 1, let δ = 2aN/(k−1)² + 2σ, and suppose J > δ. Then

X_J ≤ 2akN²/(J−δ)² + σkN.

*Proof.* Let Γ be the set of the c = c_J circles with j ≥ J, and S₀ = Σj the sum over Γ. The j points of a circle of Γ cut it into j arcs. Each arc joins two points b, c of P and contains no other point of P. As j ≥ 3, different arcs of one circle have different pairs of end points. For a pair {b,c} ⊂ P let m(bc) be the number of arcs of circles of Γ that join b and c.

*A random graph.* For every pair {b,c} with m = m(bc) > 0 we choose one of its m arcs or none, each arc with probability min(1/m, 1/k), independently of the other pairs. The chosen arcs are a drawing of a simple graph with the vertex set P. The mean number of its edges is Σ min(1, m(bc)/k) = (S₀ − Λ)/k, where Λ = Σ (m(bc) − k)⁺, both sums over all pairs. Two circles of Γ have at most two common points, and at a common point outside P only one arc of each of them can take part. Two given arcs are both chosen with probability at most 1/k². So the mean number of crossings is at most 2·C(c,2)/k² ≤ c²/k², and (R) gives, after multiplication by k,

S₀ − Λ ≤ (ρN²k)^(1/3)·c^(2/3) + σkN.

*A bound for Λ.* The m(bc) circles with an arc from b to c have different centres, and all these centres lie on the bisector of bc. For a point p ∈ P let t_p be the number of circles of Γ with centre p, and for u = 1, 2, … let P_u be the set of all p ∈ P with t_p ≥ u. We claim

Λ ≤ 2·Σ_{u≥1} Σ_ℓ (|ℓ∩P_u| − k)⁺.

Take a line ℓ and number the points p₁, p₂, … of ℓ∩P such that t_{p₁} ≥ t_{p₂} ≥ …. Let w_i = 1 for i ≤ ⌊k⌋, w_i = k − ⌊k⌋ for i = ⌊k⌋ + 1, and w_i = 0 for all larger i. Let bc be a pair with bisector ℓ, m = m(bc), and let M be the set of the numbers i of the m centres. Since Σw_i ≤ k and w_i ≤ 1, we have (m − k)⁺ ≤ Σ_{i∈M} (1 − w_i). A circle with centre on ℓ has at most two arcs whose end points have the bisector ℓ, because ℓ passes through the midpoint of such an arc and meets the circle in two points. So the sum of (m(bc) − k)⁺ over all pairs with the bisector ℓ is at most

Σ_i 2t_{p_i}(1 − w_i) = 2·Σ_{u≥1} Σ_{i: t_{p_i} ≥ u} (1 − w_i).

The numbers i with t_{p_i} ≥ u are 1, …, r with r = |ℓ∩P_u|, and Σ_{i≤r}(1 − w_i) = (r − k)⁺. This proves the claim.

We have |P_u| ≤ N and Σ_u |P_u| = c. So Lemma R1 gives Λ ≤ 2·Σ_u (a|P_u|²/(k−1)² + σ|P_u|) ≤ δc.

*The end.* X_J = S₀ − Jc ≤ (ρN²k)^(1/3)·c^(2/3) − (J − δ)c + σkN, and this is at most 4ρkN²/(27(J−δ)²) + σkN. ∎

**Lemma R3.** If c is a positive whole number with c(i+1−c) > N, then c_i < c. If i ≥ 2√N, then c_i ≤ 2N/i.

*Proof.* Two circles have at most two common points. So c circles with at least i points each contain together at least ci − c(c−1) = c(i+1−c) points. This number is at most N if c_i ≥ c. For the second claim let c = ⌊2N/i⌋ + 1. Then 2N/i < c ≤ i/2 + 1, since 4N ≤ i². So i + 1 − c ≥ i/2 and c(i+1−c) > N. ∎

**Lemma R4.** For every whole number J₀ ≥ 1

2T ≤ (J₀ − 1)·N(N−1) + (J₀ + 1)·X_{J₀} + 2·Σ_{J>J₀} X_J.

*Proof.* We have 2T = Σ(j² − j) and Σj = N(N−1), both sums over all circles. If j ≤ J₀, then j² ≤ J₀j. If j = J₀ + D with D ≥ 0, then

J₀j + (J₀+1)D + 2·Σ_{J₀<J≤j} (j−J) = J₀² + J₀D + (J₀+1)D + D(D−1) = j².

So Σj² ≤ J₀·Σj + (J₀+1)·X_{J₀} + 2·Σ_{J>J₀} X_J. ∎

### 4.3 The case n > 1000

Let N = ⌊8.8·n^3.75⌋. Then N^(1/5) > 274. Put J₀ = ⌈6.5·N^(1/5)⌉ and J₁ = ⌊2√N⌋.

*A bound for T.* For J₀ ≤ J ≤ J₁ we use Lemma R2 with k = 1 + √(10aN/J). Then δ = J/5 + 2σ, so J − δ ≥ βJ with β = 4/5 − 2σ/J₀ > 0.7963, and k ≤ (1 + (5a√N)^(−1/2))·√(10aN/J). This gives

X_J ≤ p·N^2.5·J^(−2.5) + q·N^1.5·J^(−0.5) with p = 31.42 and q = 15.2.

For J > J₁ we use Lemma R3: Σ_{J>J₁} X_J ≤ Σ_{i>J₁} i·c_i ≤ 2N², since i < N if c_i > 0. We insert this in Lemma R4 and compare the sums with integrals:

2T ≤ N^2.2·[6.5 + (7/3)·p·6.5^(−1.5)] + N²·[p·6.5^(−2.5) + 4 + 4√2·q·N^(−1/4) + q(J₀+2)(J₀N)^(−1/2)].

(Here 7/3 = 1 + 4/3, where 1 comes from (J₀+1)·X_{J₀} and 4/3 from the sum.) The first bracket is at most 10.925 and the second at most 4.38. As N² < N^2.2/274,

T ≤ 5.471·N^2.2.

*The recursion.* Let A = 32.836·N^0.2 + 3.02. Then κ₂ ≤ 6T/(N(N−1)) ≤ A. By Lemma 6, Q ≤ NT/4 + N³/8, so b₃ ≤ 4Q/(C(N,3) − T) ≤ 6T/N² + 3 + 0.01 ≤ A.

Define κ*₂ = b*₃ = A, κ*₃ = 4A, and for k ≥ 4 let b*_k and κ*_k be the numbers that the first two inequalities of the second part of Lemma 7 give, read as equalities. They are upper bounds for b_k and κ_k as long as b*_j ≤ (N−j)/2 and κ*_j < N − j for all earlier j. Put a_k = κ*_k − b*_k for k ≥ 3 (not to be confused with the constant a). Then a₃ = 3A. All a_k are ≥ 0 as long as κ*_{k−1} ≤ D/2 with D = N − k + 1: then b*_{k−1}(D − b*_{k−1}) ≤ κ*_{k−1}(D − κ*_{k−1}), so (k−3)b*_k ≤ kκ*_{k−1}, and so (k−2)a_k = kκ*_{k−1} − (k−3)b*_k ≥ 0. Since (k−3)b*_k ≥ k·b*_{k−1} we get (k−2)a_k = kκ*_{k−1} − (k−3)b*_k ≤ k·a_{k−1}. Hence a_k ≤ C(k,2)·A. Further,

b*_k = (k/(k−3))·b*_{k−1}·(1 + a_{k−1}/(N−k+1−κ*_{k−1})), so b*_k ≤ C(k,3)·A·exp(Σ_{3≤j<k} a_j/(N−j−κ*_j)).

Let m = ⌈n/5⌉ ≥ 201 and W = C(n−1,3)·A/N. As A/N ≤ 32.848·N^(−0.8) and N^0.8 ≥ 5.696·n³, W ≤ 32.848/(6·5.696) < 0.962. For n > 1000 we have C(m,3) ≤ (1.0031/125)·C(n−1,3), so C(m,3)·A ≤ 0.00773·N. We claim κ*_k ≤ N/100 for 3 ≤ k ≤ m. If this holds for all smaller indices, the exponent is at most Σ_{j<k} C(j,2)·A/(0.98N) ≤ C(m,3)·A/(0.98N) ≤ 0.0081, so

κ*_k = a_k + b*_k ≤ C(k,2)·A + 1.0082·C(k,3)·A ≤ (3/(m−2) + 1.0082)·C(m,3)·A ≤ 1.0233·0.00773·N < N/100.

From k = m on we use only κ_k ≤ (k/(k−3))·κ_{k−1}. The product of these factors up to k ≤ n − 1 is C(k,3)/C(m,3). So for m ≤ k ≤ n − 1

κ_k ≤ 1.0233·C(n−1,3)·A = 1.0233·W·N ≤ 0.985·N < N − n.

By (1) there is a good n-set. ∎ (Theorem 3 for n > 1000.)

### 4.4 The case 5 ≤ n ≤ 1000

For each of these n let N = ⌊8.8·n^3.75⌋. The program `formula.py` takes whole numbers J between ⌊N^(1/5)⌋ and N, J ≥ 3, with gaps of at most about 2 per cent. For each of them it computes a bound for X_J: from Lemma R2 for seven rational numbers k, and from Lemma R3, which bounds the numbers c_i and so the sum Σ_{i>J} c_i. Between two of the chosen J it uses that X_J and c_J decrease. Then it takes the best J₀ in Lemma R4 and gets a bound for T, and one for Q from Lemma 6. All these bounds are computed with whole numbers and fractions and rounded upwards. Finally `rec.cpp` runs the recursion with every rounding upwards. In 913 of the 996 cases Lemma 7 is enough; in the other 83 Lemma 8 is used as described in Section 4.1, with 60 cells for s and at most 40 pairs in the list. In every case the program obtains κ_k < N − k for all k < n. By (1) every set of N points contains a good n-set. ∎ (Theorem 3 for all n ≥ 5.)

The proof does not use the table of Section 1. For n = 5, …, 15 the numbers ⌊8.8·n^3.75⌋ are 3678, 7287, 12989, 21432, 33334, 49486, 70746, 98042, 132364, 174768 and 226373; the values in the table, which are proved in five-122.md and in Section 6, are all smaller.

### 4.5 A remark: what a better crossing lemma would give

This remark is not used anywhere else, and Theorems 3 and 4 and the table do not depend on it. Hungerländer (arXiv 2612.44886, Corollary 2) states that a simple graph with v vertices and e ≥ 3v edges has crossing number at least e(e−3v)(2e−3v)/(27v²). This is a very recent preprint; as far as I know it has not appeared in a journal, and I have not checked it completely. *If that corollary is correct*, then (R) holds with ρ = 27/2 and σ = 3, since e(e−3v)(2e−3v) ≥ 2(e−3v)³, and the proof above gives

f₂(n) ≤ 5.1·n^3.75 for every n ≥ 5.

Here a = 1 and N^(1/5) > 246 for n > 1000. With J₀ = ⌈4.1·N^(1/5)⌉ the numbers in Section 4.3 become p = 10.04, q = 9.5, the first bracket at most 6.923, the second at most 4.36, T ≤ 3.471·N^2.2 and W ≤ 0.945. For n ≤ 1000 the same program does the computation (`formula.py` with the argument `conditional`).

If the corollary is correct, there are also smaller values for four entries of the table:

| n | 9 | 10 | 11 | 12 |
|---|---|---|---|---|
| f₂(n) ≤, if the corollary is correct | 11474 | 19511 | 31392 | 45628 |

They are computed by `conditional_table.py` in two ways. Put h(e) = e(e−3)(2e−3)/27 for e ≥ 3 and h(e) = 0 for e < 3. The first way is Lemma 5 (c) with G(M,I) = N·h((I−M)/N) − M(M−1)/2 + I(I/N − 1)/2 and with the conditions s ≥ 1, I₀ − sM₀ ≥ 3N and G(M,g(M)) > 0 for all M ≥ 0; the proof is the same. The second way is used for n = 11 and 12. It is a sharper form of Lemma R2: let Ψ(y) be the supremum of e − y√h(e) over e ≥ 3, and δ' = 2Ψ((k−1)√(2/N)). If J ≥ 3, k > 1 and J > δ', then

X_J ≤ kN·Ψ((J−δ')/√N).

For the proof, write E = e|X| in the proof of Lemma R1. If e ≥ 3, then L²/2 ≥ |X|·h(e), so the left side there is at most |X|·(e − (k−1)√(2h(e)/|X|)); if e < 3, it is at most 3|X|. As Ψ decreases and is at least 3, both are at most |X|·Ψ((k−1)√(2/N)) if |X| ≤ N. So Λ ≤ δ'c. Now let eN be the mean number of edges in the proof of Lemma R2, so S₀ ≤ kNe + δ'c. The function h is convex and increasing, so c²/k² ≥ N·h(e), and X_J = S₀ − Jc ≤ kNe − (J−δ')c is at most kN·(e − (J−δ')√(h(e)/N)) for e ≥ 3, and at most 3kN for e < 3. The program computes Ψ in ordinary floating point with a margin of 10⁻⁹.

## 5. A shorter proof of f₂(5) ≤ 140

Suppose that there is a 5-free set in the plane with 140 or more points. Every subset of it is 5-free, so it has a 5-free subset S with exactly 140 points. Everything that follows is applied to S itself, including the bounds for points on a line and on a circle and for mirrored pairs. We derive a contradiction.

The plan is as follows. By Sections 5.1 and 5.2 no line contains more than 6 points of S. By Section 5.3 a line with 6 points of S is the perpendicular bisector of at most 8 pairs. Then we choose six different points of S at random. The pattern of their equal distances is one of about 1.9 million *models* (Section 5.5). Counting gives inequalities for the probabilities of certain events, and apart from constants, all right sides are sums over the lines of the plane (Sections 5.4, 5.6 and 5.7). Together with some squares, whose means are not negative, they contradict each other (Section 5.8).

### 5.1 Points on a line

**Lemma 10** (computer). A 5-free set on a line has at most 11 points.

*Proof.* A set of 7 points on a line contains a good four-point set R (Lemma 9 below). Let x be another point of the set. R + x is not good, so |xr| = |xr'| or |xr| = |r'r''| for some points r, r', r'' of R with r' ≠ r''. So x is a midpoint of two points of R, or x = r ± (r' − r''): at most 30 positions, given by fixed linear forms in the points of R.

Write R = {0, 2A, 2B, 2C} with unknown real numbers A, B, C and consider the points as linear forms in A, B, C. The program `line.cpp` starts with R and adds the forms one at a time. Whenever five of the points are different and have ten different distances as linear forms, some two of these distances must be equal in the actual set. The program then branches over all possibilities ±d = ±d' and passes to the quotient by this relation. Branches in which two points coincide, or in which R is no longer good, are dropped. When a set has only one free parameter left, up to scaling it is a set of integers. Every 5-free set on a line that contains a good four-point set is an image of one of the listed types with the same number of points, under a linear map that is injective on the points. The program finds 198 sets of integers and 29 types with one free ratio for 8 points, 55, 9 and 1 sets of integers for 9, 10 and 11 points, and nothing for 12. ∎

**Lemma 9** (computer, known; used in the proof of Lemma 10). Any 7 points on a line contain four with six different distances.

*Proof.* `line2.py 4` does the same classification one step lower: four points w < x < y < z on a line contain a good triple, since x is not the midpoint both of wy and of wz. The largest one has 6 points. ∎

**Lemma 11** (computer). If a 5-free set S in the plane has 8 or more points on a line ℓ, then |S| ≤ 111.

*Proof.* Let y ∈ S lie outside ℓ, and let R be a good four-point subset of S ∩ ℓ. R + y is not good. So y lies on one of the 6 bisectors of two points of R, or on one of the 24 circles with centre in R and with one of the six distances of R as radius. This holds for every good R in S ∩ ℓ. S ∩ ℓ is one of the types of Lemma 10 with at least 8 points. For each type, `off_line.py` computes all points y off ℓ that lie on such a curve for every R, in exact arithmetic. For the types with a free ratio t, a common point of three curves is a root condition for a polynomial in t with integer coefficients; the program factors these polynomials and counts, for each irreducible factor, the points that exist at its roots, together with those that exist for every t. Special values of t at which two distances of the type coincide give sets of integers and are treated as such.

The result: at most 111 points in all. The largest count occurs for S ∩ ℓ = {0, 1, …, 7}. There the line x = 7/2 is a bisector of two points of R for every good four-point subset R, so every point on it passes the test. It contains at most 11 points of S by Lemma 10. The program's count of the other points off ℓ, which is not sharp, is 92. So |S| ≤ 8 + 11 + 92 = 111. For all other types there are at most 94 points in all, those on ℓ included. ∎

So no line contains more than 7 points of our S.

**Lemma 12** (computer). A circle contains at most 20 points of a 5-free set.

*Proof.* On a half-open half circle the chord length increases strictly with the arc between the end points. So the points of the set on it, unrolled to a line, form a 5-free set, and there are at most 11 of them. Hence a circle contains at most 22 points. Suppose it contains n points, n = 21 or 22. The complement of a half-open half circle is another one, so each contains at least n − 11 points. So any n − 11 consecutive points on the circle lie on a half-open half circle and form, unrolled, one of the 9 sets of integers with 10 points (n = 21), respectively the only one with 11 points (n = 22), up to similarity and reflection. This leaves finitely many cyclic sequences of arcs. `circle.py` finds 4 for n = 21 and 1 for n = 22, and each contains a good five-point set. ∎

### 5.2 Seven points on a line

Suppose now that a line ℓ contains exactly 7 points of a 5-free set S, that no line contains more, and let P = S ∩ ℓ. A *place* is a point y off ℓ such that P + y is 5-free. All points of S∖P are places. As in Lemma 11, y is a place if and only if for every good four-point set R ⊂ P it lies on one of the 6 bisectors or 24 circles of R. The list of `line.cpp` contains for 7 points 479 sets of integers, 201 types with one free ratio, and the type {0, ±a, ±b, ±c} with two free ratios, which occurs twice in the list.

**Lemma 13** (computer). If P is similar to {0, 1, …, 6}, then |S| ≤ 139.

*Proof.* Let P = {0,…,6} on the x-axis. By exact computation (`isolated.py`) the places are the points off the axis on the 12 circles with centre 0 or 6 and radius 1, …, 6, the points off the axis on the 3 lines x = 5/2, 3, 7/2, and 152 *isolated* places on none of these. The three lines contain at most 21 points of S.

Suppose that S has a point x on one of the 12 circles. By the symmetries of P we may assume x = j(cos t, sin t) with 1 ≤ j ≤ 6 and 0 < t < π. Let y be another point of S on one of the circles. For every good triple T ⊂ P for which T + x is good, T + x + y is not good. So y lies on one of finitely many curves determined by T and x. For each circle on which y may lie, the program uses only triples T for which none of these curves is that circle, so each curve meets it in at most two points; if there is no such T, the interval of t is not accepted. Such a y is counted only if no other good triple T' ⊂ P makes T' + x + y good. An isolated place is counted under the same condition. The program `seven_circ.cpp` cuts the range of t into intervals and bounds the count on each with interval arithmetic. The intervals shorter than 6·10⁻⁵ on which it does not reach the bound 110 stay *open*; there are eight of them. If a symmetry of P moves some point of S on the circles to a point x of the above form for which t lies in no open interval, then |S| ≤ 7 + 1 + 110 + 21 = 139.

Otherwise all points of S on the circles lie on the eight short arcs that belong to the open intervals, or on their images under the symmetries of P. For x on one of these arcs the program counts again, now only those y that lie on one of the arcs or images, and never more than 20 on one circle. It finds at most 60 such y. At most 16 isolated places can occur together. So |S| ≤ 7 + 21 + 16 + 1 + 60 = 105. The same bound holds if S has no point on the circles.

*Rounding errors in this program.* All squared distances are at most 324 and are widened by 10⁻¹⁰, as are the arguments of the arc cosine; the rounding errors of the few operations before that are below 10⁻¹². The program divides only by numbers of absolute value above 10⁻⁶ and treats smaller denominators separately. Angles are widened by 10⁻¹³; this assumes that the C library computes cos, arccos and atan2 to that accuracy. The test whether a point lies on one of the short arcs has a margin of 10⁻⁹. For x close to the axis, 2j(1 − |cos t|) < 1/7, an exact rule replaces the comparison: with s = 2j(1 − |cos t|) and p = 1, …, 6 one has |x − p|² = (j−p)² + ps or (j+p)² − ps with 0 < ps < 1, so |x − 0| = j is the only one of the seven distances from x to P that is an integer, and no two of them are equal. ∎

**Lemma 14** (computer). If P is not similar to {0,…,6} and not of the form {0, ±a, ±b, ±c} up to similarity, then |S| ≤ 139. The same holds for {0,2,3,4,5,6,8}, {0,3,4,5,6,7,10} and {0,2,4,5,6,8,10}.

*Proof.* The places are computed as in Lemma 11, exactly. Consider first a type with one free ratio t. The parameter is chosen so that two points of the type coincide for t = ∞, so all its sets belong to real values of t. The ratios at which two distances of the type coincide give sets of integers, which are treated below. At the other ratios `seven_types.py` counts the places that exist for every t and adds, for each irreducible polynomial that occurs as a root condition, the number of pairs of curves that need a root of it; at rational roots the places are counted exactly. For 187 of the 201 types this gives at most 132 places at every ratio, so |S| ≤ 139. For the other 14 types the bound exceeds 132 only at 40 ratios, which are roots of irreducible polynomials of degree 2, such as t² + 3t − 1. There the program `irrational.py` computes the places in the field ℚ(t): the abscissa of a place and the square of its height are elements of this field, two of them are compared exactly, and signs are determined with a rational approximation of t with error below 2⁻³⁰⁰, where the program checks that the value has absolute value above 2⁻¹⁵⁰. At each of these ratios there are at most 60 places, because many of the pairs of curves meet in the same point.

For each set of integers other than {0,…,6}, the places on common lines (at most 7 on each) and circles (at most 20 on each) and the isolated ones are added. Where this gives more than 139, the program `seven_join.py` uses that two isolated places x, y can occur together only if P + x + y is 5-free. This defines a graph on the isolated places, and the isolated places in S form a clique. The program removes vertices one at a time, always one of smallest degree in the graph that is left. When the first vertex of a clique is removed, all others of the clique are still its neighbours, so the clique has at most one vertex more than the largest degree met at a removal. In the test for a pair two squared distances count as equal if they differ by less than 10⁻⁷, which can only enlarge the graph, as the rounding errors are below 10⁻¹⁰. This is needed for 15 sets. The largest total is 133. ∎

**Lemma 15** (computer). If P = {0, ±a, ±b, ±c} with 0 < a < b < c is not similar to {0,…,6}, then |S| ≤ 139.

*Proof.* The ratios a : b : c are treated in two groups.

(a) *Ratios on 254 lines.* These are the 49 lines on which two distances of P coincide or vanish, and the 205 lines in `lines205.txt`. P does not change under permutations and sign changes of a, b, c, so 22 lines are left up to symmetry, after leaving out a = 0 and a = b. On each of them P is a type with one free ratio. The program `lines.py` treats them as in Lemma 14. For 21 of the lines it finds at most 137 points of S at all ratios at which no distances coincide. For the line c = a + b the bound is 7 + 160, and it exceeds 139 only at the ratio a : b : c = 1 : φ : φ² with φ = (1+√5)/2; there `irrational.py` finds 58 places. The sets of integers that remain allow at most 133 points of S, except for {0,…,6} and the three sets named in Lemma 14, which applies to them.

(b) *All other ratios.* A place lies on two curves, one from the list of a fixed good four R₀ and one from another good four that the first curve does not belong to. `symmetric.py` goes through all such pairs of curves. For 16 intersection points, up to reflection in ℓ, the program finds that they satisfy the equations of every good four at every ratio. We call them *generic* and count all of them at every ratio. At a given ratio some of them may be not real or lie on ℓ, and then they are no places; this only makes the count larger. For 715 pairs the intersection is a place only if several conditions hold, each of which says that one of some given polynomials in a, b, c vanishes. The polynomials are the irreducible factors, 15,720 in all; the linear ones on the 254 lines are left out. For c = 1 the program `box.cpp` cuts the triangle 0 < a < b < 1 into boxes and shows with Taylor's formula at the centre of the box that for no ratio more than 50 pairs satisfy their conditions. Near the 8 points (0,0), (0,1/2), (0,1), (1/3,1/3), (1/2,1/2), (1/2,1), (1,1), (1/3,2/3) many of the polynomials vanish together. (The last point is the ratio 1 : 2 : 3, where P is similar to {0,…,6}.) There `blow.py` first changes the coordinates, (a,b) = (a₀,b₀) + r(±1, m) or r(m, ±1) with |m| ≤ 1 and 0 < r ≤ 1/256, and divides each polynomial by the largest possible power of r. Three of the charts need this a second time, at the points (r,m) = (0,0) and (0,1) of the first, (0,−1) and (0,0) of the second and (0,0) of the third. This gives 28 charts, listed in `charts.txt`, which `box.cpp` treats in the same way. The centres of the boxes are exact binary fractions, all variables are at most 1 in absolute value, and the sum of the absolute values of the coefficients of a polynomial is below 1400. So the rounding errors are below 10⁻¹⁰, the margin the program adds. Hence at every ratio there are at most 2·(16 + 50) = 132 places, and |S| ≤ 139. ∎

By Lemmas 11 and 13 to 15, no line contains more than 6 points of a 5-free set with 140 points.

### 5.3 Six points on a mirror line

A line ℓ *mirrors* a pair {p,p'} of points of S if ℓ is the perpendicular bisector of pp'. Pairs with the same mirror line are disjoint. In this subsection we prove:

**Proposition S** (computer-assisted). Let S be a 5-free set in the plane with at most 6 points on every line. If some line ℓ contains exactly 6 points of S and mirrors at least 9 pairs of S, then |S| ≤ 139.

Let ℓ be the x-axis and P = S ∩ ℓ, a 5-free set of six points. A dash always means reflection in ℓ. As before, a *place* is a point y off ℓ for which P + y is 5-free, and y is a place if and only if for every good four-point set R ⊂ P it lies on one of the 6 bisectors and 24 circles of R. The reflection maps places to places. A curve that belongs to every good R ⊂ P is called *common*. By Lemma 12 a circle contains at most 20 points of S. If its centre lies on ℓ, it contains at most 10 mirrored pairs. A line perpendicular to ℓ contains at most 6 points of S, so at most 3 mirrored pairs. A three-point set T ⊂ P is called a *triple without equal gaps* if its three distances are different.

**Lemma S1** (computer; the types). Up to similarity, the 5-free sets of six points on a line are

- 130 sets of integers, one of which is {0,1,2,3,4,5};
- the members of 46 types with one free ratio and of 4 types with two free ratios.

At a ratio at which two distances of a type with two free ratios coincide, the set is a member of a type with one free ratio or one of the 130 sets, and at a ratio at which two distances of a type with one free ratio coincide it is one of the 130 sets. Every set of the list except {0,1,2,3,4,5} contains a good four-point set.

*Proof.* A set of six points on a line is given by its five gaps g = (g₁, …, g₅) > 0. Its 15 distances are the sums of consecutive gaps, so they are linear forms in g. The program `types_six.py` starts with the cone of all g ≥ 0. A cone is a linear subspace intersected with g ≥ 0, and is stored as the finite set of its extreme rays, with integer coordinates. Suppose that some five of the six points have ten distances that are different as linear forms on the cone. Then every 5-free member of the cone satisfies one of the 45 equalities between two of these ten, and the program branches over them. A cone without a member that has five positive gaps is dropped. After 755 cones it arrives at 573 cones all of whose members are 5-free. These are intersected again and again with all further equalities between two distances. A cone with one ray is a set of integers. The other cones have dimension 2 or 3, and they give the types with one and two free ratios. Up to reflection there are 130, 244 and 14 cones of dimension 1, 2 and 3. Cones of dimension 2 or 3 that differ only by the choice of the parameters and by the order of the points belong to the same type; 46 and 4 types remain. The last claim is checked on the same list. ∎

The program `types_second.py` works with linear subspaces instead of cones, finds the nonnegative vectors in another way, and gets the same lists. `test_types.py` tests all 42,504 sets of six integers with least element 0 and largest element at most 24: the 8436 of them that are 5-free are exactly the ones predicted.

**Lemma S2** (the bound by classes). Let P be a set as in Lemma S1 with a good four-point subset. Let c be the largest number of points of S that the common curves can hold together, where a circle counts 20 and a line 6. Suppose that the places on no common curve are divided into k classes, such that for any two different places y, z of one class there is a triple T ⊂ P for which T + y + z is good. Then |S| ≤ 6 + c + k.

*Proof.* All points of S off ℓ are places. A class contains at most one point of S, since T + y + z ⊂ S is impossible. ∎

To see that T + y + z is good one compares ten distances. If y = (X/W, √H/W), where X, W, H are numbers and W > 0, then |y − t|² = D_t/W with a number D_t for each t ∈ P. So the distances inside P + y and those of P + y with P + z are compared without roots. The distance |yz| satisfies an equation |yz|² = A ∓ √B, with the minus sign if y and z are on the same side of ℓ and the plus sign if not. So |yz|² = E holds for one of the two signs only if (A − E)² = B, and the sign of A − E tells which one it is.

**Lemma S3** (computer; sets of integers). If P is one of the 129 sets of integers other than {0,…,5}, then |S| ≤ 138, except possibly for the 22 sets

{0,1,2,3,4,6}, {0,1,2,3,4,7}, {0,1,2,3,5,6}, {0,1,2,3,5,8}, {0,1,2,4,5,6}, {0,1,2,4,5,7}, {0,1,2,4,5,8}, {0,1,2,4,6,7}, {0,1,2,4,7,8}, {0,1,3,4,5,7}, {0,1,3,4,5,8}, {0,1,3,5,6,9}, {0,2,3,4,5,7}, {0,2,3,4,5,8}, {0,2,3,4,6,8}, {0,2,3,4,6,9}, {0,2,3,4,6,10}, {0,2,4,5,6,10}, {0,2,4,5,8,10}, {0,3,4,5,6,9}, {0,3,4,5,6,10}, {0,3,4,5,7,10}.

*Proof.* `sets.cpp` computes all places in exact 128-bit integer arithmetic; an overflow would be noticed and would count as a possible equality, and none occurs. If there are too many places, it divides them into classes one after the other: a place goes into the first class in which it is incompatible with every member. Then it applies Lemma S2. ∎

`sets_second.py` treats the other 107 sets with rational numbers and an exact search for the largest set of pairwise compatible places. It finds the same places and common curves, and the bound 138.

**Lemma S4** (computer; one free ratio). If P is a member of one of the 46 types with one free ratio, and is not {0,…,5} or one of the 22 sets of Lemma S3, then |S| ≤ 139.

*Proof.* Write P = {a_i + b_i t} with integers a_i, b_i. All real t, and t = ∞, are covered by |t| ≤ 1 and, after exchanging a_i and b_i, by |1/t| ≤ 1. The program `one_ratio.cpp` proves Lemma S2 not for a single ratio but for all t = u + s, or t = u − s, with 0 < s ≤ ε at once, where u is a rational number. All quantities X, W, H, D_t, A, B and all differences whose vanishing matters are then polynomials in s with integer coefficients. Let c_v s^v be the lowest term of such a polynomial. If |c_v| is larger than the sum of |c_j| ε^(j−v) over all j > v, then the polynomial has the sign of c_v for all 0 < s ≤ ε. Common powers of s are divided out before. If the condition fails, the program assumes that the polynomial may vanish, which only makes the bound weaker: there are then more places, and fewer pairs count as incompatible. If it cannot decide whether two curves meet or whether two distances of P are equal, the attempt fails.

The program begins with the intervals [−1,0] and [0,1]. For an interval [u,v] it tries t = u + s and t = v − s with ε = v − u. If both attempts fail, it cuts the interval at the simplest rational number of its middle half. That ratio itself is treated exactly, as in Lemma S3, unless two points or two distances coincide there. If two distances coincide, P is one of the 130 sets of integers; the program looks it up in the list. All 46 types close after finitely many steps, with |S| ≤ 139 in every case. So all ratios, rational or not, are covered. The coefficients are exact 128-bit integers; no overflow occurs. The comparison of c_v with the sum is done in double precision with a relative margin of 10⁻⁹, and ε is enlarged by 10⁻¹⁵. ∎

**Lemma S5** (computer; two free ratios). If P is a member of one of the 4 types with two free ratios and no two distances of the type coincide, then |S| ≤ 139.

*Proof.* P consists of six linear forms in a, b, d, at a ratio a : b : d. A ratio is called *degenerate* if two distances of the type coincide there, although they are different as linear forms, or if one of them is 0; these ratios lie on finitely many lines.

*Places and items.* Choose a good R₁ ⊂ P. A place above ℓ that is on no common curve lies on a curve of R₁ and on a curve of another good four to which the first one does not belong. `two_ratios.py` goes through all such pairs of curves. The three curves of a triple of curves have a common point off ℓ only if a certain polynomial in a, b, d vanishes. So for each pair of curves one of the following holds. The intersection satisfies the equations of all good fours at every ratio; then we call it a *generic* place. (At a given ratio it need not be real or off ℓ. We count it all the same, which only makes the bound larger.) Or it can be a place only if several conditions hold, each of which says that one of some given irreducible polynomials vanishes. In the second case we call the pair a *conditional item*. The generic places above ℓ are divided into classes with at most four members. For two places y, z of one class there are up to four triples T for which T + y + z is good unless one of some given irreducible polynomials vanishes. So y and z can occur together only if up to four conditions of the same form as before hold. The pair {y,z} is then an item, too, unless one of its conditions never holds. If a class contains j ≥ 1 points of S, then at least j − 1 of its pairs satisfy their conditions. So, if at a non-degenerate ratio at most m items satisfy their conditions, S has at most k + m points above ℓ that are on no common curve, where k is the number of classes. The same is true below ℓ, and |S| ≤ 6 + c + 2(k + m).

| type | good fours | c | generic places above ℓ | classes k | conditional items | pairs as items | polynomials | m allowed |
|---|---|---|---|---|---|---|---|---|
| 0 | 8 | 0 | 38 | 22 | 594 | 31 | 9441 | 44 |
| 1 | 9 | 0 | 8 | 8 | 646 | 0 | 15468 | 58 |
| 2 | 12 | 0 | 66 | 23 | 559 | 82 | 7869 | 43 |
| 3 | 12 | 6 | 30 | 18 | 561 | 21 | 5013 | 45 |

*Boxes.* It remains to show that at most m items hold at every non-degenerate ratio, except at finitely many ratios, the centres of the blow-ups below, which are treated at the end of the proof. (Such exceptions exist: 56 items of type 0 hold at a : b : d = 5 : 6 : −2.) The projective plane of the ratios is covered by three squares: one coordinate is 1, the other two are x, y ∈ [−1,1]. `blow_up.cpp` cuts each square into boxes. For a polynomial f with Taylor coefficients f_ij at the centre of a box with half widths h and k, f cannot vanish in the box if |f₀₀| is larger than the sum of |f_ij| hⁱkʲ over (i,j) ≠ (0,0). A box is accepted if at most m items remain whose conditions all contain a polynomial that may vanish.

*Blow-ups.* The boxes that are not accepted collect around points (x₀,y₀) at which many polynomials vanish. The program chooses such a point as the *centre*, either a rational point or a point of a given list, and a square around it that contains the boxes in question. In this neighbourhood it uses the coordinates (x,y) = (x₀,y₀) + r(±1, t) and (x₀,y₀) + r(t, ±1), with |t| ≤ 1 and 0 < r ≤ r₀. Together they cover the neighbourhood without the centre, whichever centre was chosen. As r > 0, each polynomial may be divided by the largest possible power of r (and, in a later step, if t = 0 is excluded because it belongs to r = 0 of the step before, also by the largest possible power of t), and then boxes in the (r,t)-plane, including r = 0, are treated as before. If boxes remain, this is repeated. A polynomial that vanishes at a point to some order becomes, after the division, at r = 0 its lowest homogeneous part, and different polynomials then vanish at different t. All twelve squares close.

*Exact zeros.* For the division one must know which coefficients at (x₀,y₀) are exactly 0. The points (x₀,y₀) are rational, or their coordinates lie in number fields of degree 2, 3 or 4. For the latter, `centres.txt` gives 943 algebraic points by the irreducible polynomials of their coordinates, and `centres.py` checks this list, 484 points of degree 2, 433 of degree 3 and 26 of degree 4. For each of them it computes the residues of the coordinates at a root of the field polynomial modulo 12 primes near 2⁶¹. Let β be a coefficient at (x₀,y₀), multiplied by a common denominator, so that it is an algebraic integer. The program follows β modulo the 12 primes and follows a bound for the absolute value of all its conjugates. If β is 0 modulo one prime ideal of degree one above each of the 12 primes, then its norm is divisible by the product of the 12 primes, which is larger than 2⁷³⁰. If the bound for the norm is smaller than this product, then β = 0. The largest bound that occurs for a norm is 2⁶⁶¹. So every coefficient that the program treats as 0 is 0. The coefficients are computed with 113-bit floating point numbers. A coefficient is a candidate for 0 if it is below 10⁻²⁴ times the sum of the absolute values of its terms; every candidate passes the exact test. For all other coefficients this quotient is above 10⁻⁷, which the program demands, far above the rounding errors.

*Rounding errors.* Each polynomial is divided by its largest coefficient. All boxes lie in the square |x|, |y| ≤ 1, and the degree in each variable is less than 40. So a Taylor coefficient at the centre of a box, times hⁱkʲ, is computed with less than 170 roundings, and the sum of the absolute values of all terms is at most the sum of the absolute values of the coefficients, which is at most 1600. Hence the absolute errors are below 10⁻¹⁰, the margin that the program adds; it adds the same margin relatively for the summation.

*The points themselves.* The points (x₀,y₀) are not covered by the blown-up charts. If such a point is a degenerate ratio, which is tested exactly in the same way, it does not concern us. There are 26, 0, 564, 526 others for the types 0, 1, 2, 3, where a point is counted once for every chart in which it occurs. `special_ratios.cpp` computes for each of them all places with interval arithmetic, in a box of half width 10⁻¹⁴ around the ratio, and applies Lemma S2. It finds |S| ≤ 62. ∎

For the types with free ratios and for 107 of the sets of integers, no mirrored pair was needed. For the 22 sets of Lemma S3 and for {0,…,5} we use the 9 pairs.

**Lemma S6** (the bound from one mirrored pair). Let {p,p'} be a pair of S mirrored by ℓ. A set of five points that contains p, p' and a point of P is not good. Every other point y of S off ℓ is a place such that neither T + p + y nor T + p' + y is good, for every triple T ⊂ P.

*Proof.* The points of ℓ have the same distance from p and p'. The rest follows from the fact that S is 5-free. ∎

So the number of points y with this property, plus 8, is a bound for |S|. The programs compute it for all p in a small box at once, with interval arithmetic in which all roundings go outwards (`interval.h`). If T + p is good, then y lies on one of the curves of T + p, that is on a bisector of two of its points or on a circle with centre in one of them and one of its six distances as radius. The same holds for T + p' and for the good fours R ⊂ P. The program chooses one such four and, for each of its curves, up to two others that do not contain this curve. It computes boxes around all intersections and drops a box if for some T one of the sets T + p + y, T + p' + y, or R + y with a good four R ⊂ P is surely good. A curve for which there is no suitable second four counts as full, with 20 points on a circle and 7 on a line. Boxes that overlap are joined. The joined box counts as one point if one can show that S has at most one point in it, and otherwise as many points as there were boxes. For this the following remark is used: let y₁, y₂ be two points of S in a small box and T a triple of points of S such that T + y is good for every y in the box, |y₁y₂| is smaller than all distances in T + y, and no distance in T + y₁ from y₁ can equal one from y₂ to another point of T. Then T + y₁ + y₂ is good unless the bisector of y₁y₂ passes through a point of T.

**Lemma S7** (computer; the 22 sets). If P is one of the 22 sets of Lemma S3 and ℓ mirrors at least 9 pairs of S, then |S| ≤ 139.

*Proof.* `curves_input.py` computes exactly the common curves and the places on none of them. If p ∈ S is a point above ℓ whose mirror image is also in S, then p is one of these places or lies on a common curve. `curves.cpp` cuts the common curves into pieces and computes the bound of Lemma S6 for each piece and for each isolated place. The pieces and places with a bound above 139 are called *heavy*. If p is not in a heavy piece, we are done. So suppose that all mirrored pairs belong to heavy pieces. A heavy piece is given a *weight*, an upper bound for the number of mirrored pairs in it. For two pieces the program tries to show that they cannot both contain a point p of the kind considered. For a set of pieces that can occur together, a bound for the number of mirrored pairs is the sum of the weights, where a circle never counts more than 10 and a line never more than 3. A complete search with a bound by colouring shows that no set of pieces that can occur together has a weight of 9 or more. For sets of up to 12 pieces it also uses the bound of Lemma S6 for all these pairs together. In detail:

(a) *Limits that are not attained.* Suppose that p moves on a circle with centre c ∈ P, next to a point x₀ of the circle on ℓ. Then |p − t| for t ∈ P, t ≠ c, is a strictly monotone function of the abscissa of p, so the limit value |x₀ − t| is never attained. On a line perpendicular to ℓ in x₀ the same is true for all t ∈ P. In the same way, if the program finds exactly one special point inside a piece, at which two distances are equal, it is split off (otherwise the piece stays whole); it is treated as a point, and in the two remaining pieces the limit values are not attained.

(b) *Weight 1.* Let p₁, p₂ be two points of S above ℓ in one piece of a circle with centre c ∈ P. Their bisector meets ℓ only in c. Let T be a triple without equal gaps, c ∉ T, such that in the whole piece T + p is good, no two of the distances concerned can be equal for different points of the piece, and |p₁p₂| is smaller than all of them. Then T + p₁ + p₂ is good, a contradiction. So if there is such a T, the weight is 1. On a line perpendicular to ℓ the bisector does not meet ℓ at all, and every such T will do.

(b′) *One point in a box.* If (b) shows that a piece contains at most one point of S, this stays true after the piece has been split as in (a). So two parts of the piece do not contain different pairs. The remark after Lemma S6, with triples T ⊂ P, shows for some small boxes that they contain at most one point of S. If two pieces lie in such a box of width and height at most 1/4, they do not contain different pairs. A pair whose upper point lies in both pieces is counted for one of them only.

(c) *Weight 2.* Consider the arc of a circle with centre c ∈ P next to its point x₀ on ℓ. Let T be a triple without equal gaps that contains neither c nor x₀. Suppose that the arc is so short that, with doubled coordinates, its width and height and the variation of each |p − t|², t ∈ T, are below 0.4; the squares of the limit values and of the distances in P are integers. For p₁, p₂ on the arc T + p₁ + p₂ can only fail to be good because |p₁ − t| = |p₂ − t'| with |x₀ − t| = |x₀ − t'|, t ≠ t'. There is at most one such pair {t,t'} in T. As the squared distances are linear in h = |x − x₀|, where x is the abscissa of p, this fixes the quotient of the two values of h: the smaller one is q times the larger one, for a fixed q < 1. With three points on the arc we would have q·q = q. So the weight is at most 2.

(d) *Two arcs next to ℓ.* Let p and q be on two arcs that begin at points x₀, x₁ of ℓ, on circles with centre in P or on lines perpendicular to ℓ. Use the parameter h = |x − x₀| on a circle and h = y² on a line. Then |p − t|² = (x₀ − t)² + β_t h exactly, where β_t depends only on the arc and on t. The numbers (x₀ − t)² and (x₁ − t)² and the squares of the distances in P are integers when all coordinates are doubled, and the corrections are smaller than 1, since y < 0.1. So two squared distances in question can be equal only if their integer parts are equal. Then the equality says something about the quotient ρ = h_p/h_q only, up to terms that go to 0 with h. The program lets ρ run through [0,1], and then h_q/h_p, in short intervals. It excludes an interval if for some T the set T + p + q, or the set T + p + q', is good for all h in question; one such set is enough, since p, q and q' all lie in S. If no ρ remains, the two arcs do not occur together. The same is done for two points on the same arc; there ρ < 1. If no ρ remains, the weight is 1. If three points on the arc have the quotients ρ₁, ρ₂ for consecutive points, then ρ₁ρ₂ must be possible as well; if this never happens, the weight is at most 2.

(e) *Far away on one line.* Let p₁ = (a,v₁) and p₂ = (a,v₂) with v₁ > v₂ ≥ V. All coordinates are doubled, W is the length of P, V > W and 2V > W² + 1. Put δ = v₁ − v₂. If T + p₁ + p₂ is not good for a triple T without equal gaps in which no two points have the same distance from the line x = a, then one of the following holds: |p₁ − t| = |p₂ − t'|, that is v₁² − v₂² = (t' − a)² − (t − a)², and then δ < 1; or δ is a distance of two points of T; or δ = |p₂ − t| for a t ∈ T. These three possibilities exclude each other, and in each of them the same value must occur for every T. The program goes through all values and finds for each of them a T for which the possibility does not hold. Then the weight is 1.

(f) *Far away on two lines, or far and near.* Let W be the length of P, with doubled coordinates. Call a piece of a line far away if y ≥ V on it with V > 4W and 3.4·V > W², and call a piece near P if y ≤ W on it and y < V − 2W. Let p = (a,v) and q = (b,w) be far away. Then |pq'| is almost v + w and different from all other distances in question. So T + p + q' fails to be good only if |p − t| = |q − t'| for some t, t' ∈ T, and v² − w² = (b − t')² − (a − t)² is the same number for all T. If p = (a,v) is far away and q is a point near P, then |pq| and |pq'| must be equal to |p − t| and |p − t'| with t, t' ∈ T. With s = |q − (a,0)|² this says (a − t)² = s − 2v·y_q and (a − t')² = s + 2v·y_q. So s ≥ 2v·y_q, and s + 2v·y_q is at most the largest of the numbers (a − t)² with t ∈ P. For pieces that do not begin at ℓ the program checks that both conditions fail for all v ≥ V and all q in the piece, and keeps the pair of pieces if the check fails. On arcs that begin at a point x₁ of ℓ, adding the two equations gives (a − t)² + (a − t')² = 2|q − (a,0)|², and as the left side is an integer, it is equal to 2(a − x₁)². If no such number v² − w², or no such pair {t,t'}, serves every triple T for which T + p and T + q are good, then the two pieces do not occur together.

The number of heavy pieces is at most 193. The search excludes weight 9 for all 22 sets. It leaves a branch as soon as the bound by colouring shows that the branch cannot reach weight 9, so it does not determine the largest weight. It does meet sets of pieces of weight 8 for {0,1,2,4,5,6}. The rounding errors are covered by the outward rounding; besides the four operations only the square root is used, which is correctly rounded by the IEEE standard, and is widened by one more unit. The last piece of a line contains all points with y ≥ V. In the program its upper end is 10^300 and stands for ∞. The bound of Lemma S6 never settles such a piece. What is used for it are (e), (f) and comparisons of distances, and these hold for all y ≥ V. ∎

`test_arcs.py` tests (d) and the first half of (f): for the pairs of arcs of all 22 sets it searches numerically for points p, q for which no T + p + q and no T + p + q' is good, and compares their quotients with those that `curves.cpp` allows. It prints how many it finds and fails if there is none, or one that is not allowed.

**Lemma S8.** If P is not similar to {0,…,5}, then Proposition S holds.

*Proof.* Lemmas S1, S3, S4, S5 and S7. ∎

**Lemma S9** (computer; {0,…,5}). If P = {0,1,2,3,4,5} and ℓ mirrors at least 9 pairs of S, then |S| ≤ 139.

*Proof.* Here P has no good four-point subset, so every point off ℓ is a place, and only the mirrored pairs give conditions. There are 14 triples T ⊂ P without equal gaps. For a point p = (x,y) with y > 0 put u = x² + y². Then for i ∈ P

(E) |p − i|² = u − 2ix + i²

is linear in (x,u). Let p, q be two points of S above ℓ whose mirror images are also in S. For each of the 14 triples T neither T + p + q nor T + p + q' is good. So in each of these five-point sets there are two pairs with equal distance, and this is an equality of one of the following kinds.

- (A) Conditions on p alone: |p − i| = k, where i ∈ T and k is a distance in T, or |p − i| = |p − j| with i, j ∈ T. These are 39 *special curves*, 30 circles |p − i| = k with 1 ≤ k ≤ 5, and 9 lines x = m/2 with 1 ≤ m ≤ 9.
- (B) The same for q.
- (C) |p − i| = |q − j| with i, j ∈ T.
- (D) |pq| is a distance in T, or |pq| = |p − i| or |pq| = |q − i| with i ∈ T; for q' the same with |pq'|.

By (E), the conditions (A), (B), (C) are linear equations in (x_p, u_p, x_q, u_q) with integer coefficients. The conditions (D) say that the number |pq| has a certain value; it has only one value, and so has |pq'|, and |pq| < |pq'|. So a system of equations decides the question: which conditions (A), (B), (C) hold, and which value |pq| and |pq'| have. The implications between these equations are decided by exact linear algebra, also in the neighbourhood of the points of ℓ and of points in which special curves meet. This is why no blow-up is needed here.

*Ranks.* The programs compute the ranks modulo the prime 2⁶¹ − 1. The rows have integer entries. For two or three points with their constants the matrices have at most 7 columns, and each row has norm at most 26.97, except for one row of norm at most 400.1 in the test whether a point lies on ℓ. By Hadamard's inequality all minors are below 2³⁸ in absolute value. So a minor is 0 if and only if it is 0 modulo the prime, and all ranks and implications are those over ℚ. For six points we use the coordinates x − 5/2 and u − 5x + 25/4. In them |p − i|² is the second coordinate minus (2i − 5)(x − 5/2) plus (i − 5/2)², so the equations (C), and the equations 2x = m, have integer coefficients. The change of coordinates is invertible modulo the prime, the rows have norm at most 8, and the minors with at most 13 rows are at most 8¹³ = 2³⁹.

Write c₀ = (5/2,0), and let r_p be the distance of p from c₀ and the *angle* of p the angle between p − c₀ and the direction of the positive x-axis.

*Step 1. The open places.* By the symmetry x → 5 − x suppose first that x ≥ 5/2. `plane.cpp` cuts the region 5/2 ≤ x ≤ 20, 0 ≤ y ≤ 20 into squares and applies Lemma S6. Every p in it gives |S| ≤ 139, except if p lies in one of 84 small open places. These are discs around points where special curves meet, neighbourhoods of points of ℓ, and two strips next to the line x = 5/2, of width below 0.003 for y ≤ 8 and below 0.0005 for 8 ≤ y ≤ 20. If one mirrored pair is not in an open place and not *far*, we are done. Here p is called far if x > 20 or x < −15 or y > 20. Then r_p ≥ 17.5, |p − i| ≥ 15 for all i ∈ P, and p lies on none of the 30 special circles. So suppose that every mirrored pair is far or in an open place. The open places other than the strips lie below y = 9, and all their points c have |c − j| < 12.3 for j ∈ P. These 82 places give, with their mirror images and joined where they are close to each other, 135 boxes. The strips are cut into 1001 pieces of height 0.02.

We divide the mirrored pairs into three classes, named by their upper points. *High*: the points with an angle between 50° and 130° that are far, or lie in a strip and have y ≥ 12. *Side*: the far points with another angle. *Low*: all others, that is, the points in open places, with y < 12 if they lie in a strip. The symmetry x → 5 − x maps each class to itself.

*Step 2. No far pair: at most 8 pairs.* Each box is combined with a type that says on which special curves the point lies: on none, on exactly one, or in a given intersection point of several. This gives 2638 nodes. Two nodes are joined if a system of equations (A) to (D) is possible in which all 14 triples are treated for q and for q', all intervals of distances fit, and the solution is not p = q, a point of ℓ, or a point on a special curve that does not belong to the type. For three nodes the same is done with the additional condition that no set of the three points or their images with two points of P is good. No node can contain two points of S with their images. Three further tests are used, each of which removes only what cannot occur.

(a) Let |pq| = s and |pq'| = t, where s and t are numbers from the list in (D). Then t > s, and

(x_p − x_q)² + y_p² + y_q² = (s² + t²)/2, 4·y_p·y_q = t² − s².

If s or t is a distance |p − i|, then its square contains y_p², which is cancelled against the left side before the two sides are compared as intervals over the boxes. All entries of the list in (D) that are equal to |pq| satisfy these equations together with this t, and all that are equal to |pq'| satisfy them together with this s. So the values of |pq| and |pq'| treat only triples of entries that pass this comparison.

(b) If the equations (A), (B), (C) of a system determine the coordinate x or u of one of the points, this value must lie in the box of the point. The value is found as the fraction a/b with |a|, b < 2³⁰ that has the residue in question modulo 2⁶¹ − 1. There is at most one such fraction, and the true value is of this form: put X = x − 5/2, W = u − 5x + 13/2 and e = i − 5/2; then |p − i|² = W − 2eX + e² − 1/4 with e² − 1/4 ∈ {0, 2, 6}. So all equations, where 2x = m is written as 2X = m − 5, have integer coefficients, their rows have norm at most 10, and the constants are at most 25 in absolute value. For at most three points there are at most 6 independent equations. By Hadamard's inequality the common denominator is at most 10⁶, the numerators of X and W are at most 6·25·10⁵ = 1.5·10⁷, and since x = X + 5/2 and u = W + 5X + 6, the numerators of 2x and u are below 10⁸ < 2³⁰.

(c) For sets of three to five nodes, five points chosen among the points and their images, or four such points of four different pairs and one point of P, are never good. If the ten intervals for the distances of such a five are disjoint, the nodes do not occur together.

`near.cpp` makes a complete search. At most 8 nodes occur together.

*Step 3. A far pair, but no side pair: at most 7 pairs.* Then some high point is far. Let H be the set of the high points in question, and say that a point with x = m/2, 1 ≤ m ≤ 9, has class m, and any other point class 0.

(a) If H has at least two members, then by Step 4 below the equations (A), (B), (C) alone treat all 14 triples for every two of them, and `vertical.cpp` lists all systems of this kind, with the class and the abscissa of each point. If H has one member, it is far.

(b) A member of H of class m ≠ 0, 5 is far, since it has |x − 5/2| ≥ 1/2 and so is in no strip. For a member of class 0 in a system with two or more points the abscissa is determined, and the program checks that it differs from 5/2 by at least 0.01; so this member is far, too. If all members have class 5, at least one of them is far, because there is a far pair.

(c) Let p be far of class m, and let c be low. Then |p − i| ≥ 15 > 12.3 > |c − j|, so (C) is empty. The distance of c from c₀ is below 12.1, so |pc| > 5. We ask which values |pc| and |pc'| can have.

If c is outside the strips, the program checks that 17.5 minus the distance of c from c₀ is larger than all |c − j|, so that neither |pc| nor |pc'| is one of the numbers |c − j|. This fails only if c is within 0.2 of (10,0) or of (−5,0). Consider (10,0); the other case is its mirror image under x → 5 − x. There only |c − 0| can be as large as |pc| or |pc'|. If one of these is equal to |c − 0| < 12.3, then p is near (20,0), it lies on no special curve, and both |pc| and |pc'| are smaller than 15, so neither is one of the numbers |p − i|. The only special curve that c can lie on is |c − 5| = 5, which treats only triples that contain 0 and 5. So the triple {1,2,4} is not treated, and the case is impossible.

If c is in a strip, then |pc'| ≥ √(r_p² + y_c²) − 0.003 > √(6.3 + y_c²) ≥ |c − j|, so |pc'| is no |c − j|. If p has class m ≥ 1 and |pc| = |c − j|, then |pc'| is either |p − i'| for some i', or it treats nothing. In the first case put a = m/2; from |pc'|² = |p − i'|² we get (x_c − a)² + y_c² + 2·y_p·y_c = (i' − a)² ≤ 20.25, so y_c < 0.6 and |pc| > 16 > |c − j|, a contradiction. In the second case the special curves alone treat all triples for c', and so they do for c; the program lists such c in any case.

So the equations (D) that remain are |pc| = |p − i| and |pc'| = |p − i'| with |p − i| < |p − i'|, and, for c in a strip and m = 0, |pc| = |c − j|. If m ≥ 1, then a = m/2, |a − 5/2| ≤ 2 and y_p > 17.3, and the equations in Step 2 (a) become

(x_c − a)² + y_c² = ((i − a)² + (i' − a)²)/2 and 4·y_p·y_c = (i' − a)² − (i − a)² ≤ 20.25,

so y_c < 0.3. For each m = 0, …, 9 `near_high.cpp` lists the nodes c for which these conditions can be met and all 14 triples are treated for c and for c'. There are 12, 5, 4, 8, 5, 20, 5, 8, 4, 5 of them. The list depends on m only, and not on p.

(d) So every low point is in a node that is allowed for the class of every far member of H. The line x = 5/2 contains at most 6 points of S, so at most 3 pairs of S mirrored by ℓ lie on it. For each of the 628 systems, among them the 10 with one member, the program adds the number of members of H and the largest number of nodes that are allowed for all classes of far members, are possible together by the tests of Step 2, and of which at most 3 − n lie on x = 5/2, where n is the number of members of class 5. The largest sum is 7.

*Step 4. High points.* For two high points p, q |pq'| > 5. We claim that |pq'| = |p − i| is impossible. Let γ ≤ −0.173 be the cosine of the angle between the directions to p and q', and g = |p − i| − r_p ≤ 1.75 (which follows from the angle), h = g/r_q ≤ 0.146. From |pq'| = r_p + g one gets r_q/r_p = 2(γ + h)/(1 − h²) < 0, a contradiction. So (D) gives nothing for q', and the equations (A), (B), (C) alone must serve all 14 triples. `vertical.cpp` finds all systems of equations with this property for 2, 3, 4, 5, 6 points, at most three of which have the same abscissa: there are 118, 179, 210, 111 and 0. So there are at most 5 high points, and H is one of the listed systems or has one member. The list is purely algebraic: it holds for any points off the special circles for which (A), (B) and (C) treat all triples. For two points the abscissas are determined by the system and lie in [−5/2, 15/2].

*Step 5. A side pair excludes high pairs.* Let p be a side point; by symmetry let its angle be below 50°. Then x_p − 5/2 > 17.5·cos 50° > 11, and p lies on no special curve. Let q be high.

(a) *q is not on the line x = 5/2.* `side_high.cpp` covers p by 250 boxes of 1°, with r in the intervals between 17.5, 20, 24, 30, 40, ∞, and q by boxes of the same form with angles between 50° and 130°, combined with the class of q, and, for the strips, by boxes with 12 ≤ r ≤ 17.5 and angles between 89° and 91° with class 0. For all 119,500 pairs of boxes the equations are impossible.

(b) *q = (5/2,Y) with Y ≥ 12.* Write r = r_p. Then |pq'|² = r² + Y² + 2Y·y_p. We consider the sets T + p + q'. As |pq'| > r ≥ 17.5, the number |pq'| is none of 1, …, 5. As |q − j|² ≤ Y² + 6.25 < Y² + r² < |pq'|², it is no |q − j|. Suppose that |pq'| = |p − i|. Since |p − i| ≤ r + 5/2, we get r² + Y² ≤ r² + 5r + 6.25, so r ≥ (Y² − 6.25)/5. If moreover some equation |p − i₁| = |q − j₁| held, then r − 5/2 ≤ √(Y² + 6.25) ≤ Y + 0.27, so r < Y + 2.8. Both together give Y² − 5Y − 20.25 < 0 and Y < 7.7, a contradiction. So (C) is empty. The point q lies on the special curve x = 5/2 only, and this treats T only if T contains two points with sum 5. As p is on no line x = m/2, only one i has |p − i| = |pq'|, and this treats only triples that contain i. So each of the 14 triples contains i or one of the pairs {0,5}, {1,4}, {2,3}. But {0,1,3} and {2,4,5} are triples without equal gaps that contain none of these pairs, and they are disjoint. This is a contradiction. So |pq'| treats nothing, and (B) and (C) alone treat all 14 triples. By the list of Step 4, x_p lies in [−5/2, 15/2], which contradicts x_p − 5/2 > 11.

*Step 6. The side points: at most 3.* For side points (A) and (B) give nothing. Suppose that there are at least two such points. By Step 4 the equations (C) alone do not serve all triples, as x is not in [−5/2, 15/2]. So |pq'| must have one of the values in (D) for two side points p, q. If p and q were on different sides, the argument of Step 4, now with γ ≤ −0.64, would give a contradiction. So all are on the same side, say x > 5/2. One value alone does not serve all 14 triples, so there is an equation (C). There are two cases. Either (h) |pq'| = k' ≤ 5; then |pq| = k is an integer with 1 ≤ k < k', since |pq| < |pq'| ≤ 5 < |p − i|, and 4·y_p·y_q = k'² − k². Or (d) |pq'| is one of the numbers |p − i|, |q − i|.

`far.cpp` cuts the region r ≥ 17.5, 0 ≤ angle ≤ 50° into boxes of 1°, with r in the intervals between 17.5, 20, 24, 30, 40, ∞, and finds which pairs of boxes are possible. They are pairs of boxes below 14° and pairs of boxes above 19°; no possible pair has one member below 16° and one above. Below 16° case (d) is impossible: by (C), r_q/r_p ≤ 1 + 5/17.5 < 1.29, but the formula of Step 4 with γ ≥ 0.848 and |h| ≤ 0.145 gives more than 1.40. So all side points are below 14° or all are above 19°.

Below 14° we have case (h) for every two of the points. For three points p, q, r the three products of heights are known, so the squares of the heights are rational, and so are the squares (x_p − x_q)² = k² − (y_p − y_q)². `horizontal.py` goes through all 1000 choices of the numbers k, k' for the three pairs and tests the conditions for all 14 triples. In all 18 solutions the three points have the same abscissa. So all points lie on one line perpendicular to ℓ, and there are at most 3 of them. (Pairs of this kind do exist, at every distance: for example |p| = |q| = r with |pq| = 1 and |pq'| = 3.)

Above 19° there are at most 2 points: `far.cpp` shows that no three boxes are possible. For the boxes of 1° this fails, because of a limit for the length of the search, for 20 triples of boxes with r ≥ 40 for all three points; they are excluded with boxes of half a degree and the intervals between 40, 60, 100, 200, 500, 2000, ∞ for r.

*Step 7. The end.* If there is no far pair, there are at most 8 pairs by Step 2. If there is a far pair and no side pair, there are at most 7 by Step 3. Suppose finally that there is a side pair. Then there is no high pair by Step 5, and there are at most 3 side pairs by Step 6. A side point is far and has class 0. So every low point is in one of the 12 nodes allowed for class 0, and `near_high.cpp` finds that at most 4 of these occur together. So there are at most 7 pairs. In each case this contradicts the 9 pairs.

*Rounding errors.* `plane.cpp` rounds outwards. In the other programs the intervals are computed in double precision and widened by 10⁻⁹, relatively for points far away; this also covers the function hypot of the C library, for which an error below 10⁻¹⁰ is enough; `far.cpp` and `side_high.cpp` compute cos and sin with the C library and widen the results by at least 10⁻¹², which assumes an error below 10⁻¹³; the coordinates of points that are not far are below 100. Whether two intervals meet decides only which equations are admitted, and in Step 2 (b) whether a value lies in a box; everything else is exact. If a search reaches its limit, the box counts as possible. ∎

This proves Proposition S. Two programs confirm parts of Lemma S9 in another way. `vertical_second.py` finds with rational numbers that there are at most 5 points in Step 4. `near_high_second.py` computes in ordinary floating point numbers, directly from the equations, all low points that can stand beside a far point of a given class, and finds again at most 7 pairs in Step 3 and at most 4 low points beside a far point of class 0. The tests `test_solver.cpp`, `test_far.cpp` and `test_planted.cpp` compare the programs with pairs and triples of points that are found numerically; they print the numbers of such cases, among them 165,139 pairs for Step 2, and fail if there are too few. `test_near.cpp` searches numerically for sets of mirrored pairs that contradict Steps 2 to 7. The largest sets that it finds have 7 pairs. There is no second program for Step 1, Step 2, Step 5 (a) and Step 6.

### 5.4 Sums over lines

From now on S is a 5-free set with N = 140 points, at most 6 on a line and, by Lemma 12, at most 20 on a circle. By Proposition S, a line with exactly 6 points of S mirrors at most 8 pairs. Let C = C(N,2) = 9730. For a line ℓ let m = m_ℓ be the number of points of S on ℓ and k = k_ℓ the number of pairs that ℓ mirrors. These pairs are disjoint and avoid the points on ℓ, so

(1a) 0 ≤ m ≤ 6, 0 ≤ k ≤ ⌊(N − m)/2⌋, and k ≤ 8 if m = 6.

For a function f with f(0,0) = f(1,0) = 0 put L[f] = (1/C)·Σ_ℓ f(m_ℓ,k_ℓ). Only finitely many lines contribute. We need four sums.

(2) L[k] = 1, since every pair has one bisector.

(3) L[m(m−1)/2] = 1, since every pair lies on one line.

(4) L[mk] = α, where αC is the number of pairs (a,{b,c}) of points of S with b ≠ c and |ab| = |ac|. This is the definition of α. Indeed, |ab| = |ac| says that a lies on the bisector of bc.

(5) Σ (m_ℓ − 3) ≤ −3, where the sum is over all lines with m_ℓ ≥ 2. This is Melchior's inequality (E. Melchior, *Über Vielseite der projektiven Ebene*, Deutsche Mathematik 5, 1941): if t_m is the number of lines that contain exactly m points of S, then t₂ ≥ 3 + Σ_{m≥4} (m−3)t_m, because S does not lie on one line.

**Lemma 16.** Let f be a function of (m,k) with f(0,0) = f(1,0) = 0, and let p, u, v be numbers with v ≥ 0 and

f(m,k) ≤ p·k + u·m(m−1)/2 + v·(m−3)·[m ≥ 2] for all whole numbers (m,k) with (1a),

where [m ≥ 2] is 1 if m ≥ 2 and 0 otherwise. Then L[f] ≤ p + u − 3v/C.

*Proof.* Add the inequality over all lines with m ≥ 2 or k ≥ 1 and use (2), (3) and (5). ∎

### 5.5 Colour models

Let x₀, …, x₅ be six different points of S. We divide the 15 pairs ij of the indices into classes, the *colours*: two pairs get the same colour if and only if their distances are equal. We write ij ~ kl for this. Since S is 5-free, every five of the six points contain two different pairs of the same colour. Not every partition of the 15 pairs comes from points of the plane.

**Lemma 17.** For six different points of the plane the following is impossible. All indices named are different, unless something else is said.

- (I1) xi ~ xj ~ xk and yi ~ yj ~ yk.
- (I2) ij ~ ik ~ jk ~ xi ~ xj ~ xk.
- (I3) ix ~ iy, jx ~ jy, kx ~ ky, and in addition ij ~ ik ~ jk, or zi ~ zj ~ zk for some z different from i, j, k; here z may be x or y.
- (I4) ap ~ aq, bp ~ bq, ar ~ as, br ~ bs, but not both pr ~ qs and ps ~ qr.

*Proof.* (I1) At most one point has equal distances from three given points: the centre of the circle through them, or none if they lie on a line. (I2) The centre of an equilateral triangle with side s has distance s/√3 from the corners. (I3) The points i, j, k lie on the bisector of xy, so on one line. Three different points of a line are neither the corners of an equilateral triangle nor on a common circle. (I4) The bisectors of pq and of rs both contain a and b, so they are the same line. The reflection in it exchanges p with q and r with s. So |pr| = |qs| and |ps| = |qr|. ∎

A *model* is a partition of the 15 pairs of six points in which every five of the points contain two pairs of the same colour and none of (I1) to (I4) occurs. So every choice of six different points of S gives a model. In the same way we speak of the pattern of three, four or five points; it is the partition of their pairs by equality of the distances.

**Lemma 18** (computer). Up to renaming the points there are 1,858,984 models. The program `colourings.cpp` meets each of them at least once.

*Proof.* Among the six five-point subsets of a model choose one whose pattern has the largest number in a list of the possible patterns; this list contains, up to renaming, all patterns of five points with two pairs of the same colour and without (I1) to (I4). Then rename the points such that this subset is {0,…,4} in the form of the list. The program goes through all these patterns and all colourings of the five pairs with the sixth point. It leaves out a colouring only if it is no model, or if a five-point subset has a larger number than {0,…,4}. So every model is met. It may be met several times; the program evaluates 2,942,208 partitions.

The number is found by the second program `second.cpp`, which makes no use of five-point patterns. It produces the partitions of a set of 15 pairs up to renaming the six points: a partition, written as a word of 15 letters in which the colours are numbered in the order of their first appearance, is kept if no renaming gives a smaller word. It finds 1,974,452 classes of partitions. The numbers of partitions in these classes are added up, and the sum is 1,382,958,545, the number of all partitions of a set with 15 elements (the Bell number B₁₅). So no partition is missing. Then it leaves out those that are not models. ∎

### 5.6 Nine inequalities

From now on x₀, …, x₅ are six different points of S, chosen at random in random order, all choices being equally likely. H is their model, and E is the mean. So H is a random model, and for every property of j different points, the mean number of ordered choices of j of the six indices with the property, divided by the number of all such choices, is the probability that j random different points of S have the property.

For a model H let cnt₀(H), …, cnt₁₀(H) be the numbers of choices of different indices with the properties in the table. For fixed different b, c we say A(v) if vb ~ vc, that is, v is on the bisector of bc, and B(v) if vb ~ bc. The column n_i gives the number of all choices. The choices of (b,c,…) are ordered.

| i | choice | n_i | property |
|---|---|---|---|
| 0 | a, {b,c} | 60 | ab ~ ac |
| 1 | {{a,b},{c,d}} | 45 | ab ~ cd |
| 2 | (b,c,v,x) | 360 | vb ~ bc ~ cx |
| 3 | {a,b,c} | 20 | ab ~ ac ~ bc |
| 4 | (b,c,v) | 120 | A(v) and B(v) |
| 5 | (b,c,v,x) | 360 | A(v) and A(x) |
| 6 | (b,c,v,x) | 360 | A(v) and B(x) |
| 7 | (b,c,v,x) | 360 | A(v), A(x) and bv ~ bx |
| 8 | (b,c,v,x) | 360 | B(v), B(x) and cv ~ cx |
| 9 | (b,c,v,x) | 360 | bv ~ cx and bx ~ cv, but not bv ~ bx |
| 10 | (b,c,v,x) | 360 | vb ~ bc ~ cx and bx ~ vx ~ cv |

Put q_i = E[cnt_i(H)]/n_i, n₄* = (N−2)(N−3) and D = C·(N−2)(N−3)/4, the number of unordered pairs of disjoint pairs of S. If a property concerns (b,c,v,x), then n₄*·q_i is the mean, over all ordered pairs (b,c) of different points of S, of the number of ordered pairs (v,x) of further points with the property. Here a line ℓ is the bisector of bc for 2k_ℓ of the 2C ordered pairs (b,c).

Let a₀ = 5.3, Y₀ = (N−1)(a₀+1) and w = 16·Y₀/(N(N−1)). In the following lemma a₀ need not be close to α; every value gives a true inequality.

**Lemma 19.** The following holds.

- (F1) (N−2)·q₀ ≤ L[mk].
- (F2) D·q₁ ≤ C(N/4 − 1/2) + C(N/4 − 1)·L[mk].
- (F3) w·D·q₁ − 8D·q₂ − 6·C(N,3)·q₃ ≤ N·Y₀²/(N−1) + 2C − wC/2 + (4−w)·C·L[mk].
- (F4) (N−2)(N−3)·q₅ ≤ L[m(m−1)k].
- (F5) (N−2)(N−3)·q₆ + (N−2)·q₄ ≤ 6·L[mk].
- (F6) (N−2)(N−3)·q₇ ≤ L[mk].
- (F7) (N−2)(N−3)·q₈ ≤ L[mk].
- (F8) −(N−2)(N−3)·q₉ ≤ L[−2k(k−1)].
- (F9) (N−2)(N−3)·q₁₀ ≤ 4.

*Proof.* We use (4) throughout. For a ∈ S and a distance s let n_a(s) be the number of points of S at distance s from a, and let e_s be the number of pairs of S with distance s. For different b, c let u(b,c) be the number of points v ≠ b, c of S with |bv| = |bc|, so u(b,c) = n_b(|bc|) − 1. The sum of u(b,c) over all ordered pairs is Σ_a Σ_s n_a(s)(n_a(s) − 1) = 2αC, so the mean of u(b,c) is α.

(F1) The probability is αC divided by N·C(N−1,2) = C(N−2). So equality holds.

(F2) D·q₁ is the number X of unordered pairs of disjoint pairs with the same distance. Two different pairs with the same distance are disjoint or have a point in common, so X = Σ_s C(e_s,2) − αC. Put δ_s = 2e_s/N and Y = Σ_s δ_s². As Σ_s e_s = C, we have

X = N²Y/8 − C/2 − αC.

The number δ_s is the average of n_a(s) over a ∈ S. So N·δ_s² ≤ Σ_a n_a(s)², and N·Y ≤ W₂ := Σ_a Σ_s n_a(s)² = 2αC + 2C. Hence Y ≤ (N−1)(α+1), and (F2) follows.

(F3) Let W₃ = Σ n_b(|bc|)·n_c(|bc|), the sum over all ordered pairs (b,c) of different points of S. For fixed s with e_s > 0 consider the 2e_s ordered pairs with |bc| = s. The average of log(n_b(s)n_c(s)) over them is (2/(2e_s))·Σ_b n_b(s) log n_b(s), and this is at least 2 log δ_s, because the function z log z (with value 0 at z = 0) is convex. By the convexity of the exponential function the average of n_b(s)n_c(s) is at least δ_s². So W₃ ≥ Σ_s 2e_sδ_s² = N·Σ_s δ_s³. Now Σ_s δ_s = N − 1, and by Cauchy's inequality Y² ≤ (N−1)·Σ_s δ_s³. So

W₃ ≥ N·Y²/(N−1) ≥ N·(2Y₀Y − Y₀²)/(N−1).

On the other hand W₃ counts the (b,c;v,x) with |bv| = |bc| = |cx|, v ≠ b, x ≠ c. There are 8D·q₂ of them for which b, c, v, x are different, since N(N−1)(N−2)(N−3) = 8D is the number of ordered choices of four points. If v = x, the three points form an equilateral triangle; there are 6·C(N,3)·q₃ such choices. The choices with v = c are Σ n_c(|bc|) = W₂ in number, and so are those with x = b; the 2C choices with both are counted twice. So W₃ = 8D·q₂ + 6·C(N,3)·q₃ + 2W₂ − 2C. Insert W₂ = 2C(α+1) and Y = (8/N²)(X + C/2 + αC), and note that (2N·Y₀/(N−1))·(8/N²) = w.

(F4) For given (b,c) there are m(m−1) ordered pairs of points on the bisector. Equality holds.

(F5) The left side is the mean over (b,c) of the number of (v,x) with v on the bisector of bc and |bx| = |bc|, x ≠ c; the second term belongs to v = x. This number is m·u(b,c) with m ≤ 6, and the mean of u is α.

(F6) Given v on the bisector of bc, a further point x of the bisector with |bx| = |bv| is the image of v under the reflection in the line bc. So there is at most one x, and the number of pairs (v,x) is at most m.

(F7) Given v with |bv| = |bc|, the point x lies on the circle about b through v and on the circle about c through v. These circles have at most one common point other than v. So there are at most u(b,c) pairs (v,x).

(F8) Let ℓ be the bisector of bc, and let {v,x} be another pair that ℓ mirrors. Take ℓ as the y-axis and b = (p,s), c = (−p,s), v = (q,t), x = (−q,t) with p, q ≠ 0. Then |bv| = |cx|, |bx| = |cv| and |bx|² − |bv|² = 4pq ≠ 0. So (v,x) and (x,v) have the property. For given (b,c) there are at least 2(k_ℓ − 1) such pairs.

(F9) We show that for given (b,c) there are at most four (v,x). Let |bc| = 1, b = (1/2,0), c = (−1/2,0), |bv| = |cx| = 1 and |bx| = |cv| = |vx| = t. The triangles bcv and cbx have the same sides, so x is the image of v = (q,h) under the reflection in the y-axis or in the point 0. We have t² = |cv|² = |bv|² + 2q = 1 + 2q and q² + h² = |bv|² − 1/4 + q = 3/4 + q. If x = −v, then t² = |vx|² = 4(3/4 + q), so q = −1 and h² = −5/4, which is impossible. If x = (−q,h), then 4q² = 1 + 2q. This has two solutions q, and to each belong at most two values of h. ∎

### 5.7 Inequalities with roots

A *rooted inequality* is given by a number s ∈ {3,4,5}, a pattern σ of s points, one or two conditions on a further point v, and a number c. The conditions are of the following kinds:

- *line (i,j)*, i ≠ j: v has the same distance from p_i and p_j;
- *circle (i,q)*: |v p_i| is the distance that belongs to the colour q of σ.

**Lemma 20.** Let p₁, …, p_s be different points of S with the pattern σ. Let n' be the number of those among p₁, …, p_s that satisfy the conditions themselves. (The point p_i satisfies no condition line (i,j) or line (j,i), and no condition circle (i,q).) This number depends only on σ. Let n be the following number:

- 6 for one line condition, 20 for one circle condition;
- 1 for two line conditions (i,j) and (k,l), {i,j} ≠ {k,l}. This case is not used if i, j, k, l are different and p_ip_k ~ p_jp_l and p_ip_l ~ p_jp_k;
- 2 for a line condition and a circle condition, and for two circle conditions with different centres. Two circle conditions with the same centre are not used.

Then at most c = max(0, n − n') points v of S other than p₁, …, p_s satisfy the conditions.

*Proof.* The points of S that satisfy line (i,j) lie on the bisector of p_ip_j, at most 6 of them. Those that satisfy circle (i,q) lie on a circle about p_i, at most 20 of them. Suppose that two line conditions belong to the same line. Then i, j, k, l are different, because the reflection in the line maps p_i to p_j, and it exchanges p_i with p_j and p_k with p_l. So |p_ip_k| = |p_jp_l| and |p_ip_l| = |p_jp_k|, and this case is excluded. Two different lines have at most one common point, a line and a circle at most two, and two circles with different centres at most two. In each case the n' points among p₁, …, p_s that satisfy the conditions are among the points counted. ∎

For a model H let a(H) be the number of ordered choices (i₁, …, i_s, z) of different indices such that the points i₁, …, i_s have, in this order, the pattern σ and z satisfies the conditions. Let b(H) be the number of ordered choices (i₁, …, i_s) with the pattern σ. Let T_s = 6·5·…·(7−s) be the number of all choices of s indices. Adding Lemma 20 over all (p₁, …, p_s) with the pattern σ and dividing by the number of all ordered choices of s points of S, we get

(6) (N−s)·E[a(H)]/(T_s·(6−s)) − c·E[b(H)]/T_s ≤ 0.

The certificate uses 356 inequalities (6): 96 with a circle, 94 with a line, 53 with a line and a circle, 102 with two circles and 11 with two lines. The file `facts.txt` gives them in words. The program checks all conditions of Lemma 20 and computes n and n' for each of them.

### 5.8 Squares, and the end of the proof

Let g be a function that gives a vector with integer coordinates to each pattern in question. The certificate contains five such functions. Each gives a function Q(H) of the model with E[Q(H)] ≥ 0.

(a) *Triples.* Let g(A) depend only on whether the three-point set A ⊂ S has three different distances, exactly two equal ones, or three equal ones. If A and B are chosen independently and uniformly, then E⟨g(A),g(B)⟩ = |E g(A)|² ≥ 0. The probability that A and B have exactly q common points is C(3,q)·C(N−3,3−q)/C(N,3). Given q, the pair (A,B) is distributed like a random pair of three-point subsets of {x₀,…,x₅} with exactly q common points; there are 20, 180, 180, 20 such ordered pairs for q = 0, 1, 2, 3. So E⟨g(A),g(B)⟩ is the mean of the function

Q₁(H) = Σ over all ordered pairs (A,B) of three-point subsets of {x₀,…,x₅} of ω_q·⟨g(A),g(B)⟩, q = |A∩B|,

where ω_q is the probability of q divided by 20, 180, 180, 20.

(b) *Two roots.* Let a, b be two different points of S, and let g(a,b;{c,d}) depend only on the pattern of a, b, c, d, in such a way that it does not change if c and d are exchanged; the program checks this. There are 203 patterns. For fixed a, b choose two pairs {c,d}, {c',d'} ⊂ S∖{a,b} independently and uniformly. The mean of ⟨g(a,b;{c,d}),g(a,b;{c',d'})⟩ is a square, so it is not negative. The two pairs are equal with probability 1/P and have exactly one common point with probability 2(N−4)/P, where P = C(N−2,2); otherwise they are disjoint. Now average over all (a,b). As in (a), the result is the mean of a function Q₂(H): a sum over the ordered pairs of indices (a,b) and the ordered pairs of two-point subsets of the other four, of which 6 are equal, 24 have one common point and 6 are disjoint, with the weights 1/(180P), 2(N−4)/(720P) and (1 − (2N−7)/P)/180.

(c) *Four roots.* Let σ be one of the three patterns of four points p₁, p₂, p₃, p₄ in which the distances p₁p₂, p₁p₃, p₁p₄, p₂p₃, p₂p₄, p₃p₄ have the colours 001234, 012234 or 012345. Let g(p₁,…,p₄;v) depend only on σ and on the pattern of p₁, …, p₄, v. For fixed p₁, …, p₄ with the pattern σ and independent random v, v' ∈ S∖{p₁,…,p₄} the mean of ⟨g(…;v),g(…;v')⟩ is not negative, and v = v' has the probability 1/(N−4). Add over all ordered (p₁,…,p₄) with the pattern σ and divide by the number of all ordered choices of four points of S. Again this is the mean of a function Q₃(H), Q₄(H) or Q₅(H) of the model: 1/360 times the sum, over all ordered choices of four indices whose points have the pattern σ, of (|g(…;v)|² + |g(…;v')|²)/(2(N−4)) + (1 − 1/(N−4))·⟨g(…;v),g(…;v')⟩, where v, v' are the other two points.

In (b) and (c) all orders of the roots with the given pattern are used, and in (a) all pairs of triples. So the functions Q_j(H) do not depend on the numbering of the six points.

**The certificate.** The file `cert.json` contains numbers y₁, …, y₉ ≥ 0 for (F1) to (F9), a number y ≥ 0 for each of the 356 inequalities (6), the five functions g as integer matrices, and the numbers

p = 38147903/50000000, u = 12950639779/125000000000, v = 51802559/500000000

for Lemma 16. For a model H let V(H) be the sum of the left sides of (F1) to (F9), with cnt_i(H)/n_i in place of q_i, and of the inequalities (6), without the sign E, each multiplied by its number y, minus Q₁(H) + … + Q₅(H). (In the file each of the nine inequalities is first divided by a fixed positive number, and the functions g by a power of 2; the README describes the format.) The right sides of (F1) to (F9) are of the form c_j + L[f_j]. So

(7) E[V(H)] ≤ Σ_j y_jc_j + L[Σ_j y_jf_j].

The program `certificate.py` checks the inequality of Lemma 16 for f = Σ_j y_jf_j and all (m,k) with (1a). So the right side of (7) is at most

θ = Σ_j y_jc_j + p + u − 3v/C = 0.99277233….

Then it computes V(H) for all models of Lemma 18. The least value is larger than 0.99460702. So E[V(H)] > θ, a contradiction. This proves f₂(5) ≤ 140. ∎

*Rounding errors.* There are none that matter. θ and the inequality of Lemma 16 are computed with fractions. The counts cnt_i(H), a(H) and b(H) are not negative. The numbers by which cnt_i(H) and a(H) are multiplied are rounded down to multiples of 2⁻⁵⁰, and those that belong to −b(H) are rounded such that the result becomes smaller, too. The squares are computed exactly in 128-bit integers, and their sum is rounded up to a multiple of 2⁻⁵⁰. So the program computes a lower bound for V(H). In `second.cpp` the unit is 2⁻⁶⁰.

The number α does not appear in the certificate: it is only one of the sums over lines. The hypothesis that a line with 6 points mirrors at most 8 pairs is needed for this certificate. With 9 pairs the inequality of Lemma 16 fails for m = 6, k = 9.

## 6. Six to fifteen points

In this section we prove the upper bounds of the table for 6 ≤ n ≤ 15. For n = 6, 7, 8 we first bound the number of points on a line: a 6-free set with 507 or more points has at most 10 points on every line, a 7-free set with 26 or more points at most 21, and an 8-free set in the plane never more than 43. Then a count of colour models as in Sections 5.4 to 5.8 follows, in Section 6.7 for n = 6 and in Section 6.10 for n = 7 and 8. For n = 9, …, 15 the recursion of Section 4.1 is used (Section 6.11). The programs are in the folder `verify/table`, those for Sections 6.7 and 6.10 in `verify/count-six` and `verify/count-seven-eight`. Lemma 10 with its classification is used, and Lemma 9 on which it rests. In Sections 6.7 and 6.10 we also use Sections 5.4 to 5.8, but nothing from Sections 5.2 and 5.3.

Two sets on a line are *similar* if a map x ↦ λx + μ with λ ≠ 0 takes one to the other; so a set is similar to its mirror image. Let f₁(n) be the least m such that any m points on a line contain a good n-set. By Lemma 10 and the set {0,…,10} we have f₁(5) = 12.

### 6.1 First and last segments

**Lemma 21.** Let P = {s₁ < … < s_N} be an n-free set on a line. Let p be the largest number such that {s₁,…,s_p} is (n−1)-free, and p' the largest number such that the last p' points of P form an (n−1)-free set. Suppose p, p' < N. Then N ≤ p + p' + 1. If N = p + p' + 1, then s_N = 2s_{p+1} − s₁, and every good (n−1)-subset of {s₁,…,s_{p+1}} contains s₁ and s_{p+1}.

*Proof.* {s₁,…,s_{p+1}} contains a good (n−1)-set A. If s_N > max A, then A + s_N is not good. The distances of s_N from the points of A are different, because s_N lies on one side of A. So s_N − a = |b − c| for some a, b, c ∈ A, and

s_N ≤ max A + (max A − min A) ≤ 2s_{p+1} − s₁.

If s_N = max A, then s_N = s_{p+1} and the same holds. So W := s_N − s₁ ≤ 2(s_{p+1} − s₁). By reflection W ≤ 2(s_N − s_{N−p'}). Adding the two gives 2W ≤ 2W − 2(s_{N−p'} − s_{p+1}), so s_{N−p'} ≤ s_{p+1} and N − p' ≤ p + 1. If N = p + p' + 1, both inequalities are equalities. Then max A = s_{p+1} and min A = s₁ for every such A. ∎

In particular f₁(n) ≤ 2f₁(n−1).

### 6.2 The search

A *type* is a finite list of vectors in ℤʳ. Its members are the images under those linear maps f: ℤʳ → ℝ that are injective on the list. For r = 1 this is one set of integers up to similarity. For r = 2 we call it a *family*; we can write its members as {u + wt} with a real parameter t. The *relations* of a set A of vectors are all d − d' and d + d', where d, d' are two differences of pairs of A. If A is *formally good*, that is, no two of its differences agree up to sign, then f(A) is good unless f vanishes on one of the relations. If f vanishes on a vector v ≠ 0, then f is a map on the quotient by v, which has rank r − 1.

We look for all n-free sets P = {s₁ < … < s_N} for which {s₁,…,s_p} is (n−1)-free and a member of a given type K, and {s₁,…,s_{p+1}} contains a good (n−1)-set, which then contains s_{p+1}. Two programs do this: `classify6.cpp` for n = 6 and `classify.cpp` for any n. They write P = K + x + Y, where x is s_{p+1} and Y consists of the other need = N − p − 1 points, all larger than x. At first x is a new free coordinate. Then the programs treat *states*, that is, types Q of p + 1 points of which one is called x.

**Lemma 22.** The following step finds, for a state Q of rank r ≥ 2, finitely many vectors v ≠ 0 and finitely many types with N points such that for every solution P = f(Q) + Y, where f is injective on Q, f(x) is larger than all other points of f(Q) and f(Q) contains a good (n−1)-set with x, the map f vanishes on one of the vectors v, or P is a member of one of the types.

*The step.* Let G be a set of formally good (n−1)-subsets of Q that contain x. (`classify6.cpp` takes all of them. `classify.cpp` takes 400 chosen at random if there are more.) If there are none, no f(Q) contains a good (n−1)-set with x, and there is no solution. A *label* of A ∈ G is a vector a + b − c with a, b, c ∈ A, c ≠ a, c ≠ b, c ≠ x (a = b is allowed) that is not a point of Q. A label of a fixed A₀ ∈ G is *generic* if it is a label of every A ∈ G. Let R be the following list of vectors. It contains the relations of A₀. For every non-generic label l of A₀ an A ∈ G without the label l is chosen, and R contains the relations of A and the vectors l − l' for all labels l' of A. Let g be the number of generic labels. If g < need, then up to need − 1 − g non-generic labels may be left out here. If g ≥ need, nothing is left out, and in addition the program goes through the sets of generic labels, adding one label at a time to Q. When the points chosen so far contain a formally good n-set E, the relations of E are put into R and this branch is left; if N points are reached, they are printed as a type.

*Proof.* Let f belong to a solution and vanish on no vector of R. If A ∈ G has its relations in R, then f(A) is good. Let y ∈ Y. As y is larger than all points of f(A), the distances of y from f(A) are different; since f(A) + y is not good, y − f(a) = f(b) − f(c) with a, b, c ∈ A. Here c ≠ x, since f(b) > f(c) and f(x) is the largest point; and c ≠ a, c ≠ b, since y ∉ f(A). As y ∉ f(Q), the vector a + b − c is not a point of Q. So y is the image of a label of A. This holds for A₀. If y = f(l) for a non-generic label l that is not left out, the same argument for the A chosen for l gives f(l) = f(l') for a label l' of A, although l − l' ∈ R. So all points of Y are images of generic labels or of labels that are left out, and different points belong to different labels. If g < need, there are at most g + (need − 1 − g) < need of them, a contradiction. If g ≥ need, Y is the image of a set of generic labels, and P is n-free. A formally good n-set E whose relations are in R would have a good image. So no branch that leads to this set of labels was left, and the program prints it. Conversely, every member of a printed type is n-free: a good n-set in f(T) is the image of a formally good n-set of T, and T contains none. ∎

The program then goes on with the quotients of Q by all vectors of R; states in which two points coincide are dropped. For r = 2 it uses more. The maps f with f(x) larger than the other points of f(Q) form a cone of angle less than 180°. It is cut at all f for which f(l) = f(x) for a label l of A₀ or f(k) = f(k') for two points of K; the vectors on which these f vanish are put into R. On each of the open pieces only those labels l are used for which f(l) > f(x). For r = 1 what remains is a finite search in integers, for x above and for x below K. So both orientations of K are covered.

The program has two variants. In the variant for *equality in Lemma 21* we have p = p' and N = 2p + 1. It tries each point of K as s₁. If some A ∈ G does not contain s₁, then by Lemma 21 f(A) is not good, so only the relations of this A are followed. In addition 2s_{p+1} − s₁ must be the largest point of Y. In the variant for *extensions* Q is a known set of N' points, and x is its largest point; then the good (n−1)-sets need not contain x. This finds all n-free sets of N points whose first N' points are in a known list.

### 6.3 Points on a line without a good six-set

**Lemma 23** (computer). Up to similarity the 6-free sets with 11 to 17 points on a line are {0,…,10} and the following. (A set of integers may be listed although it is a member of a family.)

| points | sets of integers | families with one real parameter |
|---|---|---|
| 11 | 59,611 | 187 |
| 12 | 17,316 | 35 |
| 13 | 4,124 | 5 |
| 14 | 767 | 1: {0,…,6} + {t, t+1, …, t+6} |
| 15, 16, 17 | 99, 10, 1 | none |

Here + between two sets of numbers means the union, as it does in A + y. The five families with 13 points are {0,…,6} with six of the points t, t+1, …, t+6, and {0,…,6} + {t, t+1, t+2} + {4−t, 5−t, 6−t}. The only set with 17 points is {0,…,16}.

*Proof.* Let N be 11, 12 or 13, and define p and p' as in Lemma 21 for n = 6. By Lemma 10 a 5-free set on a line has at most 11 points, and {0,…,10} is the only one with 11 points. So we may suppose p, p' < N. After a reflection p ≥ p', and Lemma 21 gives p ≥ 6 for N = 11 or p = p' = 5; p ≥ 6 for N = 12; and p ≥ 7 for N = 13 or p = p' = 6. The set {s₁,…,s_{p+1}} contains a good five-point set, which must contain s_{p+1}. So K = {s₁,…,s_p} contains a good four-point set, and it is a member of one of the types that `line.cpp` lists in Lemma 10 for 5 to 11 points. `classify6.cpp` is run for all these types, in the cases p = p' in the variant for equality. `canon.py` brings the families that it prints to a normal form: every three points of the family that are affinely independent in ℤ² are tried as (0,0), (1,0), (0,1), and the smallest result is kept.

A set with 14 or more points contains its first 13 points, which are in the list for 13 points. They contain a good five-point set, since a 5-free set has at most 11 points. The variant of `classify.cpp` for extensions finds the sets with 14 to 17 points. ∎

**Lemma 24** (computer). f₁(6) = 18: any 18 points on a line contain a good six-point set, and {0,…,16} contains none.

*Proof.* The variant for extensions finds no set with 18 points. There is a second proof, which uses only Lemmas 10 and 21. If N = 18, then p ≥ 9 after a reflection, and all 5-free sets with 9, 10 or 11 points are similar to one of 55 + 9 + 1 sets of integers. For each of them, in both orientations, and for every real position of s_{p+1}, `line18.py` shows in exact arithmetic that there are not enough points to follow. The same program finds {0,…,16} for N = 17. ∎

The repository github.com/miniminer-droid/lean-formalisations (Erdős problem 530) proves f₁(5) = 12 and that 17 is not enough for six points; Beltran's text (Section 1) reports the value 18. I do not know a published proof of it.

**Lemma 25.** A circle contains at most 34 points of a 6-free set.

*Proof.* On a half-open half circle the chord length increases strictly with the arc between the end points. So the points of the set on it, unrolled to a line, form a 6-free set, and by Lemma 24 there are at most 17 of them. A circle is the union of two half-open half circles. ∎

### 6.4 Places

Let P be a set of points on a line ℓ, which we take as the x-axis. In this section a *place* of P is a point y off ℓ such that A + y is not good for every good five-point set A ⊂ P. If S is 6-free and P ⊂ S, then all points of S off ℓ are places of P. For each A, a place y has the same distance from two points of A, or its distance from a point of A is one of the ten distances of A. So it lies on one of the 10 bisectors or one of the 50 circles that belong to A. A curve that belongs to every good A ⊂ P is called *common*; a place on no common curve is called *isolated*. If P has c common curves and i isolated places and no line contains more than |P| points of S, where |P| ≤ 34, then by Lemma 25

(8) |S| ≤ |P| + 34c + i.

**Lemma 26** (computer). Let S be a 6-free set in the plane.

(a) If a line contains 13 or more points of S, then |S| ≤ 227.

(b) If no line contains more than 12 points of S and P = S ∩ ℓ has 12 points and is not similar to one of the two sets with 12 points in the file `critical.txt`, then |S| ≤ 506.

(c) If no line contains more than 11 points of S and P = S ∩ ℓ has 11 points and is neither similar to {0,…,10} nor to one of the 35 sets with 11 points in the file `critical.txt`, then |S| ≤ 506.

*Proof.* In (a) let P be a set of 13 points of S on the line. In all cases P is one of the sets of Lemma 23 or a member of one of the families.

*Sets of integers.* Take one good A₀ ⊂ P. For each of its 60 curves, `places.cpp` either finds that it is common, or takes a good A without this curve and tests all intersections with the 60 curves of A. The test is exact: for y = (u,v) write 2u = S/D and |y|² = Q/D with integers S, Q, D; then y lies on the bisector of a and b if (a+b)D = S, and |y − a| = d if Q − Sa + a²D = d²D. In (a) no curve is common, and there are 210 places for {0,…,12} and at most 42 for all other sets. In (b) and (c) the program counts in place of i all places that it meets, also those on common curves; this can only make the right side of (8) larger. Its largest value is 350 in (b) and 503 in (c), where the sets that are excluded are left out.

*Families.* Let P = {u + wt}; the program treats t > 0, and t < 0 as the family {u − wt}. Call t *exceptional* if t = 0 or if two differences, or two sums of two points, that are formally different become equal, for differences also up to sign. There are finitely many such t, and they are rational. `exceptional.py` lists the sets of integers that belong to them. Those that have |P| different points and are 6-free are treated like the others: 78 sets in (a), 525 in (b), 3053 in (c). The largest values are again 210, 350 and 503, without the sets that are excluded. For every other t the good subsets of P are the formally good ones, and curves that are formally different are different. As before, a place is an intersection of a curve c₁ of A₀ with a curve of a set A that has no curve c₁. There are finitely many pairs of curves, and each pair has at most two common points. For them S, Q, D are polynomials in t, and the condition that y lies on a given curve of a set A_j is an equation of degree at most 3 in t with integer coefficients. `families.cpp` divides these polynomials by the linear factors that vanish at exceptional t. It cuts the range 0 < t ≤ 40 into intervals of length 1/4. A pair of curves is counted for an interval if each of up to 14 sets A_j has an equation that may have a root there, by Taylor's formula at the midpoint in exact integers. An interval is halved as long as the count is too large. For t > 40 the signs of the coefficients of the polynomials in t − 40 are used. No curve is common. There are at most 210 places in (a), 494 in (b) and 494 in (c).

So |S| ≤ 17 + 210 = 227 in (a), as the line has at most 17 points of S by Lemma 24, and |S| ≤ 506 in (b) and (c), since 12 + 494 and 11 + 494 are at most 506. ∎

### 6.5 Points on special circles

For the sets that are left we use a point of S on one of the common circles. Let P be a set of integers on the x-axis, 𝒞 a finite set of circles with centre in P and integer radius, ℒ a finite set of lines 2X = c with c an integer, and Z a finite set of points. The curves in 𝒞 and ℒ are called *special*. Let S be a 6-free set with P ⊂ S such that no line contains more than |P| points of S.

Suppose that x ∈ S lies on a special circle, with centre i and radius d. We may suppose that x lies above the axis, since S may be replaced by its mirror image in the axis. The program `arcs.cpp` gives an upper bound for the number of points y of S off the axis that lie on a special curve or belong to Z. It writes

x = (i + s·d(1−t²)/(1+t²), 2dt/(1+t²)), 0 < t ≤ 1, s = ±1,

and cuts the range of t into *windows*, in which it computes with intervals.

*Good sets with x.* For a window let 𝒯 be the good four-point sets T ⊂ P for which T + x is certainly good for all x of the window. Next to the axis the distances of x from P come close to integers, and an exact rule is used: with δ = 2dt²/(1+t²) we have

|x − q|² = (i + sd − q)² − 2s(i − q)δ.

Let w be the largest difference of two points of P, and suppose 2wδ < 1. Then for q ≠ i these numbers are not integers, since 0 < 2|i − q|δ < 1. For q ≠ q' the numbers |x − q|² and |x − q'|² differ by an integer plus 2s(q − q')δ, and 0 < 2|q − q'|δ < 1; so they are different. So T + x is good, except if i ∈ T and d is a distance of T.

*Points on a special circle.* Let y ∈ S lie on the special circle with centre j and radius e. Take T₀ ∈ 𝒯. As T₀ + x + y is not good, y satisfies one of the equations

|y−p| = |y−q|, |y−p| = |x−q|, |y−p| = |q−q'|, |y−x| = |y−p|, |y−x| = |x−p|, |y−x| = |q−q'|

with points p, q, q' of T₀. T₀ is chosen such that none of these equations describes the circle itself for any x of the window. Then each of them has at most two solutions on the circle, and the program encloses them in boxes. A box is left out if some T ∈ 𝒯 makes T + x + y certainly good for all x of the window and all y of the box. A solution on the axis is left out, too, if its abscissa is known exactly. In the test of T + x + y next to the axis one more exact rule is used: if the abscissa of y is known exactly and |y − p|² is an integer, it is different from |x − q|² for all q ≠ i. The number of boxes that remain bounds the number of points y; the point x itself is counted, because it satisfies |y − p| = |x − p|. The program may try several sets T₀ and take the smallest count, and it never counts more than 34 points on a circle (Lemma 25).

*Other points.* The points on a special line are treated in the same way, and never more than |P| are counted on one line. For z ∈ Z the program looks for a T ∈ 𝒯 such that T + x + z is good for all x of the window; if there is none, z is counted.

A window is halved as long as the total exceeds a given limit, at most 14 times. If it still exceeds the limit, the window stays *open*.

*Second pass.* If some symmetry of P, or the reflection in the axis, moves a point of S on the special circles to a point x of a window that is not open, the limit holds. Otherwise all points of S on the special circles lie on the short arcs that belong to the open windows, or on their images under the symmetries. Then the program counts again for x in these windows, and on the special circles it counts only boxes that meet one of these arcs or images. Here more sets T₀ are tried, and the windows are halved further where necessary. If this count still exceeds the limit for some of the windows, there can be a further pass, with these windows only, for the same reason: if some symmetry or the reflection moves a point of S on the special circles into one of the other windows, the limit holds; otherwise all points of S on the special circles lie on the arcs of the windows that are left, or on their images.

*Rounding.* All numbers are intervals of double precision numbers. After each operation the ends are moved outwards by |v|·2⁻⁵² + 10⁻³⁰⁰, at least one unit in the last place. Only the four operations and the square root are used. Only the coordinate ranges of the open arcs in the second pass are computed in ordinary double precision and then enlarged by 10⁻⁹ on each side.

**Lemma 27** (computer). Let S be a 6-free set in the plane and P = S ∩ ℓ. If P is similar to one of the 37 sets in `critical.txt` and no line contains more than |P| points of S, then |S| ≤ 506.

*Proof.* The file contains {0,…,11}, {0,…,10,12} and 35 sets with 11 points. For each of these sets `special.py` computes the common curves and the isolated places exactly. Let 𝒞 and ℒ be the common circles and lines and Z the set of the isolated places. The set {0,…,11} has 18 common circles, with centres 0 and 11 and radii 1, 2, 3, 4, 5, 7, 8, 9, 11, three common lines, and 532 isolated places.

*Case 1: S has no point on a common circle.* Then |S| ≤ |P| + |P|·|ℒ| + (number of isolated places in S). For some of the sets it is enough to count all isolated places; this gives at most 497. For the others let x be one isolated place in S. For every other isolated place z in S and every good four-point set T ⊂ P the set T + x + z is not good. `compatible.py` counts, for each x, the places z for which this is so. If the largest number is m, then S contains at most 1 + m isolated places. This gives |S| ≤ 70. (In this test two squared distances count as equal if they differ by less than 10⁻⁷. This can only make m larger, because the rounding errors are much smaller.) For {0,…,11} we have m = 10 and get |S| ≤ 12 + 3·12 + 11 = 59.

*Case 2: S has a point on a common circle.* `arcs.cpp` shows that S has at most 506 − |P| points off ℓ, that is 494 or 495. Windows stay open only for {0,…,8,10,11}. There are two of them, and in the second pass the count is at most 103. So |S| ≤ 506. ∎

### 6.6 The set {0,…,10}

Let S be a 6-free set in the plane, no line containing more than 11 points of S, and P = S ∩ ℓ = {0,…,10}. This set has no good five-point subset, so every point off ℓ is a place. But it has 110 good four-point subsets T. Let Γ consist of the 110 circles with centre in P and radius 1, …, 10 and the 19 lines X = c/2, 1 ≤ c ≤ 19. If a point x off ℓ is on no curve of Γ, then T + x is good for all 110 sets T.

**Lemma 28** (computer). At most 26 points of S off ℓ lie on no curve of Γ.

*Proof.* Let x = (X,·) and y = (Y,·) be two such points. For every T the sets T + x and T + y are good, but T + x + y is not. So every T contains

- (a) two points p, q, perhaps equal, with |x − p| = |y − q|, or
- (b) a point p with |x − y| = |x − p|, or
- (c) a point q with |x − y| = |y − q|, or
- (d) two points with distance |x − y|.

There is at most one p ∈ P as in (b) and at most one q ∈ P as in (c), because x and y are on none of the 19 lines. If both exist, then |x − p| = |y − q|, so (p,q) is a pair as in (a). If (d) occurs, neither (b) nor (c) does, because otherwise x or y would have an integer distance at most 10 from a point of P.

Put M = |x|² − |y|². Then |x − p| = |y − q| is the linear equation

(9) 2pX − 2qY − M = p² − q².

Let E be the set of all pairs (p,q) ∈ P × P that satisfy (9). If the equation of a pair is a linear combination of the equations of pairs in E, the pair is in E, too. So E is one of finitely many sets, and its *rank*, the number of independent equations, is at most 3. For given E, (b), (c) and (d) can only help in the way described: by one point p, by one point q, by both if (p,q) ∈ E, or by one distance. The programs test whether every T can satisfy one of (a) to (d) in this way.

*Rank at most 2.* `outside2.py` goes through all sets E of rank 0, 1 and 2; there are 6528 of rank 2. Only 11 of them, all of rank 2, pass the test. One is {(p,p)}; then X = Y and M = 0, and y is the mirror image of x in ℓ. In the other 10 the numbers q are all different, so two of the equations (9) determine Y and M when X is given. So there are at most two points y for given x.

*Rank 3.* `outside3.py` goes through all 141,097 solutions (X,Y,M) of three independent equations (9). Those for which X or Y is one of the numbers c/2, 1 ≤ c ≤ 19, are left out. Of the others that pass the test at most two have the same X. So there are at most four such points y for given x.

Altogether there are at most 1 + 10·2 + 2·2 = 25 points y besides x. ∎

**Lemma 29** (computer). |S| ≤ 506.

*Proof.* If S has no point on the 110 circles, then |S| ≤ 11 + 19·11 + 26 = 246. Otherwise let x ∈ S be on one of them. By the symmetries of P we may suppose that x is above the axis and that its circle has a centre i ≤ 4, or i = 5 and s = 1 in the notation of Section 6.5. These are 110 quarter circles, each given by 0 < t ≤ 1. We apply `arcs.cpp` with the 110 circles and the 19 lines as special curves, Z empty and the limit 469. In the first pass 309 windows stay open. They belong to short arcs next to points of the axis and next to a few other points. In the second pass the count is at most 469 for 287 of these windows, and larger, up to 641, for the other 22. All these 22 windows are at t = 0, next to the axis. In the third pass, with the 22 windows only, the largest count is 433. So at most 469 points of S lie on Γ, and |S| ≤ 11 + 26 + 469 = 506. ∎

**Proposition 30.** A 6-free set S with 507 or more points has at most 10 points on every line.

*Proof.* Let L be the largest number of points of S on a line. If L ≥ 13, use Lemma 26 (a). If L = 12, use Lemma 26 (b) and Lemma 27. If L = 11, use Lemma 26 (c), Lemma 27 and Lemma 29. ∎

### 6.7 Six points

**Proposition U** (computer-assisted). f₂(6) ≤ 507.

Suppose that this is false. Then there is a 6-free set S in the plane with exactly N = 507 points. By Proposition 30 no line contains more than 10 points of S, and by Lemma 25 no circle contains more than 34. We repeat Sections 5.4 to 5.8 for this S. In this subsection N = 507, C = C(N,2) = 128,271, and everything that is not mentioned remains as it is there. The changes are the following.

**Sums over lines (Section 5.4).** Instead of (1a) we have

(1b) 0 ≤ m ≤ 10, 0 ≤ k ≤ ⌊(N − m)/2⌋.

There is no other bound for the number of pairs that a line mirrors; nothing like Proposition S is needed. The equations (2), (3), (4) and the inequality (5) hold for every finite set that does not lie on one line, and S does not, because N > 10. In Lemma 16 the inequality for f is now required for all whole numbers (m,k) with (1b). The proof is the same.

**Models (Section 5.5).** Let x₀, …, x₅ be six different points of S. Now we only know that these six points together contain two different pairs with equal distances. Five of them may have ten different distances. Lemma 17 holds for any different points of the plane. So in this subsection a *model* is a partition of the 15 pairs of six points that has at most 14 classes and in which none of (I1) to (I4) occurs.

**Lemma U1** (computer). Up to renaming the points there are 1,860,642 models. The program `models.cpp` meets each of them at least once.

*Proof.* This is proved like Lemma 18. The list of the patterns of five points now contains, up to renaming, all patterns without (I1) to (I4), also the one with ten different distances; there are 1231 of them. Only the partition with 15 classes is left out at the end. The program evaluates 3,118,009 partitions. The number of models is found by the second program `second.cpp` in the folder `count-six`, which produces all partitions of the 15 pairs up to renaming as in the proof of Lemma 18, again with the Bell number B₁₅ as a check. ∎

**Inequalities (Section 5.6).** The numbers cnt₀(H), …, cnt₁₀(H) are defined as before. For (b,c,v,x) we write X(v,x) for the property of number 9, that is, bv ~ cx and bx ~ cv, but not bv ~ bx. There are three more properties:

| i | choice | n_i | property |
|---|---|---|---|
| 11 | (b,c,v,x) | 360 | X(v,x) and bc ~ vx, but neither bc ~ bv nor bc ~ bx |
| 12 | (b,c,v,x) | 360 | X(v,x) and bc ~ vx, and bc ~ bv or bc ~ bx |
| 13 | (b,c,v,x) | 360 | X(v,x) and bc ~ bv |

Now a₀ = 9.5, and Y₀ and w are defined with this a₀ and N = 507. The inequalities (F1), (F2), (F3), (F4), (F6), (F7) and (F9) of Lemma 19 hold without change: their proofs use neither that S is 5-free nor a bound for the points on a line or a circle. The proof of (F5) uses m ≤ 6. With m ≤ 10 it gives

(F5') (N−2)(N−3)·q₆ + (N−2)·q₄ ≤ 10·L[mk].

(F8) is replaced by four inequalities.

**Lemma U2.** The following holds.

- (G1) (N−2)(N−3)·(−q₉ + q₁₁/3) ≤ L[−2k(k−1)].
- (G2) (N−2)(N−3)·(q₁₃ − q₉ + q₁₁/3) ≤ L[mk − 2k(k−1)].
- (G3) (N−2)(N−3)·((2/3)·q₁₁ + q₁₂) ≤ 18.
- (G4) (N−2)(N−3)·q₁₂ ≤ 4.

*Proof.* Fix an ordered pair (b,c) of different points of S and let ℓ be its bisector. Let v, x be two further points with X(v,x). Then |bv| = |cx| and |cv| = |bx|, so the triangles b, c, v and c, b, x have the same sides. Hence x is the image of v under one of the two isometries of the plane that exchange b and c: the reflection in ℓ, or the reflection in the midpoint of bc. In the first case we say that (v,x) is of *type I*, otherwise of *type II*.

If (v,x) is of type I, then v is not on ℓ, as x ≠ v, and {v,x} is a pair mirrored by ℓ and different from {b,c}. Conversely, if {v,x} is such a pair, then (v,x) and (x,v) have the property X, as was shown in the proof of (F8). So there are exactly 2(k_ℓ − 1) pairs (v,x) of type I, and the mean of this number over all (b,c) is L[2k(k−1)].

Suppose now that also |bc| = |vx|. If (v,x) is of type I, then {b,c} and {v,x} are two different pairs of the same length with the same bisector. So b, c, x, v are the corners of a rectangle with the side bc, and {|bv|, |bx|} consists of the length of the other side and that of a diagonal. The rectangle is a square if and only if one of |bv|, |bx| is |bc|. If (v,x) is of type II, then bc and vx bisect each other and have the same length. So they are the diagonals of a rectangle, |bc| is larger than |bv| and |bx|, and the rectangle is not a square, because |bv| ≠ |bx|.

So the choices (b,c,v,x) with property 11 belong to rectangles that are not squares, and conversely every ordered choice of the four corners b, c, v, x of such a rectangle for which bc and vx are opposite sides or the two diagonals has property 11. Each rectangle gives 3·8 = 24 of them. In 8 of them bc and vx are the diagonals; these are of type II, and the 16 others are of type I. Let r₁ and r₂ be the means over (b,c) of the numbers of (v,x) of type I and of type II with property 11. We have seen that r₂ = r₁/2. So with n₄* = (N−2)(N−3) we have n₄*·q₁₁ = r₁ + r₂, r₂ = n₄*·q₁₁/3 and r₁ = (2/3)·n₄*·q₁₁. All (v,x) with property 12 are of type I and belong to squares with the side bc.

(G1) The mean number of (v,x) of type II is n₄*·q₉ − L[2k(k−1)], and it is at least r₂.

(G2) If (v,x) is of type I with |bv| = |bc|, then v determines x, and v is one of the u(b,c) points of S other than b and c with |bv| = |bc|. The mean of u is α = L[mk]. If (v,x) is of type II with |bv| = |bc|, it does not have property 11. So the mean number of these (v,x) is at most the mean number of (v,x) of type II minus r₂, that is, at most n₄*·q₉ − L[2k(k−1)] − n₄*·q₁₁/3. The sum of the two bounds is a bound for n₄*·q₁₃.

(G3) For given (b,c) let (v,x) be of type I with property 11 or 12. Then v and x lie on the two lines through b and c that are perpendicular to bc, one on each. Each of these lines contains at most 10 points of S, one of which is b or c. So there are at most 9 pairs {v,x}, and at most 18 pairs (v,x). The mean of the number of these (v,x) is r₁ + n₄*·q₁₂.

(G4) There are only two squares with the side bc, and each gives two pairs (v,x). ∎

**Inequalities with roots (Section 5.7).** In Lemma 20 the number n is now 10 for one line condition and 34 for one circle condition; the other cases are unchanged, and so is the proof. The certificate uses 900 inequalities (6): 139 with a circle, 181 with a line, 215 with a line and a circle, 325 with two circles and 40 with two lines. The file `count-six/facts.txt` gives them in words.

**Squares and the end (Section 5.8).** The three kinds of squares are the same, for the same patterns, with N = 507. That S is 5-free was not used there. The file `count-six/cert.json` contains numbers y ≥ 0 for the twelve inequalities (F1), (F2), (F3), (F4), (F5'), (F6), (F7), (F9), (G1), (G2), (G3), (G4) and for the 900 inequalities (6), five functions g as integer matrices, and the numbers

p = 902225879/1000000000, u = 7673296309/1000000000000, v = 479581/62500000

for Lemma 16. The function V(H) is defined as before, now with these inequalities. The program `count-six/certificate.py` checks the inequality of Lemma 16 for all (m,k) with (1b) and the conditions of Lemma 20, and finds

E[V(H)] ≤ θ = 0.98392766….

Then `models.cpp` computes V(H) for all models of Lemma U1, with the same rounding as in Section 5.8. The least value is larger than 0.99806043. So E[V(H)] > θ, a contradiction. This proves Proposition U. ∎

### 6.8 Seven points: points on a line

**Lemma 31** (computer). (a) Up to similarity there are exactly 1520 sets of 22 points on a line that are 7-free. All of them are similar to sets of integers; their widths are between 21 and 33.

(b) There are exactly 176, 14 and 1 such sets with 23, 24 and 25 points, and none with 26 points. So f₁(7) = 26; the only set with 25 points is {0,…,24}.

(c) Let P be one of the 1520 sets, on a line ℓ. For every point y off ℓ there is a good six-point set A ⊂ P such that A + y is good.

*Proof.* (a) Let P = {s₁ < … < s₂₂} be 7-free and define p and p' as in Lemma 21 for n = 7. By Lemma 24 both are at most 17, so 22 ≤ p + p' + 1, and after a reflection p ≥ 11. {s₁,…,s_{p+1}} contains a good six-point set, which must contain s_{p+1}. So K = {s₁,…,s_p} contains a good five-point set. Hence it is not {0,…,10}, and it is one of the 81,928 sets of integers or a member of one of the 228 families of Lemma 23. For each of them `classify.cpp` is run with n = 7 and N = 22. It finds 1520 sets of integers and no family.

(b) The first 22 points of a 7-free set with more than 22 points are one of the 1520 sets or its mirror image, and they contain a good six-point set by Lemma 24. The variant of `classify.cpp` for extensions gives the numbers. The set {0,…,24} is 7-free, since the program finds it.

(c) If A + y is not good, then y lies on one of the 15 bisectors of pairs of A or on one of the 90 circles with centre in A whose radius is one of the 15 distances of A. `places_n.cpp` works like `places.cpp`: it takes one good A₀, and for each of its 105 curves a good A without this curve, which exists in all cases, and tests all intersections with the 105 curves of A exactly. No point y off ℓ passes the test for all good sets A that are used. (If P has 3000 or more good six-point sets, 400 of them, chosen at random, are used. This can only make the number of points larger.) ∎

**Proposition 32.** A 7-free set S in the plane with 22 or more points on a line has at most 25 points.

*Proof.* Let P consist of 22 points of S on the line ℓ. By Lemma 31 (c) S has no point off ℓ, and by Lemma 31 (b) |S| ≤ 25. ∎

### 6.9 Eight points: points on a line

**Lemma 33** (computer). f₁(8) ≤ 44: any 44 points on a line contain a good eight-point set.

*Proof.* Let P = {s₁ < … < s₄₄} be 8-free and define p and p' for n = 8. By Lemma 31 (b) both are at most 25, so 44 ≤ p + p' + 1, and after a reflection p ≥ 22. So K = {s₁,…,s_p} is one of the 1520 + 176 + 14 + 1 = 1711 sets of Lemma 31, in one of its two orientations, and {s₁,…,s_{p+1}} contains a good seven-point set. `classify.cpp` with n = 8 and N = 44 finds no such P. ∎

This is probably not sharp. The set {0,…,33} is 8-free, because it is known that 8 different integers with 28 different distances span at least 34. So 35 ≤ f₁(8) ≤ 44.

### 6.10 The count for seven and eight points

**Proposition 38** (computer-assisted). f₂(7) ≤ 1855.

**Proposition 39** (computer-assisted). f₂(8) ≤ 6055.

Let n be 7 or 8, let N = 1855 for n = 7 and N = 6055 for n = 8, and suppose that the proposition for n is false. Then there is an n-free set S in the plane with exactly N points. As in Section 6.7 we repeat Sections 5.4 to 5.8 for this S. In this subsection C = C(N,2), and everything that is not mentioned remains as it is in Section 5 with the changes of Section 6.7. Three things are different. There are other numbers for points on a line and on a circle, there are more inequalities for lines, and there is a new kind of inequality, which uses that S is n-free. That is needed here because six points of S may now have 15 different distances. The numbers are the following.

| | n = 7 | n = 8 |
|---|---|---|
| N, the number of points of S | 1855 | 6055 |
| μ, the largest number of points of S on a line | 21 | 43 |
| ν, the largest number of points of S on a circle | 50 | 86 |
| a₀ in (F3) | 21 | 41 |

The bound μ is Proposition 32 for n = 7, as N > 25, and Lemma 33 for n = 8.

**Lemma 34.** No circle contains more than ν points of S.

*Proof.* A circle is the union of two half circles, each with one of its two end points. On such a half circle the distance of two points increases strictly with the arc between them. So the points of S on it, unrolled to a line, form an n-free set on this line. By Lemma 31 (b) it has at most 25 points for n = 7, and by Lemma 33 at most 43 for n = 8. ∎

**Sums over lines (Section 5.4).** Instead of (1a) we have

(1c) 0 ≤ m ≤ μ, 0 ≤ k ≤ ⌊(N − m)/2⌋.

The set S does not lie on one line, so (2) to (5) and Lemma 16 hold, now with (1c) in place of (1a).

**Models (Section 5.5).** The six points x₀, …, x₅ may form a good set. So in this subsection a *model* is any partition of the 15 pairs of six points in which none of (I1) to (I4) occurs. These are the models of Section 6.7 and the partition into 15 classes, for which nothing has to be excluded. By Lemma U1 there are 1,860,643 models up to renaming the points. The program `models.cpp` in the folder `count-seven-eight` meets each of them at least once, and evaluates 3,118,010 partitions.

**Inequalities (Section 5.6).** We use the same twelve inequalities as in Section 6.7. The inequalities (F1), (F2), (F3), (F4), (F6), (F7), (F9), (G1), (G2) and (G4) hold for every finite set of at least six points, because their proofs use neither that S is n-free nor a bound for the points on a line. In (F3) the numbers Y₀ and w are defined with N and a₀ from the table; the inequality is true for every a₀. In (F5) and (G3) the number 10 of points on a line is replaced by μ, and with the same proofs we get

(F5'') (N−2)(N−3)·q₆ + (N−2)·q₄ ≤ μ·L[mk],

(G3') (N−2)(N−3)·((2/3)·q₁₁ + q₁₂) ≤ 2(μ − 1).

There are also inequalities that contain no q_i. They say that not too many lines contain many points.

**Lemma 35.** Let s > 1 be a whole number and B_s ≥ N a whole number such that G(M, B_s + sM) > 0 for all real M ≥ 0, with G as in Lemma 5 (c). Then

- (H_s) 0 ≤ B_s/C + L[−max(0, m − s)],
- (J_s) 0 ≤ ⌊N/2⌋·B_s/C + L[−k·max(0, m − s)].

*Proof.* By Lemma 5 (c), with I₀ = B_s + sM₀, any M lines have at most B_s + sM incidences with S. Take any set of lines with m > s, and let M be their number. Then the sum of m − s over these lines is at most B_s. For the set of all lines with m > s this is (H_s). For 1 ≤ i ≤ ⌊N/2⌋ take now the lines with m > s and k ≥ i, and add the ⌊N/2⌋ inequalities. A line with m > s is counted k times, because k ≤ ⌊N/2⌋. This gives (J_s). ∎

The certificate for n = 7 uses (H_s) for s = 4, 6, 8, …, 18. The one for n = 8 uses (H_s) and (J_s) for s = 4, 8, 12, …, 40 and for s = 30 and 31. The program finds B_s with whole numbers: 58N²·G(M, B_s + sM) is a cubic polynomial in M, its leading coefficient and its value at 0 are positive, and its discriminant is negative. So it has exactly one real root, this root is negative, and the polynomial is positive for M ≥ 0. For example B₁₆ = 24,091 for n = 7, and B₃₀ = 66,655 for n = 8.

**Inequalities with roots (Section 5.7).** The number that is called n in Lemma 20 is now μ for one line condition and ν for one circle condition. The other cases are unchanged, and so is the proof. The numbers of inequalities (6) in the two certificates are these; the files `facts7.txt` and `facts8.txt` give the inequalities in words.

| | circle | line | line and circle | two circles | two lines | together |
|---|---|---|---|---|---|---|
| n = 7 | 243 | 135 | 205 | 346 | 48 | 977 |
| n = 8 | 198 | 67 | 112 | 243 | 48 | 668 |

**Reasons and types.** Let A ⊂ S be a good set and v ∈ S∖A. A subset R ⊂ A with two or three points is a *reason* of (A,v) if R + v contains two different pairs with equal distances. If (A,v) has a reason, then A + v is not good. Conversely, if A + v is not good, there is a reason. For A + v contains two different pairs with equal distances, and v belongs to one of them, because A is good. So the two pairs contain together at least two and at most three points of A, and if we take these points as R, then R + v contains both pairs. If u ∈ A, then the reasons of (A − u, v) are those reasons of (A,v) that do not contain u.

For a good five-point set Q ⊂ S and v ∈ S∖Q the *type* t(Q,v) is the set of all reasons of (Q,v), up to renaming the points of Q. The type 0 is the empty set of reasons; it means that Q + v is good.

**Lemma 36.** Let S be a 7-free set with N ≥ 7 points, let D = N − 5 (in this lemma and the next one) and r = (N−6)/(6D). Let f ≥ 0 be a function on the types with f(0) = 0 and

(10) Σ_{u∈A} f(t(A−u, v)) ≥ 1 for every good six-point set A ⊂ S and every v ∈ S∖A for which A + v is not good.

Let 0 < a < 1, and put φ(0) = a − r and φ(t) = max(0, √f(t) − √a)² for all types t ≠ 0. Then

(11) Σ_Q Σ_{v∈S∖Q} φ(t(Q,v)) ≥ 0,

where Q runs through the good five-point subsets of S.

*Proof.* If there is no good five-point set, the sum is empty. If there is no good six-point set, the following two sums over A are empty, and the proof remains valid. For a good five-point set Q let κ(Q) be the number of v ∈ S∖Q with t(Q,v) ≠ 0, and let F(Q) = Σ_v f(t(Q,v)), where v runs through S∖Q. The pairs (Q,w) with w ∈ S∖Q and Q + w good correspond to the pairs (A,u) with a good six-point set A and u ∈ A, by A = Q + w and u = w. For each Q there are D − κ(Q) such points w. So the number of good six-point sets is (1/6)·Σ_Q (D − κ(Q)). In F(A − u) the point v = u contributes f(0) = 0. Hence by (10)

Σ_Q (D − κ(Q))·F(Q) = Σ_A Σ_{u∈A} F(A − u) = Σ_A Σ_{v∈S∖A} Σ_{u∈A} f(t(A−u, v)) ≥ Σ_A (N − 6) = rD·Σ_Q (D − κ(Q)).

Here we used that S is 7-free: for no v ∈ S∖A the set A + v is good. So

(12) Σ_Q (D − κ(Q))·(F(Q) − rD) ≥ 0.

Now fix Q. For a type i ≠ 0 let x_i be the number of v of type i, divided by D, and write f_i for f(i). Let x = Σ_{i≠0} x_i = κ(Q)/D, so 0 ≤ x ≤ 1. Put c_i = f_i − 2√(f_i a) if f_i ≥ a, and c_i = −a otherwise. We claim that

(13) (1 − x)·Σ f_i x_i ≤ Σ c_i x_i + a.

For fixed x both sides are linear functions on the simplex given by x_i ≥ 0 and Σ x_i = x. So it is enough to consider its corners, where x_i = x for one i and all other x_j are 0. If f_i ≥ a, then the right side minus the left side is f_i x² − 2√(f_i a)·x + a = (√f_i·x − √a)² ≥ 0. If f_i < a, it is (1 − x)(a − f_i x) ≥ 0.

As F(Q) = D·Σ f_i x_i, the term of Q in (12), divided by D², is (1 − x)(Σ f_i x_i − r). By (13) it is at most

Σ c_i x_i + a − r(1 − x) = Σ (c_i + a)·x_i + (a − r)(1 − x).

Now c_i + a = φ(i), and (1 − x)D is the number of v of type 0. So the right side is (1/D)·Σ_v φ(t(Q,v)), and (11) follows. ∎

For n = 8 we use the same step twice. The step from good six-point sets to good seven-point sets uses that S is 8-free. It gives an inequality for the good six-point sets, and this inequality replaces the 7-freeness in the step from five to six points.

**Lemma 37.** Let S be an 8-free set with N ≥ 8 points, let D and r be as in Lemma 36, let r₇ = (N−7)/(7(N−6)) and 0 < b < r₇. For a good six-point set A ⊂ S and v ∈ S∖A such that A + v is not good let j(A,v) be the number of points of A that belong to all reasons of (A,v), so 0 ≤ j(A,v) ≤ 3. For j = 0, …, 3 put ψ_j = max(0, √(1/(7−j)) − √b)². Let f ≥ 0 be a function on the types with f(0) = 0 and

(14) Σ_{u∈A} f(t(A−u, v)) ≥ 1 + ψ_j/(r₇ − b), j = j(A,v), for all these (A,v).

Let 0 < a < 1, and define φ as in Lemma 36. Then (11) holds.

*Proof.* Put g(A,v) = 1/(7 − j(A,v)) if A + v is not good, and g(A,v) = 0 if A + v is good. Let B ⊂ S be a good seven-point set and v ∈ S∖B. As S is 8-free, B + v is not good. Let I be the set of the points of B that belong to all reasons of (B,v), and let j be the number of its points, so j ≤ 3. Let u ∈ B∖I. Some reason of (B,v) does not contain u, so (B − u) + v is not good. The reasons of (B − u, v) are some of the reasons of (B,v), so all points of I belong to them, and j(B−u, v) ≥ j. So g(B−u, v) ≥ 1/(7−j). There are 7 − j such points u, and we get

Σ_{u∈B} g(B−u, v) ≥ 1.

This is (10) with seven points in place of six. The proof of Lemma 36 used only that f(t(Q,v)) is a number ≥ 0 that belongs to the pair (Q,v) and is 0 if Q + v is good. So we can repeat it with six-point sets, seven-point sets, N − 6, r₇, b and g in place of five-point sets, six-point sets, D, r, a and f. The result is

Σ_A ( Σ ψ_{j(A,v)} − (r₇ − b)·#{v ∈ S∖A : A + v is good} ) ≥ 0,

where A runs through the good six-point subsets of S, and the inner sum is over all v ∈ S∖A for which A + v is not good. Divide by r₇ − b, and add the number of all pairs (A,v) for which A + v is not good to both sides. For every A there are N − 6 points v, so

Σ_A Σ (1 + ψ_{j(A,v)}/(r₇ − b)) ≥ Σ_A (N − 6),

with the same inner sum. By (14), and since f ≥ 0 for all other v,

Σ_A Σ_{v∈S∖A} Σ_{u∈A} f(t(A−u, v)) ≥ Σ_A (N − 6).

In the proof of Lemma 36 the conditions (10) and that S is 7-free were used only for this inequality. The rest of that proof does not change. ∎

**The conditions on f.** The conditions (10) and (14) are checked for more pairs (A,v) than occur in the plane. As A is good, the reasons of (A,v) depend only on the colours of the six pairs {v,x}, x ∈ A. Each of them has the colour of one of the 15 pairs of A, or a new colour, and several of them may have the same new colour. This gives Σ_j C(6,j)·15^(6−j)·Bell(j) = 17,858,633 colourings, where j is the number of pairs with a new colour and Bell(j) is the number of partitions of a set with j elements. For exactly one of them A + v is good. The program goes through the 17,858,632 others and finds for each the six types of (A−u, v) and the number j(A,v). Up to the order of the six types there are 1472 different results, in which 114 types occur, including the type 0. For each function f of the certificate and each of the 1472 results (10) or (14) is checked. No other type occurs in a model; the program would stop.

**The inequality for models.** For a model H and v ∈ {x₀, …, x₅} let Q_v be the set of the other five points. Let Φ(H) be the sum of φ(t(Q_v, v)) over those v for which Q_v is good. All pairs (Q,v) of a five-point subset Q ⊂ S and a point v ∈ S∖Q are equally likely to occur as (Q_v, v). So by (11)

(15) E[Φ(H)] ≥ 0.

Each choice of f and a, and for n = 8 of b, gives such an inequality. The certificate contains 12 of them for n = 7 and 10 for n = 8. In both cases f, a and b are given by √f, √a and √b, which are multiples of 2⁻¹⁶. So all numbers φ(t) are rational. The numbers √(1/(7−j)) in ψ_j are rounded upwards.

**Squares and the end (Section 5.8).** The three kinds of squares are the same, with the new N. The files `seven.json` and `eight.json` in the folder `count-seven-eight` contain numbers y ≥ 0 for the twelve inequalities named above under Section 5.6, for (H_s), for n = 8 also for (J_s), for the inequalities (6) and for the inequalities (15). They also contain the functions f with a and b, the five functions g, and numbers p, u, v for Lemma 16. V(H) is the sum of the left sides, as before, minus the sum of y·Φ(H) over the inequalities (15), minus Q₁(H) + … + Q₅(H). The inequalities (H_s) and (J_s) have the left side 0. So (7) holds, and the right side is at most θ = Σ_j y_jc_j + p + u − 3v/C by Lemma 16. The program `count-seven-eight/certificate.py` checks everything that is needed with fractions: the inequality of Lemma 16 for all (m,k) with (1c), the numbers B_s, the conditions of Lemma 20, and (10) or (14). Then `models.cpp` computes V(H) for all models, with the rounding of Section 5.8; the numbers φ(t) are rounded upwards, so that V(H) becomes smaller. The results are

| | n = 7 | n = 8 |
|---|---|---|
| p | 468282851/500000000 | 356821449/500000000 |
| u | 50169/100000000000000 | 13169/50000000000000 |
| v | 0 | 0 |
| θ | 0.99898104… | 0.99836708… |
| the least value of V(H) is larger than | 0.99964193 | 0.99941556 |

So E[V(H)] > θ in both cases, a contradiction. This proves Propositions 38 and 39. ∎

### 6.11 The values of the table for n ≥ 9

Let 9 ≤ n ≤ 15, let N be the upper bound in the table for n, and suppose that S is an n-free set with N points. `table.py` computes an upper bound for T from Lemma 5 (b) and (c) in exact arithmetic, and an upper bound for Q from Lemma 6. Then `rec.cpp` runs the recursion of Lemmas 7 and 8, with 1200 cells for s and at most 800 pairs in the list, and obtains κ_k < N − k for all k < n. By (1) S contains a good n-set, a contradiction. ∎ (With Propositions U, 38 and 39 this proves the table.)

With one point less the program, with these settings, does not reach this conclusion in any of the seven cases; finer cells would lower some of the values slightly.

## 7. What was checked, and how

| statement | program | second check |
|---|---|---|
| Theorem 4, f₂(5) ≤ 122 | the programs in `five-122/verify` | see Section 6 of five-122.md |
| f₂(5) ≤ 130 | the programs in `five-130/verify` | most parts have one program only; see Section 9 of five-130.md |
| set of 25 points | `ring25.py` | a separately written search (not included) |
| sets of 84 and 121 points | `lattice.cpp` | `patch.cpp` |
| sets of 162, 211, 253, 271, 313, 349 points | `patch.cpp` | a separate program (not included), for n = 10 and 11 two; `patch.cpp` finds good subsets in three sets that are not free |
| Lemmas R1 to R4 | proved in the text | `test_circles.py`: all quantities counted on 13 sets with 12 to 484 points; Lemma R2 gives a bound in 168 of 480 cases |
| Theorem 3, n ≤ 1000 | `formula.py`, `rec.cpp` | a separate program in ordinary floating point (not included), with the same result; with the constant 8.3 in place of 8.8 `formula.py` reaches no conclusion for n = 40, …, 60 |
| the remark in Section 4.5 | `formula.py`, `conditional_table.py` | a separate program (not included), with the same four values; the preprint itself is not checked here |
| Lemma 10 | `line.cpp` | `line2.py`; `line_bruteforce.py` for all integer sets of 7 and 8 points up to span 18 |
| Lemma 11 | `off_line.py` | `off_line2.py`, which gives the bound 98 |
| Lemma 12 | `circle.py` | none |
| Lemma 13 | `isolated.py`, `seven_circ.cpp` | none |
| Lemma 14 | `line.cpp`, `seven_types.py`, `seven_join.py`, `irrational.py` | the list of 7-point sets by brute force up to span 18 (`line_bruteforce.py`); none for the clique bound and the irrational ratios |
| Lemma 15 | `symmetric.py`, `blow.py`, `box.cpp`, `lines.py`, `irrational.py` | `test_places.py`: at 273 integer ratios the exact places, 30 of them other than the 16 generic ones, are all predicted by `symmetric.py`; `test_charts.py`: exact test of all 28 charts |
| Lemma S1 | `types_six.py` | `types_second.py`; `test_types.py` for all sets of integers up to span 24 |
| Lemma S3 | `sets.cpp` | `sets_second.py` |
| Lemma S4 | `one_ratio.cpp` | none; it uses the same arithmetic as `sets.cpp` |
| Lemma S5 | `two_ratios.py`, `centres.py`, `blow_up.cpp`, `special_ratios.cpp` | none |
| Lemma S7 | `curves_input.py`, `curves.cpp` | none for the weights, the graph and the search; `test_arcs.py` tests the arguments for arcs next to ℓ and far away |
| Lemma S9, Step 1 | `plane.cpp` | none |
| Lemma S9, Step 2 | `near.cpp` | none; `test_solver.cpp`, `test_near.cpp` |
| Lemma S9, Step 3 | `near_high.cpp` | `near_high_second.py`, in ordinary floating point; `test_near.cpp` |
| Lemma S9, Step 4 | `vertical.cpp` | `vertical_second.py` |
| Lemma S9, Step 5 | `side_high.cpp` for (a); (b) proved in the text | none; `test_far.cpp` tests the solver |
| Lemma S9, Step 6 | `far.cpp`, `horizontal.py` | none; `test_far.cpp`, `test_planted.cpp` test the solver on pairs that satisfy the equations; no real pair above 19° was found |
| Lemma 16, sums (2) to (5) | proved in the text | `test_sets.py`: eight sets with 11 to 25 points |
| Lemmas 17 and 18 | `colourings.cpp` | `second.cpp`, which finds the partitions in another way; its count is checked with the Bell number B₁₅ |
| Lemmas 19 and 20 | proved in the text; the conditions of Lemma 20 in `certificate.py` | `second.py` states the inequalities again and checks the conditions again; `test_sets.py` counts both sides on the eight sets |
| certificate: inequality of Lemma 16, θ, least value of V | `certificate.py`, `colourings.cpp` | `second.py`, `second.cpp`; the two least values agree to more than 11 digits |
| the list of rooted inequalities in words | `facts.py`, `facts.txt` | |
| Lemma 23, 11 to 13 points | `classify6.cpp`, `canon.py` | `exhaustive.cpp`: all sets of integers of width at most 64; random 6-free sets; separate programs (not included) for all sets of integers of width at most 105, 110 and 126 for 11, 12 and 13 points |
| Lemma 23, 14 to 17 points | `classify.cpp` | a separate program (not included) for all sets of integers of width at most 100 |
| Lemma 24 | `classify.cpp` | `line18.py` |
| Lemma 26, sets of integers | `places.cpp`, `exceptional.py` | a separate program (not included) for samples of the sets |
| Lemma 26, families | `families.cpp` | none; 5088 members at random rational t with `places.cpp`, by a separate test (not included) |
| Lemma 27 | `special.py`, `compatible.py`, `arcs.cpp` | none; `arcs.cpp` was compared with separate counts (not included) at some thousand single points x |
| Lemma 28 | `outside2.py`, `outside3.py` | a separate program (not included), which goes through the values of X in another way and allows at most 24 points |
| Lemma 29 | `arcs.cpp` | none; compared as for Lemma 27, also at points x in the windows of the second and third pass |
| Lemma U1 | `models.cpp` | `count-six/second.cpp`, which finds the partitions in another way; its count is checked with the Bell number B₁₅ |
| Lemma U2, Section 6.7 | proved in the text; the conditions of Lemma 20 in `count-six/certificate.py` | `count-six/second.py` states the inequalities again and checks the conditions again; `count-six/test_sets.py` counts both sides on 11 sets with 11 to 37 points |
| Proposition U: inequality of Lemma 16, θ, least value of V | `count-six/certificate.py`, `models.cpp` | `count-six/second.py`, `count-six/second.cpp` |
| Lemma 31 (a) | `classify.cpp` | `second_line.cpp` with `second_generic.py` for all sets of integers K and all real s_{p+1}; `exhaustive.cpp` for all sets of integers of widths 21 to 34; none for the families K |
| Lemma 31 (b) | `classify.cpp` | a separate program (not included) gave the same sets |
| Lemma 31 (c) | `places_n.cpp` | a separate program (not included) gave the same result |
| Lemma 33 | `classify.cpp` | `second_line.cpp`, a complete second proof from the list of 1711 sets |
| Lemmas 34 to 37, Section 6.10 | proved in the text; the numbers B_s, the conditions of Lemma 20, and (10) and (14) in `count-seven-eight/certificate.py`, `models.cpp` | separate programs (not included) for n = 7 and n = 8, which state the inequalities again and check (10), (14) and the conditions again; `count-seven-eight/test_sets.py`: each (H_s), (J_s) alone, and ten tests of the inequality for E[V(H)] without them on eight sets with 37 to 121 points, with random six-point subsets; the set with 121 points is tested without (15), and for n = 8 f and b are adapted to the smaller sets |
| Proposition 38 (n = 7): inequality of Lemma 16, θ, least value of V | `count-seven-eight/certificate.py`, `models.cpp` | the same separate program (not included): it finds the 1,860,643 different models, evaluates each of them once, in ordinary floating point with a margin, and its θ and least value agree to 9 digits |
| Proposition 39 (n = 8): inequality of Lemma 16, θ, least value of V | `count-seven-eight/certificate.py`, `models.cpp` | the same for n = 8 with a separate program (not included): 1,860,643 different models, ordinary floating point with a margin, the same θ and least value to 9 digits |
| the table, n ≥ 9 | `table.py`, `bounds.py`, `rec.cpp` | `table_second.py`: another program for the recursion; the bound for T comes from `bounds.py` in both |

**Weak points.** The following programs have no second implementation: `circle.py`, `isolated.py`, `seven_circ.cpp`, `seven_types.py`, `seven_join.py`, `irrational.py`, `symmetric.py`, `blow.py`, `box.cpp`, `lines.py`, `one_ratio.cpp`, `two_ratios.py`, `centres.py`, `blow_up.cpp`, `special_ratios.cpp`, `curves_input.py`, `curves.cpp`, `plane.cpp`, `near.cpp`, `side_high.cpp`, `far.cpp` and `horizontal.py`, and in Section 6 `places.cpp`, `families.cpp`, `special.py`, `compatible.py`, `arcs.cpp`, `outside2.py`, `outside3.py`, `exceptional.py` and `places_n.cpp`; for some of them there are tests, see the table. The second programs for `ring25.py`, for `formula.py` and for the sets with 162 to 349 points in Section 2 are not included; for n = 12, …, 15 the second program branches in the same two ways as `patch.cpp` and also uses the symmetry of the set. An error in one of them could remain unnoticed. Theorem 3 and, for n ≥ 7, the table use the theorem of Ackerman quoted in Section 3; I have not checked its proof. Theorem C rests in addition on the theorems and programs that [cubic.md](cubic.md) names. For Theorem 4 see Section 6 of [five-122.md](five-122/five-122.md). Most parts of the proof of f₂(5) ≤ 130 rest on one program each, see Section 9 of [five-130.md](five-130/five-130.md). What follows is about the proof of f₂(5) ≤ 140 in Section 5. The bound 139 for |S| in Lemmas 13, 14, 15, S4, S7 and S9 is exactly what is needed and leaves no reserve. The same holds for the number 8 of mirrored pairs: the search in Step 2 of Lemma S9 and the search for {0,1,2,4,5,6} in Lemma S7 both meet systems of 8 pairs, and with 9 pairs the certificate fails. The certificate itself is checked by two programs, but the difference between θ and the least value of V is only 0.0018. `blow_up.cpp` and the programs for Lemma S9 other than `plane.cpp` use double precision with a safety margin and not directed rounding.

In Section 6 the following rests on one program. (1) The runs of `classify6.cpp` and `classify.cpp` for starting sets K that have a free ratio: the exhaustive searches cover only sets of integers up to a certain width. (2) The families with 11, 12 and 13 points at all real t that are not exceptional: only `families.cpp`. (3) The interval program `arcs.cpp` for {0,…,10}, {0,…,11} and the sets in `critical.txt`. In this program the second exact rule next to the axis, that |y − p|² = |x − q|² is impossible for q ≠ i if |y − p|² is an integer, is confirmed only by the argument in the text: a version of the program with the rule applied wrongly, also for q = i, was not noticed by the tests. The bound 506 in Lemmas 26, 27 and 29 is exactly what is needed for f₂(6) ≤ 507 and leaves no reserve. The certificate for six points is checked by two programs; the difference between θ and the least value of V is 0.0141. The multipliers of (G3) and (G4) are small, so the certificate would also close with somewhat larger constants there, and the programs would not notice an error of this kind; these two inequalities rest on their short proofs and on the tests. The two programs for Section 6.7 were adapted from those for Section 5, so an error that both pairs share would remain.

For Section 6.10 the package contains one program. The certificates for n = 7 and n = 8, with the condition (14), were also checked by separate programs, which are not included and have large parts in common with each other. The program in the package has many functions in common with `models.cpp` of Section 6.7. The differences between θ and the least value of V are only 0.0007 for n = 7 and 0.0010 for n = 8. The tests on real sets find a wrong sign or a wrong factor, but not a small error, because for these sets the inequality holds with much room. The bounds 21, 25 and 43 for points on a line rest on the programs for Lemmas 31 and 33.

`sh run_all.sh` (Python 3 with sympy and numpy, g++) compiles and runs everything except the programs for f₂(5) ≤ 122 and f₂(5) ≤ 130 in about three and a half hours with two processes, or less with four, and ends with `ALL CLOSED`. The programs for f₂(5) ≤ 122 have a command of their own, `bash five-122/verify/run_all.sh`, which takes about two minutes. So have those for f₂(5) ≤ 130, `bash five-130/verify/run_all.sh OUTDIR J`; they take about 23 hours of processor time. The programs for sets with a rotation symmetry, `bash symmetric/verify/run_all.sh`, take about five minutes. No human expert has read this text, and nothing here is formalised.

Worked out with the help of an AI assistant.

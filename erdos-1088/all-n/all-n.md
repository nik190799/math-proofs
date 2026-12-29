# Points in the plane with all distances different: bounds for f₂(n)

## Abstract

Let f₂(n) be the least m such that any m distinct points of the plane contain n points whose C(n,2) pairwise distances are all different. We prove f₂(n) ≥ n² − n + 1 for every n ≥ 3. This is an equality for n = 3 and n = 4, but not for n = 5, …, 9. We give sets that show f₂(5) ≥ 26, f₂(8) ≥ 85 and f₂(9) ≥ 122; for n = 6 and 7 this follows from sets of Beltran. In the other direction we prove f₂(5) ≤ 167 and f₂(n) ≤ 1.4·n^4.5 for every n ≥ 5, with better values for 6 ≤ n ≤ 12. The upper bounds are computer-assisted, in exact arithmetic or with bounds for the rounding errors; one program assumes that the C library computes cos, arccos and atan2 with an error below 10⁻¹³. The programs are in the folder [verify](verify/).

## 1. Results and earlier work

All point sets are finite sets of distinct points. A set is *good* if all its pairwise distances are different. A set is *n-free* if it has no good subset of n points. So f₂(n) − 1 is the largest size of an n-free set in the plane. Every subset of an n-free set is n-free.

**Theorem 1.** f₂(n) ≥ n² − n + 1 for every n ≥ 3.

**Theorem 2** (computer-assisted). f₂(5) ≥ 26, f₂(8) ≥ 85, f₂(9) ≥ 122.

**Theorem 3** (computer-assisted for n ≤ 1000). f₂(n) ≤ 1.4·n^4.5 for every n ≥ 5. For 6 ≤ n ≤ 12 the values in the table hold.

**Theorem 4** (computer-assisted). f₂(5) ≤ 167.

| n | n² − n + 1 | f₂(n) ≥ | f₂(n) ≤ | formula of Shmalo |
|---|---|---|---|---|
| 3 | 7 | 7 | 7 | 18 |
| 4 | 13 | 13 | 13 | 280 |
| 5 | 21 | **26** | **167** | 1765 |
| 6 | 31 | 38 (Beltran) | **1651** | 7101 |
| 7 | 43 | 62 (Beltran) | **3937** | 21826 |
| 8 | 57 | **85** | **8136** | 56008 |
| 9 | 73 | **122** | **15191** | 126225 |
| 10 | 91 | | **26261** | 257905 |
| 11 | 111 | | **42743** | 488026 |
| 12 | 133 | | **66310** | 868176 |

Bold entries are proved here. The value f₂(3) = 7 is due to Erdős, and f₂(4) = 13 is proved in [another text of this repository](../proof-13.md); neither is used below.

**Earlier work.**

- Yitzchak Shmalo (*Structural bounds and exact cube certificates for rainbow distances*, Zenodo record 24733737) proved, for every dimension d, a bound that for d = 2 reads f₂(n) ≤ 2K² − q² + 1 with q = C(n−1,2) and K = nq. The last column evaluates it.
- Mandrilsquad1441 (Beltran), repository github.com/Mandrilsquad1441/erdos-resultados, folder erdos1088, gave f₂(5) ≥ 25, f₂(6) ≥ 38 and f₂(7) ≥ 62 with sets in the triangular lattice, and also considered regular polygons with their centre for small n.
- For large n more is known, without explicit constants. Clemen, Führer and Roche-Newton (arXiv 2606.05841) prove that every N points of the plane contain a good subset of size at least cN^(1/3), so f₂(n) ≤ Cn³; earlier, Lefmann and Thiele (*Point sets with distinct distances*, 1995) had cN^(1/4), and Charalambides (arXiv 1211.1776) cN^(1/3)/log N. So Theorem 3 has the weaker exponent; what it adds is an explicit constant valid for every n ≥ 5. In the other direction, Lee, Pohoata and Zhu (arXiv 2607.05374) announce sets which imply f₂(n) ≥ n^(2+ε) for some ε > 0 and all large n. If so, no formula that grows like n² can be right for all n.
- I could read only the abstract of the paper by Lefmann and Thiele. I could not consult Erdős's 1975 paper, MathSciNet or zbMATH.

## 2. Lower bounds

**Proof of Theorem 1.** Let m = n(n−1) − 1. This number is odd and at least 5. Take the regular m-gon with its centre, n(n−1) points in all. The vertices determine only (m−1)/2 = C(n,2) − 1 different distances, so no n vertices form a good set. A good set that contains the centre contains at most one vertex, because any two vertices have the same distance from the centre. So it has at most two points. As n ≥ 3, there is no good subset of n points. ∎

**Proof of Theorem 2.** The following sets are n-free. Each check goes through all subsets in exact arithmetic.

- *n = 5, 25 points.* Let ζ = e^(2πi/12). The set consists of 0, the twelve points ζᵏ, and the twelve points ζᵏ(ζ − 1). It is a centre with two regular 12-gons, with radii 1 and 2 sin 15°, turned by 15° against each other. It has 12 different distances, and none of its 53,130 subsets of five points is good (`ring25.py`, computing in ℤ[ζ]).
- *n = 8, 84 points.* In the triangular lattice {a + bω}, ω = e^(2πi/6), take the points whose squared distance from the centre of a lattice triangle is at most 73/3 and is not 67/3 (`lattice.cpp`).
- *n = 9, 121 points.* In the same lattice take the points whose squared distance from a fixed lattice point is at most 31 (`lattice.cpp`).

The program also confirms Beltran's sets of 37 and 61 points for n = 6 and 7, the lattice points with squared distance at most 9 and at most 16 from a lattice point. ∎

I do not know whether any of these sets is largest possible.

## 3. Counting equal distances

Let P be a set of N ≥ 5 points of the plane. Let T be the number of pairs (a, {b,c}) with a, b, c ∈ P, b ≠ c and |ab| = |ac|. Let Q be the number of four-point subsets of P that contain two disjoint pairs with equal distances.

**Lemma 5.** Let h = ⌊N/2⌋ and M₀ = C(N,2)/h, which is N or N − 1. Let g be a concave function with the property that any M ≥ 0 lines have at most g(M) incidences with P. Then T ≤ h·g(M₀). Such functions are:

- (a) g(M) = LM, if no line contains more than L points of P;
- (b) g(M) = M/2 + √(M²/4 + MN(N−1));
- (c) g(M) = I₀ + s(M − M₀), if s > 1, I₀ − sM₀ ≥ N and G(M, g(M)) > 0 for all M ≥ 0, where
 G(M,I) = (I−M)³/(29N²) − 35N/29 − M(M−1)/2 + I(I/N − 1)/2;
- (d) g(M) = 14.5^(1/3)·(NM)^(2/3) + 6.95N + M.

*Proof.* T is the sum over all pairs {b,c} of the number of points of P on the perpendicular bisector of bc. Pairs with the same bisector are disjoint, so a line is the bisector of at most h pairs. For 1 ≤ i ≤ h let M_i be the number of lines that are bisectors of at least i pairs, and I_i the number of incidences of these lines with P. Then ΣM_i = C(N,2) and T = ΣI_i ≤ Σg(M_i) ≤ h·g(M₀) by concavity.

(a) is clear. For (b), two points lie on at most one line, so if the lines contain r₁, …, r_M points, then Σr_j(r_j − 1) ≤ N(N−1). By Cauchy, I²/M − I ≤ N(N−1) for I = Σr_j.

For (c) and (d) we use a theorem of Ackerman (*On topological graphs with at most four crossings per edge*, arXiv 1509.01932, Theorem 6): a simple graph with N vertices and E edges has crossing number at least E³/(29N²) − 35N/29, and at least E³/(29N²) if E ≥ 6.95N. Join any two points of P that are consecutive on one of the M lines. This is a simple graph with E ≥ I − M edges. Two edges cross only if their lines meet outside P. The number of pairs of lines that meet in a point of P is Σ_p C(r_p,2) ≥ I(I/N − 1)/2, where r_p is the number of lines through p. So the number of crossings is at most M(M−1)/2 − I(I/N−1)/2.

For (c), suppose I > g(M). As g(M) ≥ N + sM > M, we have I > M, and the theorem gives G(M,I) ≤ 0. But G increases in I for I ≥ N, and I > g(M) ≥ N, so G(M,I) > G(M,g(M)) > 0, a contradiction.

For (d), if I − M ≥ 6.95N, then (I−M)³/(29N²) ≤ M²/2. ∎

**Lemma 6.** Q ≤ N(2T + N(N−1))/8 − N(N−1)/4 − T. The right side increases with T.

*Proof.* Let e_d be the number of pairs at distance d, and n_a(d) the number of points of P at distance d from a. Two different pairs at the same distance share a point or are disjoint, so Σ_d C(e_d,2) ≥ T + Q. By Cauchy, (2e_d)² = (Σ_a n_a(d))² ≤ N·Σ_a n_a(d)². Also Σ_a Σ_d n_a(d)² = 2T + N(N−1). So Σe_d² ≤ N(2T + N(N−1))/4, and Q ≤ (Σe_d² − C(N,2))/2 − T. ∎

## 4. Proof of Theorem 3

Let G_k be the family of good k-subsets of P. For A ∈ G_k let κ(A) be the number of points v ∈ P∖A for which A + v is not good. Let b(A) be the number of v ∈ P∖A such that A + v contains two disjoint pairs with equal distance, one of which contains v. So b(A) ≤ κ(A). If v is counted by κ(A) but not by b(A), then A + v contains an isosceles triple with v. Let κ_k and b_k be the averages of κ(A) and b(A) over G_k. If κ_k < N − k, then some good k-set extends to a good (k+1)-set. So:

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

The right sides may be evaluated with upper bounds in place of the averages, with D²/4 in place of b(D − b) if the bound for b exceeds D/2. The next lemma does not throw away the variance. It improves the bounds in the table by about 15 to 18 per cent, and is used only there.

**Lemma 8.** Let k ≥ 4 and D = N − k + 1. Let X = κ(C) and Y = b(C) for a random C ∈ G_{k−1}, with means μ < D and ν. Let s² be the variance of X and x = −Cov(X,Y). Then

b_k ≤ (k/(k−3))·(ν + x/(D−μ)), κ_k ≤ (k/(k−3))·(μ − s²/(D−μ)), (k−2)κ_k ≤ k(μ − s²/(D−μ)) + b_k,

and x² ≤ s²(ν(μ−ν) − x).

*Proof.* The proof of Lemma 7 gives the first three inequalities, now with the exact values E[(D−X)Y] = (D−μ)ν + x and E[(D−X)X] = (D−μ)μ − s². As 0 ≤ Y ≤ X, E[Y²] ≤ E[XY] = μν − x, so Var Y ≤ ν(μ−ν) − x. Cauchy's inequality gives the last claim. ∎

*How the program uses Lemma 8.* Say that a pair (K,B) covers (μ,ν) if μ ≤ K and ν ≤ B. The program `rec.cpp` keeps a finite list of pairs, one of which covers (κ_{k−1}, b_{k−1}). For a pair (K,B) of the list put V = B(K−B) if B ≤ K/2 and V = K²/4 otherwise. Then ν(μ−ν) ≤ V, and x ≤ 2sV/(s + √(s²+4V)) ≤ V, an expression that increases with s. The half-line s ≥ 0 is cut into cells. In each cell x is estimated at the right end, and s²/(D−μ) from below at the left end; there s is replaced by D − K if it is larger, since μ − t²/(D−μ) increases with μ as long as t ≤ D − μ. Each cell gives a pair that covers (κ_k, b_k) if s lies in the cell. To keep the list short, neighbouring pairs are replaced by the pair of their maxima. All roundings go upwards.

**The case 5 ≤ n ≤ 1000.** For each of these n let N = ⌊1.4·n^4.5⌋. The program `every_n.py` computes an upper bound for T from Lemma 5 (b) and (c), then one for Q from Lemma 6, in exact arithmetic. For (c) it chooses numbers I₀ and s and checks the hypothesis exactly: 58N²·G(M, g(M)) is a cubic polynomial in M with positive leading coefficient, positive value at 0 and negative discriminant, so it has just one real root, a negative one. Then it runs the recursion of Lemma 7, with every rounding upwards. In every case it obtains κ_k < N − k for all k < n. By (1) every set of N points contains a good n-set.

**The case n > 1000.** Let N = ⌊1.4·n^4.5⌋ and A = 7.316·N^(1/3) + 27. Lemma 5 (d) with M₀ ≤ N gives T ≤ 1.2193·N^(7/3) + 3.975·N². So κ₂ ≤ 6T/(N(N−1)) ≤ A. By Lemma 6, Q ≤ NT/4 + N³/8, so b₃ ≤ 4Q/(C(N,3) − T) ≤ 6T/N² + 3 + 0.01 ≤ A.

Define κ*₂ = b*₃ = A, κ*₃ = 4A, and for k ≥ 4 let b*_k and κ*_k be the numbers that the first two inequalities of the second part of Lemma 7 give, read as equalities. They are upper bounds for b_k and κ_k as long as b*_j ≤ (N−j)/2 and κ*_j < N − j for all earlier j. Put a_k = κ*_k − b*_k for k ≥ 3. Then a₃ = 3A, and since (k−3)b*_k ≥ k·b*_{k−1} we get (k−2)a_k = kκ*_{k−1} − (k−3)b*_k ≤ k·a_{k−1}. Hence a_k ≤ C(k,2)·A. Further,

b*_k = (k/(k−3))·b*_{k−1}·(1 + a_{k−1}/(N−k+1−κ*_{k−1})), so b*_k ≤ C(k,3)·A·exp(Σ_{3≤j<k} a_j/(N−j−κ*_j)).

Let m = ⌈n/5⌉ ≥ 201 and W = C(n−1,3)·A/N. As 7.316/6 < 1.21934 and N^(2/3) ≥ 1.2514·n³, W ≤ 0.9745. For n > 1000 we have C(m,3) ≤ (1.0031/125)·C(n−1,3), so C(m,3)·A ≤ 0.00783·N. We claim κ*_k ≤ N/100 for 3 ≤ k ≤ m. If this holds for all smaller indices, the exponent is at most Σ_{j<k} C(j,2)·A/(0.98N) ≤ C(m,3)·A/(0.98N) ≤ 0.0081, so

κ*_k = a_k + b*_k ≤ C(k,2)·A + 1.0082·C(k,3)·A ≤ (3/(m−2) + 1.0082)·C(m,3)·A ≤ 1.0233·0.00783·N < N/100.

From k = m on we use only κ_k ≤ (k/(k−3))·κ_{k−1}. The product of these factors up to k ≤ n − 1 is C(k,3)/C(m,3). So for m ≤ k ≤ n − 1

κ_k ≤ 1.0233·C(n−1,3)·A = 1.0233·W·N ≤ 0.9973·N < N − n.

By (1) there is a good n-set. ∎ (Theorem 3 for all n ≥ 5.)

**The table.** For 7 ≤ n ≤ 12 the program finds by the same method, without Lemma 5 (a), now with Lemma 8 as well, that N points suffice for the N in the table. For n = 6 it first treats points on a line. If x₁ < … < x_N are points on a line, then x_i is the midpoint of at most min(i−1, N−i) pairs, so T ≤ Σ_i min(i−1, N−i). If four of them w < x < y < z contain two disjoint equal pairs, then x − w = z − y or y − w = z − x, which is the same condition. So x, y and w determine z, and Q ≤ Σ_{i<j} min(i−1, N−j). The recursion shows that any 41 points on a line contain a good six-point set. So Lemma 5 (a) holds with L = 40 for a 6-free set, and the recursion gives f₂(6) ≤ 1651. ∎

The true value on a line is reported to be 18 instead of 41. With 18 the same program would give 1110 instead of 1651. I have not checked that value and do not use it.

## 5. Proof of Theorem 4

Suppose that there is a 5-free set in the plane with 167 or more points. Every subset of it is 5-free, so it has a 5-free subset S with exactly 167 points. Everything that follows is applied to S itself, including the bounds for points on a line and on a circle. We derive a contradiction.

### 5.1 Points on a line

**Lemma 10** (computer). A 5-free set on a line has at most 11 points.

*Proof.* A set of 7 points on a line contains a good four-point set R (Lemma 9 below). Let x be another point of the set. R + x is not good, so |xr| = |xr'| or |xr| = |r'r''| for some points r, r', r'' of R with r' ≠ r''. So x is a midpoint of two points of R, or x = r ± (r' − r''): at most 30 positions, given by fixed linear forms in the points of R.

Write R = {0, 2A, 2B, 2C} with unknown real numbers A, B, C and consider the points as linear forms in A, B, C. The program `line.cpp` starts with R and adds the forms one at a time. Whenever five of the points are different and have ten different distances as linear forms, some two of these distances must be equal in the actual set. The program then branches over all possibilities ±d = ±d' and passes to the quotient by this relation. Branches in which two points coincide, or in which R is no longer good, are dropped. When a set has only one free parameter left, up to scaling it is a set of integers. Every 5-free set on a line that contains a good four-point set is an image of one of the listed types with the same number of points, under a linear map that is injective on the points. The program finds 198 sets of integers and 29 types with one free ratio for 8 points, 55, 9 and 1 sets of integers for 9, 10 and 11 points, and nothing for 12. ∎

**Lemma 9** (computer, known; used in the proof of Lemma 10). Any 7 points on a line contain four with six different distances.

*Proof.* `line2.py 4` does the same classification one step lower: four points w < x < y < z on a line contain a good triple, since x is not the midpoint both of wy and of wz. The largest one has 6 points. ∎

**Lemma 11** (computer). If a 5-free set S in the plane has 8 or more points on a line ℓ, then |S| ≤ 111.

*Proof.* Let y ∈ S lie outside ℓ, and let R be a good four-point subset of S ∩ ℓ. R + y is not good. So y lies on one of the 6 bisectors of two points of R, or on one of the 24 circles with centre in R and with one of the six distances of R as radius. This holds for every good R in S ∩ ℓ. S ∩ ℓ is one of the types of Lemma 10 with at least 8 points. For each type, `off_line.py` computes all points y off ℓ that lie on such a curve for every R, in exact arithmetic. For the types with a free ratio t, a common point of three curves is a root condition for a polynomial in t with integer coefficients; the program factors these polynomials and counts, for each irreducible factor, the points that exist at its roots, together with those that exist for every t. Special values of t at which two distances of the type coincide give sets of integers and are treated as such.

The result: at most 111 points in all. The largest count occurs for S ∩ ℓ = {0, 1, …, 7}, where all the bisectors have one line in common; this line contains at most 11 points of S by Lemma 10, and the program's count of the other points, which is not sharp, is 92. For all other types the count is at most 94. ∎

So no line contains more than 7 points of our S.

**Lemma 12.** A circle contains at most 22 points of a 5-free set.

*Proof.* On a half-open half circle the chord length increases strictly with the arc between the end points. So the points of the set on it, unrolled to a line, form a 5-free set, and there are at most 11 of them by Lemma 10. The circle is the union of two half-open half circles. ∎

### 5.2 Seven points on a line

Suppose now that a line ℓ contains exactly 7 points of a 5-free set S, that no line contains more, and let P = S ∩ ℓ. A *place* is a point y off ℓ such that P + y is 5-free. All points of S∖P are places. As in Lemma 11, y is a place if and only if for every good four-point set R ⊂ P it lies on one of the 6 bisectors or 24 circles of R. The list of `line.cpp` contains for 7 points 479 sets of integers, 201 types with one free ratio, and the type {0, ±a, ±b, ±c} with two free ratios, which occurs twice in the list.

**Lemma 13** (computer). If P is similar to {0, 1, …, 6}, then |S| ≤ 166.

*Proof.* Let P = {0,…,6} on the x-axis. By exact computation (`isolated.py`) the places are the points off the axis on the 12 circles with centre 0 or 6 and radius 1, …, 6, the points off the axis on the 3 lines x = 5/2, 3, 7/2, and 152 *isolated* places on none of these. The three lines contain at most 21 points of S.

Suppose that S has a point x on one of the 12 circles. By the symmetries of P we may assume x = j(cos t, sin t) with 1 ≤ j ≤ 6 and 0 < t < π. Let y be another point of S on one of the circles. For every good triple T ⊂ P for which T + x is good, T + x + y is not good. So y lies on one of finitely many curves determined by T and x. For each circle on which y may lie, the program uses only triples T for which none of these curves is that circle, so each curve meets it in at most two points; if there is no such T, the interval of t is not accepted. Such a y is counted only if no other good triple T' ⊂ P makes T' + x + y good. An isolated place is counted under the same condition. The program `seven_circ.cpp` cuts the range of t into intervals and bounds the count on each with interval arithmetic. The intervals shorter than 6·10⁻⁵ on which it does not reach the bound 137 stay *open*; there are six of them. If a symmetry of P moves some point of S on the circles to a point x of the above form for which t lies in no open interval, then |S| ≤ 7 + 1 + 137 + 21 = 166.

Otherwise all points of S on the circles lie on the six short arcs that belong to the open intervals, or on their images under the symmetries of P. For x on one of these arcs the program counts again, now only those y that lie on one of the arcs or images, and never more than 22 on one circle. It finds at most 52 such y. At most 16 isolated places can occur together. So |S| ≤ 7 + 21 + 16 + 1 + 52 = 97. The same bound holds if S has no point on the circles.

*Rounding errors in this program.* All squared distances are at most 324 and are widened by 10⁻¹⁰, as are the arguments of the arc cosine; the rounding errors of the few operations before that are below 10⁻¹². The program divides only by numbers of absolute value above 10⁻⁶ and treats smaller denominators separately. Angles are widened by 10⁻¹³; this assumes that the C library computes cos, arccos and atan2 to that accuracy. The test whether a point lies on one of the short arcs has a margin of 10⁻⁹. For x close to the axis, 2j(1 − |cos t|) < 1/7, an exact rule replaces the comparison: with s = 2j(1 − |cos t|) and p = 1, …, 6 one has |x − p|² = (j−p)² + ps or (j+p)² − ps with 0 < ps < 1, so |x − 0| = j is the only one of the seven distances from x to P that is an integer, and no two of them are equal. ∎

**Lemma 14** (computer). If P is not similar to {0,…,6} and not of the form {0, ±a, ±b, ±c} up to similarity, then |S| ≤ 165. The same holds for {0,2,3,4,5,6,8}, {0,3,4,5,6,7,10} and {0,2,4,5,6,8,10}.

*Proof.* The places are computed as in Lemma 11, exactly. Consider first a type with one free ratio t. The parameter is chosen so that two points of the type coincide for t = ∞, so all its sets belong to real values of t. The ratios at which two distances of the type coincide give sets of integers, which are treated below. At the other ratios `seven_types.py` counts the places that exist for every t and adds, for each irreducible polynomial that occurs as a root condition, the number of pairs of curves that need a root of it; at rational roots the places are counted exactly. For 200 of the 201 types this gives at most 144 places, so |S| ≤ 151. For the type {−t, 0, t, 2t, 1 − 2t, 1 − t, 1} the bound is 160, and it exceeds 158 only at the two roots of t² + 3t − 1 (these bounds are even numbers, because the places are symmetric in ℓ). There the program `irrational.py` computes the places in the field ℚ(t): the abscissa of a place and the square of its height are elements of this field, two of them are compared exactly, and signs are determined with a rational approximation of t with error below 2⁻³⁰⁰, where the program checks that the value has absolute value above 2⁻¹⁵⁰. At each of the two roots there are only 56 places, because many of the pairs of curves meet in the same point.

For each set of integers other than {0,…,6}, the places on common lines (at most 7 on each) and circles (at most 22 on each) and the isolated ones are added. Where this gives more than 166, the program `seven_join.py` uses that two isolated places x, y can occur together only if P + x + y is 5-free. This defines a graph on the isolated places, and the isolated places in S form a clique. The program removes vertices one at a time, always one of smallest degree in the graph that is left. When the first vertex of a clique is removed, all others of the clique are still its neighbours, so the clique has at most one vertex more than the largest degree met at a removal. In the test for a pair two squared distances count as equal if they differ by less than 10⁻⁷, which can only enlarge the graph, as the rounding errors are below 10⁻¹⁰. The largest total is 165, for {0,1,3,4,5,6,9}. ∎

**Lemma 15** (computer). If P = {0, ±a, ±b, ±c} with 0 < a < b < c is not similar to {0,…,6}, then |S| ≤ 165.

*Proof.* The ratios a : b : c are treated in two groups.

(a) *Ratios on 254 lines.* These are the 49 lines on which two distances of P coincide or vanish, and the 205 lines in `lines205.txt`. P does not change under permutations and sign changes of a, b, c, so 22 lines are left up to symmetry, after leaving out a = 0 and a = b. On each of them P is a type with one free ratio. The program `lines.py` treats them as in Lemma 14. For 21 of the lines it finds at most 137 points of S at all ratios at which no distances coincide. For the line c = a + b the bound is 7 + 160, and it exceeds 165 only at the ratio a : b : c = 1 : φ : φ² with φ = (1+√5)/2; there `irrational.py` finds 58 places. The sets of integers that remain allow at most 133 points of S, except for {0,…,6} and the three sets named in Lemma 14, which applies to them.

(b) *All other ratios.* A place lies on two curves, one from the list of a fixed good four R₀ and one from another good four that the first curve does not belong to. `symmetric.py` goes through all such pairs of curves. There are 16 intersection points, up to reflection in ℓ, that are places for every ratio. For 715 pairs the intersection is a place only if several conditions hold, each of which says that one of some given polynomials in a, b, c vanishes. The polynomials are the irreducible factors, 15,720 in all; the linear ones on the 254 lines are left out. For c = 1 the program `box.cpp` cuts the triangle 0 < a < b < 1 into boxes and shows with Taylor's formula at the centre of the box that for no ratio more than 63 pairs satisfy their conditions. Near the 8 points (0,0), (0,1/2), (0,1), (1/3,1/3), (1/2,1/2), (1/2,1), (1,1), (1/3,2/3) many of the polynomials vanish together. (The last point is the ratio 1 : 2 : 3, where P is similar to {0,…,6}.) There `blow.py` first changes the coordinates, (a,b) = (a₀,b₀) + r(±1, m) or r(m, ±1) with |m| ≤ 1 and 0 < r ≤ 1/256, and divides each polynomial by the largest possible power of r. Two of the charts need this a second time, at the points (r,m) = (0,0) and (0,1) of the one and (0,−1) of the other. This gives 24 charts, listed in `charts.txt`, which `box.cpp` treats in the same way. The centres of the boxes are exact binary fractions, all variables are at most 1 in absolute value, and the sum of the absolute values of the coefficients of a polynomial is below 1400. So the rounding errors are below 10⁻¹⁰, the margin the program adds. Hence there are at most 2·(16 + 63) = 158 places, and |S| ≤ 165. ∎

By Lemmas 11 and 13 to 15, no line contains more than 6 points of a 5-free set with 167 points.

### 5.3 Four points with two equal distances

From now on S is a 5-free set with N = 167 points, at most 6 on a line and, by Lemma 12, at most 22 on a circle. Let C = C(N,2) = 13,861. As in Section 3, T is the number of pairs (a, {b,c}) of points of S with b ≠ c and |ab| = |ac|. Since T is the sum over all pairs {b,c} of the number of points of S on the bisector of bc, T = αC with 0 ≤ α ≤ 6. Let Δ be the number of equilateral triangles in S, e_s the number of pairs at distance s, and n_a(s) the number of points of S at distance s from a. Put

W₂ = Σ_a Σ_s n_a(s)² = 2T + 2C = 2C(α+1), W₃ = Σ n_b(|bc|)·n_c(|bc|), the sum over all ordered pairs (b,c) with b ≠ c.

Let Q* be the number of four-point subsets of S that contain two disjoint pairs with equal distance but no isosceles triple. A *matching* consists of two disjoint pairs with the same distance s. Let X be the number of matchings, and V the number of those matchings {ab, cd} for which at least one of the four distances |ac|, |ad|, |bc|, |bd| is s as well. For a line ℓ let m_ℓ be the number of points of S on ℓ and k_ℓ the number of pairs whose bisector is ℓ. Put K = Σ_ℓ C(k_ℓ,2).

**Lemma 16.** Q* ≤ X − V − K + 5C/2.

*Proof.* Pairs with the same bisector are disjoint. So K counts the pairs (F,ℓ) of a four-point set F ⊂ S and a line ℓ such that the reflection in ℓ exchanges the points of F in two pairs. For a given F let x be the number of its matchings, p the number of those counted in V, and t the number of such lines. Then X, V, K are the sums of x, p, t. If p > 0, then F contains an isosceles triple. We show that x − p − t ≥ 1 if F is counted in Q*, and x − p − t ≥ 0 otherwise, except that x − p − t = −1 is possible if F is a square or consists of four vertices of a regular pentagon.

No point of F lies on a line counted in t, and such a line is the bisector of both pairs that it exchanges. So different lines give different partitions of F into two pairs. Suppose that there are two such lines. Then F is not contained in a line g, because both lines would be perpendicular to g and pass through the centre of gravity of F. The product of the two reflections is a rotation or a translation, and it exchanges the points of F in the pairs of the third partition. So it is a half turn, and the two lines are perpendicular. Hence F is a rectangle. The third partition does not belong to a line counted in t, because a motion of the plane is determined by its values on F. So t ≤ 2, and t = 2 only for rectangles.

*t = 2.* A rectangle has x = 3. If it is not a square, its two sides and its diagonal are different, so p = 0, there is no isosceles triple, and x − p − t = 1. For a square p = 2 and x − p − t = −1.

*t = 1.* Let F = {(±u,0), (±v,w)} with u, v > 0. If u = v, then F is a rectangle and t = 2; so u ≠ v. The two legs, of length √((u−v)² + w²), form a matching, and the two diagonals, of length √((u+v)² + w²), form another. The third partition consists of the pairs of lengths 2u and 2v and is not a matching. So x = 2. (This includes w = 0, four points on a line.) If p = 0, then x − p − t = 1. If p = 1, there is an isosceles triple and x − p − t = 0. If p = 2, then the leg and the diagonal each equal one of 2u, 2v. The diagonal is longer than the leg, so the leg is the shorter and the diagonal is the longer of the two, and (diagonal)² − (leg)² = 4uv = diagonal · leg. So the ratio of diagonal and leg is the golden ratio. Hence F is determined up to similarity, and it consists of four vertices of a regular pentagon. Here x − p − t = −1.

*t = 0.* If F has an isosceles triple, x ≥ p is all we need. If not, p = 0, and x ≥ 1 if F is counted in Q*.

Every pair is the diagonal of at most one square, and a square has two diagonals, so S contains at most C/2 squares. Four vertices a, b, c, d of a regular pentagon, in this order, are determined by the pair bc and one of its two sides, so there are at most 2C such sets. ∎

**Lemma 17.** V ≥ W₃/2 − 5W₂/4 + 3C/2 − 63Δ.

*Proof.* Let {b,c} be a pair at distance s, x = n_b(s) − 1 and y = n_c(s) − 1. Consider all a ≠ c with |ab| = s and all d ≠ b with |cd| = s, a ≠ d. Then {ab, cd} is a matching counted in V, since |bc| = s. A matching with exactly j cross distances equal to s is met j times when {b,c} runs through all pairs. So V is the sum over all pairs {b,c} and all (a,d) of 1/j. We claim that for each {b,c} the sum over (a,d) is at least

(3) xy − (x+y)/4 − e(x+y)/2,

where e ∈ {0,1,2} is the number of points of S that have distance s from both b and c.

We have j = 1 + [|ac| = s] + [|bd| = s] + [|ad| = s]. Given a ≠ c, there are at most two points at distance s from both a and c. One of them is b, so at most one d has |ad| = s. In the same way, each d has at most one such a.

*e = 0.* Here j is 1, or 2 for at most min(x,y) ≤ (x+y)/2 pairs (a,d). The sum is at least xy − (x+y)/4.

*e = 1.* Let z be the common point. The pairs with a, d ≠ z contribute at least (x−1)(y−1) − (x+y−2)/4. The pairs (z,d) with d ≠ z have j = 2, except for at most one with j = 3, and the same holds for the pairs (a,z). They contribute at least (x+y−2)/2 − 1/3. The sum of the two bounds is xy − 3(x+y)/4 + 1/6.

*e = 2.* Let z, z' be the two common points; |zz'| = √3·s ≠ s. The pairs with neither a nor d in {z,z'} contribute at least (x−2)(y−2) − (x+y−4)/4, those with exactly one of a, d in {z,z'} at least (x+y−4) − 4/6, and (z,z') and (z',z) contribute 1/3 each. The sum is xy − 5(x+y)/4 + 1.

This proves (3). Now xy − (x+y)/4 = n_b n_c − (5/4)(n_b + n_c) + 3/2 with n_b = n_b(s), n_c = n_c(s). The sum of n_b n_c over all pairs is W₃/2, and the sum of n_b + n_c over all pairs is Σ_b Σ_c n_b(|bc|) = W₂. In the last term of (3), (x+y)/2 ≤ 21, because a circle contains at most 22 points of S, and the sum of e over all pairs is 3Δ. ∎

**Lemma 18.** Let Y = Σ_s (2e_s/N)². Then Y ≤ (N−1)(α+1), X = N²Y/8 − C/2 − T and W₃ ≥ NY²/(N−1).

*Proof.* Put δ_s = 2e_s/N. This is the average of n_a(s) over a ∈ S, so δ_s² ≤ (1/N)Σ_a n_a(s)² and Y ≤ W₂/N = (N−1)(α+1). Two different pairs at the same distance share a point or form a matching, so X = Σ_s C(e_s,2) − T. This is the second claim. For fixed s consider the 2e_s ordered pairs (b,c) with |bc| = s. The average of log(n_b(s)n_c(s)) over them is (2/(2e_s))·Σ_b n_b(s) log n_b(s), and this is at least 2 log δ_s, because the function z log z (with value 0 at z = 0) is convex. By the convexity of the exponential function the average of n_b(s)n_c(s) is at least δ_s². So W₃ ≥ Σ_s 2e_s δ_s² = N Σ_s δ_s³. Finally Σ_s δ_s = N − 1, and by Cauchy's inequality Y² = (Σ_s δ_s²)² ≤ (N−1)·Σ_s δ_s³. ∎

**Lemma 19.** K ≥ C·((9/8)·max(α−2, 0)² − 1)/2, and K ≥ 0.

*Proof.* We have Σ_ℓ k_ℓ = C and Σ_ℓ m_ℓ k_ℓ = T = αC. So K = (Σ_ℓ k_ℓ² − C)/2, and we may assume α > 2. For m ≥ 2 let t_m be the number of lines that contain exactly m points of S. Counting pairs gives Σ_m C(m,2)t_m = C. The points of S are not all on one line, so Melchior's inequality (E. Melchior, *Über Vielseite der projektiven Ebene*, Deutsche Mathematik 5, 1941) says t₂ ≥ 3 + Σ_{m≥4} (m−3)t_m. Together, 18t₆ + 12t₅ + 7t₄ + 3t₃ ≤ C, since C(m,2) + m − 3 = 18, 12, 7, 3 for m = 6, 5, 4, 3. As (m−2)² = 16, 9, 4, 1 for these m, and 16/18 is the largest of the ratios 16/18, 9/12, 4/7, 1/3, the sum of (m_ℓ−2)² over all lines with m_ℓ ≥ 3 is at most 8C/9. Leaving out the lines with m_ℓ ≤ 2, whose terms are not positive, and using Cauchy's inequality, we get

(α−2)C = Σ_ℓ (m_ℓ−2)k_ℓ ≤ Σ_{m_ℓ≥3} (m_ℓ−2)k_ℓ ≤ (8C/9)^(1/2)·(Σ_ℓ k_ℓ²)^(1/2).

So Σ_ℓ k_ℓ² ≥ (9/8)(α−2)²C. ∎

### 5.4 Six random points

Choose points of S independently and uniformly, with repetition. We must say what "bad" means if a point is chosen more than once. Let h = 58. For each p ∈ S fix two disjoint sets A₁(p), A₂(p) ⊂ S∖{p} with h points each, the two *halves* of p. This is done before the points are chosen; how it is done will be said in Lemma 22. In the following two definitions the points are chosen points and may coincide.

- *Bad triples.* {p,p,p} is bad. {p,p,x} with x ≠ p is bad if x lies in neither half of p. Three different points form a bad triple if they form an isosceles triple.
- *Bad fours.* A four is bad only if none of the triples in it is bad. Under this condition, four different points form a bad four if they contain two disjoint pairs with equal distance; {p,p,x,y} with p, x, y different is bad if x and y lie in the same half of p; and {p,p,x,x} is always bad.

**Lemma 20.** Among any five chosen points there is a bad triple or a bad four.

*Proof.* Suppose there is no bad triple. If the five points are different, two of their pairs have the same distance. The pairs do not share a point, so they are disjoint, and the four points are bad. Otherwise let p be a point that is chosen at least twice. It is chosen exactly twice. The other three chosen points x, y, z are not p, and each lies in one of the two halves of p. So two of them, say x and y, lie in the same half. Then {p,p,x,y} is bad, also if x = y. ∎

A *model* is a set of triples and four-subsets of {1,…,6}, called bad, such that no bad four contains a bad triple and every five of the six numbers contain a bad triple or a bad four. By Lemma 20 six chosen points always give a model H, whatever the halves are.

**Lemma 21** (computer). Up to renaming the six numbers there are 7420 models.

`models.cpp` lists them. `models_count.cpp` checks that the renamings of the listed models are 3,666,281 different labelled models, and that a direct count of all labelled models gives the same number.

**Squares.** Let H be the random model of six chosen points. Let s ∈ {0,2,4} and e = (6−s)/2. Fix the first s points. The next e points and the last e points are independent and have the same distribution. As the halves are fixed in advance, whether a triple or a four is bad depends only on the points in it. For each possible structure F of s + e points let p_F be the conditional probability that the first s and the next e points have the structure F, where the e points are not distinguished. For real numbers l_F, the square (Σ l_F·p_F)² ≥ 0 is the conditional expectation of a function of the model H alone. If the first s points do not have the chosen type, the function is 0. We take expectations. The certificate uses such squares for the types of the first s points that `models.cpp` lists.

**The certificate.** For a model H let b₃(H) and b₄(H) be the numbers of its bad triples and bad fours. The file `cert.json` contains integers that define a function

v(H) = λ₀·b₃(H)/20 + μ₀·b₄(H)/15 − (squares).

The program `certificate.py` computes v(H) for all 7420 models in integers and finds that the minimum v₀ is positive. Let i and d be the probabilities that three, respectively four, chosen points are bad. The expectation of b₃/20 is i, that of b₄/15 is d, and the expectation of the squares is at least 0. So λ₀i + μ₀d ≥ E v(H) ≥ v₀. The program checks that λ₀/v₀ ≤ 4.8703 and μ₀/v₀ ≤ 4.0025. Hence, for every choice of the halves,

(4) 4.8703·i + 4.0025·d ≥ 1.

### 5.5 The probabilities i and d

*Triples.* There are N ordered triples (p,p,p), and 3N(N−1−2h) bad ordered triples in which exactly two points coincide. An isosceles triple of S is counted once in T, or three times if it is equilateral, so there are T − 2Δ of them. Hence

(5) N³·i = N + 3N(N−1−2h) + 6T − 12Δ.

*Fours.* Let B be the number of triples (p,x,y) such that x ≠ y lie in the same half of p and p, x, y form an isosceles triple. There are 2Nh(h−1) triples (p,x,y) with x ≠ y in the same half of p, and p, p, x, y can be arranged in 6 ways, the order of x and y being already counted. If {p,p,x,x} contains no bad triple, then x lies in a half of p and p in a half of x, so there are at most 2Nh/2 = Nh such sets {p,x}, each with 6 arrangements. A point that is chosen three times gives a bad triple. So

(6) N⁴·d ≤ 24Q* + 6(2Nh(h−1) − B) + 6Nh.

Now we choose the halves. For p ∈ S call the points of S at one distance from p a *circle of p*. Arrange the N − 1 points of S∖{p} in a cycle in which each circle of p occupies consecutive positions, a *block*. The order of the points in each block, the cyclic order of the blocks and the position of the whole on the cycle are chosen at random, uniformly and independently. The halves of p are the points in the positions 1, …, h and h+1, …, 2h.

**Lemma 22.** Let x ≠ y be two points of S∖{p}, and put M = N − 1 = 166.

(a) If x and y are on the same circle of p, they are in the same half of p with probability at least 2(h − 23/3)/M.

(b) If they are on circles of p with a and b points, respectively, and s = a + b, the probability is at least g(s) = 2(h − s/2)²/((M − s)M).

*Proof.* If y follows x at distance D on the cycle, 0 < D < M, then the number of rotations for which x and y are in the same half with x before y is 2·max(0, h−D), out of M. The same holds with x and y exchanged and M − D in place of D.

(a) Let the circle have n ≤ 22 points. The mean distance of two random positions in a block of length n is (n+1)/3 ≤ 23/3. So the probability is at least 2(h − 23/3)/M.

(b) Let G be the number of points between the block of x and the following block of y. Then D = G + 1 + (points after x in its block) + (points before y in its block). The last two numbers are independent of G and have the means (a−1)/2 and (b−1)/2. So for fixed G the mean of D is G + s/2. The function max(0, h−D) is convex, so its mean is at least f(G) = max(0, h − s/2 − G) for fixed G.

Let L = M − s, the number of points in the other blocks. The order of the blocks that follow the block of x can be produced as follows. Every other block gets a random time, all times being independent and uniform in [0,1], and the blocks follow in the order of their times. Let u be the time of the block of y. Then G is the sum of the lengths of the blocks with a time less than u, and for fixed u each of them is counted with probability u. So the mean of G for fixed u is uL. As f is convex, the mean of f(G) is at least ∫₀¹ f(uL)du. We have 2 ≤ s ≤ 44, so 0 ≤ h − s/2 ≤ L, and the integral is (h − s/2)²/(2L). This gives the probability (2/M)·(h − s/2)²/(2L) for x before y. By symmetry the same bound holds for y before x. The two events exclude each other, and the sum of the bounds is g(s). ∎

*The mean of B.* The isosceles triple in the definition of B has p as its apex or not. In 2T triples (p,x,y) of different points |px| = |py|. The other triples (p,x,y) that form an isosceles triple belong to a pair (a,{b,c}) counted in T: p is b or c, and x, y are the other two points in one of the two orders. These are 4T triples, and those that come from equilateral triangles, 12Δ of them, must be left out, since there |px| = |py|. For the remaining ones Lemma 22 (b) applies with s = n_p(|px|) + n_p(|py|).

The function g is convex for 0 ≤ s < M, since (h − s/2)²/(M − s) is a square of a linear function divided by a positive linear function. So it lies above its tangent at 14: with g₀ = g(14) = 0.2061… and c = −g'(14) = 0.00268…,

g(s) ≥ g₀ + 14c − cs.

The sum of s over all 4T triples is at most 2W₃ + 10W₂. Indeed, for p = b we have s = n_b(|ab|) + n_b(|bc|), for each of the two orders of x and y. So the sum of s is twice the sum of n_b(|ab|) + n_b(|bc|) over all ordered triples (a,b,c) with b ≠ c and |ab| = |ac|. For given a and b there are n_a(|ab|) − 1 such c. So the first terms give the sum of n_b(|ab|)(n_a(|ab|) − 1) over the ordered pairs (a,b), and this is W₃ − W₂. For given b and c at most 6 points a lie on the bisector of bc, so the second terms give at most 6W₂. The mean of B is therefore at least

(7) 2T·2(h − 23/3)/M + (4T − 12Δ)(g₀ + 14c) − c(2W₃ + 10W₂).

The right side of (6) is linear in B, and i does not depend on the choice of the cycles. So there are cycles for which B is at least (7). We take these.

*The end of the proof.* Insert (7) and Lemmas 16 to 19 into (6). In the bound for N⁴·d that results, W₃ has the coefficient −12 from V and +12c from B, together −12(1−c) < 0. So we may replace W₃ by NY²/(N−1). The terms with Y are then 3N²Y − 12(1−c)NY²/(N−1). This increases with Y as long as (1−c)Y ≤ N(N−1)/8, and by Lemma 18, Y ≤ (N−1)(α+1) ≤ 7(N−1). So we may put Y = (N−1)(α+1). Then the bound for N⁴·d is a function of α, Δ and K only, in which

X = C(N(α+1)/4 − 1/2 − α), W₃ = 2C(α+1)², W₂ = 2C(α+1), T = αC.

The coefficient of Δ in the bound for 4.8703·i + 4.0025·d is

−12·4.8703/N³ + 4.0025·(24·63 + 72(g₀ + 14c))/N⁴,

which is negative. So we may put Δ = 0. For K we use K ≥ 0 if α ≤ 3, and Lemma 19 if α ≥ 3. What is left on each of the two intervals is a polynomial of degree 2 in α with rational coefficients. The program `final_inequality.py` computes it exactly:

| α | bound for 4.8703·i + 4.0025·d (coefficients rounded) | largest value |
|---|---|---|
| 0 ≤ α ≤ 3 | 0.135683 + 0.156677α − 0.001707α² | 0.5904 at α = 3 |
| 3 ≤ α ≤ 6 | 0.132688 + 0.160529α − 0.002670α² | 0.99974 at α = 6 |

It determines the largest values exactly, at the end points and at the vertex if that lies in the interval. So 4.8703·i + 4.0025·d < 1, which contradicts (4). This proves Theorem 4. ∎

For N = 166 the same bound is 1.0052 at α = 6, so with this certificate the argument gives no more.

## 6. What was checked, and how

| statement | program | second check |
|---|---|---|
| sets of 25, 84, 121 points | `ring25.py`, `lattice.cpp` | separately written searches (not included) |
| Theorem 3, n ≤ 1000, and the table | `every_n.py`, `rec.cpp` | separate programs in ordinary floating point (not included) gave the same values for n = 6 and 7 and values within one per cent for n ≥ 8 |
| Lemma 10 | `line.cpp` | `line2.py`; `line_bruteforce.py` for all integer sets of 7 and 8 points up to span 18 |
| Lemma 11 | `off_line.py` | `off_line2.py`, which gives the bound 98 |
| Lemma 13 | `isolated.py`, `seven_circ.cpp` | none |
| Lemma 14 | `line.cpp`, `seven_types.py`, `seven_join.py`, `irrational.py` | the list of 7-point sets by brute force up to span 18 (`line_bruteforce.py`); a program in ordinary floating point (not included) found the same number of places at the irrational ratios |
| Lemma 15 | `symmetric.py`, `blow.py`, `box.cpp`, `lines.py`, `irrational.py` | `test_places.py`: at 273 integer ratios the exact places, 30 of them other than the 16 generic ones, are all predicted by `symmetric.py`; `test_charts.py`: exact test of all 24 charts |
| Lemmas 16 to 19 | proved in the text | `test_counts.py`: all four-point subsets of 27 sets with 11 to 30 points, in which every case of the proofs occurs; `test_halves.py`: Lemma 19 on random systems of lines |
| Lemmas 20 and 22, formulas (5) and (6) | proved in the text | `test_halves.py`: random choices from the 25-point set of Section 2, and Lemma 22 by complete enumeration for small numbers of points |
| Lemma 21 | `models.cpp` | `models_count.cpp` |
| certificate, inequality (4) | `certificate.py` | a separate program (not included) found the same minimum |
| end of the proof | `final_inequality.py` | a separate program (not included) |

`sh run_all.sh` (Python 3 with sympy, g++) compiles and runs everything in about six minutes on four cores and ends with `ALL CLOSED`. No human expert has read this text, and nothing here is formalised.

Worked out with the help of an AI assistant.

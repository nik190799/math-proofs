# Points in the plane with all distances different: bounds for f₂(n)

## Abstract

Let f₂(n) be the least m such that any m distinct points of the plane contain n points whose C(n,2) pairwise distances are all different. We prove f₂(n) ≥ n² − n + 1 for every n ≥ 3. This is an equality for n = 3 and n = 4, but not for n = 5, …, 9. We give sets that show f₂(5) ≥ 26, f₂(8) ≥ 85 and f₂(9) ≥ 122; for n = 6 and 7 this follows from sets of Beltran. In the other direction we prove f₂(5) ≤ 210 and f₂(n) ≤ 1.4·n^4.5 for every n ≥ 5, with better values for 6 ≤ n ≤ 12. The upper bounds are computer-assisted, in exact arithmetic or with every rounding upwards. The programs are in the folder [verify](verify/).

## 1. Results and earlier work

All point sets are finite sets of distinct points. A set is *good* if all its pairwise distances are different. A set is *n-free* if it has no good subset of n points. So f₂(n) − 1 is the largest size of an n-free set in the plane. Every subset of an n-free set is n-free.

**Theorem 1.** f₂(n) ≥ n² − n + 1 for every n ≥ 3.

**Theorem 2** (computer-assisted). f₂(5) ≥ 26, f₂(8) ≥ 85, f₂(9) ≥ 122.

**Theorem 3** (computer-assisted for n ≤ 1000). f₂(n) ≤ 1.4·n^4.5 for every n ≥ 5. For 6 ≤ n ≤ 12 the values in the table hold.

**Theorem 4** (computer-assisted). f₂(5) ≤ 210.

| n | n² − n + 1 | f₂(n) ≥ | f₂(n) ≤ | formula of Shmalo |
|---|---|---|---|---|
| 3 | 7 | 7 | 7 | 18 |
| 4 | 13 | 13 | 13 | 280 |
| 5 | 21 | **26** | **210** | 1765 |
| 6 | 31 | 38 (Beltran) | **1651** | 7101 |
| 7 | 43 | 62 (Beltran) | **3937** | 21826 |
| 8 | 57 | **85** | **8136** | 56008 |
| 9 | 73 | **122** | **15191** | 126225 |
| 10 | 91 | | **26261** | 257905 |
| 11 | 111 | | **42743** | 488026 |
| 12 | 133 | | **66310** | 868176 |

Bold entries are proved here. The value f₂(3) = 7 is due to Erdős, and f₂(4) = 13 is proved in [another file of this folder](../proof-13.md); neither is used below.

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

Let S be a 5-free set in the plane with |S| = 210. We derive a contradiction. This is enough, because a larger 5-free set has a 5-free subset of 210 points.

### 5.1 Points on a line

**Lemma 10** (computer). A 5-free set on a line has at most 11 points.

*Proof.* A set of 7 points on a line contains a good four-point set R (Lemma 9 below). Let x be another point of the set. R + x is not good, so |xr| = |xr'| or |xr| = |r'r''| for some points r, r', r'' of R with r' ≠ r''. So x is a midpoint of two points of R, or x = r ± (r' − r''): at most 30 positions, given by fixed linear forms in the points of R.

Write R = {0, 2A, 2B, 2C} with unknown real numbers A, B, C and consider the points as linear forms in A, B, C. The program `line.cpp` starts with R and adds the forms one at a time. Whenever five of the points are different and have ten different distances as linear forms, some two of these distances must be equal in the actual set. The program then branches over all possibilities ±d = ±d' and passes to the quotient by this relation. Branches in which two points coincide, or in which R is no longer good, are dropped. When a set has only one free parameter left, up to scaling it is a set of integers. Every 5-free set on a line that contains a good four-point set is an image of one of the listed types with the same number of points, under a linear map that is injective on the points. The program finds 198 sets of integers and 29 types with one free ratio for 8 points, 55, 9 and 1 sets of integers for 9, 10 and 11 points, and nothing for 12. ∎

**Lemma 9** (computer, known; used in the proof of Lemma 10). Any 7 points on a line contain four with six different distances.

*Proof.* `line2.py 4` does the same classification one step lower: four points w < x < y < z on a line contain a good triple, since x is not the midpoint both of wy and of wz. The largest one has 6 points. ∎

**Lemma 11** (computer). If a 5-free set S in the plane has 8 or more points on a line ℓ, then |S| ≤ 111.

*Proof.* Let y ∈ S lie outside ℓ, and let R be a good four-point subset of S ∩ ℓ. R + y is not good. So y lies on one of the 6 bisectors of two points of R, or on one of the 24 circles with centre in R and with one of the six distances of R as radius. This holds for every good R in S ∩ ℓ. S ∩ ℓ is one of the types of Lemma 10 with at least 8 points. For each type, `off_line.py` computes all points y off ℓ that lie on such a curve for every R, in exact arithmetic. For the types with a free ratio t, a common point of three curves is a root condition for a polynomial in t with integer coefficients; the program factors these polynomials and counts, for each irreducible factor, the points that exist at its roots, together with those that exist for every t. Special values of t at which two distances of the type coincide give sets of integers and are treated as such.

The result: at most 111 points in all. The largest count occurs for S ∩ ℓ = {0, 1, …, 7}, where all the bisectors have one line in common; this line contains at most 11 points of S by Lemma 10, and the program's count of the other points, which is not sharp, is 92. For all other types the count is at most 94. ∎

So no line contains more than β = 7 points of our S.

**Lemma 12.** A circle contains at most 22 points of S.

*Proof.* Cut the circle into two half-open half circles. On a half-open half circle the chord length increases strictly with the arc between the end points. So the points of S on it, unrolled to a line, form a 5-free set and are at most 11. ∎

### 5.2 Six random points

Choose points of S independently and uniformly, with repetition. Call three chosen points *bad* if two of them coincide or they form an isosceles triple. Call four chosen points bad if none of the triples in them is bad and they contain two disjoint pairs with equal distance. Let i and d be the probabilities that three, respectively four, chosen points are bad. With N = 210:

(2) i ≤ (3N − 2 + 3β(N−1))/N², d ≤ 3(N−1)(N(β+1) − 2 − 4β)/N³.

Indeed, N³ − N(N−1)(N−2) = 3N² − 2N triples have a repetition, and at most 6T ≤ 6β·C(N,2) ordered triples are isosceles, by Lemma 5 (a). The second bound is 24Q/N⁴ with Lemma 6 and T ≤ β·C(N,2).

**Lemma 13.** Among any five chosen points there is a bad triple or a bad four.

*Proof.* If two of them coincide, there is a bad triple. If not, they are five points of S and two of their pairs have the same distance. If the pairs share a point, there is a bad triple. If they are disjoint, the four points contain a bad triple or are bad. ∎

A *model* is a set of triples and four-subsets of {1,…,6}, called bad, such that no bad four contains a bad triple and every five of the six numbers contain a bad triple or a bad four. Six chosen points always give a model H.

**Lemma 14** (computer). Up to renaming the six numbers there are 7420 models.

`models.cpp` lists them. `models_count.cpp` checks that the renamings of the listed models are 3,666,281 different labelled models, and that a direct count of all labelled models gives the same number.

**Three kinds of inequalities.** Let H be the random model of six chosen points.

*(A) Squares.* Let s ∈ {0,2,4} and e = (6−s)/2. Fix the first s points. The next e points and the last e points are independent and have the same distribution. For each possible structure F of s + e points let p_F be the conditional probability that the first s and the next e points have the structure F, where the e points are not distinguished. For real numbers l_F, the square (Σ l_F·p_F)² ≥ 0 is the conditional expectation of a function of the model H alone. If the first s points do not have the chosen type, the function is 0. We take expectations. The certificate uses such squares for the types of the first s points that `models.cpp` lists.

*(B) Pairs.* Let p, q, u₁, u₂, u₃ be five chosen points of a given structure g that excludes p = q. This is the case if one of the triples {p,q,u_j} is not bad. For the sixth point x, the triple {p,q,x} is bad only if x is p or q, or lies on the bisector of pq, or on the circle with centre p through q, or on the circle with centre q through p. By Lemma 12 these are at most 2 + β + 21 + 21 = β + 44 points. So the probability of "structure g, and {p,q,x} is bad" is at most ((β+44)/N) times the probability of g, and (β+44)/N = 51/210 < 0.245.

*(C) Triples.* Let a, b, c, u, v be five chosen points of a given structure in which {a,b,c} is not bad. If {a,b,c,x} is a bad four, then x lies on the circle around one of a, b, c whose radius is the distance of the other two. By Lemma 12 these are at most 66 points, and 66/210 < 0.317.

**The certificate.** For a model H let b₃(H) and b₄(H) be the numbers of its bad triples and bad fours. The file `cert_a.json` contains integers that define a function

v(H) = λ₀·b₃(H)/20 + μ₀·b₄(H)/15 − (squares of kind A) − Σ_g ν_g·(t_g·[g] − [g and bad]),

with ν_g ≥ 0, where [g] and [g and bad] are the proportions of the orderings of the six points of H that show the structure g, respectively g together with the bad set in (B) or (C), and t_g = 0.245 or 0.317. The program `verify.py` computes v(H) for all 7420 models in integers and finds that the minimum m is positive. The expectation of b₃/20 is i, that of b₄/15 is d, and the expectations of the other terms are at most 0. So λ₀i + μ₀d ≥ E v(H) ≥ m, that is,

4.8415·i + 4.0101·d ≥ 1 (the exact coefficients are λ₀/m and μ₀/m).

By (2) with N = 210 and β = 7 the left side is less than 0.9988. This contradiction proves Theorem 4. ∎

The same certificate with β = 11 needs no Lemma 11 and gives f₂(5) ≤ 316.

## 6. What was checked, and how

| statement | program | second check |
|---|---|---|
| sets of 25, 84, 121 points | `ring25.py`, `lattice.cpp` | separately written searches (not included) |
| Theorem 3, n ≤ 1000, and the table | `every_n.py`, `rec.cpp` | separate programs in ordinary floating point (not included) gave the same values for n = 6 and 7 and values within one per cent for n ≥ 8 |
| Lemma 10 | `line.cpp` | `line2.py`; `line_bruteforce.py` for all integer sets of 7 and 8 points up to span 18 |
| Lemma 11 | `off_line.py` | `off_line2.py`, which gives the bound 98 |
| Lemma 14 | `models.cpp` | `models_count.cpp` |
| certificate | `lin.cpp`, `verify.py` | a separate program (not included) found the same minimum |

`sh run_all.sh` (Python 3 with sympy, g++) compiles and runs everything in about two minutes and ends with `ALL CLOSED`. No human expert has read this text, and nothing here is formalised.

Worked out with the help of an AI assistant.

# Lower bounds with explicit constants for multicolour Ramsey numbers of C6 and C10

Worked out with the help of an AI assistant.

**Status.** Not peer reviewed; no human expert has read this document. The order of growth of these numbers was known before (Li and Lih 2009), and the graphs used are known constructions (Section 7). We found no published leading constant for R_k(C6) or R_k(C10). The constants below are what a nearly perfect packing of the known dense graphs without C6 or C10 gives. The printed colourings that we know of give, after repeated halving, about 0.450 for C6 and 0.688 for C10 (Section 7).

## 0. Statement and conventions

For a graph C, R_k(C) is the least N such that every colouring of the edges of the complete graph K_N with k colours contains a one-coloured copy of C.

**Theorem.**
1. liminf_{k→∞} R_k(C6)/k^(3/2) ≥ 8/9.
2. limsup_{k→∞} R_k(C6)/k^(3/2) ≥ (6(√5−2))^(3/2)/(√5−1)^2 = 1.10331…
3. liminf_{k→∞} R_k(C10)/k^(5/4) ≥ 2^(15/4)/5^(3/2) = 1.20339…

For infinitely many k the constant in part 3 is improved to 1.2349 in [proof-cycles-10-limsup.md](proof-cycles-10-limsup.md).

**Parameters.** The two cases are treated together by a pair (c,s): for C6, (c,s) = (3,2); for C10, (c,s) = (5,4). The forbidden cycle is C_{2c}, and the exponent is (s+1)/s.

f(N) = f_{2c}(N) is the least number of colours in an edge colouring of K_N with no one-coloured C_{2c}; f(1) = 0. It is nondecreasing, and

  (0.1) f(N) ≤ k implies R_k(C_{2c}) > N.

[M] = {1,…,M}. "Family" means that repetitions are allowed; degrees and codegrees are then counted with repetition. The degree of a point is the number of members containing it; the codegree of two distinct points is the number of members containing both. A closed walk or cycle of length m has m steps. C(M,2) = M(M−1)/2. Integers are read in F_q when they are added to elements of F_q, q prime.

**Results used without proof.**
- **(K)** Kahn's theorem, in this form: *"For every k, ε > 0, there exists δ > 0 such that the following holds. If H is a k-bounded hypergraph of maximum degree at most D and codegree at most δD, then χ′_ℓ(H) ≤ (1+ε)D."* This is quoted from Kang, Kelly, Kühn, Methuku, Osthus, *Graph and hypergraph colouring via nibble methods: a survey*, arXiv 2106.13733, Theorem 2.4, where it is attributed to J. Kahn, *Asymptotically good list-colorings*, J. Combin. Theory Ser. A 73 (1996) 1–59. The original was not opened. Here k-bounded means that every edge has at most k points, and χ′_ℓ is the list chromatic index, which is at least the chromatic index χ′. So the edges of H split into at most (1+ε)D matchings. No lower bound on degrees is needed. (The earlier theorem of Pippenger and Spencer, J. Combin. Theory Ser. A 51 (1989) 24–42, would also suffice; it needs all degrees to be nearly equal.)
- Standard facts. *Chernoff*: a sum X of independent 0/1 variables with mean μ satisfies Pr(|X−μ| ≥ tμ) ≤ 2exp(−t²μ/3) for 0 < t ≤ 1. *McDiarmid*: if X is a function of independent variables Z_1,…,Z_m and changing Z_i alone changes X by at most L_i, then Pr(|X−EX| ≥ t) ≤ 2exp(−2t²/ΣL_i²). *Bertrand*: for every real x ≥ 1 there is a prime in (x,2x]. *Prime number theorem*: the ratio of consecutive primes tends to 1.

## 1. Shared lemmas

**Lemma 1 (covering).** For every integer h ≥ 2 and α in (0,1) there are g = g(h,α) in (0,1/20] and n0 = n0(h,α) such that the following holds. Let V be a set of n ≥ n0 points, F a nonempty finite family of h-element subsets of V, and D > 0, with
- (C1) every degree in [(1−g)D, (1+g)D];
- (C2) every codegree at most n^(−1/5) D.

Then at most (1+α)n/h members of F cover V.

*Proof.* Put g = α/(10h), η = α/(2h), and let δ be given by (K) for h and η. Put d = n^(1/10) and p = d/D. A member of F contains two points, so 1 ≤ n^(−1/5)D; hence D ≥ n^(1/5) and p ≤ 1. Keep each member of F independently with probability p, and let H be the set of distinct h-sets kept at least once; so H has no repeated edges.

Let an h-set S occur m_S ≥ 1 times in F. By (C2), p·m_S ≤ p·n^(−1/5)D = n^(−1/10). Hence Pr(S∈H) = 1−(1−p)^(m_S) lies between (1−n^(−1/10))p·m_S and p·m_S. These events are independent for different S.

*Degrees.* The degree of v in H is a sum of independent 0/1 variables with mean μ satisfying (1−g)(1−n^(−1/10))d ≤ μ ≤ (1+g)d. For n large gd ≤ μ ≤ 2d (as g ≤ 1/20), so Chernoff with t = gd/μ ≤ 1 gives Pr(|deg_H(v)−μ| ≥ gd) ≤ 2exp(−g²d²/(3μ)) ≤ 2exp(−g²n^(1/10)/6). Summed over the n points this tends to 0.

*Codegrees.* The codegree of two points in H is a sum of independent 0/1 variables with mean at most n^(−1/10). The probability that it is at least 30 is at most (n^(−1/10))^30 = n^(−3). Summed over pairs this tends to 0.

So for n large some H has all degrees between (1−3g)d and (1+2g)d and all codegrees at most 29 ≤ δd. By (K) with maximum degree at most (1+2g)d, H is a union of at most (1+η)(1+2g)d matchings. H has at least (1−3g)dn/h edges, so some matching has at least

  (1−3g)/((1+2g)(1+η)) · n/h ≥ (1−5g−η) n/h

edges and misses at most (5g+η)n points. By (C1) every point has positive degree in F, so one further member of F for each missed point completes a cover. Its size is at most n/h + (5g+η)n = n/h + αn/h. ∎

**Lemma 2 (choice of directions; concentration).** Let M ≥ 3, h ≥ 2, s ≥ 1 and K > 0 be fixed, let q be a prime, and let [M] be the set of *blocks*. Let 𝒫 be a finite set of *placements*. Each π∈𝒫 has a set E(π) of exactly h ordered pairs (a,b) of distinct blocks, no two with the same underlying unordered pair, and for each (a,b)∈E(π) a *label* Λ_ab(π)∈F_q^s, whose first coordinate is called the *key*. Let V be the set of all v = ({a,b},λ) with {a,b} an unordered pair of blocks and λ∈F_q^s; n = |V| = C(M,2)q^s. Say that π *meets v in direction (a,b)* if (a,b)∈E(π) and Λ_ab(π) = λ. Assume that for some T > 0:
- (H1) for every v = ({a,b},λ) and each of its two directions, exactly T placements meet v in that direction;
- (H2) for every v = ({a,b},λ), each of its directions, every unordered pair {a′,b′} ≠ {a,b} and every A′∈F_q: at most T/q of the placements in (H1) have (a′,b′) or (b′,a′) in E(π) with key A′;
- (H3) for v, v′ with different block pairs, at most KT/q placements meet both, in whatever directions.

A *direction function* dir assigns to every ({a,b},A), A∈F_q, one of the blocks a, b. Call π *good* for dir if dir({a,b}, key of Λ_ab(π)) = a for all (a,b)∈E(π). Let F(dir) be the family of the sets e(π) = {({a,b},Λ_ab(π)) : (a,b)∈E(π)} over all good π. Put D = T·2^(−(h−1)).

*Conclusion.* For every g > 0 there is q0 = q0(g,M,h,s) such that for every prime q ≥ q0 there is a dir for which all degrees of F(dir) lie in [(1−g)D,(1+g)D]. Moreover, for every dir, all codegrees are at most 2^(h−1)KD/q.

*Proof.* Each e(π) has exactly h elements, one for each of h different block pairs. Choose the values of dir independently and uniformly. Fix v = ({a,b},λ), let A be the key of λ, and condition on the value of dir({a,b},A), say a. The good placements whose set contains v are then those which meet v in direction (a,b) and satisfy the other h−1 conditions of goodness. These h−1 conditions concern different block pairs, all different from {a,b}, so they are independent of each other and of the conditioned value. Hence the conditional expectation of deg(v) is T·2^(−(h−1)) = D. It is D for either conditioned value.

Under this conditioning deg(v) depends only on the values dir({a′,b′},A′) with {a′,b′} ≠ {a,b}: fewer than C(M,2)q independent variables. (Values dir({a,b},A″) with A″ ≠ A have no influence, since each placement has only one label for {a,b}.) By (H2) each of them changes deg(v) by at most T/q. McDiarmid's inequality gives, for either conditioned value and therefore unconditionally,

  Pr(|deg(v)−D| > gD) ≤ 2exp(−2g²D²/(C(M,2)·q·T²/q²)) = 2exp(−2g²·4^(−(h−1))·q/C(M,2)).

Multiplied by n = C(M,2)q^s this tends to 0 as q → ∞. This proves the first claim. Two points of V with the same block pair are never in a common e(π); for the others use (H3) and T = 2^(h−1)D. ∎

**Lemma 3 (copies of lines).** Let Γ be a bipartite graph with classes P and L ("points" and "lines") and with no cycle of length at most 2c, c ≥ 2. Let G be a bipartite graph with classes X, Y, and let φ map X injectively into P and Y into L, so that every line is the image of at most c−1 elements of Y and edges go to edges. Then G has no C_{2c}.

*Proof.* A C_{2c} in G is mapped to a closed walk of length 2c in Γ through c distinct points. The subgraph formed by the edges of the walk is connected, has at most 2c edges, and by assumption contains no cycle; so it is a tree. A closed walk uses each edge of a tree an even number of times, so the tree has at most c edges and at most c+1 vertices. Of these, c are the distinct points, so there is exactly one line. All c distinct Y-vertices of the cycle are mapped to it, a contradiction. ∎

**Lemma 4 (pairs inside blocks).** Assume (I): for every prime p and all disjoint sets V1, V2 of size at most p^(s+1), the pairs between V1 and V2 can be coloured with p^s colours without a one-coloured C_{2c}. Then there is a constant K_s, depending only on s, with f(N) ≤ K_s N^(s/(s+1)) for all N ≥ 1.

*Proof.* Put θ = s/(s+1). Let N ≥ 2 and m = ⌈N/2⌉. By Bertrand take a prime p with m^(1/(s+1)) < p ≤ 2m^(1/(s+1)). Split the points into two parts of size at most m ≤ p^(s+1). Colour the pairs between the parts by (I). Colour both parts with the same f(m) further colours; the parts are disjoint and C_{2c} is connected, so no one-coloured C_{2c} arises. Hence f(N) ≤ f(m) + 2^s m^θ. After i halvings the size is ⌈N/2^i⌉ ≤ N/2^i + 1, and after t = ⌈log2 N⌉ halvings it is 1. As (x+1)^θ ≤ x^θ+1,

  f(N) ≤ 2^s Σ_{i=1}^{t} ((N/2^i)^θ + 1) ≤ 2^s (N^θ/(2^θ−1) + log2 N + 1) ≤ K_s N^θ. ∎

**Lemma 5 (from special N to k).** Let ν, κ > 0 be constants, Q an infinite set of positive integers, and N_q (q∈Q) integers with N_q ≥ (ν−o(1))q^(s+1) and f(N_q) ≤ κq^s for all large q∈Q.
- (a) limsup_k R_k(C_{2c})/k^((s+1)/s) ≥ νκ^(−(s+1)/s).
- (b) If Q contains all large primes, then liminf_k R_k(C_{2c})/k^((s+1)/s) ≥ νκ^(−(s+1)/s).

*Proof.* (a) Take k = ⌊κq^s⌋; f(N_q) is an integer, so f(N_q) ≤ k ≤ κq^s, so R_k > N_q by (0.1) and R_k/k^((s+1)/s) > N_q/(κq^s)^((s+1)/s) ≥ (ν−o(1))κ^(−(s+1)/s). (b) For large k let q be the largest prime with κq^s ≤ k. By the prime number theorem q = (1−o(1))(k/κ)^(1/s). Then f(N_q) ≤ κq^s ≤ k, so R_k > N_q ≥ (ν−o(1))(k/κ)^((s+1)/s). ∎

## 2. The graph Γ3(F) for C6

F is a field; P = L = F³; X ~ Y iff

  X2+Y2 = X1Y1 and X3+Y3 = X1²Y1.

**Lemma 6.** For every field F, Γ3(F) has no C4 and no C6.

*Proof.* A vertex on either side is determined by any one of its neighbours together with its own first coordinate. So two different neighbours of one vertex have different first coordinates.

A C4 X,Y,X′,Y′: subtracting the first equations, Y1(X1−X1′) = X2−X2′ = Y1′(X1−X1′), so Y1 = Y1′, although Y, Y′ are different neighbours of X. Contradiction.

A C6 X,Y,X′,Y′,X″,Y″ in cyclic order: X1, X1′, X1″ are pairwise different. Put d1 = (X1−X1′, X1²−X1′²), d2 = (X1′−X1″, X1′²−X1″²), d3 = −d1−d2. Subtracting the equations along Y, Y′, Y″ and adding gives Y1d1+Y1′d2+Y1″d3 = 0, that is (Y1−Y1″)d1+(Y1′−Y1″)d2 = 0. But det(d1,d2) = (X1−X1′)(X1′−X1″)(X1″−X1) ≠ 0. So Y1 = Y1″, although Y, Y″ are different neighbours of X. Contradiction. ∎

**(I) holds for C6, s = 2.** Embed V1 and V2 in F_p³. For x∈V1, y∈V2 use the colour (x2+y2−x1y1, x3+y3−x1²y1)∈F_p². Each colour class becomes a subgraph of Γ3(F_p) after a translation of y2, y3. So by Lemma 4

  (2.1) f_6(N) ≤ K_2 N^(2/3) for all N ≥ 1.

## 3. The graph Γ5(F) for C10

F is a field; P = L = F⁵; p ~ l iff
- (E2) l2+p2 = p1l1,
- (E3) l3+p3 = p2l1,
- (E4) l4+p4 = p3l1,
- (E5) l5+p5 = p2l3−p3l2.

**Theorem 7.** For every field F, Γ5(F) has no cycle of length 4, 6, 8 or 10.

*Proof.* **3.1 Coordinates of a cycle.** Given p and l1, the equations determine l2, l3, l4, l5 in turn; given l and p1, they determine p2,…,p5 in turn. So two different neighbours of one vertex have different first coordinates. Let P_0 L_0 P_1 L_1 … P_{m−1} L_{m−1} be a cycle of length 2m, 2 ≤ m ≤ 5, indices mod m. Let x_i, y_i be the first coordinates of P_i, L_i, and w_i = x_{i+1}−x_i. Then

  w_i ≠ 0, y_i ≠ y_{i+1} for all i (cyclically), and Σw_i = 0.

**3.2 The closing conditions.** Go from a point p over a neighbouring line l with l1 = y to the neighbour p′ of l with p′1 = p1+d. Subtracting (E2)–(E4) for p and p′,

  p2′ = p2+yd, p3′ = p3+y²d, p4′ = p4+y³d,

and from (E5), with l2 = p1y−p2 and l3 = p2y−p3,

  p5′−p5 = yd·l3−y²d·l2 = d(2y²p2−yp3−y³p1).

Let β, γ be the second and third coordinates of P_0. At P_i these coordinates are β+Σ_{j<i}y_jw_j and γ+Σ_{j<i}y_j²w_j, and the first one is x_0+Σ_{j<i}w_j. The walk returns to P_0 iff

  (M) Σ_i w_iy_i^e = 0 for e = 0,1,2,3

and the sum of the increments of p5 is zero. In that sum β, γ, x_0 contribute 2βΣw_iy_i²−γΣw_iy_i−x_0Σw_iy_i³ = 0. What remains is Σ_{j<i} w_iw_j(2y_i²y_j−y_iy_j²−y_i³). So the last condition is

  (3.1) Δ = 0, where Δ := −Σ_{0≤j<i≤m−1} w_iw_j y_i(y_i−y_j)².

**3.3 Reduction.** Let t_1,…,t_r be the different values among the y_i and W(t) the sum of the w_i with y_i = t. By (M), Σ_t W(t)t^e = 0 for e = 0,…,3. If r ≤ 4, the rows e = 0,…,r−1 form an invertible Vandermonde matrix, so W(t) = 0 for every t. Since all w_i ≠ 0, every value is then taken at least twice, and never at cyclically adjacent positions.
- For m = 2, 3 any two positions are adjacent: impossible.
- For m = 5, five positions with each value taken at least twice would need a value taken at least three times (5 is not a sum of twos). But there are no three pairwise non-adjacent positions in a 5-cycle: impossible. So r = 5.
- For m = 4 we have r ≤ 4, and the only possibility is y = (a,b,a,b), a ≠ b, w = (d,e,−d,−e), d, e ≠ 0.

**3.4 m = 4.** In (3.1) the pairs with y_i = y_j vanish. The pairs (i,j) = (1,0),(3,0),(2,1),(3,2) have w_iw_j = de, −de, −de, de and y_i = b, b, a, b. So Δ = −(a−b)²·de·(b−b−a+b) = de(a−b)³ ≠ 0. There is no C8.

**3.5 m = 5: solving (M).** Now y_0,…,y_4 are distinct. Put a_i = Π_{l≠i}(y_i−y_l)^(−1). Then

  (3.2) Σ_i a_iy_i^e = 0 for e = 0,1,2,3

(Lagrange interpolation of t^e at the five points; compare coefficients of t⁴). The 4×5 system (M) has rank 4, so w_i = c·a_i with one constant c ≠ 0. By (3.1), Δ = −c²E with

  (3.3) E := Σ_{0≤j<i≤4} a_ia_j y_i(y_i−y_j)².

**3.6 The identity.** We prove, as an identity of rational functions over ℤ in the variables y_0,…,y_4,

  **(3.4) E·Π = −1, Π := (y_0−y_2)(y_0−y_3)(y_1−y_3)(y_1−y_4)(y_2−y_4).**

Π runs over the five pairs that are not cyclically adjacent. The only denominators occurring in (3.4) are products of differences y_i−y_j, so (3.4) may be evaluated at any distinct elements of any field, and it gives Δ = c²/Π ≠ 0. So there is no C10, which completes the proof of Theorem 7 once (3.4) is shown.

*Proof of (3.4).* Let R = ℤ[y_0,…,y_4], a unique factorisation domain in which the differences y_i−y_j (i<j) are pairwise non-associated primes. E is an element of R divided by a product of such differences. For each difference we bound its exponent in the reduced denominator of E (the "order of the pole").

(i) *Cyclic invariance.* E(y_0,y_1,y_2,y_3,y_4) = E(y_1,y_2,y_3,y_4,y_0). Indeed, the right side is the sum (3.3) for the order 1,2,3,4,0 of the indices. It differs from the left side only in the pairs {i,0}, where a_ia_0y_i(y_i−y_0)² is replaced by a_0a_iy_0(y_0−y_i)². The difference is a_0Σ_i a_i(y_i−y_0)³ = 0, by (3.2).

(ii) *No pole along y_0 = y_1.* Only a_0 and a_1 contain the factor y_0−y_1, each once in the denominator. The term (1,0) of (3.3) has the factor (y_1−y_0)², which cancels it. For i∈{2,3,4} the terms (i,0) and (i,1) together are a_iy_i[a_0(y_i−y_0)²+a_1(y_i−y_1)²]. With G(t) = (y_i−t)²/((t−y_2)(t−y_3)(t−y_4)) we have a_0(y_i−y_0)² = G(y_0)/(y_0−y_1) and a_1(y_i−y_1)² = −G(y_1)/(y_0−y_1). The bracket is (G(y_0)−G(y_1))/(y_0−y_1), and the numerator of G(y_0)−G(y_1) over the common denominator vanishes for y_0 = y_1, so it is divisible by y_0−y_1. The other terms do not contain y_0−y_1. By (i) there is no pole along y_i = y_{i+1} for any i mod 5.

(iii) *At most a simple pole along y_i = y_j for i, j not adjacent.* Only a_i and a_j contain this factor, each once, and the only term containing a_ia_j has the factor (y_i−y_j)².

By (ii) and (iii), E·Π∈R. Each a_i is homogeneous of degree −4, so E is homogeneous of degree −8+3 = −5 and E·Π is homogeneous of degree 0. So E·Π is an integer constant.

(iv) *The constant.* Consider (y_0−y_2)E, which has no pole along y_0 = y_2, and put y_0 = y_2 = u there; write y_1 = b, y_3 = v, y_4 = z. Then (y_0−y_2)a_0 becomes H := 1/((u−b)(u−v)(u−z)), and (y_0−y_2)a_2 becomes −H, while a_1 becomes A_1 = 1/((b−u)²(b−v)(b−z)). Terms of (3.3) without index 0 or 2 become 0, and so does the term (2,0), which has no pole. The terms (3,0) and (3,2) become +H·a_3v(v−u)² and −H·a_3v(v−u)² and cancel; so do (4,0) and (4,2). There remain (1,0) and (2,1):

  H·A_1·b(b−u)² − H·A_1·u(u−b)² = H·A_1(b−u)³ = H(b−u)/((b−v)(b−z)) = −1/((u−v)(u−z)(b−v)(b−z)).

The remaining factors (y_0−y_3)(y_1−y_3)(y_1−y_4)(y_2−y_4) of Π become (u−v)(b−v)(b−z)(u−z). The product is −1. ∎

**3.7 Automorphisms.** For a, τ∈F define (right-hand sides in the old coordinates)
- B(a): p ↦ (p1, p2+a, p3, p4, p5+2ap3), l ↦ (l1, l2−a, l3+al1, l4, l5+2al3+a²l1);
- T(τ): p ↦ (p1, p2, p3+τ, p4, p5−τp2), l ↦ (l1, l2, l3−τ, l4+τl1, l5−τl2).

**Lemma 8.** In every characteristic B(a) and T(τ) preserve the relation p ~ l and its negation, and B(a)B(a′) = B(a+a′), T(τ)T(−τ) = 1.

*Proof.* The composition rules follow by substitution; so the maps are bijections, and it is enough that they preserve ~. B(a): in (E2) and (E4) nothing changes. In (E3) both sides gain al1. In (E5) the left side gains 2al3+a²l1+2ap3; the right side gains ap2l1+a²l1+al3+ap3, which is the same since p2l1 = l3+p3. T(τ): (E2) is unchanged; in (E3) the left side gains τ−τ = 0; in (E4) both sides gain τl1; in (E5) both sides gain −τp2−τl2. ∎

**Lemma 9 (labels).** For x, y∈F⁵ define λ(x,y) = (A,e,k,Z) by
- A = x1y1−x2−y2,
- e = x3+y3−(x2+A)y1,
- k = (x3−e)y1−x4−y4,
- Z = (x2+A)y3−(x3−e)y2−x5−y5−2Ax3−e(x2+A).

Let u, u′, z, z′, τ, κ, κ′∈F, and put x″ = (x1,x2,x3,x4+κ,x5+z), y″ = (y1,y2,y3,y4+κ′,y5+z′). Then

  (3.5) B(u)x″ ~ B(−u′)T(τ)y″ iff λ(x,y) = (u+u′, τ, κ+κ′, z+z′).

Here B(u) acts on a point, and T(τ), B(−u′) act on lines. The coordinate A is symmetric in x and y.

*Proof.* Apply B(u′) and then T(−τ) to both sides (Lemma 8): the left relation is equivalent to T(−τ)B(U)x″ ~ y″ with U = u+u′. The point is

  (x1, x2+U, x3−τ, x4+κ, x5+z+2Ux3+τ(x2+U)).

Equations (E2)–(E5) for it and y″ say, in turn, U = A; then τ = e; then κ+κ′ = k; then z+z′ = Z. ∎

**(I) holds for C10, s = 4.** Embed V1 and V2 in F_p⁵ and colour the pair x∈V1, y∈V2 with λ(x,y)∈F_p⁴. By (3.5) with u′ = κ′ = z′ = 0 the class of (A,e,k,Z) is {(x,y) : B(A)x″ ~ T(e)y}, where x ↦ B(A)x″ and T(e) are bijections. So it is a subgraph of a copy of Γ5(F_p), and has no C10 by Theorem 7, for every prime p including 2. By Lemma 4

  (3.6) f_10(N) ≤ K_4 N^(4/5) for all N ≥ 1.

## 4. Proof of parts 1 and 3

The two proofs run in parallel. Fix an integer r ≥ 2 and α∈(0,1). Let q > r be prime and l = ⌊q/r⌋ ≥ 1, so that q−r < rl ≤ q. Put

| | c | s | M | h | block 𝔅 | graph |
|---|---|---|---|---|---|---|
| C6 | 3 | 2 | 3r | 2r² | F_q² × {0,…,l−1} | Γ3(F_q) |
| C10 | 5 | 4 | 5r | 4r² | F_q³ × {0,…,l−1} × F_q | Γ5(F_q) |

So M = cr, h = (c−1)r², |𝔅| = lq^s. The vertex set is W = [M] × 𝔅, and

  N_q := |W| = crl·q^s ≥ c·q^(s+1)(1−r/q).

The numbers 0,…,l−1 in the block are read in F_q. (The map c_S below is not to be confused with the number c.) A *splitting* S consists of an r-subset P0 of [M], the complement L0, a bijection c_S: P0 → {0,…,r−1}, and a map c_S: L0 → {0,…,r−1} taking each value exactly c−1 times. Let s0 be the number of splittings, and s1 the number of those with a∈P0 and b∈L0. By symmetry s1 is the same for all ordered pairs (a,b), a ≠ b, and s1 > 0. The slabs jl+{0,…,l−1}, 0 ≤ j < r, are disjoint in F_q because rl ≤ q.

**4.1 Placements and colour graphs.**

*C6.* A placement is π = (S,u,w), u∈F_q^M, w∈F_q. For a∈P0 and b∈L0 put
- φ(a,x) = (x1, x2+u_a, x3+c_S(a)l), a point;
- φ(b,y) = (y1, y2+u_b, y3+c_S(b)l+w), a line.

*C10.* A placement is π = (S,u,z,τ,w), u, z∈F_q^M, τ, w∈F_q. For a∈P0 and b∈L0 put
- φ(a,x) = B(u_a)(x1,x2,x3,x4+c_S(a)l,x5+z_a), a point;
- φ(b,y) = B(−u_b)T(τ)(y1,y2,y3,y4+c_S(b)l+w,y5+z_b), a line.

In both cases let G(π) be the graph on W in which (a,x), a∈P0, and (b,y), b∈L0, are joined iff φ(a,x) ~ φ(b,y), with no other edges.

**Lemma 10.** G(π) has no C_{2c}.

*Proof.* We check the hypotheses of Lemma 3. Γ3 has no C4, C6 (Lemma 6), and Γ5 has no C4, C6, C8, C10 (Theorem 7).

*φ is injective on P0 × 𝔅.* On each block it is injective. For C6 the third coordinate of φ(a,x) lies in the slab with number c_S(a). For C10 the fourth coordinate does, since B(u_a) does not change p4. Different a∈P0 have different slabs.

*Each line has at most c−1 preimages.* For fixed b the map is injective. For C6, the third coordinate of φ(b,y) minus w lies in the slab with number c_S(b). For C10, T(τ) changes l4 to l4+τl1 and B(−u_b) changes neither l1 nor l4; so for the line φ(b,y) the value l4−τl1−w lies in the slab with number c_S(b). Hence the line determines c_S(b), and exactly c−1 blocks b∈L0 have that value. ∎

**4.2 Labels.** For x, y∈𝔅, x in the point block and y in the line block, put, for C6, λ(x,y) = (x1y1−x2−y2, x1²y1−x3−y3), and for C10, λ(x,y) as in Lemma 9. Then for a∈P0, b∈L0

  (4.1) φ(a,x) ~ φ(b,y) iff λ(x,y) = Λ_ab(π), where

  C6: Λ_ab(π) = (u_a+u_b, (c_S(a)+c_S(b))l+w);
  C10: Λ_ab(π) = (u_a+u_b, τ, (c_S(a)+c_S(b))l+w, z_a+z_b).

For C6 this is immediate; for C10 it is (3.5). The first coordinate (the key) of λ(x,y) is x1y1−x2−y2, which is **symmetric** in x and y.

**4.3 Hypotheses of Lemma 2.** Put E(π) = P0 × L0; it has (c−1)r² = h elements, no two with the same underlying unordered pair. M ≥ 6. Put T = s1q^(M−1) for C6 and T = s1q^(2M−2) for C10.

- (H1) Let v = ({a,b},λ) and take direction (a,b). There are s1 splittings with a∈P0, b∈L0. For each, the first coordinate of λ is one linear condition on u: q^(M−1) choices. In C6 the second coordinate determines w. In C10 the second coordinate gives τ, the third determines w, and the fourth is one linear condition on z: q^(M−1) choices. The total is T, for both directions.
- (H2) If {a′,b′} ≠ {a,b}, the additional condition u_{a′}+u_{b′} = A′ is linearly independent of the condition on u_a+u_b. So the count is at most T/q.
- (H3) Let v, v′ have different block pairs. A splitting S determines which block of each pair is the point block, if the placement meets both at all. For each of the at most s0 splittings, u satisfies two independent equations; in C10 also z does, and τ and w are determined. So at most s0q^(M−2) placements for C6, and s0q^(2M−4) for C10, meet both. Both are at most KT/q with K = s0/s1, which does not depend on q.

**4.4 Covering.** Let g, n0 be given by Lemma 1 for h and α. For all large primes q, Lemma 2 gives a direction function dir such that F(dir) satisfies (C1) with this g and D = T·2^(−(h−1)) > 0. Then n = C(M,2)q^s ≥ n0, F(dir) is nonempty (its degrees are positive), and codegrees are at most 2^(h−1)KD/q. Since n^(−1/5) = C(M,2)^(−1/5) q^(−s/5) with s/5 ≤ 4/5 < 1, (C2) holds for q large. So at most (1+α)n/h members of F(dir) cover V; for each of these sets choose one good placement π with this e(π). These placements are called the cover.

**4.5 The colouring.** Consider an edge of K_W between (a,x) and (b,y), a ≠ b. The number A = x1y1−x2−y2 does not depend on which block is regarded as the point block. The block dir({a,b},A) is taken as the point block; say it is a. Let λ = λ(x,y) with x in the point block. Its key is A. So the edge has a well-defined element v = ({a,b},λ) of V. Some good placement π of the cover has v∈e(π). As π is good and v has key A, π meets v in direction (a,b). By (4.1) the edge belongs to G(π). Give it the colour π (choose one if there are several). Then every edge between different blocks is coloured, and each colour class is a subgraph of some G(π), so by Lemma 10 it contains no C_{2c}.

The pairs inside blocks are coloured with new colours, the same for all blocks; blocks are disjoint and have at most q^(s+1)/r points. By (2.1) and (3.6) this needs at most K_s r^(−s/(s+1)) q^s colours. Hence for all large primes q

  f(N_q) ≤ κq^s, κ = κ(r,α) = (1+α)C(M,2)/h + K_s r^(−s/(s+1)).

**4.6 End.** Lemma 5(b) with ν = c gives liminf_k R_k(C_{2c})/k^((s+1)/s) ≥ c·κ(r,α)^(−(s+1)/s) for all r ≥ 2 and α∈(0,1). The left side does not depend on r and α. Let r → ∞ and α → 0.
- C6: C(3r,2)/(2r²) = (9/4)(1−1/(3r)) → 9/4, and 3·(4/9)^(3/2) = 8/9. This proves part 1.
- C10: C(5r,2)/(4r²) = (25/8)(1−1/(5r)) → 25/8, and 5·(8/25)^(5/4) = 2^(15/4)/5^(3/2). This proves part 3. ∎

## 5. Proof of part 2

**5.1 A graph on one copy of F_q³.** Let e ≥ 1, p = 2^e, q = 2p² = 2^(2e+1), and F = F_q, of characteristic 2. Then t^(2p²) = t for t∈F; the maps t ↦ t^p and t ↦ t^(2p) are additive bijections of F, inverse to each other. For x, y∈F³ put

  ψ(x,y) = (x2+y3^p+x1^p y1, x3+y2^(2p)+x1^(2p) y1).

*Swap.* If ψ(x,y) = (A,B), then ψ(y,x) = (B^p, A^(2p)). Indeed B^p = x3^p+y2+x1y1^p and A^(2p) = x2^(2p)+y3+x1y1^(2p). In particular ψ(x,y) = 0 iff ψ(y,x) = 0. Let G0 be the graph on F³ in which X, Y are adjacent iff X ≠ Y and ψ(X,Y) = 0.

**Lemma 11.** G0 has no C3, C4, C6.

*Proof.* Let G′ be the bipartite graph on F³×{1,2} with (X,1) ~ (Y,2) iff ψ(X,Y) = 0. The bijective substitutions X1′ = X1^p, Y2′ = Y3^p, Y3′ = Y2^(2p) turn the equations into X2+Y2′ = X1′Y1, X3+Y3′ = X1′²Y1. So G′ is isomorphic to Γ3(F) and has no C4, C6 by Lemma 6. A C4 or C6 X_1X_2X_3… in G0 gives the cycle (X_1,1)(X_2,2)(X_3,1)… of the same length in G′. A triangle X_1X_2X_3 gives the C6 (X_1,1)(X_2,2)(X_3,1)(X_1,2)(X_2,1)(X_3,2). ∎

**5.2 Placements.** Fix a power r ≥ 4 of 2 and an integer m with 0 ≤ m ≤ r. Let q ≥ r be as in 5.1, 𝔗 an additive subgroup of F of index r, M = r+m, 𝔅 = F×F×𝔗, W = [M]×𝔅, so |W| = Mq³/r.

A *scheme* S consists of a map c_S from [M] onto F/𝔗 under which m cosets have two preimages ("double" cosets) and the others one; a linear order of the double cosets; and for each double coset the choice of one of its two blocks as "first". A placement is π = (S,σ,u) with σ_a∈c_S(a) for each a∈[M], and u∈F^M. Put φ(a,x) = x+(0,u_a,σ_a). A block a is mapped bijectively onto F×F×c_S(a), so every vertex of F³ has at most two preimages in W, and two preimages lie in different blocks.

*Kept pairs.* A pair {a,b} of blocks is kept by S if c_S(a) ≠ c_S(b) and, in case both cosets are double and c_S(a) comes before c_S(b) in the order, a is first. (So the pairs kept between two given double cosets are two, and they share a block.) G(π) is the graph on W in which (a,x), (b,y) are joined iff {a,b} is kept and ψ(φ(a,x),φ(b,y)) = 0.

**Lemma 12.** G(π) has no C6.

*Proof.* If (a,x), (b,y) are joined, their images differ (different cosets), so edges go to edges of G0. Suppose there is a C6 in G(π). Its image is a closed walk of length 6 in G0; let H be the subgraph formed by its edges. H is connected, has at most 6 edges, and has no C3, C4, C6 by Lemma 11.

*H contains no C5.* In a closed walk, the edges used an odd number of times form a graph with all degrees even. If H contained a C5, the walk would use its five edges and have one further step. If this step repeats an edge of the C5, the odd edges form a path with four edges; if not, they form the C5 and one more edge. Both graphs have vertices of odd degree. Contradiction.

So H is a tree. Every edge of H is used an even number of times, so H has at most 3 edges. The six different vertices of the C6 are mapped at most two to one, so H has at least 3 vertices, and each vertex of H is visited at most twice.
- H a path with 2 edges, or a star with 3 edges: every second step visits the centre, so it is visited 3 times. Contradiction.
- H a path v_1v_2v_3v_4: each edge is used exactly twice, and the walk is v_1v_2v_3v_4v_3v_2 up to rotation and reversal. The two visits to v_2 are two different vertices of the C6, in blocks a ≠ a′; those to v_3 are in blocks b ≠ b′. The C6 has an edge between blocks a and b and one between a′ and b′ (naming b, b′ suitably). So the cosets of v_2 and v_3 are both double, they are different, and the two disjoint pairs {a,b}, {a′,b′} between them are both kept. But all kept pairs between two double cosets share a block. Contradiction. ∎

*Number of kept pairs.* For every S it is

  h = C(r−m,2)+2m(r−m)+m(m−1) = (r²+2rm−m²−r−m)/2 ≥ 2.

(Single–single: one pair for each two cosets; single–double: two; double–double: two.) For r ≥ 4 we have h ≥ 2: the three terms are nonnegative, and one of them is at least 2 in each of the cases m = 0 (h ≥ 6), 0 < m < r (2m(r−m) ≥ 2), m = r (h ≥ 12).

**5.3 Labels and hypergraph.** Fix the order of the blocks. Since t ↦ t^p, t ↦ t^(2p) are additive, for a < b

  ψ(φ(a,x),φ(b,y)) = ψ(x,y)+(u_a+σ_b^p, σ_a+u_b^(2p)).

So for a kept pair a < b, (a,x) and (b,y) are joined iff

  (5.1) ψ(x,y) = Λ_ab(π) := (u_a+σ_b^p, σ_a+u_b^(2p)).

(Because of the swap property nothing depends on a direction: listing the pair as (b,a) only renames the labels.) Let V be the set of all ({a,b},λ), a < b, λ∈F²; n = |V| = C(M,2)q². Let F be the family of the h-sets e(π) = {({a,b},Λ_ab(π)) : a < b, {a,b} kept} over all placements.

*Hypothesis (C1), with all degrees equal.* Fix ({a,b},(A,B)), a < b. For every scheme S keeping {a,b} and every σ, equation Λ_ab(π) = (A,B) has exactly one solution (u_a,u_b). So the degree is D = n1|𝔗|^M q^(M−2), where n1 is the number of schemes keeping {a,b}. The set of schemes is invariant under permutations of [M], so n1 is the same for all {a,b}, and n1/n_S = h/C(M,2) > 0, where n_S is the number of all schemes. So D > 0, F is nonempty, and (C1) holds for every g.

*Hypothesis (C2).* Two different elements of V with the same block pair are in no common e(π). For different block pairs, which involve at least 3 blocks, the labels determine u on these blocks when S and σ are given; so the codegree is at most n_S|𝔗|^M q^(M−3) = (C(M,2)/h)·D/q. This is at most n^(−1/5)D = C(M,2)^(−1/5) q^(−2/5) D for q large.

**5.4 Count.** Fix α∈(0,1). By Lemma 1, for large e at most (1+α)n/h placements cover V. Every edge of K_W between different blocks a < b has exactly one element ({a,b},ψ(x,y)) of V. Give it as colour a placement of the cover whose set contains this element; by (5.1) the edge belongs to G(π). By Lemma 12 there is no one-coloured C6. Pairs inside blocks (q³/r points each) are coloured with at most K_2r^(−2/3)q² new colours by (2.1), the same for all blocks. So for all large e

  f_6(Mq³/r) ≤ κq², κ = (1+α)C(M,2)/h+K_2r^(−2/3).

Lemma 5(a) with s = 2, Q = {2^(2e+1)}, ν = M/r = 1+m/r gives limsup_k R_k(C6)/k^(3/2) ≥ (1+m/r)κ^(−3/2).

**5.5 End.** Let ρ∈[0,1] be real, and let r → ∞ through powers of 2, m = ⌊ρr⌋, α → 0. Then C(M,2)/h → (1+ρ)²/(1+2ρ−ρ²), and

  limsup_k R_k(C6)/k^(3/2) ≥ (1+ρ)·((1+2ρ−ρ²)/(1+ρ)²)^(3/2) = (1+2ρ−ρ²)^(3/2)/(1+ρ)².

Take ρ = √5−2. Then ρ²+4ρ−1 = 0, so 1+2ρ−ρ² = 6ρ, and 1+ρ = √5−1. The value is (6(√5−2))^(3/2)/(√5−1)² = 1.10331…. (This ρ is the maximum on [0,1]: the logarithmic derivative 3(1−ρ)/(1+2ρ−ρ²)−2/(1+ρ) has the sign of 1−4ρ−ρ².) This proves part 2. ∎

This argument reaches only those k near κq² with q = 2^(2e+1), so it gives a limsup and not a bound for all k.

## 6. Verification by computer

The proofs above do not depend on a computation. The program [code/cycles_6_10.py](code/cycles_6_10.py) (Python 3, standard library, exact arithmetic, about 15 seconds) checks small cases. All checks passed, and every planted error was detected.
- Identity (3.4) at 400 random rational points. Planted error: one factor y_i replaced by y_j.
- Γ5(F_q), q = 2, 3, all points, and q = 5, one point: no cycle of length ≤ 10. Planted error: + for − in (E5). Γ3(F_q), q = 2, 3, 5, 7, all points: no cycle of length ≤ 6.
- (3.5) for all pairs x, y with q = 3 and four random sets of shifts. Planted error: the term a²l1 dropped.
- G(π) for C6 with r = 2, q = 5, 7 (random shifts): no C6. Planted error: three copies of a line.
- G(π) for C10 with r = 2, q = 5: no C10 through 40 random vertices; this search is partial. Planted error: five copies of a line.
- Section 5, q = 8: the swap property for all pairs; no C6 in G(π) for (r,m) = (2,1), (4,1), (4,2), (4,4); all 192 degrees equal to D = 4096 for (r,m) = (2,1). Planted error: all pairs between double cosets kept.
- The numerical values of the three constants.

These finite checks say nothing about large q, about Lemma 1, or about the choice of dir.

## 7. Known results used or closely related

- *Order of growth.* R_k(C_{2m}) = Θ(k^(m/(m−1))) for m = 2, 3, 5 is due to Y. Li and K.-W. Lih, *Multi-color Ramsey numbers of even cycles*, European J. Combin. 30 (2009) 114–118, [doi:10.1016/j.ejc.2008.02.008](https://doi.org/10.1016/j.ejc.2008.02.008). They colour K_{N,N}, N = q^m, with q^(m−1) colours without a one-coloured C_{2m} and then halve the vertex set repeatedly. No leading constant is stated for m = 3, 5. Summing the colours of all halvings gives R_k(C_{2m}) ≥ ((2^((m−1)/m)−1)^(m/(m−1))−o(1))·k^(m/(m−1)), that is 0.450… for C6 and 0.687… for C10.
- *Decompositions of complete graphs.* F. Lazebnik and A. J. Woldar, *General properties of some families of graphs defined by systems of equations*, J. Graph Theory 38 (2001) 65–86, decompose K_{N,N} and K_N into isomorphic graphs defined by equations and note the resulting lower bounds for multicolour Ramsey numbers. F. Lazebnik and D. Mubayi, *New lower bounds for Ramsey numbers of graphs and hypergraphs*, Adv. in Appl. Math. 28 (2002), have a related conditional bound. We found no statement there about C6 or C10. The 2026 edition of S. Radziszowski's survey *Small Ramsey Numbers* (Section 6.3.2) gives the order of growth only.
- *The graphs.* Γ5 is the representation of the biaffine part of the classical generalised hexagon given in the survey arXiv 2503.07915, Section 4.1, equation (6), attributed there to Williford; its girth 12 is stated there for prime powers q ≥ 4. Γ3 is, up to exchanging points and lines, the representation of the biaffine part of the generalised quadrangle in equation (5) there. Theorem 7 and Lemma 6 are thus known facts, for finite fields; they are proved here to keep the text self-contained. See also C. Benson (1966) and R. Wenger (1991) for graphs without C4, C6, C10.
- *Copies of vertices.* Taking copies of one side of such graphs (Lemma 3) is due to F. Lazebnik, V. A. Ustimenko and A. J. Woldar, *Properties of certain families of 2k-cycle-free graphs*, J. Combin. Theory Ser. B 60 (1994) 293–298, with the densities 2/3^(4/3) for C6 and 4/5^(6/5) for C10. The polarity graph with a doubled part of proportion √5−2 (Sections 5.1–5.2) is from Z. Füredi, A. Naor and J. Verstraëte, *On the Turán number for the hexagon*, Adv. Math. 203 (2006) 476–496.
- *Covers from nearly disjoint colour classes.* Theorem (K) and its predecessors by Pippenger–Spencer and others; see Section 0. Theorem (K) was read in the survey quoted there, not in the original.

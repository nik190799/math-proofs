# Ramsey numbers of several long even cycles and several long odd cycles

## 1. Results

Graphs are finite and simple. C_{2n} is the cycle with 2n edges, and in the same way for other indices. Let s ≥ 2 and r ≥ 0. R_s(n; l_1, ..., l_r) is the least N such that every colouring of the edges of the complete graph K_N with s *even colours* and r *odd colours* 1, ..., r contains a C_{2n} with all edges of one even colour, or for some i a C_{2l_i+1} with all edges of the odd colour i. For r = 0 we write R_s(n). This is the Ramsey number of C_{2n} for s colours.

This page uses the page [proof-cycles-one-even.md](proof-cycles-one-even.md), called [E], and two statements proved on the page [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md), called [L]. They treat one even colour. The page [proof-cycles-two-even.md](proof-cycles-two-even.md), called [T], treats two even cycles, also of different lengths. It is not needed here.

**Theorem 1 (three even colours).** For all r ≥ 0 and ε > 0 there are C and n0 such that for all n ≥ n0 and all integers l_1, ..., l_r with C ≤ l_i ≤ n

2^r·4(n-1) + 1 ≤ R_3(n; l_1, ..., l_r) ≤ 2^r·4n + εn.

So this Ramsey number is 4·2^r·n+o(n), if all l_i ≤ n and the smallest l_i tends to infinity with n.

**Theorem 2 (any number of even colours).** For all s ≥ 2, r ≥ 0 and ε > 0 there are C and n0 such that for all n ≥ n0 and all integers l_1, ..., l_r with C ≤ l_i ≤ n

2^r·(R_s(n)-1) + 1 ≤ R_s(n; l_1, ..., l_r) ≤ 2^r·(2s-1)n + εn, and R_s(n) ≥ 2(s-1)(n-1) + 1.

For s = 2 the two sides agree up to o(n): R_2(n) ≥ 3n-1, see below, so the number is 3·2^r·n+o(n). This case is contained in [T]. The proof here is different.

**Theorem 1 depends on a computer check.** One step of its proof, Step 5 of Theorem H in Section 5, is a list of 1076 small systems of linear inequalities. They are in the file data/cycles-several-even-certificate.json, and the program code/cycles_several_even_certificate.py checks them in exact arithmetic. Section 5 says exactly what has to be checked. Theorem 2 does not depend on a computer check.

**The constants** C and n0 depend on s, r and ε (in Theorem 1 on r and ε). They are not explicit, because the proof uses the regularity lemma. C does not depend on n, so the odd cycles may be much shorter than the even ones. But C may grow when ε gets smaller.

**A lower bound for the l_i is needed.** Let r = 2 and l_1 = l_2 = 1. The edges of K_5 can be coloured with the odd colours 1 and 2 without a triangle of one colour (two cycles C_5). Replace every point by a copy of a colouring of K_{R_s(n)-1} with the even colours only and without a C_{2n} of one colour. Edges between copies get the colour of the edge of K_5. This colouring has 5(R_s(n)-1) points and no forbidden cycle. For s = 3 this is at least 20(n-1), and Theorem 1 with r = 2 and small ε would be false.

**The lower bounds.** Let n ≥ 2 and l_i ≥ 1.

*Doubling.* Take a colouring of K_{R_s(n)-1} with the even colours and without a C_{2n} of one colour. For i = 1, ..., r take two disjoint copies of the coloured graph we have, and give colour i to all edges between the copies. The components of the colours used before do not grow, and colour i is bipartite, so it contains no odd cycle. At the end there are 2^r·(R_s(n)-1) points.

*The even colours alone.* Take 2(s-1) disjoint sets A_1, B_1, ..., A_{s-1}, B_{s-1} of n-1 points each. All edges inside A_i∪B_i, for all i, get colour s. For i < i' the edges between A_i and A_{i'} and those between B_i and B_{i'} get colour i, and the edges between A_i and B_{i'} and those between B_i and A_{i'} get colour i'. The components of colour s have 2(n-1) points. So there is no C_{2n} of colour s. An edge of a colour i < s has exactly one end in A_i∪B_i. If this end is in A_i, the other end is in an A_{i'} with i' > i or in a B_{i'} with i' < i. If it is in B_i, the other end is in a B_{i'} with i' > i or in an A_{i'} with i' < i. So every component of colour i has at most n-1 points in A_i∪B_i, and they meet all its edges. A set of points that meets all edges of a C_{2n} has at least n points. So there is no C_{2n} of colour i. This gives R_s(n) ≥ 2(s-1)(n-1)+1. A lower bound of this size is known (see below); we give a construction to be complete.

*Two even colours.* Take 2n-1 points with all edges of the first colour, and n-1 further points such that all edges that meet them have the second colour. So R_2(n) ≥ 3n-1.

**What was known.**

- *r = 0, s = 2.* R_2(n) = 3n-1 for n ≥ 3 (R. J. Faudree and R. H. Schelp, 1974; V. Rosta, 1973).
- *r = 0, s = 3.* R_3(n) = 4n+o(n) (A. Figaj and T. Łuczak, The Ramsey number for a triple of long even cycles, J. Combin. Theory Ser. B 97, 2007, 584-596; they treat three even cycles of different lengths proportional to n), and R_3(n) = 4n for all sufficiently large n (F. S. Benevides and J. Skokan, The 3-colored Ramsey number of even cycles, J. Combin. Theory Ser. B 99, 2009, 690-708; there the cycle has n points and the value is 2n). So Theorem 1 is known for r = 0.
- *r = 0, s ≥ 4.* R_s(n) ≤ (2s-1)n+o(n) (C. Knierim and P. Su, Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26, arXiv 1801.04128, Theorem 2; there the cycle has n points and the bound is (k-1/2+o(1))n for k ≥ 4 colours). The lower bound 2(s-1)n+o(n) is due to Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi (New lower bounds on the multicolor Ramsey numbers R_r(C_{2m}), Graphs and Combinatorics 22, 2006, 283-288). The true value is not known. So for r = 0 Theorem 2 is their bound. For r = 0 smaller bounds are on the pages [proof-cycles-four-colours.md](proof-cycles-four-colours.md) (s = 4) and [proof-cycles-five-or-more-colours.md](proof-cycles-five-or-more-colours.md) (s ≥ 5).
- *r = 1, s = 2.* Known, see [T], Section 1. For r ≥ 2 and s = 2 see [T].
- *r ≥ 1, s ≥ 3.* We have found neither the theorems of this page nor a conjecture of them. The section on cycles in more than three colours in S. Radziszowski's survey *Small Ramsey Numbers* (2026) does not list them. Our search was short, and we cannot exclude that they are known.

So the new part is r ≥ 1 and s ≥ 3.

**What is not covered:** odd cycles longer than n; even cycles of different lengths for s ≥ 3; the exact value; and the gap between 2(s-1) and 2s-1 for s ≥ 4, which is open already for r = 0.

**Plan.** Section 2 passes from a colouring of K_N to a finite *system*: a complete coloured graph in which no component of a colour has a large fractional matching. After this step there are no uncoloured pairs. Section 3 proves an inequality for systems. In Section 4 Theorem 2 follows quickly. For s = 3 we need more. Section 5 treats three colours with one *hole*, a set inside which no colours are given. Section 6 bounds the terms that belong to one point of the cube {0,1}^r. Section 7 puts this together and proves Theorem 1.

## 2. From colourings to systems

**Words.** For τ ∈ {0,1,∗}^r let ω(τ) be the number of stars of τ, its *weight*, and let Cub(τ) be the subcube of all points of {0,1}^r that agree with τ in all places without a star. It has 2^{ω(τ)} points. We write σ∼τ if Cub(σ)∩Cub(τ) ≠ ∅; so σ∼σ. We have σ≁τ if and only if σ_i, τ_i are 0 and 1, in some order, for some place i. Words of weight 0 are called *points of the cube*, words of weight 1 are called *edges of the cube*, and words of weight at least 2 are called *big*. For r = 0 there is one word, the empty word. It is a point of the cube.

**Fractional matchings.** A *fractional matching* of a graph Γ gives every edge a number ≥ 0 such that the sum at each point is at most 1. Let ν∗(Γ) be the largest possible sum of these numbers over all edges. A *fractional cover* gives every point a number ≥ 0 such that the sum of the numbers at the two ends of every edge is at least 1. By [L], Section 3.1, (Q2), the least sum of a fractional cover over all points is ν∗(Γ), and it is attained by a cover with values in {0, 1/2, 1}. In particular 2ν∗(Γ) is an integer.

**Systems.** Let ν ≥ 1 be real. An *(s,r)-system of capacity ν* is a finite set P with a partition into classes P_τ, τ ∈ {0,1,∗}^r (some may be empty), and with colours on some pairs, such that:

- (S1) every pair of different points in classes P_σ, P_τ with σ∼τ (σ = τ is allowed) has exactly one colour, and this is an even colour or an odd colour i with σ_i = τ_i = ∗;
- (S2) no other pair has a colour;
- (S3) ν∗(K) ≤ ν for every component K of the graph of the pairs of one colour.

For a subset of P we get again a system of capacity ν, since components only shrink or split.

**Lemma 1 (reduction).** Let s ≥ 2, r ≥ 0 and B ≥ 1. Suppose that for every ε' > 0 there is a ν_0 such that every (s,r)-system of capacity ν ≥ ν_0 has at most (B+ε')ν points. Then for every ε > 0 there are C and n0 such that R_s(n; l_1, ..., l_r) ≤ (B+ε)n for all n ≥ n0 and all integers l_i with C ≤ l_i ≤ n.

*Proof.* We may assume ε ≤ 1. Let Φ = B+1. Take ν_0 ≥ 1 for ε' = ε/2.

*Tools from [E] and [L].* For 0 < ρ ≤ 1/250 there are numbers a_ρ and b_ρ (called s and p in [E], Section 2) and a function g, which depend only on ρ. The function g does not decrease and grows like a logarithm. We also use the coloured regularity lemma as it is quoted in [L], Section 3.1, and the following statement, which is proved there.

**(Q1)** Let 0 < Δ ≤ 1, 0 < ζ ≤ Δ/2 and χ = 2ζ/(Δ-ζ) ≤ 1/20. Let A_1, ..., A_k be disjoint sets of q points each in a graph 𝒢, and let Γ be a graph with the points A_1, ..., A_k such that every edge of Γ is a pair that is ζ-regular in 𝒢 with density at least Δ. Let K be a component of Γ, q ≥ 2/ζ and q ≥ (k²+10)/χ. Then 𝒢 contains a path with at least 2q·ν∗(K) - 10χkq edges, and all its edges run between sets that are joined in Γ.

*Order of the constants.* We choose one after the other:

- λ = ε/(16Φ²), and an integer m with m ≥ Φν_0 and m ≥ 10(s+r)/λ²;
- Δ = 1/(2(r+s)), and ζ > 0 with ζ ≤ 1/(400(r+s)²), ζ ≤ 1/(20m²) and κ := 4Φ√ζ ≤ ε/(24Φ²);
- ρ = min{1/250, ζ/(7(r+s))}. This fixes a_ρ, b_ρ and g. Let C = ⌈a_ρ/2⌉;
- K_0 and N_0 from the regularity lemma for ζ, at least m clusters, r+s graphs and 3^r classes;
- n0 so large that for all n ≥ n0: n ≥ 4/ε, 2n ≥ b_ρ+2, g(Φn) ≤ n, (r+s)(Φ/2)·g(Φn) ≤ √ζ·n, 0.9n ≥ N_0, and every integer q ≥ 0.9n/K_0 satisfies q ≥ 2/ζ and q ≥ (K_0²+10)/χ, where χ = 2ζ/(Δ-ζ).

The last line is possible because g(Φn)/n → 0. We have ζ ≤ Δ/2 and χ ≤ 4ζ/Δ = 8(r+s)ζ ≤ 1/50, and so 10χΦ ≤ 80(r+s)Φζ ≤ 4Φ√ζ = κ, as 20(r+s)√ζ ≤ 1.

Let n ≥ n0 and C ≤ l_i ≤ n. Suppose that the lemma is false for these numbers. Then there is a colouring without the forbidden cycles on N = ⌊(B+ε)n⌋ points. As n ≥ 4/ε, we have (B+3ε/4)n ≤ N ≤ Φn, and N ≥ n. Let V be the set of points.

*Step 1: parts.* We apply [E], Lemma 1 to each even colour. Each time we delete at most 2.5ρN² edges, and the graph that is left splits into parts that are ρ-mixing, or bipartite and ρ-bimixing. To each odd colour we apply the lemma of [E], Section 2, that is called "[OE], Lemma 1" there. Each time we delete at most 2ρN² edges, and each part is ρ-mixing or bipartite. The edges that are not deleted are called *kept*. For every odd colour i take a 2-colouring of every bipartite part, and let V_∗^i be the union of the ρ-mixing parts. So V = V_0^i∪V_1^i∪V_∗^i, and every kept edge of colour i joins V_0^i to V_1^i or lies inside V_∗^i. For a word τ let V_τ be the intersection of the sets V_{τ_i}^i, i = 1, ..., r. Then

(1) a kept edge between V_σ and V_τ with σ∼τ has an even colour, or an odd colour i with σ_i = τ_i = ∗, and then it lies inside V_∗^i.

Indeed, if it has colour i and joins V_0^i to V_1^i, then σ_i, τ_i are 0 and 1 in some order, and σ≁τ.

By [E], Lemma 4(a) and (b), the latter with L = n, from every ρ-mixing part (of any colour) and every bipartite part of an even colour we can remove at most g(N) points such that no path with 2n kept edges (even colours) or 2n+1 kept edges (odd colours) is left in it. Nothing has to be removed if the part has at most 2n points. The conditions of that lemma are 2n ≥ b_ρ+2, g(N) ≤ n, l_i ≤ n and 2l_i ≥ a_ρ, and they hold. In each colour fewer than N/(2n) parts have more than 2n points. So there is a set Ω of at most (r+s)(Φ/2)·g(Φn) ≤ √ζ·N points such that V\Ω contains no path with 2n kept edges of one even colour, and for no odd colour i a path with 2n+1 kept edges of colour i inside V_∗^i.

*Step 2: clusters.* Apply the regularity lemma to the r+s graphs of the kept edges of one colour on V\Ω, and to the classes V_τ\Ω. Let A_1, ..., A_k be the clusters and q their common size, so m ≤ k ≤ K_0 and

(2) (1-2√ζ)N ≤ (1-ζ)(1-√ζ)N ≤ kq ≤ N, and kq ≥ 0.9N.

A pair of different clusters in classes V_σ, V_τ with σ∼τ is *good* if it is ζ-regular in all r+s graphs and at least half of its pairs of points are kept edges. A pair that violates the second condition contains more than q²/2 deleted edges. So there are at most (2.5s+2r)ρN²·2/q² ≤ (5s+4r)ρk²/0.81 ≤ 7(r+s)ρk² ≤ ζk² such pairs. Together with the pairs that are not regular, at most 2ζk² pairs of clusters in classes V_σ, V_τ with σ∼τ are not good.

A good pair has density at least Δ = 1/(2(r+s)) in one of the colours. Give it one such colour. By (1) this is a colour that (S1) allows. Let Γ_γ be the graph of the good pairs with colour γ. Then

(3) every component K of Γ_γ has ν∗(K) ≤ c_0 := (1+κ)n/q.

Indeed, by (Q1) there is a path of kept edges of colour γ in V\Ω with at least 2q·ν∗(K) - 10χkq edges. If γ is an odd colour i, all its edges lie inside V_∗^i by (1). So 2q·ν∗(K) ≤ 2n+10χΦn ≤ (2+κ)n.

*Step 3: a random sample.* Some pairs of clusters are not good and have no colour. We get rid of them by taking a random set P of m clusters, all sets of m clusters with the same probability. Let c_1 = m·c_0/k+λm.

- The probability that a given pair of clusters lies in P is m(m-1)/(k(k-1)) ≤ m²/k². So the expected number of pairs in P that lie in classes V_σ, V_τ with σ∼τ and are not good is at most 2ζm² ≤ 1/10. So with probability at least 9/10 there is no such pair.
- Let γ be a colour. For every component K of Γ_γ take a fractional cover φ_K of K with values in [0,1] and sum ν∗(K) ≤ c_0. Let T_K be the sum of φ_K over the clusters in P∩K. Its expected value is m·ν∗(K)/k ≤ m·c_0/k. Think of φ_K as a function on all k clusters, with the value 0 outside K. The variance of a sum over a random sample without replacement is at most the variance with replacement, which is at most m/k times the sum of the squares φ_K(A)², and so at most m|K|/k. By Chebyshev's inequality T_K > c_1 has a probability of at most |K|/(kλ²m). The sum over all components of Γ_γ is at most 1/(λ²m), and the sum over all colours is at most (r+s)/(λ²m) ≤ 1/10.

So there is a set P of m clusters without uncoloured pairs in classes V_σ, V_τ with σ∼τ and with T_K ≤ c_1 for all colours and all components. Let P_τ be the set of the clusters of P in V_τ, and keep the colours. Then (S1) and (S2) hold. A component of a colour in P lies in one component K of Γ_γ, and φ_K gives a fractional cover of it. So its ν∗ is at most T_K ≤ c_1. So P is an (s,r)-system of capacity c_1. We have c_1 ≥ m·n/(kq) ≥ m/Φ ≥ ν_0. So by the assumption m = |P| ≤ (B+ε/2)c_1.

On the other hand, by (2) and N ≥ (B+3ε/4)n,

c_1/m = (1+κ)n/(kq) + λ ≤ (1+κ)/((1-2√ζ)(B+3ε/4)) + λ ≤ 1/(B+3ε/4) + 3κ + λ,

because √ζ ≤ 1/4 gives 1/(1-2√ζ) ≤ 1+4√ζ ≤ 1+κ, and (1+κ)² ≤ 1+3κ. Here 3κ+λ ≤ ε/(8Φ²)+ε/(16Φ²) < ε/(4Φ²), and

1/(B+ε/2) - 1/(B+3ε/4) = (ε/4)/((B+ε/2)(B+3ε/4)) ≥ ε/(4Φ²).

So c_1/m < 1/(B+ε/2), a contradiction. ∎

So for the upper bounds it is enough to study systems of large capacity. For B we take 2^r(2s-1) in Theorem 2 and 4·2^r in Theorem 1.

## 3. The loss inequality

Let P be an (s,r)-system of capacity ν. Let K be a component of a colour. We choose a fractional cover of K with values in {0, 1/2, 1} as follows. If |K| ≤ 2ν, all values are 1/2. If |K| > 2ν, we take a cover with the least possible sum, which is ν∗(K) ≤ ν. Let H_K, Q_K and I_K be the sets of the points of K with the values 1, 1/2 and 0. A point is a *hub point*, a *half point* or a *zero point* of the colour if it is in H_K, Q_K or I_K for its component K of this colour. Put core(K) = H_K∪Q_K. In both cases

(4) 2|H_K|+|Q_K| ≤ 2ν. So |core(K)| ≤ 2ν-|H_K| and |H_K| ≤ ν.

(5) No edge of K joins two zero points or a zero point to a half point. So all neighbours of a zero point are in H_K. The number of edges of the colour at a zero point is at most ν, and at a half point it is at most |core(K)|-1 ≤ 2ν-1.

(6) |I_K| ≥ |H_K|.

For (6) let |K| > 2ν. The cover with all values 1/2 has the sum (|H_K|+|Q_K|+|I_K|)/2. It is not smaller than |H_K|+|Q_K|/2.

For a point x of K let deg(x) be its number of neighbours in K, and let the *loss* f(x) be ν/2 if x is a hub point, ν-deg(x)/2 if x is a half point, and 0 if x is a zero point. By (5) f ≥ 0.

**Lemma 2.** The number of edges of K is at most Σ_{x∈K} (ν-f(x)).

*Proof.* Put a_1 = |H_K|, a_2 = |Q_K| and a_3 = |I_K|. The number of edges is half of the sum of all degrees. The part of the half points in it, half of the sum of their degrees, is equal to their part of the right side. The degrees of the zero points add up to at most a_1a_3, and those of the hub points to at most a_1(a_1+a_2)+a_1a_3. As a_1+a_2 ≤ 2ν-a_1 by (4), half of the sum of all these degrees is at most a_1(2ν-a_1)/2+a_1a_3. The part of the right side for hub points and zero points is νa_1/2+νa_3. The difference is

νa_1/2+νa_3-νa_1+a_1²/2-a_1a_3 = (ν-a_1)(a_3-a_1/2) ≥ 0 by (4) and (6). ∎

*Remark.* This is a version of a result of Knierim and Su for matchings. Their Lemma 3 says: "For every connected graph G = (V,E) without a matching of size n/2 there is a partition S∪Q∪I of the vertex set such that (1) |Q|+2|S| = min{v(G), n-1}, (2) I is an independent set; additionally, if v(G) ≤ n-1, then I = ∅, (3) every vertex in Q has at most one neighbor in I, (4) every vertex in I has degree less than n/2." With the loss (n-1)/4 on S, (n-1)/2-deg(v)/2 on Q and 0 on I, their Lemma 4 says that in a graph without a connected matching of size n/2 the sum of the losses of the vertices is at most (n-1)v(G)/2-e(G). Their n is our 2ν. We use only Lemma 2 above, which is proved here.

**The balance of a system.** Let D ⊆ {0,1}^r, and suppose that P_τ = ∅ unless Cub(τ) ⊆ D. We say that the word τ is *in* D if Cub(τ) ⊆ D. Put δ = 1/(2ν), and for all words τ in D

w_τ = |P_τ|/(2ν), d_τ = Σ_{σ∼τ} w_σ (σ = τ included), and |w| = Σ_τ w_τ = |P|/(2ν).

The *colours at* a point x ∈ P_τ are the s even colours and the odd colours i with τ_i = ∗. These are s+ω(τ) colours, and all pairs at x have one of them. For such a colour let f_γ(x) be the loss of x in its component of colour γ. The *gain* of x is

gain(x) = s+ω(τ)-d_τ+δ - Σ_γ f_γ(x)/ν (sum over the colours at x).

**Lemma 3.** Σ_{x∈P} gain(x) ≥ 0.

*Proof.* A point x ∈ P_τ lies in exactly 2νd_τ-1 coloured pairs. So the number of coloured pairs is Σ_x (2νd_τ-1)/2 = ν·Σ_x (d_τ-δ). By Lemma 2, used for all components of all colours, it is at most Σ_x Σ_γ (ν-f_γ(x)) = ν·Σ_x (s+ω(τ)-Σ_γ f_γ(x)/ν). ∎

We call a point of P *strong* if it is a hub point in at least one of the colours at it. We call it *small* if it is not strong but a zero point in at least one of the colours at it, and *balanced* if it is a half point in all colours at it.

(7) If x ∈ P_τ is strong, then gain(x) ≤ s+ω(τ)-d_τ+δ-1/2.

(8) If x is balanced, then gain(x) = 0. Indeed, Σ_γ f_γ(x)/ν = s+ω(τ)-(2νd_τ-1)/(2ν) = s+ω(τ)-d_τ+δ.

(9) If x is not strong, then by (5) x is in at most (s+ω(τ))(2ν-1) coloured pairs, so 2νd_τ ≤ (s+ω(τ))(2ν-1)+1, and so d_τ ≤ s+ω(τ).

(10) If x is small and τ is a point of the cube, then 2νd_τ ≤ 1+ν+(s-1)(2ν-1) < (2s-1)ν for s ≥ 3, and ≤ (2s-1)ν for s = 2. So d_τ ≤ s-1/2.

**Removing words.** We use the following process with a number c > 0. Start with D = {0,1}^r. As long as there is a word τ in D with d_τ ≤ 2^{ω(τ)}·c, where the sum in d_τ is over the words σ in D, take such a τ, delete all points in the classes P_σ with σ∼τ, and replace D by D\Cub(τ). A word σ in the old set D is in the new set if and only if Cub(σ)∩Cub(τ) = ∅. So at every time the points that are left are those in the classes of the words in D. In each step we delete at most 2ν·2^{ω(τ)}·c points of P, and D loses 2^{ω(τ)} points. So

(11) at most 2νc·(2^r-|D|) points of P are deleted, where D is the set at the end, and at the end d_τ > 2^{ω(τ)}·c for every word τ in D.

If D ≠ ∅ at the end, then the points that are left are a system of capacity ν. For the classes, covers, losses and gains of this new system we use the same notation.

## 4. Proof of Theorem 2

**Lemma 4.** Let s ≥ 2 and Λ > 0. Let 𝒜 be a finite set with s equivalence relations, such that any two points of 𝒜 are equivalent in at least one of them and every class of each relation has at most Λ points. Then |𝒜| ≤ (s²/(s+1))·Λ.

*Proof.* Let 𝒜 ≠ ∅. Consider all functions ψ ≥ 0 on 𝒜 such that ψ(𝓔) := Σ_{x∈𝓔} ψ(x) ≤ 1 for every class 𝓔 of each of the relations. They form a bounded polytope. The function with the constant value 1/Λ belongs to it. So it is enough to show ψ(𝒜) ≤ s²/(s+1) for a vertex ψ of the polytope at which ψ(𝒜) is largest. Let 𝒜' be the set of the points x with ψ(x) > 0. As ψ is a vertex, there are |𝒜'| classes with ψ(𝓔) = 1. (The conditions that hold with equality determine ψ, and those of the form ψ(x) = 0 belong to points outside 𝒜'.)

Let x ∈ 𝒜', and add up ψ(𝓔) over the s classes 𝓔 that contain x. Every other point is in at least one of these classes, and x is in all of them. So s ≥ ψ(𝒜)+(s-1)ψ(x). In particular ψ(𝒜) < s. The classes with ψ(𝓔) = 1 of one relation are disjoint, so there are at most s-1 of them. So |𝒜'| ≤ s(s-1). The sum of the inequality over all x ∈ 𝒜' is s|𝒜'| ≥ |𝒜'|·ψ(𝒜)+(s-1)ψ(𝒜). So

ψ(𝒜) ≤ s|𝒜'|/(|𝒜'|+s-1) ≤ s·s(s-1)/((s+1)(s-1)) = s²/(s+1). ∎

**Proposition 1.** Let s ≥ 2, r ≥ 0 and 0 < ε' ≤ 1. Every (s,r)-system of capacity ν ≥ 1/ε' has at most 2^r(2s-1+2ε')ν points.

*Proof.* We have δ ≤ ε'/2. Use the process of Section 3 with c = s-1/2+ε'. If D = ∅ at the end, then |P| ≤ 2νc·2^r by (11), as claimed. Suppose D ≠ ∅, and consider the system that is left. We look at the gains.

- *x ∈ P_τ with ω = ω(τ) ≥ 1.* Then d_τ > 2^ω(s-1/2)+2ε'. We have 2^ω(s-1/2) ≥ s+ω: for ω = 1 this is s ≥ 2, and if ω grows by 1, the left side grows by at least 3. The losses are ≥ 0, so gain(x) < -2ε'+δ < 0.
- *x ∈ P_τ with ω(τ) = 0.* Then d_τ > s-1/2+ε', and by (10) x is not small. If x is strong, then gain(x) < -ε'+δ < 0 by (7). If x is balanced, then gain(x) = 0.

By Lemma 3 no gain is negative. So all points that are left are balanced and lie in classes of points of the cube. Take a point τ ∈ D of the cube. Different points of the cube are not ∼, so 0 < d_τ = w_τ, and |P_τ| = 2νw_τ > (2s-1)ν. Any two points of P_τ are joined in one of the s even colours. All points of P_τ are half points of these colours, so by (4) at most 2ν of them lie in one component. By Lemma 4, used for the relations "in the same component of colour γ" and Λ = 2ν, |P_τ| ≤ 2ν·s²/(s+1) = 2ν(s-1+1/(s+1)) < (2s-1)ν. This is a contradiction. ∎

The upper bound of Theorem 2 follows from Proposition 1 and Lemma 1 with B = 2^r(2s-1). (For given ε' in Lemma 1 use Proposition 1 with a number that is smaller by the factor 2^{r+1}.) ∎

## 5. Three colours and one hole

**Theorem H.** Let ν > 0 be real, and let Z be the disjoint union of the finite sets X and Y, |Z| ≥ 2. Let every pair of points of Z that is not inside Y have at least one of three colours; pairs inside Y may have colours or not. Suppose that ν∗(K) ≤ ν for every component K of every colour. Then |X| ≤ 3ν or |Z| ≤ 4ν.

Both numbers are best possible, see Section 8. Steps 1 to 4 are done by hand, Step 5 by computer.

**Step 1: |Z| = 4ν+1.** For X = ∅ there is nothing to prove. Otherwise there is a coloured pair. Replace ν by the largest ν∗(K) of all components. It is not larger than the old ν, so this makes the statement stronger. Now 2ν is an integer and ν ≥ 1. Suppose that |X| > 3ν and |Z| > 4ν. Delete points, first from Y and then, if Y = ∅, from X, until |Z| = 4ν+1. The condition on the components stays true, and |X| > 3ν too: if we have deleted points of X, then X = Z.

**Step 2: one large component for each colour.** Call a component *large* if it has more than 2ν points, that is, at least 2ν+1 points. Two large components of one colour would have 4ν+2 > |Z| points. So each colour i ∈ {1, 2, 3} has at most one large component 𝒞_i. Take a fractional cover of 𝒞_i with values in {0, 1/2, 1} and sum at most ν, and let H_i, Q_i, I_i be the sets of its points with the values 1, 1/2, 0. So |H_i|+|Q_i|/2 ≤ ν, and the values at the ends of an edge of 𝒞_i have a sum ≥ 1. In a component that is not large (a *small component*) all points get the value 1/2. Then the sum is again at most ν, and the values at the ends of an edge have the sum 1. (A point without an edge of a colour is a small component.)

**Step 3: points outside the hubs.** We have |H_1|+|H_2|+|H_3| ≤ 3ν < |X|. So there is a point x_0 ∈ X in none of the sets H_i. Let x be any point of X in none of the H_i. In a colour i with x ∉ I_i, x and its neighbours are at most 2ν points: they lie in a small component or in H_i∪Q_i. In a colour i with x ∈ I_i the neighbours lie in H_i, so there are at most ν of them. If x is in two of the sets I_i, then |Z| ≤ 2ν+ν+ν. If x is in all three, then |Z| ≤ 1+3ν ≤ 4ν. Both contradict |Z| = 4ν+1. So every x ∈ X that is in no H_i is in at most one I_i.

**Step 4: types.** Every z ∈ Z gets a letter for each colour i:

- H, Q or I if z is in H_i, Q_i or I_i;
- B if z is in the small component of x_0 (only if x_0 is in a small component of colour i);
- o if z is in another small component.

The *type* of z is its side (X or Y) together with its three letters. A type is called *present* if there is a point of this type. The point x_0 has only letters Q, I, B, and I at most once by Step 3. The three colours play the same role. So we may assume that the letters of x_0 are one of

QQQ, QQB, QBB, BBB, IQQ, IQB, IBB.

We say that two letters (for the same colour) *meet* if both are in {H, Q, I} and their values have a sum ≥ 1, or both are B, or both are o. If a pair of points has the colour i, then its letters for i meet. So:

- (a) Every z ≠ x_0 has a type which meets the type of x_0 in some colour.
- (b) Let t, t' be types, not both on the side Y, that meet in no colour (*clash*). Then they are not both present. (A type on the side X never clashes with itself, by Step 3.)
- (c) Let t, t' be types, not both on the side Y, that meet in exactly one colour i, and let their letters for i be o (*link of colour i*). Then every pair of a point of type t and a different point of type t' has the colour i.
- (d) Let 𝒯 be a set of present types that is connected by links of colour i, or a single present type with letter o for i. Then all points of all types that have a link of colour i to a type in 𝒯 lie in one small component of colour i. (If t ∈ 𝒯 has a link to t', all points of these two types lie in one component by (c), when t' is present.)
- (e) The sum of the values over the points of 𝒞_i is at most ν, the sum over the small component of x_0 in colour i is at most ν, and so is the sum over each of the components in (d).

A type on the side X without the letter H and with two or three letters I is impossible by Step 3. All types that violate (a) are impossible too, with the exception of the type of x_0 itself, which does not violate it.

**Step 5: the certificate.** For each of the seven possible letters of x_0 the file contains a binary tree. At each inner node a type t is named, and there are two branches: in the first one t is present, and so all types that clash with t are not; in the second one t is not present. So every possible Z belongs to a leaf. At each leaf there are two numbers α, β ≥ 0, not both 0, and for some of the sums S in (e) a number π_S ≥ 0, such that

(12) Σ_S π_S·(value of a point of type t in the sum S) ≥ β + (α if t is on the side X) for every type t that is still possible at this leaf, and

(13) Σ_S π_S ≤ 3α+4β.

The value of t in a sum is 0 if points of type t are not (or not certainly) in the component. The components in (d) are given by a present type with the letter o; the set 𝒯 consists of all types that are known to be present at this leaf and can be reached from it by links. If we add (12) over all points of Z, we get by (e) and (13)

α|X|+β|Z| ≤ (Σ_S π_S)·ν ≤ (3α+4β)ν.

So |X| > 3ν and |Z| > 4ν are not both true. This contradiction proves Theorem H. ∎

**What the checker verifies.** The seven trees have 77, 68, 180, 540, 23, 96 and 92 leaves, in the order of the list in Step 4, together 1076. The program code/cycles_several_even_certificate.py uses only the standard library of Python and exact fractions. It takes from the file only the types at the inner nodes and the numbers α, β, π_S with the names of the sums. It computes itself the list of the possible types, the clashes and links, the types that are possible at each leaf, and the components in (d). It verifies that all seven trees are there, that each named type is possible and not yet known to be present, that no type which is known to be present is excluded on the same branch, that all numbers have the right sign, and (12) and (13) at every leaf. It stops with an error if one of these conditions fails. It runs in less than a second. (With --faults it takes about 20 seconds.) It does not verify Steps 1 to 4, which are the proof above. With --faults it also checks damaged copies of the file, all of which must be rejected: with 2.9 or 2.99 for 3, or 3.9 or 3.99 for 4; with one tree missing; with one number π_S lowered by 1/20; with a branch replaced by the other one; with a tree replaced by one of its leaves. How the certificate was computed plays no role for the proof.

## 6. The gain of one class

In this section s = 3. Let P be a (3,r)-system of capacity ν in which only the classes of words in D are not empty. Let τ ∈ D be a point of the cube. Put X = P_τ, let Z be the union of all P_σ with σ∼τ, and Y = Z\X. So |X| = 2νw_τ and |Z| = 2νd_τ. As τ has no star, all pairs of Z that are not inside Y have one of the three even colours. We use the covers of Section 3 for the components of the even colours in P. By (4) and (5) all bounds for them stay true if we count only points of Z. Let

p = w_τ, d = d_τ, Gain = (1/(2ν))·Σ_{x∈X} gain(x), and Bd(p,d) = 6 - 13d/4 + p/4 + d²/2 - p²/2.

**Lemma 5.** Let d > 2. Then

(i) p ≤ 3/2;

(ii) if d ≤ 5/2, then Gain ≤ Bd(p,d)+δp;

(iii) if 5/2 < d ≤ 3, then Gain ≤ δp; if d > 3, then Gain ≤ (5/2-d+δ)p.

*Proof of (i).* We have |Z| > 4ν. So Theorem H gives |X| ≤ 3ν. ∎

*Proof of (iii).* By (10) no point of X is small. For strong points use (7) with s+ω(τ) = 3, and for balanced points (8). If d > 3, no point of X is balanced, by (9). ∎

**The proof of (ii)** takes the rest of this section. Let 2 < d ≤ 5/2. We measure all sets of points in units of ν: we write ‖A‖ for |A|/ν. Put

ξ = ‖X‖ = 2p, and ‖Z‖ = 2d = 4+η. So 0 < η ≤ 1.

In these units (4) says 2‖H_K‖+‖Q_K‖ ≤ 2, so ‖core(K)‖ ≤ 2-‖H_K‖ and ‖H_K‖ ≤ 1. A calculation gives

(14) 2Bd(p,d) = (1/2-η/2)ξ + G, where G = (3-ξ)(1+ξ/4) + η(ξ/2-5/4) + η²/4.

(Both sides are 3+ξ/4-ξ²/4-5η/4+η²/4.) By (i) ξ ≤ 3. We have

(15) G ≥ (3-ξ)(1+ξ/4) ≥ 0 if ξ ≥ 5/2, and G ≥ 13/16 if ξ ≤ 5/2.

For the second statement, η(ξ/2-5/4) ≥ ξ/2-5/4, so G ≥ 7/4+ξ/4-ξ²/4. This is a concave function of ξ. Its values at 0 and 5/2 are 7/4 and 13/16.

*The gains.* A strong point of X has gain at most 5/2-d+δ = 1/2-η/2+δ. A balanced point has gain 0 ≤ 1/2-η/2. Let x ∈ X be small. If x is a zero point in two of the colours, then by (5) |Z| ≤ 1+ν+ν+(2ν-1) = 4ν, and if it is one in all three colours, then |Z| ≤ 1+3ν ≤ 4ν. So x is a zero point in exactly one colour γ and a half point in the two others. The degrees of x in the three colours add up to |Z|-1. So

(16) gain(x) = 3-d+δ-2+(|Z|-1-deg_γ(x))/(2ν) = 1-deg_γ(x)/(2ν).

If X has no small point, then 2·Gain ≤ (1/2-η/2+δ)ξ, and (ii) follows from (14) and G ≥ 0, as δξ = 2δp. From now on suppose that small points exist. Let γ be one of the three colours and let v ∈ X be a small point that is a zero point of colour γ. We call γ the first colour, and the two others the second and the third colour. The second and the third colour play the same role.

### 6.1 The structure around a small point

Let K, L, M be the components of v in the first, second and third colour. So v ∈ I_K∩Q_L∩Q_M. All neighbours of v in the first colour are in H_K, in the second colour in core(L) and in the third colour in core(M). So Z ⊆ H_K∪core(L)∪core(M). (Here and below we take only the points in Z of all these sets.) Put

- J = H_K \ (core(L)∪core(M)) and j = ‖J‖, so j ≤ ‖H_K‖ ≤ 1;
- L' = core(L) \ (core(M)∪H_L) and M' = core(M) \ (core(L)∪H_M);
- W = core(L)∩core(M), and F = H_M \ core(L);
- h_K = ‖H_K‖, h_L = ‖H_L‖, h_M = ‖H_M‖.

So Z is the disjoint union of J, W, core(L)\core(M) and core(M)\core(L). We have core(M)\core(L) = M'∪F (disjoint). From ‖core(L)‖ ≤ 2-h_L, ‖core(M)‖ ≤ 2-h_M and ‖Z‖ = 4+η we get

(17) ‖W‖ = j+‖core(L)‖+‖core(M)‖-‖Z‖ ≤ j-η-h_L-h_M;

(18) ‖M'‖+‖F‖ = ‖Z‖-j-‖core(L)‖ ≥ 2+η-j+h_L, and as ‖F‖ ≤ h_M, ‖M'‖ ≥ 2+η-j+h_L-h_M;

(19) in the same way ‖L'‖ ≥ 2+η-j+h_M-h_L.

As v ∈ W, (17) gives j > η+h_L+h_M. So J ≠ ∅, h_L < 1 and h_M < 1, and so L' and M' are not empty.

**The same K, L, M for all small points.** Let v' ∈ X be another small point that is a zero point of the first colour, and let K_1, L_1, M_1 be its components. Then K_1 = K, L_1 = L and M_1 = M.

*Proof.* The pair vv' does not have the first colour, since no two zero points are joined. By symmetry let it have the second colour. Then L_1 = L.

*Suppose M_1 ≠ M.* Then core(M_1) and core(M) are disjoint. As Z ⊆ H_{K_1}∪core(L)∪core(M_1), the set core(M)\core(L) lies in H_{K_1}. So ‖Z‖ ≤ ‖H_K‖+‖core(L)‖+‖core(M)\core(L)‖ ≤ 1+2+1 = 4, a contradiction. So M_1 = M.

*Suppose K_1 ≠ K.* Then H_{K_1} and H_K are disjoint. The set J is disjoint from core(L)∪core(M), and Z ⊆ H_{K_1}∪core(L)∪core(M). So J ⊆ H_{K_1}∩H_K = ∅. But J ≠ ∅. So K_1 = K. ∎

Let S_γ be the set of all small points in X that are zero points of colour γ. So S_γ ⊆ W, and J and j are the same for all points of S_γ. By (17)

(20) ‖S_γ‖ ≤ j-η.

Let v' ∈ S_γ and z ∈ J. The pair v'z does not have the second colour, because v' is a half point of L and all its neighbours in this colour are in core(L). In the same way it does not have the third colour. So it has the first colour. So deg_γ(v') ≥ jν, and by (16)

(21) gain(v') ≤ 1-j/2.

### 6.2 A bound for X

**Claim.** ξ ≤ 1+2j-η.

*Colours of some pairs.* By (5) the neighbours of a half point in a colour lie in the core of its component. The points of L' are half points of L and not in core(M). The points of M' are half points of M and not in core(L). The points of J are in neither core.

- (P1) A pair of a point x ∈ L' and a point y ∈ M', not both in Y, has the first colour. It does not have the second colour, as y ∉ core(L), and not the third, as x ∉ core(M).
- (P2) A pair of a point x ∈ X∩L' and a point z ∈ J∪F does not have the second colour, as z ∉ core(L).

**No point of X∩L' or of X∩M' is a zero point of the first colour.** By symmetry it is enough to treat x ∈ X∩L'. Suppose x ∈ I_U for a component U of the first colour. As x ∉ W, x is not small. So x is strong. It is not a hub point of the first or second colour, so it is a hub point of the third colour. Let U' be its component in the third colour. As x ∉ core(M), U' ≠ M. By (P1) all pairs between x and M' have the first colour, so M' ⊆ H_U.

*If U = K:* M' and J are disjoint subsets of H_K. So ‖M'‖+j ≤ 1, and by (18) 2+η+h_L-h_M ≤ 1. So h_M ≥ 1+η, a contradiction to (4).

*If U ≠ K:* Let z ∈ F. The pair xz does not have the second colour by (P2), and not the third one, as z ∈ M and x ∈ U' ≠ M. So it has the first colour, and z ∈ H_U. So M'∪F ⊆ H_U, and by (18) 1 ≥ ‖M'‖+‖F‖ ≥ 2+η-j+h_L. So j ≥ 1+η, a contradiction to j ≤ 1.

So every point of X∩(L'∪M') is a hub point or a half point of the first colour.

**First case: all points of X∩(L'∪M') are hub points of the first colour.** They lie in one component U: by (P1) each point of X∩L' is joined to all of M' in the first colour, and each point of X∩M' to all of L', and L' and M' are not empty. (If X∩L' and X∩M' are both not empty, the two components are the same, since a point of X∩L' is joined to a point of X∩M'.) So ‖X∩(L'∪M')‖ ≤ ‖H_U‖ ≤ 1. As X ⊆ W∪H_L∪H_M∪(X∩(L'∪M'))∪J, (17) gives

ξ ≤ (j-η-h_L-h_M)+h_L+h_M+1+j = 1+2j-η.

**Second case: some point of X∩(L'∪M') is a half point of the first colour.** Suppose first that there are such points x ∈ X∩L' and y ∈ X∩M'. By (P1) xy has the first colour. So both are in Q_U for the same component U. Again by (P1), and as they are half points, M' ⊆ core(U) and L' ⊆ core(U). So by (18) and (19) 2 ≥ ‖L'‖+‖M'‖ ≥ 4+2η-2j ≥ 2+2η, a contradiction.

So by symmetry we may assume that there is a point x ∈ X∩L'∩Q_U, for a component U of the first colour, and that all points of X∩M' are hub points of the first colour. By (P1) M' ⊆ core(U). So X∩M' ⊆ H_U.

*If U = K:* H_K contains J, which is disjoint from M'. So ‖M'∩H_K‖ ≤ h_K-j, and by (18) the part of M' in Q_K has ‖M'\H_K‖ ≥ 2+η+h_L-h_M-h_K. By (4) this is at most 2-2h_K. So h_K ≤ h_M-h_L-η ≤ h_M. But by (17) and ‖W‖ ≥ 0 we have h_M ≤ j-η-h_L < j ≤ h_K. This is a contradiction.

*If U ≠ K:* Let z ∈ J, which is a point of K. The pair xz does not have the first colour, as U ≠ K, and not the second one by (P2). So it has the third colour. Let U' be the component of x in the third colour. *Then U' ≠ M.* Indeed, x ∉ core(M). If x were in I_M, all its neighbours in the third colour would be in H_M, but z is one and is not in core(M). So for z' ∈ F ⊆ M the pair xz' does not have the third colour, and by (P2) not the second one. So it has the first colour, and as x ∈ Q_U, F ⊆ core(U).

All points of X∩L' lie in U, since by (P1) they are joined to M' ⊆ U in the first colour. As they are not zero points of the first colour, X∩L' ⊆ core(U). So core(U) contains the disjoint sets X∩L', M' and F. As X∩M' ⊆ H_U, (4) gives

‖X∩L'‖+‖M'‖+‖F‖+‖X∩M'‖ ≤ ‖core(U)‖+‖H_U‖ ≤ 2. So by (18) ‖X∩L'‖+‖X∩M'‖ ≤ j-η-h_L.

The set Q_M contains the disjoint sets W\H_M and M'. So ‖W\H_M‖+‖M'‖+2h_M ≤ 2, and by (18) ‖W\H_M‖ ≤ 2-2h_M-(2+η-j+h_L-‖F‖) = j-η-h_L+‖F‖-2h_M.

Now X ⊆ (W\H_M)∪H_M∪H_L∪(X∩L')∪(X∩M')∪J. So

ξ ≤ (j-η-h_L+‖F‖-2h_M)+h_M+h_L+(j-η-h_L)+j = 3j-2η-h_L+(‖F‖-h_M) ≤ 3j-2η.

As j ≤ 1, this is at most 1+2j-η. So the Claim is proved. ∎

### 6.3 End of the proof of (ii)

For every colour γ with S_γ ≠ ∅ let j_γ be its number j. The sets S_γ are disjoint, because a small point of X is a zero point in only one colour. The points of X that are not small have gain at most 1/2-η/2+δ. So by (21)

2·Gain - (1/2-η/2)ξ ≤ δξ + Σ_γ ‖S_γ‖·(1-j_γ/2-1/2+η/2) = δξ + Ξ, where Ξ = Σ_γ ‖S_γ‖·(1-j_γ+η)/2.

We show Ξ ≤ G. Then (14) gives 2·Gain ≤ 2Bd(p,d)+2δp, which is (ii). We have two bounds for Ξ.

- By (20) Ξ ≤ Σ_γ (j_γ-η)(1-(j_γ-η))/2 ≤ 3·(1/8) = 3/8. (The factor 1-j_γ+η is positive.)
- By the Claim 2(1-j_γ) ≤ 3-ξ-η, so (1-j_γ+η)/2 ≤ (3-ξ+η)/4. As the S_γ are disjoint subsets of X, Ξ ≤ ξ(3-ξ+η)/4.

If ξ ≤ 5/2, then Ξ ≤ 3/8 < 13/16 ≤ G by (15). If ξ ≥ 5/2, we use the second bound. By the Claim and j ≤ 1 we have ξ ≤ 3-η, so η ≤ 3-ξ. So Ξ ≤ ξ(3-ξ)/2 ≤ (3-ξ)(1+ξ/4) ≤ G by (15), where the second inequality is ξ ≤ 4. This proves (ii) and Lemma 5. ∎

## 7. Proof of Theorem 1

**Proposition 2.** Let r ≥ 0 and 0 < ε' ≤ 1. Every (3,r)-system of capacity ν ≥ 1/ε' has at most 2^r(4+2ε')ν points.

*Proof.* Now δ ≤ ε'/2 ≤ 1/2. Use the process of Section 3 with c = 2+ε'. At most 2ν(2+ε')(2^r-|D|) points are deleted. If D = ∅, we are done. Otherwise consider the system that is left. For all words τ in D

(22) d_τ > 2^{ω(τ)}(2+ε').

It is enough to show

(23) |w| ≤ (2+ε')|D|, where |w| belongs to the system that is left.

*Points in classes of words with stars.* Let ω(τ) ≥ 1 and x ∈ P_τ. As 2^{ω+1} ≥ 3+ω, (22) gives d_τ > 3+ω(τ). So x is strong by (9), and by (7) gain(x) ≤ 5/2+ω(τ)-d_τ+δ. For a point u ∈ D of the cube let Gain_u be the number Gain of Section 6 for the word u. By Lemma 3

0 ≤ Σ_{u∈D} Gain_u + Σ_{ω(τ)≥1} w_τ(5/2+ω(τ)-d_τ+δ).

Add 3|w| = Σ_u 3w_u+Σ_{ω(τ)≥1} 3w_τ. This gives

(24) 3|w| ≤ Σ_{u∈D} (3w_u+Gain_u) + Σ_{ω(τ)≥1} w_τ(11/2+ω(τ)-d_τ+δ).

*Big words.* For ω ≥ 2 we have 11/2+ω-2^{ω+1} ≤ -1/2. By (22) d_τ > 2^{ω+1}+4ε', so the bracket in (24) is negative. We drop the terms of the big words.

*Edges of the cube.* For u ∈ D let p = w_u, let μ = μ_u be the sum of w_e over the edges e of the cube with u ∈ Cub(e), and let θ = θ_u be the sum of w_σ over the big words σ with u ∈ Cub(σ). So d_u = p+μ+θ. Let e be an edge of the cube in D. For each word σ∼e we look at its share in Σ_{u∈Cub(e)} (w_u+μ_u+θ_u/2). For a point of the cube the share is w_σ. For an edge σ ≠ e it is w_σ too, since Cub(σ) and Cub(e) have only one common point. For σ = e it is 2w_e. For a big word it is w_σ or w_σ/2. So

d_e ≥ Σ_{u∈Cub(e)} (w_u+μ_u+θ_u/2) - w_e.

Multiply 13/2-d_e by w_e and add over all e. We use Σ_e w_e = ½Σ_u μ_u and Σ_e w_e² = ½·Σ_u Σ_{e∋u} w_e² ≤ ½·Σ_u μ_u². So

Σ_e w_e(13/2-d_e) ≤ Σ_{u∈D} μ_u(13/4-w_u-μ_u/2-θ_u/2).

As μ+θ = d-p, the bracket is 13/4-p/2-d/2. By Lemma 5 Gain_u is at most a main term Gain°, which is Bd(p,d) or 0 or (5/2-d)p, plus δw_u. The terms with δ add up to at most δ|w|. So

(25) (3-δ)|w| ≤ Σ_{u∈D} f_u, where f_u = 3p + Gain° + μ(13/4-p/2-d/2).

**f_u ≤ 6 for every u ∈ D.** We have d > 2, 0 ≤ p ≤ 3/2 by Lemma 5(i), p ≤ d and 0 ≤ μ ≤ d-p.

- *2 < d ≤ 5/2.* The coefficient of μ is at least 13/4-3/4-5/4 > 0. So f_u is at most its value for μ = d-p, which is 3p+Bd(p,d)+(d-p)(13/4-p/2-d/2). The last product is 13d/4-13p/4-d²/2+p²/2. So the value is exactly 6.
- *5/2 < d ≤ 3.* Here Gain° = 0. The coefficient of μ is at least 13/4-3/4-3/2 > 0. So f_u ≤ 3p+(d-p)(13/4-p/2-d/2). The derivative of this with respect to d is 13/4-d > 0. So f_u is at most the value for d = 3, which is 21/4-p/4+p²/2. This is a convex function of p with the values 21/4 at p = 0 and 6 at p = 3/2. So f_u ≤ 6.
- *d > 3 and p+d ≥ 13/2.* Then the coefficient of μ is ≤ 0, and f_u ≤ 3p+(5/2-d)p ≤ 5p/2 < 6.
- *d > 3 and p+d < 13/2.* Then f_u is at most its value for μ = d-p. If we put d = p+μ, this is val(μ) = 11p/2-p²-2pμ+13μ/4-μ²/2. This function has its maximum at μ = 13/4-2p, and it decreases for larger μ. As d > 3, μ > 3-p. If p ≥ 1/4, then 13/4-2p ≤ 3-p, so val(μ) ≤ val(3-p) = 21/4-3p/4+p²/2 ≤ 21/4-p/4+p²/2 ≤ 6. If p < 1/4, then val(μ) ≤ val(13/4-2p) = p²-p+169/32 ≤ 169/32 < 6.

So by (25) |w| ≤ 6|D|/(3-δ) = 2|D|/(1-δ/3). As δ ≤ ε'/2 ≤ 1/2, 1/(1-δ/3) ≤ 1+δ/2 ≤ 1+ε'/4. So |w| ≤ (2+ε'/2)|D|, and (23) is proved. Together |P| ≤ 2ν(2+ε')·2^r. ∎

*Proof of Theorem 1.* The lower bound was proved in Section 1: R_3(n) ≥ 4(n-1)+1, and doubling gives the factor 2^r. The upper bound follows from Proposition 2 and Lemma 1 with s = 3 and B = 4·2^r, in the same way as for Theorem 2. ∎

## 8. Remarks and status

*Theorem H is best possible.* Let Z = X consist of four sets of ν points each, for an integer ν. The six pairs of sets split into three pairs of disjoint pairs; give each colour to one of these three. All pairs inside the sets get colour 1. All components have 2ν points, so ν∗ ≤ ν. Here |X| = |Z| = 4ν. For the other number let X consist of three disjoint sets H_1, H_2, H_3 of ν points each, and let Y be as large as we like. A pair that is not inside Y gets the least colour i such that H_i contains one of its points. The set H_i meets all edges of colour i, so ν∗ ≤ ν. Here |X| = 3ν.

*Where the proof of Theorem 1 is tight.* In the notation of Section 7 the bound for f_u is equal to 6 whenever 2 < d ≤ 5/2 and μ_u = d-p, and also for p = μ_u = 3/2 and d = 3. We do not know whether there are colourings near all these vectors. An exact result would need a study of them.

- **The method.** The description of a colouring by subcubes of {0,1}^r with sizes as weights is due to M. Jenssen and J. Skokan (Exact Ramsey numbers of odd cycles via nonlinear optimisation, arXiv 1608.05705). Connected matchings in the reduced graph are due to T. Łuczak. The loss of a vertex is due to Knierim and Su, see Section 3. Lemma 4 is a weak form of a consequence of a theorem of Z. Füredi (Maximum degree and fractional matchings in uniform hypergraphs, Combinatorica 1, 1981, 155-162): an intersecting s-uniform hypergraph that is not a projective plane of order s-1 has a point that lies in at least a 1/(s-1) part of the edges. We prove the weaker bound because it is enough here and the proof is short.
- **Used without proof here:** the regularity lemma as quoted in [L], Section 3.1; the statements (Q1) and (Q2), which are proved in [L], Section 3.1; and from [E], Section 2, Lemmas 1 and 4 and the lemma called "[OE], Lemma 1". [E] uses the theorem of Erdős–Gallai and two lemmas of the page proof-cycles-odd-exact.md. If one of these pages has an error in the parts used, then this page has it too. The theorems named under "What was known" are not used in the proofs.
- **Computer part.** Theorem 1 uses Theorem H, and so the certificate and its checker (Section 5). Theorem 2 does not.

**What was checked.** The certificate is described in Section 5. The second program, code/cycles_several_even.py, is not part of the proof. It checks in exact arithmetic: Lemma 2 and the statements (4), (5), (6) on random small graphs; Lemma 4 on all families of relations on few points and on affine planes; the facts on words, and the numbers in the process of Section 3; the bound for d_e and the sum over the edges of the cube in Section 7 on random vectors; f_u ≤ 6 on a grid and on random values, with the algebraic identities; (14), (15) and the end of Section 6; the Claim of Section 6.2 on random systems of cells with |Z| > 4ν; the inequalities between the constants in Lemma 1; and the constructions of Section 1 for small cases. It also searches for weighted systems that violate Theorem 1, Theorem 2 or Theorem H, for s ≤ 3 and r ≤ 1, and found none; the largest value found is equality. It does not test the regularity lemma, (Q1), or the lemmas of [E]. These tests are small. For r = 0 the results agree with the known ones named in Section 1. For r ≥ 1 and s ≥ 3 we know of no independent result to compare with.

Both programs run with Python 3 and need no other packages. With --faults they plant errors on purpose and report whether each one is found.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.

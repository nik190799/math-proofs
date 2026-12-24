# One long even cycle and several long odd cycles: odd cycles of any length

## 1. Results

Graphs are finite and simple. C_q is the cycle with q edges. R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) is the least N such that every colouring of the edges of the complete graph K_N with the colours 0, 1, ..., r contains a C_{2n} with all edges of colour 0, or for some i ≥ 1 a C_{2l_i+1} with all edges of colour i. Colour 0 is called **blue**; the colours 1, ..., r are the *odd colours*. Always l = max l_i.

This page continues the page [proof-cycles-one-even.md](proof-cycles-one-even.md), called [E] here. There the exact value is proved, with explicit constants, for odd cycles that are at most a little longer than the even one (l ≤ (1+1/20)n, and without explicit constants l ≤ (1+1/12)n). Here the odd cycles may be longer.

**Theorem 1 (asymptotic value).** For all r ≥ 1, Θ ≥ 1 and ε > 0 there are C and n0 such that for all n ≥ n0 and all integers l_1, ..., l_r with C ≤ l_i ≤ Θn

2^{r-1}·max(4n-2, 2l+n-1) + 1 ≤ R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) ≤ 2^{r-1}·max(4n, 2l+n) + εn.

**Theorem 2 (exact value).** For all r ≥ 1 and δ > 0 there are C and n0 such that for all n ≥ n0 and all integers l_1, ..., l_r with C ≤ l_i ≤ (3/2-δ)n

R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) = 2^r·(2n-1) + 1.

This formula is false whenever 2l ≥ 3n (and n ≥ 2). So the number 3/2 cannot be replaced by a larger one.

**The constants** C and n0 are not explicit. The proofs use the regularity lemma, and the proof of Theorem 2 also uses a compactness argument. C depends on r, Θ, ε in Theorem 1 and on r, δ in Theorem 2, but not on n. So the odd cycles may be much shorter than the even one.

**The lower bounds.** Let n ≥ 2 and l_i ≥ 1. *First construction.* Take K_{2n-1} with all edges blue. *Second construction.* Let l = l_1, say. Take a set of 2l points with all edges inside it of colour 1, and n-1 further points; all edges that meet one of the further points are blue. Colour 1 has only 2l non-isolated points, so it has no C_{2l+1}. The n-1 further points meet all blue edges, but a set of points that meets all edges of a C_{2n} has at least n points. So there is no blue C_{2n}.

*Doubling.* Take two disjoint copies of a coloured complete graph and give all edges between them an odd colour i that was not used before. Then colour i is bipartite, and the connected components of the other colours do not grow. So no forbidden cycle appears. Double the first construction with the colours 1, ..., r and the second one with the colours 2, ..., r. This gives colourings on 2^r·(2n-1) = 2^{r-1}·(4n-2) points and on 2^{r-1}·(2l+n-1) points. This is the lower bound in Theorem 1, and the one in Theorem 2. If 2l ≥ 3n, then 2l+n-1 > 4n-2, and so the formula of Theorem 2 is false.

**What was known.**

- *r = 1.* The Ramsey numbers of all pairs of cycles are classical (R. J. Faudree and R. H. Schelp, 1974; V. Rosta, 1973). Here R(C_{2n}, C_{2l+1}) = max(4n-1, 2l+n), up to small exceptions. This is the lower bound of Theorem 1.
- *r = 2.* A. Figaj and T. Łuczak (The Ramsey number for a triple of large cycles, arXiv 0709.0048, Theorem 1(iii)) found the asymptotic value for lengths proportional to n. For an even cycle of length k_1 and odd cycles of lengths k_2 and k_3 it is max{4k_1, k_1+2k_2, k_1+2k_3}+o(n). This is Theorem 1 for r = 2 and lengths proportional to n. D. G. Ferguson (The Ramsey number of mixed-parity cycles III, arXiv 1508.07176, Theorem C) found the exact value for large n: max{4k_1-3, k_1+2k_2-3, k_1+2k_3-3}. With k_1 = 2n and max{k_2,k_3} = 2l+1 this is again the lower bound of Theorem 1.
- *Any r, fixed odd lengths.* P. Allen, G. Brightwell and J. Skokan (Ramsey-goodness—and otherwise, Combinatorica 33, 2013, arXiv 1010.5079, Corollary 26) proved the formula of Theorem 2 for odd lengths 2l_i+1 > 2^i that are fixed, and all n that are sufficiently large depending on them. Here the l_i may grow with n.
- *r ≥ 3, odd lengths growing with n.* We have found neither the statements of this page nor a conjecture of them. Our search was short. The section on cycles in more than three colours in S. Radziszowski's survey *Small Ramsey Numbers* (2026) lists only the result just named. We have not consulted Ferguson's thesis. So we cannot exclude that the results are known. The idea of the doubling construction for mixed parities is in print: Ferguson describes it in the final discussion of the paper just named, for four colours, and says that there are too many cases to give conjectures.

More is said in Section 8. The case l ≥ 3n/2 is settled here only asymptotically. For r ≥ 3 we do not know whether the lower bound in Theorem 1 is then the exact value.

**Plan.** As in [E], every colouring gives a vector of class sizes, indexed by the subcubes of {0,1}^r. Section 2 states what we take from [E]. Section 3 proves four inequalities for this vector. Three of them are new compared with [E], and they come from connected matchings in a reduced graph. Section 4 bounds a quadratic form on vectors without large entries of weight 0 and 1. Section 5 removes the large entries one by one and proves Theorem 1. Sections 6 and 7 prove Theorem 2.

## 2. What is used from [E]

**Words.** For τ ∈ {0,1,∗}^r let ω(τ) be the number of stars of τ, its *weight*, and let Q(τ) be the subcube of all points of {0,1}^r that agree with τ in all places without a star. It has 2^{ω(τ)} points. We write σ∼τ if Q(σ)∩Q(τ) ≠ ∅; so σ∼σ. We have σ≁τ if and only if σ_i, τ_i are 0 and 1, in some order, for some place i. Words of weight 0 are called *points of the cube*, words of weight 1 are called *edges of the cube*, and words of weight at least 2 are called *big*. For a real vector x ≥ 0 indexed by the words let

|x| = Σ_τ x_τ, B(x) = Σ_{σ∼τ} x_σx_τ (ordered pairs, σ = τ included), and x[τ] = Σ_{σ∼τ} x_σ (σ = τ included).

**The parameters.** Let 0 < ρ ≤ 1/250. The numbers s and p of [E], Section 2, depend only on ρ, and the function g(·) of [E], Section 2, depends only on ρ, does not decrease, and grows like a logarithm.

**The setting.** Let the edges of K_N, with set of points V, be coloured with the colours 0, ..., r, without a blue C_{2n} and without a C_{2l_i+1} of colour i for i = 1, ..., r. Let L be an integer with L ≥ max(n, l), and assume

(1) 2n ≥ p+2, g(N) ≤ n, and 2l_i ≥ s for i = 1, ..., r.

Then [E], Sections 2 and 3, gives the following.

- **(U1)** One can delete at most (2r+2.5)ρN² edges such that the edges that are left, the *kept* edges, have this structure. For every odd colour i there is a partition V = V_0^i ∪ V_1^i ∪ V_∗^i, and every kept edge of colour i joins V_0^i to V_1^i or lies inside V_∗^i. ([E], Section 3. V_∗^i is the union of the "mixing parts" of colour i.)
- **(U2)** There is a set Ω of at most (r+1)·(N/(2n))·g(N) points such that V\Ω contains no path with 2n kept blue edges, and for no i a path with 2L+1 kept edges of colour i inside V_∗^i. ([E], Lemma 4(a) and (b). Every such path lies in one part of its colour, and this part has more than 2n points. There are fewer than N/(2n) such parts in each colour. For each of them Lemma 4 removes at most g(N) points. Lemma 4(b) allows every L ≥ l_i with L ≥ g(N), so we may use the same L for all odd colours.)
- **(U3)** Every set X of points spans at most (n+g(N))·|X| kept blue edges and at most (L+g(N))·|X∩V_∗^i| kept edges of colour i inside V_∗^i. ([E], Lemma 4(c).)

For a word τ let V_τ be the intersection of the sets V_{τ_i}^i, i = 1, ..., r. The *profile* of the colouring is the vector v with

v_τ = |V_τ|/(2n). So |v| = N/(2n).

(In [E] the sizes are divided by 2(n+g(N)). The difference does not matter here.) From (U1) we get:

(2) A kept edge between V_σ and V_τ with σ∼τ (σ = τ is allowed) is blue, or it has an odd colour i with σ_i = τ_i = ∗, and then it lies inside V_∗^i.

Indeed, if it has colour i and joins V_0^i to V_1^i, then σ_i, τ_i are 0 and 1 in some order, and σ≁τ.

## 3. Four inequalities for the profile

Put θ = L/n. So θ ≥ 1. We say that a vector v ≥ 0 satisfies the four *conditions for θ with error η* (η ≥ 0) if the following holds.

- **(F)** For every set 𝒲 of words, Σ v_σv_τ ≤ Σ_{τ∈𝒲} (1+θω(τ))v_τ + η, where the first sum is over the ordered pairs σ∼τ with σ, τ ∈ 𝒲.
- **(A0)** If τ is a point of the cube and v_τ > 1/2+η, then v[τ] ≤ 1+η.
- **(A1)** If τ is an edge of the cube and v_τ > (1+θ)/2+η, then v[τ] ≤ θ+1/2+η.
- **(A2)** If τ is an edge of the cube and v_τ > 1/2+η, then Σ v_σ ≤ 1/2+η, where the sum is over all points and edges σ of the cube with σ∼τ and σ ≠ τ.

**Lemma 1.** Let r ≥ 1, Θ ≥ 2 and 0 < η ≤ 1, and put Φ = 2^r(Θ+2). There is a ρ_0 > 0, which depends only on r, Θ, η, such that for every ρ with 0 < ρ ≤ ρ_0 there is an n_1 such that in the setting of Section 2 with this ρ, with n ≥ n_1, n ≤ N ≤ Φn, L ≤ Θn and 2l_i ≥ s for all i, the profile satisfies the four conditions for θ = L/n with error η.

### 3.1 The tools

**Coloured regularity lemma (quoted).** Let 𝒢 be a graph and A, A' disjoint sets of points of 𝒢. The density d(A,A') is the number of edges of 𝒢 between A and A', divided by |A||A'|. The pair (A,A') is ζ-regular in 𝒢 if |d(E,E')-d(A,A')| ≤ ζ for all E ⊆ A, E' ⊆ A' with |E| ≥ ζ|A| and |E'| ≥ ζ|A'|. *For all ζ > 0 and all integers k_0, b_1, b_2 ≥ 1 there are integers K_0 and N_0 with the following property. Let 𝒢_1, ..., 𝒢_{b_1} be graphs on the same set of at least N_0 points, and let this set be divided into b_2 classes. Then one can divide the set into an exceptional set of at most ζ times the number of all points and K clusters A_1, ..., A_K of the same size, k_0 ≤ K ≤ K_0, such that every cluster lies in one class, and all but at most ζK² of the pairs of clusters are ζ-regular in each of the graphs 𝒢_1, ..., 𝒢_{b_1}.* (Szemerédi 1978. For several graphs and a given first partition see J. Komlós and M. Simonovits, Szemerédi's regularity lemma and its applications in graph theory, 1996.)

**Fractional matchings (Q2).** Let Γ be a finite graph. A *fractional matching* gives every edge e a number f(e) ≥ 0 such that the sum over the edges at each point is at most 1. A *fractional cover* gives every point A a number f∗(A) ≥ 0 such that f∗(A)+f∗(A') ≥ 1 for every edge AA'. *There are a fractional matching f and a fractional cover f∗, both with values in {0, 1/2, 1} only, such that Σ_e f(e) = Σ_A f∗(A). So this number is the largest value of Σ_e f(e) over all fractional matchings.*

*Proof.* Replace every point A by two points A^+, A^-, and every edge AA' by the two edges A^+A'^- and A'^+A^-. This graph is bipartite. By König's theorem it has a matching and a set of points meeting all edges with the same number of elements. Let f(AA') be half the number of those of the two edges that are in the matching, and let f∗(A) be half the number of those of A^+, A^- that are in the covering set. These have the required properties, and both sums are half of the common number. The last statement holds because Σ_e f(e) ≤ Σ_{AA'} f(AA')(f∗(A)+f∗(A')) ≤ Σ_A f∗(A) for every fractional matching f and every fractional cover f∗. ∎

**From matchings to paths (Q1).** This is a well-known step of T. Łuczak's method. We give a version with a proof. *Let 0 < Δ ≤ 1, 0 < ζ ≤ Δ/2 and χ = 2ζ/(Δ-ζ) ≤ 1/20. Let A_1, ..., A_K be disjoint sets of M points each in a graph 𝒢, and let Γ be a graph with the points A_1, ..., A_K such that every edge AA' of Γ is a pair that is ζ-regular in 𝒢 with density at least Δ. Let f be a fractional matching of one connected component of Γ with values in {0, 1/2, 1}, and let M ≥ 2/ζ and M ≥ (K²+10)/χ. Then 𝒢 contains a path with at least 2M·Σ_e f(e) - 10χKM edges. All its points lie in clusters of this component, and all its edges run between clusters that are joined in Γ.*

*Proof. The step.* Let E_1, E_2, ..., E_b be a sequence of subsets of clusters such that the clusters of E_j and E_{j+1} are always joined in Γ. We look for different points u_j ∈ E_j such that u_1u_2...u_b is a path. Suppose that for each j at least χM+1 points of E_j are not among u_1, ..., u_{j-1}. Call this set of points E'\_j. We choose the points one after the other, so that u_j has at least (Δ-ζ)|E'\_{j+1}| neighbours in E'\_{j+1} for j < b. This is possible: u_j has to be chosen from E'\_j, for j > 1 among the at least (Δ-ζ)χM = 2ζM neighbours of u_{j-1}. As the clusters of E_j and E_{j+1} are different, E'\_{j+1} does not depend on the choice of u_j. Fewer than ζM points of the cluster of E_j have fewer than (Δ-ζ)|E'\_{j+1}| neighbours in E'\_{j+1}, since these points and E'\_{j+1} would have a density below Δ-ζ, and |E'\_{j+1}| ≥ χM ≥ ζM. As 2ζM > ζM and |E'\_1| > χM ≥ 2ζM, there is a choice.

*The sequence.* Reserve in each cluster a set of ⌈3χM⌉ points. Let e_1, ..., e_k be the edges with f(e) > 0. As f(e) ≥ 1/2 for these, k ≤ K. For each e = e_j choose in the two clusters of e two sets of the same size, at least f(e)(M-3χM-1)-1, disjoint from the reserved sets and from the sets for other edges. This is possible since the sum of f at each cluster is at most 1. Now let the sequence alternate between the two sets for e_1 as long as at least χM+1 points of the next set are unused. Then let it go along a path of Γ, through the reserved sets, to a cluster of e_2, alternate between the two sets for e_2, and so on. The connecting pieces use at most K² reserved points in total, so more than 3χM-K² ≥ χM+1 points in each reserved set always stay unused. For e the sequence has at least 2(f(e)(M-3χM-1)-1-χM-2) ≥ 2f(e)M-8χM-8 points. So the path has at least 2M·Σf(e) - 8χKM - 8K - 1 ≥ 2M·Σf(e) - 10χKM edges, as 2χM ≥ 20. ∎

### 3.2 The constants and the reduced graph

*Order of the constants.* Let r, Θ, η be given. We choose one after the other:

- Δ = 1/(2r+2), and ζ > 0 with ζ ≤ 1/(400(r+1)²) and κ := 4Φ√ζ ≤ η/8;
- ρ_0 = min{1/250, ζ/(8r+10), η/((3r+4)Φ²)}, and any ρ with 0 < ρ ≤ ρ_0. This fixes s, p and the function g;
- k_0 = ⌈1/√ζ⌉, and K_0, N_0 from the regularity lemma for ζ, k_0, b_1 = r+1 graphs and b_2 = 3^r classes;
- n_1 so large that for all n ≥ n_1: 2n ≥ p+2, g(Φn) ≤ n, 0.96n ≥ N_0, (r+1)(Φ/2)·g(Φn) ≤ √ζ·Φn, (r+1)(Φ/2)·g(Φn)/n + Φ/(4n) ≤ η/2, and every integer M ≥ 0.96n/K_0 satisfies M ≥ 2/ζ and M ≥ (K_0²+10)/χ, where χ = 2ζ/(Δ-ζ).

This is possible because g(Φn)/n → 0. The condition (1) holds. We have χ ≤ 4ζ/Δ = 8(r+1)ζ ≤ 1/50. As κ ≤ 1/8, |Ω| ≤ √ζ·Φn = κn/4 ≤ N/32.

*Proof of (F).* Let V_𝒲 be the union of the V_τ with τ ∈ 𝒲, and let v' be the vector v with all entries outside 𝒲 replaced by 0. The number of unordered pairs of different points of V_𝒲 in classes V_σ, V_τ with σ∼τ is (4n²B(v')-|V_𝒲|)/2. By (2) each of these pairs is deleted, or kept and blue, or kept, of an odd colour i and inside V_∗^i. So by (U1) and (U3), with g = g(N), |V_𝒲| = 2n|v'| and Σ_i |V_𝒲∩V_∗^i| = 2n·Σ_τ ω(τ)v'\_τ,

2n²B(v') - n|v'| ≤ 2n(n+g)|v'| + 2n(L+g)·Σ_τ ω(τ)v'\_τ + (2r+2.5)ρN².

Divide by 2n². As |v'| ≤ Φ/2 and ω ≤ r, B(v') is at most Σ (1+θω(τ))v'\_τ plus

(r+1)(Φ/2)g/n + Φ/(4n) + (r+1.25)ρΦ² ≤ η/2 + η/3 < η. This is (F).

*The reduced graph.* Apply the regularity lemma to the r+1 graphs of the kept edges of the colours 0, ..., r on V\Ω and to the classes V_τ\Ω. Let M be the common size of the K clusters. So KM ≤ N and KM ≥ (1-ζ)(N-N/32) ≥ 0.96N.

A pair of clusters in V_σ and V_τ with σ∼τ (σ = τ is allowed) is *good* if it is ζ-regular in all r+1 graphs and at least half of its pairs of points are kept edges. A pair that is not good for the second reason contains more than M²/2 ≥ 0.46N²/K² deleted edges. So there are at most (2r+2.5)ρK²/0.46 ≤ (8r+10)ρK² ≤ ζK² such pairs. So all but at most 2ζK² pairs of clusters in classes V_σ, V_τ with σ∼τ are good. Throw away all clusters that are in more than 2√ζ·K pairs of this kind (in classes V_σ, V_τ with σ∼τ) that are not good. These are at most 4ζK²/(2√ζK) = 2√ζ·K clusters. Let 𝒜 be the set of the other clusters.

We measure sets of clusters by m(X) = |X|·M/n for X ⊆ 𝒜, where |X| is the number of clusters in X. So a class which lies completely in clusters of 𝒜 has the measure 2v_τ. As KM/n ≤ Φ, we have:

- **(R1)** The points in no cluster of 𝒜 are at most (√ζ+ζ+2√ζ)Φn ≤ κn points in total.
- **(R2)** Let A ∈ 𝒜 lie in V_σ. The clusters A' ∈ 𝒜 in classes V_τ with τ∼σ such that AA' is not a good pair, together with A itself, have measure at most 2√ζ·Φ+Φ/k_0 ≤ κ.

We give a good pair AA' every colour in which it has density at least Δ = 1/(2r+2). As half of the pairs of points are kept, it gets at least one colour. By (2) we have:

- **(R3)** A good pair between V_σ and V_τ, σ∼τ, has only the colour blue and colours i with σ_i = τ_i = ∗.

For a colour i let the i-graph be the graph on 𝒜 whose edges are the good pairs with the colour i. For a connected component Y of it let ν(Y) be M/n times the largest value of a fractional matching of Y.

- **(R4)** ν(Y) ≤ 1+κ if i is blue, and ν(Y) ≤ θ+κ if i is an odd colour.

*Proof of (R4).* By (Q2) and (Q1) there is a path in V\Ω of kept edges of colour i with at least 2ν(Y)n-10χKM edges, and if i is odd, it lies inside V_∗^i by (2). Here 10χKM ≤ 80(r+1)ζΦn ≤ 4√ζΦn = κn, as √ζ ≤ 1/(20(r+1)). By (U2) the path has fewer than 2n edges if i is blue and fewer than 2L+1 = 2θn+1 edges if i is odd. So 2ν(Y)-κ ≤ 2 or 2ν(Y)-κ ≤ 2θ. ∎

*Greedy matchings.* Let X, X' ⊆ 𝒜 be disjoint sets such that all good pairs between X and X' have a fixed colour i, where all clusters of X lie in classes that are ∼ to all classes of clusters of X'. Take a maximal matching of such pairs. If a cluster A ∈ X is not matched, then it forms no good pair with an unmatched cluster of X'. So by (R2):

(3) The matching covers a set of the same measure in X and X', and this measure is at least min(m(X),m(X'))-κ.

In the same way, if all good pairs inside X ⊆ V_τ have the colour i, then a maximal matching inside X covers all of X up to measure κ. A matching that covers a set of clusters of measure t is a fractional matching with M/n·Σf(e) = t/2.

### 3.3 Proof of (A0) and (A2)

*(A0).* Let τ have weight 0, let T be the set of clusters of 𝒜 in V_τ, and U the set of clusters of 𝒜 in the other classes V_σ with σ∼τ. Put t = m(T) and u = m(U). As τ has no star, all good pairs inside T and between T and U are blue by (R3). Suppose v_τ > 1/2+η. Then t ≥ 2v_τ-κ > 1+2η-κ ≥ 1+2κ. By (R2) any two clusters of T have a common blue neighbour in T, and every cluster of U has a neighbour in T. So T∪U lies in one blue component Y. We claim

ν(Y) ≥ min(t, (t+u)/2)-κ.

Match T with U by (3); let the covered measure on each side be t'. If u ≥ t, then t' ≥ t-κ. If u < t, then t' ≥ u-κ. Then match the rest of T inside itself, up to κ. In total this covers at least 2t'+(t-t')-κ ≥ t+u-2κ. This proves the claim. By (R4) min(t,(t+u)/2) ≤ 1+2κ. As t > 1+2κ, t+u ≤ 2+4κ. By (R1) 2v[τ] ≤ t+u+κ ≤ 2+5κ. So v[τ] ≤ 1+2.5κ ≤ 1+η.

*(A2).* Let τ have weight 1, and let v_τ > 1/2+η. Let T be as before, and X the set of clusters of 𝒜 in all classes V_σ with ω(σ) ≤ 1, σ∼τ, σ ≠ τ. Two different words σ∼τ of weight at most 1 have no common star, because words of weight 1 with their star at the same place are equal or ≁. So all good pairs between T and X are blue. As before, t = m(T) > 1+2κ. If m(X) ≤ 2κ, then we are done. Otherwise any two clusters of X have a common neighbour in T and any two clusters of T have one in X. So T∪X lies in one blue component, and by (3) and (R4) min(t,m(X))-κ ≤ 1+κ. So in both cases m(X) ≤ 1+2κ. By (R1) the sum in (A2) is at most (1+3κ)/2 ≤ 1/2+η.

### 3.4 Proof of (A1)

Let τ have weight 1, with its star at the place i, and let v_τ > (1+θ)/2+η. We call colour i *red* here. Let T, U, t = m(T) and u = m(U) be as in the proof of (A0). So U contains the clusters of 𝒜 in all classes V_σ with σ∼τ, σ ≠ τ, also in those of big words. By (R3) all good pairs inside T and between T and U are blue or red (or both). Good pairs inside U may have other colours, and we do not use them. Put c_blue = 1 and c_red = θ. We have t ≥ 2v_τ-κ > 1+θ+2η-κ, and so

(4) t > 1+θ+15κ, as η ≥ 8κ. In particular t > 2.

**(α) One colour connects T.** *There is a colour α (blue or red) with a component Y that contains T up to a set of measure at most 4κ.*

Suppose that no blue component has this property. The blue components divide T into sets of measure less than t-4κ. We choose a union X of some of these sets such that m(X) > 2κ and m(T\X) > 2κ. If one of the sets has measure more than 2κ, take it as X. If not, add sets until the measure is larger than 2κ; then it is at most 4κ, and t-4κ > 2κ. There is no blue pair between X and T\X. So all good pairs between X and T\X are red. By (R2) any two clusters of X have a common red neighbour in T\X, and any two clusters of T\X have one in X. So T lies in one red component.

Let T' = T∩Y and t' = m(T') ≥ t-4κ, and let β be the other one of the two colours.

**(β) The cover.** Apply (Q2) to Y with the edges of colour α. Let Y_1, Y_½, Y_0 be the sets of clusters of Y where f∗ is 1, 1/2, 0. There is no α-pair inside Y_0 or between Y_0 and Y_½. Let t_1, t_½, t_0 be the measures of the parts of T' in Y_1, Y_½, Y_0, let u_1, u_½, u_0 be the same for U∩Y, and let u_out = m(U\Y). So t' = t_1+t_½+t_0, u = u_1+u_½+u_0+u_out, and by (R4)

(5) (t_1+u_1) + (t_½+u_½)/2 ≤ ν(Y) ≤ c_α+κ.

Let T_½ = T'∩Y_½, T_0 = T'∩Y_0, U_½ = U∩Y_½, and let J = (U∩Y_0)∪(U\Y), with measure q = u_0+u_out. There is no α-pair between Y and U\Y. So the following good pairs do not have the colour α, and so they have the colour β: the pairs inside T_0, the pairs between T_0 and T_½∪J∪U_½, and the pairs between T_½ and J.

**(γ) A connected matching of colour β.** *There is a component Y' of colour β with*

(6) ν(Y') ≥ min(t_½,q) + min(t_0, (t_0+|t_½-q|+u_½)/2) - 4κ.

*First case: t_0 ≤ 2κ.* The right side is at most min(t_½,q)-2κ. If min(t_½,q) ≤ 2κ, there is nothing to show. Otherwise T_½∪J lies in one component of colour β by (R2), and by (3) it has a matching with ν ≥ min(t_½,q)-κ.

*Second case: t_0 > 2κ.* Any two clusters of T_0 have a common β-neighbour in T_0, and every cluster of T_½∪J∪U_½ has a β-neighbour in T_0. So all these sets lie in one component of colour β. Match T_½ with J. By (3) the covered measure on each side is some b with min(t_½,q)-κ ≤ b ≤ min(t_½,q). The clusters of T_½∪J that are left over and those of U_½ form a set X of measure z ≥ |t_½-q|+u_½. Match X with T_0; let b' ≥ min(z,t_0)-κ be the covered measure on each side. If z ≥ t_0, we have ν ≥ b+b' ≥ min(t_½,q)+t_0-2κ. If z < t_0, match the rest of T_0 inside itself, up to κ. Then ν ≥ b+b'+(t_0-b'-κ)/2 = b+(t_0+b'-κ)/2 ≥ min(t_½,q)+(t_0+z)/2-2κ. This proves (6).

**(δ) The three cases.** By (R4) ν(Y') ≤ c_β+κ. So the sum of the two minima in (6) is at most c_β+5κ.

- *The second minimum is t_0, and q ≥ t_½.* Then t_½+t_0 ≤ c_β+5κ, and t_1 ≤ c_α+κ by (5). So t' ≤ 1+θ+6κ and t ≤ 1+θ+10κ. This contradicts (4).
- *The second minimum is t_0, and q < t_½.* Then q+t_0 ≤ c_β+5κ. By (5) t_1+u_1+t_½+u_½ ≤ 2c_α+2κ. So t'+u ≤ 2c_α+c_β+7κ.
- *The second minimum is the other term.* As 2·min(t_½,q)+|t_½-q| = t_½+q, we get t_½+q+t_0+u_½ ≤ 2c_β+10κ. By (5) t_1+u_1 ≤ c_α+κ. So t'+u ≤ c_α+2c_β+11κ.

As θ ≥ 1, both 2c_α+c_β and c_α+2c_β are at most 1+2θ. So t+u ≤ t'+4κ+u ≤ 1+2θ+15κ, and by (R1) v[τ] ≤ (t+u+κ)/2 ≤ θ+1/2+8κ ≤ θ+1/2+η. This is (A1), and Lemma 1 is proved. ∎

*The losses in (A1), collected:* 4κ for the points of T outside Y, at most 4κ in (6), κ for each use of (R4) (one or two times in (5), one time for Y'), and κ for (R1).

**The exact form.** *If v satisfies the four conditions for θ ≥ 1 with error η, then x = v/(1+2η) satisfies (A0), (A1), (A2) with error 0, and (F) with error η.* All thresholds and right sides in (A0) to (A2) are numbers b ≥ 1/2. So b(1+2η) ≥ b+η. If x_τ > b for a threshold b, then v_τ > b+η, and if then a sum of entries of v is at most b'+η, the same sum for x is at most b'. For (F) divide by (1+2η)²; the linear part becomes at most the linear part for x, and η does not grow.

## 4. The light lemma

In this section θ ≥ 3/2, a = 1+θ ≥ 5/2 and c = θ+1/2 = a-1/2 ≥ 2. For x ≥ 0 put

F_θ(x) = B(x) - Σ_τ (1+θω(τ))x_τ, H_θ(x) = Σ_τ (2c+1+θω(τ))x_τ - B(x). So 2c·|x| = H_θ(x)+F_θ(x).

Let D ⊆ {0,1}^r. We call a vector x ≥ 0 *light on D for θ* if

- x_τ = 0 unless Q(τ) ⊆ D;
- x_τ ≤ 1/2 if ω(τ) = 0, and x_τ ≤ (1+θ)/2 if ω(τ) = 1;
- for every edge e of the cube with x_e > 1/2, the points and edges σ∼e, σ ≠ e, of the cube satisfy Σ x_σ ≤ 1/2.

**Lemma 2.** If x is light on D for θ ≥ 3/2, then H_θ(x) ≤ c²·|D|. So |x| ≤ c|D|/2 + F_θ(x)/(2c).

*Proof.* **Step 0: the cubes of the big words become disjoint.** Let σ ≠ τ be big words with σ∼τ, x_σ > 0 and x_τ > 0. Move weight from one of them to the other, so that x_σ+x_τ does not change. The quadratic part of B on this line has the coefficient 1+1-2 = 0, so H_θ is an affine function on it. So we can move in one of the two directions until one of the two entries is 0, and H_θ does not get smaller. Points and edges of the cube do not change, so x stays light. The number of big words with positive entry falls. At the end the cubes Q(σ) of the big words σ with x_σ > 0 are pairwise disjoint. These σ are called the big words *of x*.

**Step 1: splitting H_θ.** The coefficient of x_τ in the linear part of H_θ is λ_ω = 2a+ω(a-1), where ω = ω(τ); so λ_0 = 2a and λ_1 = 3a-1. For w ∈ D let S_w be the sum of x_e over the edges e of the cube at w. Two different edges e∼e' share exactly one point. Give half of the linear term and half of the square of x_e to each of the two ends of e. Then the part of H_θ(x) that contains only points and edges of the cube is Σ_{w∈D} ψ_w, where

(7) ψ_w = 2a·x_w - x_w² - 2x_w·S_w + (3a-1)S_w/2 - S_w² + ½·Σ_e x_e² (the last sum is over the edges e at w).

For a big word σ of x let h(σ) be the sum of all x_w with w ∈ Q(σ) and all x_e with edges e∼σ. The terms of H_θ(x) that contain x_σ are, with ω = ω(σ), λ_ω·x_σ-x_σ²-2x_σ·h(σ) ≤ ((λ_ω/2-h(σ))₊)², where b₊ = max(b,0).

**Step 2: groups.** An edge e of the cube is *strong* if x_e > 1/2. As x is light, two different strong edges e, e' have e≁e'. So each point is on at most one strong edge. Let σ be a big word of x. We divide the points of Q(σ) into groups: the two ends of a strong edge with both ends in Q(σ) form a group, and every other point is a group alone. Each group has a *load*:

- for a point w on no strong edge, h_w = x_w+S_w/2;
- for a point w on a strong edge e whose other end is not in Q(σ), h_w = x_w+(S_w-x_e)/2+x_e;
- for the group {w,w'} of a strong edge e, h_e = x_e + x_w+x_{w'} + (S_w-x_e)/2 + (S_{w'}-x_e)/2.

The sum of the loads of the groups in Q(σ) is at most h(σ): an edge that is not strong gives at most half of its entry to each of its ends in Q(σ), and a strong edge is counted once.

*We have λ_ω/2 ≤ 2^{ω/2}·c for ω ≥ 2.* For ω = 2 both sides are 2a-1 = 2c. And λ_{ω+1}/λ_ω = 1+(a-1)/(2a+ω(a-1)) < 1+1/(2+ω) ≤ 5/4 < √2.

Now let the groups G in Q(σ) have |G| ∈ {1,2} points and the loads h_G. The function (b₊)² is convex and does not decrease, and Σ_G |G|/2^ω = 1. So

((λ_ω/2-h(σ))₊)² ≤ Σ_G (|G|/2^ω)·((λ_ω/2-2^ω·h_G/|G|)₊)² = Σ_G |G|·((2^{-ω/2}·λ_ω/2 - 2^{ω/2}·h_G/|G|)₊)² ≤ Σ_G |G|·((c-2h_G/|G|)₊)².

In the last step we used the inequality just proved and 2^{ω/2} ≥ 2. So a group {w} contributes at most ((c-2h_w)₊)², and a group {w,w'} with the strong edge e at most 2((c-h_e)₊)².

**Step 3: three inequalities.** It is now enough to prove:

- (i) If w is on no strong edge, then ψ_w ≤ c²-((c-2h_w)₊)².
- (ii) If e is a strong edge with the ends w, w' in one cube Q(σ), then ψ_w+ψ_{w'} ≤ 2c²-2((c-h_e)₊)².
- (iii) If e is a strong edge with the ends w, w' that do not lie in one cube Q(σ), then ψ_w+ψ_{w'} ≤ 2c²-((c-2h_w)₊)²-((c-2h_{w'})₊)².

Points in no cube Q(σ) need less, namely the same inequalities without the squares that belong to them. The sum over D gives H_θ(x) ≤ c²|D|.

*Proof of (i).* We write y = x_w and S = S_w. All x_e at w are at most 1/2, so ½Σx_e² ≤ S/4. Also y ≤ 1/2.

*Let 2h_w = 2y+S ≤ c.* Then c²-(c-2h_w)² = 4c·h_w-4h_w², and by (7) this minus ψ_w is at least

(8) y(2a-2-3y-2S) + S(a/2-3/4).

For fixed y this is linear in S, so it is enough to look at S = 0 and at S = c-2y. For S = 0 it is y(2a-2-3y) ≥ 0. For S = c-2y it is y²-y+(a-1/2-2y)(a/2-3/4). This does not decrease with a, and for a = 5/2 it is (1-y)² ≥ 0.

*Let 2h_w > c.* With b = y+S we have ψ_w ≤ -b²+(3a/2-1/4)b+(a/2+1/4)y ≤ (3a/2-1/4)²/4+a/4+1/8 = 9a²/16+a/16+9/64. And c² minus this is 7a²/16-17a/16+7/64. For a = 5/2 this is 3/16, and it increases for a ≥ 5/2.

*For (ii) and (iii)* let y = x_e, so 1/2 < y ≤ a/2. Let P = x_w+x_{w'} and S' = (S_w-y)+(S_{w'}-y). As x is light, P+S' ≤ 1/2. The sum of the squares of the x_{e'} with e' ≠ e at w is at most (S_w-y)², and the same holds for w'. So (7) gives

(9) ψ_w+ψ_{w'} ≤ (3a-1)y - y² + P(2a-2y) + S'((3a-1)/2-2y).

*Proof of (ii).* Here h_e = y+P+S'/2 ≤ a/2+1/2 ≤ c. So 2c²-2(c-h_e)² = 4c·h_e-2h_e², and this minus the right side of (9) is

y(a-1-y) + P(2a-2-2y) + S'(a-1)/2 - 2(P+S'/2)².

As P+S'/2 ≤ 1/2, the last term is at least -(P+S'/2). So the whole is at least

y(a-1-y) + P(2a-3-2y) + S'(a-2)/2 ≥ y(a-1-y) + ½·min(0, 2a-3-2y).

This is a concave function of y. For y = 1/2 it is ½(a-3/2) > 0. For y = a/2 it is a²/4-3/2 ≥ 1/16 if a ≤ 3, and a(a-2)/4 > 0 if a ≥ 3. So it is positive for 1/2 ≤ y ≤ a/2.

*Proof of (iii).* As (3a-1)/2-2y ≤ 2a-2y and 2a-2y > 0, (9) gives ψ_w+ψ_{w'} ≤ (3a-1)y-y²+½(2a-2y) = (3a-2)y-y²+a =: G_1(y). The loads h_w, h_{w'} are at least y.

*If 2y ≥ c,* both squares are 0. G_1 increases for y ≤ a/2. So 2c²-G_1(y) ≥ 2(a-1/2)²-5a²/4 = 3a²/4-2a+1/2 ≥ 3/16.

*If 2y ≤ c,* it is enough that 2c²-2(c-2y)²-G_1(y) = y(5a-2)-7y²-a ≥ 0. This is concave in y. For y = 1/2 it is 3a/2-11/4 ≥ 1. For y = c/2 it is 2c²-G_1(c/2) > 0 by the case before. ∎

The bound is attained: for a word τ of weight 2 the vector with x_τ = 2c and all other entries 0 has H_θ(x) = 4c² = c²·|Q(τ)|.

## 5. Proof of Theorem 1

The lower bound was proved in Section 1. For the upper bound we may assume ε ≤ 1 and Θ ≥ 2. Let Φ = 2^r(Θ+2) as in Lemma 1.

*The constants.* Take η = ε/(8Φ), then ρ = ρ_0 from Lemma 1 for r, Θ, η, then C = ⌈s/2⌉ with s from ρ, and then n0 ≥ max(n_1, 2) with εn0 ≥ 2^{r+3}.

Let n ≥ n0 and C ≤ l_i ≤ Θn, and put N = 2^{r-1}·max(4n, 2l+n)+⌊εn⌋. Suppose that there is a colouring of the edges of K_N without the required cycles. (We work with exactly this N. So N ≤ 2^{r-1}(2Θ+2)n+n ≤ Φn, and the number of points is bounded in terms of n.) Let

L = max(⌈3n/2⌉, l) and θ = L/n.

Then n ≤ L ≤ Θn, L ≥ l_i for all i, and θ ≥ 3/2. With a and c as in Section 4,

(10) 2c = 2θ+1 ≤ max(4, 2l/n+1) + 1/n.

By Lemma 1 the profile v satisfies the four conditions for θ with error η. Let x = v/(1+2η). So x satisfies (A0), (A1), (A2) exactly and (F) with error η.

*Removing the large entries.* We start with D = {0,1}^r. As long as there is a word τ with Q(τ) ⊆ D which is a point of the cube with x_τ > 1/2 or an edge of the cube with x_τ > (1+θ)/2, we do the following: we delete τ and all words σ∼τ with Q(σ) ⊆ D, and replace D by D\Q(τ). A word σ with Q(σ) ⊆ D is not deleted if and only if Q(σ)∩Q(τ) = ∅. So at every time the words that are left are exactly the words σ with Q(σ) ⊆ D, for the present set D. By (A0) the sum of the entries deleted in one step is at most x[τ] ≤ 1 ≤ c/2 if τ is a point, and by (A1) it is at most x[τ] ≤ θ+1/2 = c if τ is an edge. So it is at most c/2 for every point that is removed from D.

Let x' be the vector of the entries that are left at the end. It is light on D for θ: the bounds for points and edges hold as no further step is possible, and the last condition is (A2). By (F) for the set of all σ with Q(σ) ⊆ D we have F_θ(x') ≤ η. So by Lemma 2 |x'| ≤ c|D|/2+η/(2c). Together

|x| ≤ 2^r·c/2 + η/(2c) ≤ 2^{r-2}·2c + η/4.

As N = 2n|v| = 2n(1+2η)|x|, (10) gives

N ≤ (1+2η)·(2^{r-1}·max(4n, 2l+n) + 2^{r-1} + ηn/2) ≤ 2^{r-1}·max(4n, 2l+n) + 2ηΦn + 2^r + ηn.

(Here 2^{r-1}·max(4n,2l+n) ≤ Φn, and 1+2η ≤ 2.) Now 2ηΦn = εn/4, ηn ≤ εn/4 and 2^r ≤ εn/8. So ⌊εn⌋ ≤ 5εn/8. But ⌊εn⌋ > εn-1 ≥ 7εn/8, as εn ≥ 8. This is a contradiction. ∎

## 6. Stability below 3n/2

Let x° be the vector with x°\_τ = 1 for all τ of weight 0 and x°\_τ = 0 for all other τ.

**Lemma 3.** Let 0 < δ ≤ 1/2 and 1 ≤ θ ≤ 3/2-δ, and let x ≥ 0 satisfy the four conditions for θ with error 0. If |x| ≥ 2^r, then x = x°.

*Proof.* Remove large entries as in Section 5, with this θ. A step with a point of the cube deletes at most 1. A step with an edge deletes at most θ+1/2 ≤ 2-δ, and it removes two points from D. Let D be the final set and x' the vector that is left. Its entries of weight 0 are at most 1/2 and those of weight 1 are at most (1+θ)/2 ≤ 5/4, because no further step is possible, and by (A2) it satisfies the last condition in the definition of a light vector. So it is light on D for 3/2. We use Lemma 2 with 3/2 in place of θ; there c = 2. So H_{3/2}(x') ≤ 4|D|. By (F)

F_{3/2}(x') = F_θ(x') - (3/2-θ)·Σ_τ ω(τ)x'\_τ ≤ -δ·Σ_τ ω(τ)x'\_τ.

As 4|x'| = H_{3/2}(x')+F_{3/2}(x'), we get |x'| ≤ |D| - (δ/4)·Σ_τ ω(τ)x'\_τ.

So |x| ≤ 2^r, and as |x| ≥ 2^r, all these inequalities are equalities: no step used an edge of the cube, |x'| = |D|, and x'\_τ = 0 for all τ with ω(τ) ≥ 1. But x' is light, so its entries of weight 0 are at most 1/2, and |x'| ≤ |D|/2. So D = ∅. So every point τ of the cube was used in a step, and x_τ > 1/2. By (A0) x[τ] ≤ 1 for all 2^r points τ of the cube. We add these inequalities. A word σ is ∼ to exactly 2^{ω(σ)} points of the cube. So

Σ_σ 2^{ω(σ)}·x_σ ≤ 2^r ≤ |x|.

So x_σ = 0 if ω(σ) ≥ 1. The other entries are at most 1, and their sum is at least 2^r. So x = x°. ∎

**Lemma 4.** Let 0 < δ ≤ 1/2 and ξ > 0. There is an η with 0 < η ≤ 1, which depends only on r, δ, ξ, such that the following holds for all θ with 1 ≤ θ ≤ 3/2-δ. If v ≥ 0 satisfies the four conditions for θ with error η, and 2^r-η ≤ |v| ≤ 2^r, then |v_τ-x°\_τ| summed over all τ is at most ξ.

*Proof.* Suppose not. Then for j = 1, 2, ... there are θ_j and vectors v^{(j)} which satisfy the assumptions with error 1/j, but for which this sum is larger than ξ. All these vectors lie in a bounded set. So we may assume that θ_j → θ and v^{(j)} → v, where 1 ≤ θ ≤ 3/2-δ. Then |v| = 2^r, and (F) holds for v and θ with error 0, because both sides are continuous.

Each of the conditions (A0), (A1), (A2) for one word τ says: *v_τ ≤ b+η, or a certain sum of entries is at most b'+η*, where b, b' depend continuously on θ. For infinitely many j the same one of these two inequalities holds, and it is not strict. So it holds in the limit, with error 0. So v satisfies all conditions for θ with error 0. By Lemma 3 v = x°, but the sum of |v_τ-x°\_τ| is at least ξ. This is a contradiction. ∎

## 7. Proof of Theorem 2

The lower bound and the last statement were proved in Section 1. For the upper bound we may assume δ ≤ 1/2, because the statement for min(δ, 1/2) contains the statement for δ.

*The constants.* We choose one after the other: η from Lemma 4 for r, δ and ξ = 1/400; then ρ ≤ ρ_0, with ρ_0 from Lemma 1 for r, Θ = 2 and η, and so small that also (2r+2.5)ρ·4^{r+1} ≤ 2^{-26}; then s from ρ and C = max(⌈s/2⌉, 3·2^{r-1}); then n0 ≥ n_1 such that also 2^r ≤ ηn0, 4^r ≤ n0/1000 and r·2^{r+9} ≤ n0. None of these choices uses a later one, and C depends only on r and δ.

Let n ≥ n0 and C ≤ l_i ≤ (3/2-δ)n, and suppose that there is a colouring of the edges of K_N without the required cycles, where N = 2^r(2n-1)+1. So n ≤ N ≤ 2^{r+1}n ≤ 2^r·4n. Let L = max(n, l) and θ = L/n, so 1 ≤ θ ≤ 3/2-δ. By Lemma 1 the profile v satisfies the four conditions for θ with error η. We have |v| = N/(2n) ≤ 2^r and |v| ≥ 2^r-2^r/(2n) ≥ 2^r-η. So by Lemma 4

(11) Σ_τ |v_τ-x°\_τ| ≤ 1/400.

Now we continue as in [E], Section 7. That section uses the following facts and no others, apart from the length condition in the step (E3), which we treat below. *From here on σ, τ are points of the cube, μ = 1/1000, and τ⊕i is τ with the i-th place changed.*

- N = 2^r(2n-1)+1, and there are at most 2^{-26}·n² deleted edges, by (U1) and N ≤ 2^{r+1}n.
- 1.995n ≤ |V_τ| ≤ 2.01n for every τ, and the V_τ have together at least 2^{r+1}n-0.0051n points. This is (11) multiplied by 2n.
- All kept edges inside V_τ are blue, and a kept edge between V_σ and V_τ, σ ≠ τ, that is not blue has an odd colour i with σ_i ≠ τ_i. This follows from (U1), because σ and τ have no star.
- 4^r ≤ n/1000, r·2^{r+9} ≤ n and l_i ≥ 3·2^{r-1} for all i.

The steps (E1) and (E2) of [E] do not use the l_i. They give, for every point τ of the cube, a set W_τ ⊆ V_τ such that:

- **(E1)** Any two different points of W_τ are joined by a blue path with exactly n-1 edges inside V_τ.
- **(E2)** 1.99n ≤ |W_τ| ≤ 3n. The set Z of all points in no W_τ has at most n/50 points. Every point of W_τ is on at most μn deleted edges. There is no blue edge between W_σ and W_τ for σ ≠ τ. All kept edges between W_τ and W_{τ⊕i} have the colour i. For each pair σ ≠ τ there is an odd colour j(σ,τ) such that σ and τ differ at the place j(σ,τ), and at least 3n²/r edges between W_σ and W_τ have this colour.

**(E3)** *For every point o ∈ V there is a τ such that o has at least n/2 blue neighbours in W_τ.*

*Proof.* Suppose this is false for o. Then for every τ at least |W_τ|-1-n/2 ≥ n edges from o to W_τ have odd colours. So there is an odd colour j(o,τ) such that o has at least n/r neighbours of this colour in W_τ.

Consider the complete graph on the 2^r+1 points {0,1}^r ∪ {o}. Its edge oτ gets the colour j(o,τ), and its edge στ the colour j(σ,τ). If each of the r colours formed a bipartite graph, then the sides of a point in the r colours would give different words in {0,1}^r to all 2^r+1 points, which is impossible. So some colour i contains an odd cycle. On {0,1}^r colour i joins only words with different i-th places, so it is bipartite there. So the cycle goes through o. Let its points be o, τ_1, ..., τ_{2q}, in this order, with q ≥ 1. The τ_k are different, so 2q ≤ 2^r.

*The points of a cycle in K_N.* Choose z_1 ∈ W_{τ_1} and y_{2q} ∈ W_{τ_{2q}} which are joined to o in colour i, and for k = 1, ..., 2q-1 an edge y_kz_{k+1} of colour i with y_k ∈ W_{τ_k} and z_{k+1} ∈ W_{τ_{k+1}}. We choose them one after the other so that all these 4q points are different from each other and from o. This is possible: there are at least n/r choices for z_1 and for y_{2q}, and at least 3n²/r edges to choose from for each y_kz_{k+1}. Each point is on at most 3n of these edges. At any time at most 4q ≤ 2^{r+1} < n/r points, with o, are used, so they do not destroy all choices.

*Joining them.* For k = 2, ..., 2q join z_k to y_k by a path with 2 edges of colour i whose middle point is in W_{τ_k⊕i}. Join z_1 to y_1 by a path with d edges of colour i whose points lie alternately in W_{τ_1} and W_{τ_1⊕i}, where

d = 2l_i+2-6q.

This number is even, and d ≥ 2, because l_i ≥ 3·2^{r-1} ≥ 3q. We choose the inner points of all these paths one after the other and avoid all points used before. Every point of W_{τ_k} is joined in colour i to all points of W_{τ_k⊕i} except at most μn, and the other way round. A new point must be a neighbour of its predecessor, and the last inner point of a path also of the end of the path. So at most 2μn points are excluded by missing edges. The path with d edges has at most d/2+1 = l_i+2-3q ≤ l_i-1 points in each of the sets W_τ. All other points (o, the y_k and z_k, and the 2q-1 middle points) are 6q ≤ 3·2^r points. So each choice excludes at most

l_i + 2μn + 3·2^r ≤ 1.5n + 0.002n + 0.006n < 1.51n

points, since 2^{r+9} ≤ n gives 3·2^r ≤ 0.006n. Each W_τ has at least 1.99n points. So all choices are possible. **This is the only place where an upper bound for l_i is used.**

*The length.* Together with o we have a cycle of colour i. It has the 2 edges at o, the 2q-1 edges y_kz_{k+1}, 2(2q-1) edges in the short paths, and d edges in the long one. The sum is 2+(2q-1)+(4q-2)+2l_i+2-6q = 2l_i+1. So we have a C_{2l_i+1} of colour i, a contradiction. ∎

**(E4)** The step (E4) of [E] does not use the l_i. Assign every point of W_τ to τ and every point of Z to one τ as in (E3). As N = 2^r(2n-1)+1, some τ gets at least 2n points. (E4) finds a blue cycle through exactly 2n of these points, with Dirac's theorem and |Z| ≤ n/50. This is a blue C_{2n}, the final contradiction. So R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) ≤ 2^r(2n-1)+1, and Theorem 2 is proved. ∎

## 8. Remarks, related work and status

*A lower bound on the l_i is needed.* For l_1 = l_2 = 1 and r = 2 the formula of Theorem 2 is false for all n ≥ 2, see [E], Section 8.

*Why 3/2 is the border in the proof.* For θ = 3/2 there are other vectors with |x| = 2^r that satisfy the four conditions, for example (for r = 1) the vector with the entry 2 at the word ∗ and 0 elsewhere. So Lemma 3 is false there. For l ≥ 3n/2 an exact result would need a separate study of the vectors with equality in Lemma 2.

- **The method.** The description of a colouring by subcubes of {0,1}^r with sizes as weights, and the idea of moving weight between two words, are due to M. Jenssen and J. Skokan (Exact Ramsey numbers of odd cycles via nonlinear optimisation, arXiv 1608.05705). They prove the exact formula for long odd cycles. In their concluding remarks they say that it would be interesting to extend the methods to mixed parity. Connected matchings in the reduced graph are due to T. Łuczak.
- **Quoted without proof:** the regularity lemma of Section 3.1, König's theorem, and through [E] the theorems of Erdős–Gallai and Dirac and two lemmas of the page proof-cycles-odd-exact.md, which are proved there. From [E] we use Sections 2, 3 and 7. The other quoted theorems of [E] (Jackson; Balogh, Kostochka, Lavrov and Liu) are not needed here.
- **Two or more even colours** are not covered.

**What was checked.** The program code/cycles_one_even_long.py checks, in exact arithmetic, the inequalities (i), (ii), (iii) of Lemma 2 on grids and random values, the algebraic identities behind them, the splitting (7), and the reduction for big words in Steps 1 and 2. It searches for vectors that violate Lemma 2, for r ≤ 3 with many starting points, and found none; the largest value found is equality. It also checks the three cases in Section 3.4 with their losses, the statement (Q2) on small random graphs, that x° satisfies the four conditions, the numbers in (E3), and the constructions of Section 1 for small cases. It does not test Lemma 1 as a whole, the statement (Q1), Lemma 4, or the graph arguments in Section 7. These tests are not part of the proof, and the small cases are far below the range of the theorems. For r = 1 and r = 2 the results agree with the known values named in Section 1. For r ≥ 3 we know of no independent result to compare with.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.

# Ramsey numbers of two long even cycles and several long odd cycles

## 1. Results

Graphs are finite and simple. C_j is the cycle with j edges. Let r ≥ 0. R(C_{2n}, C_{2m}, C_{2l_1+1}, ..., C_{2l_r+1}) is the least N such that every colouring of the edges of the complete graph K_N with the r+2 colours *blue*, *green*, 1, ..., r contains a blue C_{2n}, or a green C_{2m}, or for some i ≥ 1 a C_{2l_i+1} with all edges of colour i. The colours 1, ..., r are the *odd colours*. Always m ≤ n, and μ = m/n.

This page uses two other pages: [proof-cycles-one-even.md](proof-cycles-one-even.md), called [E], and [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md), called [L]. They treat one even cycle.

**Theorem.** For all r ≥ 0, 0 < μ_0 ≤ 1 and ε > 0 there are C and n0 such that for all n ≥ n0, all integers m with μ_0·n ≤ m ≤ n and all integers l_1, ..., l_r with C ≤ l_i ≤ n

2^r·(2n+m-2) + 1 ≤ R(C_{2n}, C_{2m}, C_{2l_1+1}, ..., C_{2l_r+1}) ≤ 2^r·(2n+m) + εn.

In particular, for two even cycles of the same length the Ramsey number is (3·2^r+o(1))n, if all l_i ≤ n and the smallest l_i tends to infinity with n.

**The constants** C and n0 are not explicit, because the proof uses the regularity lemma. C depends only on r and ε, and n0 depends only on r, μ_0 and ε. In particular C does not depend on n, so the odd cycles may be much shorter than the even ones. But C may grow when ε gets smaller.

**The lower bound.** It holds for all n ≥ m ≥ 2 and l_i ≥ 1. Take K_{2n-1} with all edges blue, and m-1 further points. All edges that meet a further point are green. The blue edges meet only 2n-1 points, so there is no blue C_{2n}. The m-1 further points meet all green edges, but a set of points that meets all edges of a C_{2m} has at least m points. So there is no green C_{2m}. This colouring has 2n+m-2 points. For i = 1, ..., r take two disjoint copies of the coloured graph we have, and give colour i to all edges between the copies. The components of the colours used before do not grow, and colour i is bipartite, so it contains no odd cycle. At the end there are 2^r·(2n+m-2) points.

**What was known.**

- *r = 0.* The Ramsey numbers of all pairs of cycles are classical (R. J. Faudree and R. H. Schelp, 1974; V. Rosta, 1973). Here R(C_{2n}, C_{2m}) = 2n+m-1 for n ≥ m ≥ 2, except for n = m = 2. This is the lower bound of the Theorem.
- *r = 1.* A. Figaj and T. Łuczak (The Ramsey number for a triple of large cycles, arXiv 0709.0048, Theorem 1(ii)) found the asymptotic value for lengths proportional to n. For even cycles of lengths a_1n and a_2n and an odd cycle of length a_3n it is max{2a_1+a_2, a_1+2a_2, a_1/2+a_2/2+a_3}·n+o(n). With a_1 = 2, a_2 = 2μ and a_3 ≤ 2 this is (4+2μ)n+o(n), the value of the Theorem. D. G. Ferguson (The Ramsey number of mixed-parity cycles I and II, arXiv 1508.07154 and 1508.07171) found the exact value for large n and such lengths. In our range it is 4n+2m-3, again the lower bound of the Theorem.
- *r ≥ 2.* We have found neither the Theorem nor a conjecture of it. The section on cycles in more than three colours in S. Radziszowski's survey *Small Ramsey Numbers* (2026) does not list it. For one even cycle and fixed odd lengths a general formula is known, see [L], Section 1. But our search was limited. So we cannot exclude that the result is known. The idea of doubling a colouring for mixed parities is in print, see [L], Section 1.

So the Theorem is of interest for r ≥ 2.

**A lower bound for the l_i is needed.** Let r = 2 and l_1 = l_2 = 1. The edges of K_5 can be coloured with the colours 1 and 2 without a triangle of one colour (two cycles C_5). Replace every point by a copy of the blue and green colouring on 2n+m-2 points from above. Edges between copies get the colour of the edge of K_5. There is still no triangle of colour 1 or 2. This colouring has 5(2n+m-2) points. For ε < 2 and large n this is more than 4(2n+m)+εn.

**What is not covered.**

- *Odd cycles longer than n.* Let r ≥ 1. Take 2l_1 points with all edges between them of colour 1, then n-1 points such that all edges that meet them and go to these or to earlier points are blue, and then m-1 points such that all edges that meet them are green. As above there is no forbidden cycle. Doubling with the colours 2, ..., r gives 2^{r-1}·(2l_1+n+m-2) points. This is more than 2^r·(2n+m-2) if and only if 2l_1 > 3n+m-2. So the upper bound of the Theorem is false if l_1 ≥ (3/2+μ/2+δ)n with a fixed δ > 2^{-r}·ε and n is large. We do not know what happens for r ≥ 2 and n < max l_i < (3n+m)/2. Section 6 shows where the proof stops.
- *Three or more even colours.* See [proof-cycles-several-even.md](proof-cycles-several-even.md).
- *Even cycles with m/n → 0.* Here n0 depends on μ_0. We do not know if this is necessary.
- *The exact value* for r ≥ 2.

**Plan.** As in [E] and [L], every colouring gives a vector of class sizes, indexed by the subcubes of {0,1}^r (Section 2). Section 3 proves two conditions for this vector: a quadratic inequality (F), and a condition (J) on the entries that belong to single points of the cube. Section 4 bounds a quadratic form. Section 5 removes the large entries one by one and proves the Theorem.

## 2. The profile

**Words** (as in [L], Section 2). For τ ∈ {0,1,∗}^r let ω(τ) be the number of stars of τ, its *weight*, and let Q(τ) be the subcube of all points of {0,1}^r that agree with τ in all places without a star. It has 2^{ω(τ)} points. We write σ∼τ if Q(σ)∩Q(τ) ≠ ∅; so σ∼σ. We have σ≁τ if and only if σ_i, τ_i are 0 and 1, in some order, for some place i. Words of weight 0 are called *points of the cube*, words of weight 1 are called *edges of the cube*, and words of weight at least 2 are called *big*. For r = 0 there is one word, the empty word. It is a point of the cube. For a real vector x ≥ 0 indexed by the words let

|x| = Σ_τ x_τ, B(x) = Σ_{σ∼τ} x_σx_τ (ordered pairs, σ = τ included), and x[τ] = Σ_{σ∼τ} x_σ (σ = τ included).

**The parameters.** Let 0 < ρ ≤ 1/250. The numbers s and p and the function g(·) are those of [E], Section 2. They depend only on ρ. The function g does not decrease and grows like a logarithm.

**The setting.** Let the edges of K_N, with set of points V, be coloured with blue, green and the colours 1, ..., r, without a blue C_{2n}, without a green C_{2m} and without a C_{2l_i+1} of colour i for i = 1, ..., r. Let m ≤ n and l_i ≤ n, and assume

(1) 2m ≥ p+2, g(N) ≤ m, and 2l_i ≥ s for i = 1, ..., r.

We apply [E], Lemma 1 to the blue graph and also to the green graph. Each time we delete at most 2.5ρN² edges, and the graph that is left splits into *parts*. Each part is ρ-mixing, or bipartite and ρ-bimixing. To each odd colour we apply Lemma 1 of the page [proof-cycles-odd-exact.md](proof-cycles-odd-exact.md); it is stated in [E], Section 2, as "[OE], Lemma 1". Each time we delete at most 2ρN² edges, and each part is ρ-mixing or bipartite. The edges that are not deleted are called *kept*. For every odd colour i take a 2-colouring of every bipartite part, and let V_∗^i be the union of the ρ-mixing parts. This gives:

- **(U1)** At most (2r+5)ρN² edges are deleted. For every odd colour i there is a partition V = V_0^i ∪ V_1^i ∪ V_∗^i, and every kept edge of colour i joins V_0^i to V_1^i or lies inside V_∗^i.
- **(U2)** There is a set Ω of at most (N/(2n)+N/(2m))·g(N) points such that V\Ω contains no path with 2n kept blue edges and no path with 2m kept green edges.
- **(U3)** Every set X of points spans at most (n+g(N))·|X| kept blue edges, at most (m+g(N))·|X| kept green edges, and at most (n+g(N))·|X∩V_∗^i| kept edges of colour i inside V_∗^i.

*Proof of (U2) and (U3).* A kept path lies in one part of its colour. By [E], Lemma 4(a), a blue part with at most 2n points contains no path with 2n edges, and from any other blue part we can remove at most g(N) points such that no such path is left. There are fewer than N/(2n) blue parts with more than 2n points. For green the same lemma is used with m in place of n. By (1) its conditions hold for both. Then (U3) is [E], Lemma 4(c), summed over the parts: with n for blue, with m for green, and with L = n for the ρ-mixing parts of the odd colours; here l_i ≤ n, 2l_i ≥ s and n ≥ g(N) are needed. ∎

For a word τ let V_τ be the intersection of the sets V_{τ_i}^i, i = 1, ..., r. (For r = 0 it is V.) The *profile* of the colouring is the vector v with v_τ = |V_τ|/(2n). So |v| = N/(2n). From (U1) we get:

(2) A kept edge between V_σ and V_τ with σ∼τ (σ = τ is allowed) is blue or green, or it has an odd colour i with σ_i = τ_i = ∗, and then it lies inside V_∗^i.

Indeed, if it has colour i and joins V_0^i to V_1^i, then σ_i, τ_i are 0 and 1 in some order, and σ≁τ.

## 3. Two conditions for the profile

We say that a vector v ≥ 0 satisfies the *conditions for μ with error η* (η ≥ 0) if the following holds.

- **(F)** For every set 𝒲 of words, Σ v_σv_τ ≤ Σ_{τ∈𝒲} (1+μ+ω(τ))v_τ + η, where the first sum is over the ordered pairs σ∼τ with σ, τ ∈ 𝒲.
- **(J)** If τ is a point of the cube and v_τ > (1+μ)/2+η, then v[τ] ≤ 1+μ/2+η.

**Lemma 1.** Let r ≥ 0, 0 < μ_0 ≤ 1 and 0 < η ≤ 1, and put Φ = 2^{r+2}. There is a ρ_0 > 0, which depends only on r and η, such that for every ρ with 0 < ρ ≤ ρ_0 there is an n_1, which depends only on r, μ_0, η and ρ, such that in the setting of Section 2 with this ρ, with n ≥ n_1, μ_0·n ≤ m ≤ n, n ≤ N ≤ Φn and s/2 ≤ l_i ≤ n for all i, the profile satisfies the conditions for μ = m/n with error η.

### 3.1 The tools

We use the coloured regularity lemma as it is quoted in [L], Section 3.1, and two statements that are proved there.

**(Q2)** For every finite graph Γ there are a fractional matching f and a fractional cover f∗, both with values in {0, 1/2, 1} only, such that Σ_e f(e) = Σ_A f∗(A). (A *fractional matching* gives every edge e a number f(e) ≥ 0 such that the sum at each point is at most 1. A *fractional cover* gives every point A a number f∗(A) ≥ 0 such that f∗(A)+f∗(A') ≥ 1 for every edge AA'.) This number is the largest value of Σ_e f(e) over all fractional matchings.

**(Q1)** Let 0 < Δ ≤ 1, 0 < ζ ≤ Δ/2 and χ = 2ζ/(Δ-ζ) ≤ 1/20. Let A_1, ..., A_K be disjoint sets of M points each in a graph 𝒢, and let Γ be a graph with the points A_1, ..., A_K such that every edge of Γ is a pair that is ζ-regular in 𝒢 with density at least Δ. Let f be a fractional matching of one connected component of Γ with values in {0, 1/2, 1}, and let M ≥ 2/ζ and M ≥ (K²+10)/χ. Then 𝒢 contains a path with at least 2M·Σ_e f(e) - 10χKM edges.

### 3.2 The constants, and the proof of (F)

This is [L], Section 3.2, with one more colour. We write it out, because the constants change.

*Order of the constants.* Let r, μ_0, η be given. We choose one after the other:

- Δ = 1/(2r+4), and ζ > 0 with ζ ≤ 1/(400(r+2)²) and κ := 4Φ√ζ ≤ η/8;
- ρ_0 = min{1/250, ζ/(5r+11), η/((3r+8)Φ²)}, and any ρ with 0 < ρ ≤ ρ_0. This fixes s, p and the function g;
- k_0 = ⌈1/√ζ⌉, and K_0, N_0 from the regularity lemma for ζ, k_0, r+2 graphs and 3^r classes;
- n_1 so large that for all n ≥ n_1: 2μ_0·n ≥ p+2, g(Φn) ≤ μ_0·n, 0.96n ≥ N_0, (1+1/μ_0)(Φ/2)·g(Φn) ≤ √ζ·Φn, (r+2)(Φ/2)·g(Φn)/n + Φ/(4n) ≤ η/2, and every integer M ≥ 0.96n/K_0 satisfies M ≥ 2/ζ and M ≥ (K_0²+10)/χ, where χ = 2ζ/(Δ-ζ).

The numbers Δ, ζ, κ, ρ_0 do not depend on μ_0. The choice of n_1 is possible because g(Φn)/n → 0. The condition (1) holds. We have χ ≤ 4ζ/Δ = 8(r+2)ζ ≤ 1/50 and ζ ≤ Δ/2. As κ ≤ 1/8 and n ≤ N,

|Ω| ≤ (1+1/μ_0)(Φ/2)·g(Φn) ≤ √ζ·Φn = κn/4 ≤ N/32.

*Proof of (F).* Let V_𝒲 be the union of the V_τ with τ ∈ 𝒲, and let v' be the vector v with all entries outside 𝒲 replaced by 0. The number of unordered pairs of different points of V_𝒲 in classes V_σ, V_τ with σ∼τ is (4n²B(v')-|V_𝒲|)/2. By (2) each of these pairs is deleted, or kept and blue, or kept and green, or kept, of an odd colour i and inside V_∗^i. We have |V_𝒲| = 2n|v'| and Σ_i |V_𝒲∩V_∗^i| = 2n·Σ_τ ω(τ)v'\_τ. So by (U1) and (U3), with g = g(N),

2n²B(v') - n|v'| ≤ 2n(n+m+2g)|v'| + 2n(n+g)·Σ_τ ω(τ)v'\_τ + (2r+5)ρN².

Divide by 2n². As |v'| ≤ Φ/2 and ω ≤ r, B(v') is at most Σ (1+μ+ω(τ))v'\_τ plus

(r+2)(Φ/2)g/n + Φ/(4n) + (r+2.5)ρΦ² ≤ η/2 + η/3 < η. This is (F). ∎

### 3.3 The reduced graph

Apply the regularity lemma to the r+2 graphs of the kept edges of one colour on V\Ω, and to the classes V_τ\Ω. Let M be the common size of the K clusters. So k_0 ≤ K ≤ K_0, KM ≤ N and KM ≥ (1-ζ)(N-N/32) ≥ 0.96N.

A pair of clusters in V_σ and V_τ with σ∼τ (σ = τ is allowed) is *good* if it is ζ-regular in all r+2 graphs and at least half of its pairs of points are kept edges. A pair that is not good for the second reason contains more than M²/2 ≥ 0.46N²/K² deleted edges. So there are at most (2r+5)ρK²/0.46 ≤ (5r+11)ρK² ≤ ζK² such pairs. So all but at most 2ζK² pairs of clusters in classes V_σ, V_τ with σ∼τ are good. Throw away all clusters that are in more than 2√ζ·K pairs that are not good. These are at most 2√ζ·K clusters. Let 𝒜 be the set of the other clusters.

For X ⊆ 𝒜 let ‖X‖ = M/n times the number of clusters in X, the *measure* of X. As KM/n ≤ Φ, we have:

- **(R1)** The points in no cluster of 𝒜 are at most (√ζ+ζ+2√ζ)Φn ≤ κn points in total.
- **(R2)** Let A ∈ 𝒜 lie in V_σ. The clusters A' ∈ 𝒜 in classes V_τ with τ∼σ such that AA' is not a good pair, together with A itself, have measure at most 2√ζ·Φ+Φ/k_0 ≤ κ.

We give a good pair every colour in which it has density at least Δ = 1/(2r+4). As half of the pairs of points are kept, it gets at least one colour. By (2) we have:

- **(R3)** If τ is a point of the cube and σ∼τ, then a good pair between V_σ and V_τ has only the colours blue and green (one of them or both).

For blue and for green consider the graph on 𝒜 whose edges are the good pairs with this colour. For a connected component Y of it let ν(Y) be M/n times the largest value of a fractional matching of Y. Put c_blue = 1 and c_green = μ.

- **(R4)** ν(Y) ≤ c_α+κ for every component Y of colour α, where α is blue or green.

*Proof of (R4).* By (Q2) and (Q1) there is a path in V\Ω of kept edges of colour α with at least 2ν(Y)n-10χKM edges. Here 10χKM ≤ 80(r+2)ζΦn ≤ 4√ζ·Φn = κn, as √ζ ≤ 1/(20(r+2)). By (U2) the path has fewer than 2c_α·n edges. So 2ν(Y)-κ ≤ 2c_α. ∎

*Greedy matchings.* Let X, X' ⊆ 𝒜 be disjoint sets such that the clusters of X lie in classes that are ∼ to all classes of clusters of X', and let all good pairs between X and X' have a colour α. Take a maximal matching of such pairs. If a cluster A ∈ X is not matched, then it forms no good pair with an unmatched cluster of X'. So by (R2):

(3) The matching covers a set of the same measure in X and X', and this measure is at least min(‖X‖,‖X'‖)-κ.

In the same way, if all good pairs inside X ⊆ V_τ have the colour α, then a maximal matching inside X covers all of X up to measure κ. A matching that covers a set of clusters of measure t is a fractional matching with (M/n)·Σf(e) = t/2.

### 3.4 Proof of (J)

The argument is the one of [L], Section 3.4, with green in place of the odd colour there, and with the bounds 1 and μ in (R4). We write it out in full.

Let τ be a point of the cube with v_τ > (1+μ)/2+η. Let T be the set of clusters of 𝒜 in V_τ, and U the set of clusters of 𝒜 in the other classes V_σ with σ∼τ. Put t = ‖T‖ and u = ‖U‖. By (R3) all good pairs inside T and between T and U are blue or green (or both). Good pairs inside U may have other colours, and we do not use them. By (R1) t ≥ 2v_τ-κ > 1+μ+2η-κ, and so

(4) t > 1+μ+15κ, as η ≥ 8κ.

**(a) One colour connects T.** *There is a colour α (blue or green) with a component Y that contains T up to a set of measure at most 4κ.*

Suppose that no blue component has this property. The blue components divide T into sets of measure less than t-4κ. We choose a union X of some of these sets such that ‖X‖ > 2κ and ‖T\X‖ > 2κ. If one of the sets has measure more than 2κ, take it as X. If not, add sets until the measure is larger than 2κ; then it is at most 4κ, and t-4κ > 2κ by (4). There is no blue pair between X and T\X. So all good pairs between X and T\X are green. By (R2) any two clusters of X have a common green neighbour in T\X, and any two clusters of T\X have one in X. Also some cluster of X has a green neighbour in T\X. So T lies in one green component.

Let T' = T∩Y and t' = ‖T'‖ ≥ t-4κ, and let β be the other one of the two colours.

**(b) The cover.** Apply (Q2) to Y with the edges of colour α. Let Y_1, Y_½, Y_0 be the sets of clusters of Y where f∗ is 1, 1/2, 0. There is no α-pair inside Y_0 or between Y_0 and Y_½. Let t_1, t_½, t_0 be the measures of the parts of T' in Y_1, Y_½, Y_0, let u_1, u_½, u_0 be the same for U∩Y, and let u_out = ‖U\Y‖. So t' = t_1+t_½+t_0, u = u_1+u_½+u_0+u_out, and by (R4)

(5) (t_1+u_1) + (t_½+u_½)/2 ≤ ν(Y) ≤ c_α+κ.

Let T_½ = T'∩Y_½, T_0 = T'∩Y_0, U_½ = U∩Y_½, and let Z = (U∩Y_0)∪(U\Y), with measure q = u_0+u_out. There is no α-pair between Y and U\Y. So the following good pairs do not have the colour α, and so they have the colour β: the pairs inside T_0, the pairs between T_0 and T_½∪Z∪U_½, and the pairs between T_½ and Z.

**(c) A connected matching of colour β.** *There is a component Y' of colour β with*

(6) ν(Y') ≥ min(t_½,q) + min(t_0, (t_0+|t_½-q|+u_½)/2) - 4κ,

*or the right side of (6) is at most 0.*

*First case: t_0 ≤ 2κ.* The right side is at most min(t_½,q)-2κ. If min(t_½,q) ≤ 2κ, it is at most 0. Otherwise T_½∪Z lies in one component of colour β by (R2), and by (3) it has a matching with ν ≥ min(t_½,q)-κ.

*Second case: t_0 > 2κ.* Any two clusters of T_0 have a common β-neighbour in T_0, and every cluster of T_½∪Z∪U_½ has a β-neighbour in T_0. So all these sets lie in one component of colour β. Match T_½ with Z. By (3) the covered measure on each side is some d with min(t_½,q)-κ ≤ d ≤ min(t_½,q). The clusters of T_½∪Z that are left over and those of U_½ form a set X with ‖X‖ ≥ |t_½-q|+u_½. Match X with T_0; let d' ≥ min(‖X‖,t_0)-κ be the covered measure on each side. If ‖X‖ ≥ t_0, we have ν(Y') ≥ d+d' ≥ min(t_½,q)+t_0-2κ. If ‖X‖ < t_0, match the rest of T_0 inside itself, up to κ. Then ν(Y') ≥ d+d'+(t_0-d'-κ)/2 = d+(t_0+d'-κ)/2 ≥ min(t_½,q)+(t_0+‖X‖)/2-2κ. This proves (6).

**(d) The three cases.** By (R4) ν(Y') ≤ c_β+κ. So in all cases the sum of the two minima in (6) is at most c_β+5κ.

- *The second minimum is t_0, and q ≥ t_½.* Then t_½+t_0 ≤ c_β+5κ, and t_1 ≤ c_α+κ by (5). So t' ≤ 1+μ+6κ and t ≤ 1+μ+10κ. This contradicts (4).
- *The second minimum is t_0, and q < t_½.* Then q+t_0 ≤ c_β+5κ. By (5) t_1+u_1+t_½+u_½ ≤ 2c_α+2κ. So t'+u ≤ 2c_α+c_β+7κ.
- *The second minimum is the other term.* As 2·min(t_½,q)+|t_½-q| = t_½+q, we get t_½+q+t_0+u_½ ≤ 2c_β+10κ. By (5) t_1+u_1 ≤ c_α+κ. So t'+u ≤ c_α+2c_β+11κ.

As μ ≤ 1, both 2c_α+c_β and c_α+2c_β are at most 2+μ. So t+u ≤ t'+4κ+u ≤ 2+μ+15κ, and by (R1) v[τ] ≤ (t+u+κ)/2 ≤ 1+μ/2+8κ ≤ 1+μ/2+η. This is (J), and Lemma 1 is proved. ∎

**The exact form.** *If v satisfies the conditions for μ with error η, then x = v/(1+2η) satisfies (J) with error 0 and (F) with error η.* The threshold and the right side in (J) are at least 1/2, so multiplying them by 1+2η adds at least η. If x_τ > (1+μ)/2, then v_τ > (1+μ)/2+η, so v[τ] ≤ 1+μ/2+η and x[τ] ≤ 1+μ/2. For (F) divide by (1+2η)²; the linear part becomes at most the linear part for x, and η does not grow.

## 4. The light lemma

Let 0 < μ ≤ 1 and λ = 2+μ. For x ≥ 0 put

F_μ(x) = B(x) - Σ_τ (1+μ+ω(τ))x_τ, H_μ(x) = Σ_τ (3+2μ+ω(τ))x_τ - B(x). So λ·|x| = H_μ(x)+F_μ(x).

**Lemma 2.** Let D ⊆ {0,1}^r, and let x ≥ 0 be a vector with x_τ = 0 unless Q(τ) ⊆ D, and with x_τ ≤ 1 if ω(τ) = 0. Then H_μ(x) ≤ (λ²/2)·|D|. So |x| ≤ (λ/2)·|D| + F_μ(x)/λ.

There is no bound for the entries at edges of the cube and at big words.

*Proof.* **Step 0: the cubes of the big words become disjoint.** Let σ ≠ τ be big words with σ∼τ, x_σ > 0 and x_τ > 0. Move weight from one of them to the other, so that x_σ+x_τ does not change. The quadratic part of B on this line has the coefficient 1+1-2 = 0, so H_μ is an affine function on it. So we can move in one of the two directions until one of the two entries is 0, and H_μ does not get smaller. The other entries do not change. The number of big words with positive entry falls. At the end the cubes Q(σ) of the big words σ with x_σ > 0 are pairwise disjoint. These σ are called the big words *of x*.

**Step 1: splitting H_μ.** For w ∈ D let S_w be the sum of x_e over the edges e of the cube at w. If x_e > 0, both ends of e are in D. Two different edges e∼e' share exactly one point. So Σ_{w∈D} S_w² is the part of B(x) that contains only edges, plus Σ_e x_e². Give half of the linear term (4+2μ)x_e and half of x_e² to each of the two ends of e. Then the part of H_μ(x) that contains only points and edges of the cube is Σ_{w∈D} ψ_w, where

(7) ψ_w = (3+2μ)x_w - x_w² - 2x_w·S_w + λ·S_w - S_w² + ½·Σ_e x_e² (the last sum is over the edges e at w).

As Σ_e x_e² ≤ S_w²,

(8) ψ_w ≤ (3+2μ)x_w - x_w² - 2x_w·S_w + λ·S_w - S_w²/2 = x_w² - x_w + λ·b_w - b_w²/2, where b_w = 2x_w+S_w.

(Put S_w = b_w-2x_w. The coefficient of x_w is 3+2μ-2λ = -1, the terms x_w·b_w cancel, and the coefficient of x_w² is -1+4-2 = 1.)

**Step 2: big words.** For a big word σ of x let h(σ) be the sum of all x_w with w ∈ Q(σ) and all x_e with edges e∼σ. Every edge e∼σ has an end in Q(σ). If we give half of x_e to each end in Q(σ), we get h(σ) ≥ Σ_{w∈Q(σ)} b_w/2. Let ω = ω(σ) and γ_ω = 3+2μ+ω. For a real number c₀ we write (c₀)₊ = max(c₀,0). The terms of H_μ(x) that contain x_σ are

(3+2μ+ω)x_σ - x_σ² - 2x_σ·h(σ) ≤ ((γ_ω/2-h(σ))₊)².

Here γ_ω/2-h(σ) is at most the sum of the 2^ω numbers (γ_ω/2^{ω+1}-b_w/2)₊. By the Cauchy–Schwarz inequality the last square is at most

2^ω·Σ_{w∈Q(σ)} ((γ_ω/2^{ω+1}-b_w/2)₊)² = Σ_{w∈Q(σ)} ((γ_ω/2^{ω/2+1} - 2^{ω/2}·b_w/2)₊)² ≤ Σ_{w∈Q(σ)} ((γ-b_w)₊)², where γ = (5+2μ)/4.

In the last step we used 2^{ω/2} ≥ 2 and γ_ω/2^{ω/2+1} ≤ γ for ω ≥ 2. For ω = 2 this is an equality, and γ_{ω+1}/γ_ω = 1+1/γ_ω < 6/5 < √2.

**Step 3: one point of the cube.** Each w ∈ D is in at most one cube Q(σ) of a big word of x. So it is enough to prove for each w ∈ D

(9) ψ_w ≤ λ²/2 and ψ_w + ((γ-b_w)₊)² ≤ λ²/2.

As 0 ≤ x_w ≤ 1, x_w²-x_w ≤ 0. So by (8) ψ_w ≤ λb_w-b_w²/2 ≤ λ²/2. This is the first inequality, and the second one if b_w ≥ γ. Let 0 ≤ b_w < γ. As 2γ = λ+1/2, (8) gives

ψ_w + (γ-b_w)² ≤ λb_w - b_w²/2 + γ² - 2γb_w + b_w² = γ² + (b_w²-b_w)/2.

This is a convex function of b_w. So it is at most the larger one of its values γ² at 0 and γ²+(γ²-γ)/2 at γ. As γ > 1, this is the second one, and

λ²/2 - γ² - (γ²-γ)/2 = (2λ-1)²/32 > 0. (Put γ = (2λ+1)/4.)

This proves (9). The sum over D gives H_μ(x) ≤ (λ²/2)|D|. The last statement follows from λ|x| = H_μ(x)+F_μ(x). ∎

## 5. Proof of the Theorem

The lower bound was proved in Section 1. For the upper bound we may assume ε ≤ 1. Let Φ = 2^{r+2} as in Lemma 1.

*The constants.* Take η = ε/(8Φ), then ρ = ρ_0 from Lemma 1 for r and η, then C = ⌈s/2⌉ with s from ρ, and then n0 ≥ n_1 with n_1 from Lemma 1 and εn0 ≥ 2. (So C does not depend on μ_0.)

Let n ≥ n0, μ_0·n ≤ m ≤ n and C ≤ l_i ≤ n, and put N = 2^r(2n+m)+⌊εn⌋. Then n ≤ N ≤ (3·2^r+1)n ≤ Φn. Suppose that there is a colouring of the edges of K_N without the required cycles. Let μ = m/n and λ = 2+μ. By Lemma 1 the profile v satisfies the conditions for μ with error η. Let x = v/(1+2η). So x satisfies (J) exactly and (F) with error η.

*Removing the large entries.* We start with D = {0,1}^r. As long as there is a point τ ∈ D of the cube with x_τ > (1+μ)/2, we do the following: we delete all words σ∼τ with Q(σ) ⊆ D (τ is one of them), and replace D by D\{τ}. A word σ with Q(σ) ⊆ D is not deleted if and only if τ ∉ Q(σ). So at every time the words that are left are exactly the words σ with Q(σ) ⊆ D, for the present set D. By (J) the sum of the entries deleted in one step is at most x[τ] ≤ 1+μ/2 = λ/2.

Let D be the final set, and let x' be the vector of the entries that are left at the end, with 0 at all other words. Then x'\_τ ≤ (1+μ)/2 ≤ 1 for all points τ of the cube. By (F) for the set of all σ with Q(σ) ⊆ D we have F_μ(x') ≤ η. So by Lemma 2 |x'| ≤ (λ/2)|D|+η/λ. Together

|x| ≤ (λ/2)·2^r + η/λ ≤ 2^r·(1+μ/2) + η/2.

As N = 2n|v| = 2n(1+2η)|x| and 2^r(2n+m) ≤ Φn and 1+2η ≤ 2,

N ≤ (1+2η)(2^r(2n+m)+ηn) ≤ 2^r(2n+m) + 2ηΦn + 2ηn.

As 2 ≤ Φ, the last two terms are at most 3ηΦn = 3εn/8. So ⌊εn⌋ ≤ 3εn/8. But ⌊εn⌋ > εn-1 ≥ εn/2, as εn ≥ 2. This is a contradiction. So R ≤ N ≤ 2^r(2n+m)+εn. ∎

## 6. Remarks and status

*Condition (J) is needed.* For μ = 1 and r = 1 the vector with the entries 1.5, 1.5 and 0.43 at the words 0, 1 and ∗ satisfies (F) with error 0, but its sum is 3.43 > 3. It violates (J).

*Where the proof stops for longer odd cycles.* Let l = max l_i = θn with θ > 1. Then the coefficient 1+μ+ω(τ) in (F) becomes 1+μ+θω(τ). Let μ = 1, r = 1, and let v have the entries 1, 1 and z at the words 0, 1 and ∗, where z > 0 is the root of z² + (2-θ)z = 2. For θ > 1 we have z > 1. If θ is close to 1, this vector satisfies this form of (F) for every set 𝒲, and it satisfies (J), but |v| = 2+z > 3. So a new condition for edges of the cube would be needed. For r = 1 the formula is still true for such θ, by the known results.

*Many extremal vectors.* The bound |x| ≤ 2^r(1+μ/2) is attained by different vectors. One has the entry 1+μ/2 at every point of the cube. For r = 1 another one has the entry 2+μ at the word ∗. It comes from the inequalities and we do not know a colouring for it. An exact result would need a study of all vectors with equality.

- **The method.** The description of a colouring by subcubes of {0,1}^r with sizes as weights, and the idea of moving weight between two words, are due to M. Jenssen and J. Skokan (Exact Ramsey numbers of odd cycles via nonlinear optimisation, arXiv 1608.05705). Connected matchings in the reduced graph are due to T. Łuczak.
- **Used without proof here:** the regularity lemma as quoted in [L], Section 3.1; the statements (Q1) and (Q2), which are proved in [L], Section 3.1; and Lemmas 1 and 4 of [E], Section 2, which are proved there. The proofs of these two lemmas and the applications here use the theorem of Erdős–Gallai and two lemmas of the page proof-cycles-odd-exact.md, and the proof of (Q2) uses König's theorem. If one of these pages has an error in the parts used, then this page has it too.

**What was checked.** The program code/cycles_two_even.py checks, in exact arithmetic, the inequality (9) and the bound (8) on grids and random values, the algebraic identities behind them, the splitting (7), and Steps 0 and 2 of Lemma 2 on random vectors. It searches for vectors that violate Lemma 2, for r ≤ 3, and found none; the largest value found is equality. It goes through the three cases in Section 3.4, with their losses, for all covers on a grid. It also tests the inequality (6) and the conclusion of (J) without losses on small graphs whose points stand for sets of the same measure. It checks the numerical inequalities between the constants, the vectors in this section, and the constructions of Section 1 for small cases. It does not test Lemma 1 as a whole, the regularity lemma, or the statements (Q1) and (Q2). These tests are not part of the proof, and the small cases are far below the range of the Theorem. For r = 0 and r = 1 the result agrees with the known values named in Section 1. For r ≥ 2 we know of no independent result to compare with.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.

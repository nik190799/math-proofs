# Ramsey numbers of one long even cycle and several long odd cycles

## 1. Results

Graphs are finite and simple. C_q is the cycle with q edges. R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) is the least N such that every colouring of the edges of the complete graph K_N with the colours 0, 1, ..., r contains a C_{2n} with all edges of colour 0, or for some i ≥ 1 a C_{2l_i+1} with all edges of colour i. Colour 0 is called **blue**; the colours 1, ..., r are the *odd colours*.

**Theorem 1 (exact value).** For r ≥ 1 put C0(r) = r²·2^{3r+36} and n0(r) = 2^{12r+136}.

(i) R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) = 2^r·(2n-1) + 1 for all n ≥ n0(r) and all integers l_1, ..., l_r with C0(r) ≤ l_i ≤ (1+1/20)n.

(ii) There is an absolute constant n∗ (it does not depend on r) such that the same holds for all n ≥ max{n0(r), n∗} and all l_i with C0(r) ≤ l_i ≤ (1+1/12)n.

**Theorem 2 (asymptotic bound).** Let r ≥ 1, 0 < ε ≤ 1, ρ = ε/((4r+5)·4^{r+3}) and Λ = ln(1/ρ). Then

R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) ≤ (1+ε)·2^{r+1}·n

for all n ≥ 2^{11}·Λ²/(ερ³) and all l_1, ..., l_r with 5Λ/(2ρ) ≤ l_i ≤ n.

**The constants.** In Theorem 1(i) all constants are explicit. In (ii) only n∗ is not: it comes from a quoted theorem on 2-coloured graphs of large minimum degree, whose proof gives no value. The range of the l_i does not shrink when r grows. In Theorem 2 everything is explicit. In both theorems the lower bound for the l_i does not depend on n. So the odd cycles may be much shorter than the even one.

**What was known.** For r = 1 the Ramsey numbers of all pairs of cycles are classical (Faudree and Schelp, Rosta). For r = 2 the asymptotic value is due to Figaj and Łuczak and the exact value to Ferguson, for large n (lengths proportional to n). For every r and *fixed* odd lengths 2l_i+1 > 2^i the formula of Theorem 1 was proved for all sufficiently large n by P. Allen, G. Brightwell and J. Skokan (Ramsey-goodness—and otherwise, Combinatorica 33, 2013, arXiv 1010.5079, Corollary 26). There n has to be large depending on the l_i. So Theorem 1 is of interest mainly for r ≥ 3 and odd cycles whose lengths grow with n, and for its explicit range. See Section 9.

**The lower bound.** Let n ≥ 2 and l_i ≥ 1. Start with K_{2n-1}, all edges blue. For i = 1, ..., r take two disjoint copies of the coloured graph we have, and give colour i to all edges between the copies. At the end there are 2^r·(2n-1) points. The blue components have 2n-1 points, so there is no blue C_{2n}. Every odd colour is bipartite, so it contains no odd cycle. So R ≥ 2^r·(2n-1) + 1 always. In particular the factor 2^{r+1} in Theorem 2 is best possible.

**The formula fails for longer odd cycles.** Let l = max l_i, say l = l_1. Take a set A of 2l points with all edges inside A of colour 1, and a set B of n-1 further points. All edges that meet B are blue. There is no C_{2l+1} of colour 1, because colour 1 has only 2l non-isolated points. Every blue edge has an end in B. In a C_{2n} every set of points that meets all edges has at least n points, and |B| = n-1. So there is no blue C_{2n}. Now double as above with the colours 2, ..., r. The new colours are bipartite, and the components of the colours 0 and 1 do not grow. So

(1) R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) ≥ 2^{r-1}·(2l+n-1) + 1, l = max l_i.

This is larger than 2^r·(2n-1) + 1 if and only if 2l+n-1 > 4n-2, that is, 2l ≥ 3n. So the formula of Theorem 1 is false as soon as max l_i ≥ 1.5n, for every r. For (1+1/12)n < max l_i < 1.5n the proof on this page gives nothing; see the page [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md), where the constants are not explicit.

Two or more even colours are not covered by this page; see [proof-cycles-two-even.md](proof-cycles-two-even.md) and [proof-cycles-several-even.md](proof-cycles-several-even.md).

**What is left** is the upper bound in both theorems.

**Quoted theorems.**

- **Erdős–Gallai.** A graph with h ≥ 1 points and more than (q-1)h/2 edges contains a path with q edges (q ≥ 1).
- **Dirac.** A graph with h ≥ 3 points and all degrees at least h/2 has a Hamilton cycle.
- **Jackson.** Let G be a bipartite graph with sides A and B, 2 ≤ |A| ≤ k and |B| ≤ 2k-2, where every point of A has degree at least k. Then G contains a cycle with 2|A| edges. (B. Jackson, Cycles in bipartite graphs, 1981; quoted as Theorem 3.9 in arXiv 1906.02854.)

Only for part (ii) of Theorem 1 we also use:

- **Balogh, Kostochka, Lavrov and Liu.** There is an absolute constant n_1 such that for every graph G with u = 3t+h > n_1 points (h ∈ {0,1,2}) and all degrees at least (3u-1)/4, every colouring of the edges of G with two colours contains a cycle with at least 2t+h edges, all of one colour. (Monochromatic paths and cycles in 2-edge-coloured graphs with large minimum degree, arXiv 1906.02854, Theorem 2.2.)

We also use two lemmas of the companion page [proof-cycles-odd-exact.md](proof-cycles-odd-exact.md), called [OE] here, where they are proved in full: Lemma 1, and parts (i) and (ii) of the proof of Lemma 2 (and so Lemma 2 itself). They are stated in Section 2. Everything else is proved here, also the statements for bipartite graphs, which are not in [OE].

**Plan.** We delete few edges of each colour, so that every colour splits into parts in which long paths can be closed to cycles of exactly the forbidden length (Section 2). The positions of a point in the odd colours give a word in {0,1,∗}^r, that is, a subcube of {0,1}^r. The sizes of the classes of points with the same word satisfy a quadratic inequality, and this bounds their sum (Sections 3 and 4). This gives Theorem 2. For Theorem 1 we show that near equality almost all points lie in 2^r classes of about 2n points, which are almost completely blue (Sections 5 and 6), and then remove all errors (Section 7).

## 2. Parts, and paths of one exact length

Let H be a graph on a set W of h points. As in [OE], for X, Y ⊆ W let E(X,Y) be the number of ordered pairs (u,v) such that uv is an edge of H and exactly one of the statements "u ∈ X", "v ∈ Y" is true. H is **ρ-mixing** if E(X,Y) ≥ ρz(2h-z) for all X, Y ⊆ W, where z = |X|+|Y|. No bipartite graph is ρ-mixing.

A *bipartite* graph H is **ρ-bimixing** if

(2) e(X, W\X) ≥ ρ·|X|·(h-|X|) for all X ⊆ W,

where e(X, W\X) is the number of edges with one end in X and one in W\X. With X = {v} this says that all degrees are at least ρ(h-1). A graph with one point is ρ-bimixing.

**[OE], Lemma 1.** Let G be a graph on N points and 0 < ρ < 1. One can delete at most 2ρN² edges and split the set of points into parts, so that no remaining edge joins two parts, and the remaining graph on each part is bipartite or ρ-mixing.

**Lemma 1 (the same for blue).** Let G be a graph on N points and 0 < ρ < 1. One can delete at most 2.5ρN² edges and split the set of points into parts, so that no remaining edge joins two parts, and the remaining graph on each part is ρ-mixing, or bipartite and ρ-bimixing.

*Proof.* Apply [OE], Lemma 1. As long as there is a bipartite part W with a set X ⊆ W that violates (2), delete all edges between X and W\X and replace W by X and W\X. For such an X the right side of (2) is positive, so X ≠ ∅ and X ≠ W, and both new parts are smaller than W. They are again bipartite, and the parts that are ρ-mixing are never changed. So the process stops. Each step deletes fewer than ρ|X||W\X| edges. The |X||W\X| pairs of points between X and W\X lie in one part before the step and never again. So all steps together delete at most ρN²/2 edges. ∎

**Notation.** From now on 0 < ρ ≤ 1/250, Λ = ln(1/ρ), s = ⌊5Λ/ρ⌋, and p is the **even** one of the two numbers s, s+1. For h ≥ 1 let

q(h) = ⌈(4/ρ²)·ln(h²p)⌉, g(h) = (p-1)·q(h).

So Λ > 5.52. The numbers s and p depend on ρ only, g(h) does not decrease when h grows, and for fixed ρ it grows only like ln h. (In [OE] the same is defined with s instead of p. As p ≥ s, our q(h) and g(h) are at least as large, so g(h) ≤ h implies the condition needed there.)

For a graph H with h points put θ = ρ²/4, and for a set X of points let Γ(X) be the set of all points with at least θh neighbours in X. If X ⊆ X', then Γ(X) ⊆ Γ(X').

**[OE], proof of Lemma 2, parts (i) and (ii).** Let H be ρ-mixing with h points and g(h) ≤ h. For every point a there is a set S ⊆ N(a) such that for the sets X_1 = S, X_{i+1} = Γ(X_i) we have: X_j is the set of all points, for every j ≥ s. (N(a) is the set of neighbours of a. The proof there does not use the size of g(h).)

**Lemma 2 (growth in a bimixing graph).** Let H be bipartite and ρ-bimixing, with sides A and B, h points and g(h) ≤ h. For every point a there is a set S ⊆ N(a) such that for X_1 = S, X_{i+1} = Γ(X_i) we have: for every j ≥ s, X_j is the full side that contains a if j is even, and the full other side if j is odd.

*Proof.* By symmetry let a ∈ A. As p ≥ s ≥ 5·5.52·250 - 1 and q(h) ≥ 4·250²·ln p, h ≥ g(h) is larger than 10^9. So (h-1)² ≥ 0.998h² and ρ(h-1) ≥ 0.99ρh.

*(i) Start.* N(a) ⊆ B has at least ρ(h-1) points, and each has at least ρ(h-1) neighbours, all in A. So there are at least ρ²(h-1)² ≥ 0.998ρ²h² edges between N(a) and A. As long as possible, delete points of N(a) or A with fewer than θh remaining neighbours. This destroys at most θh(|N(a)|+|A|) ≤ θh·h = ρ²h²/4 edges. So at least 0.74ρ²h² edges are left, and we have nonempty sets S ⊆ N(a) and T ⊆ A with S ⊆ Γ(T), T ⊆ Γ(S) and |S||T| ≥ 0.74ρ²h². So |S|+|T| ≥ 2√0.74·ρh ≥ 1.72ρh.

Put X_1 = S and X_{i+1} = Γ(X_i). A point with a neighbour in B lies in A, and the other way round. So X_i ⊆ B for odd i and X_i ⊆ A for even i. We have X_2 ⊇ T, X_3 ⊇ Γ(T) ⊇ S = X_1, and as Γ is monotone, X_{i+2} ⊇ X_i for all i ≥ 1.

*(ii) Growth.* Let Z_i = X_i ∪ X_{i+1} and z_i = |Z_i|. The union is disjoint, so z_{i+1} - z_i = |X_{i+2}| - |X_i| = |X_{i+2} \ X_i| ≥ 0, and z_i ≥ z_1 ≥ 1.72ρh. We count the edges between Z_i and its complement by their ends v outside Z_i. If v is on the side of X_{i+1}, then its neighbours in Z_i lie in X_i. As v ∉ X_{i+1} = Γ(X_i), there are fewer than θh of them. If v is on the side of X_i, then its neighbours in Z_i lie in X_{i+1}. There are fewer than θh of them if v ∉ X_{i+2}, and at most h otherwise. So by (2)

ρz_i(h-z_i) ≤ θh(h-z_i) + h·|X_{i+2} \ X_i|.

As θh = ρ·(ρh)/4 ≤ ρz_i/6.88 ≤ ρz_i/6, we get

(3) z_{i+1} - z_i ≥ (5ρ/(6h))·z_i·(h-z_i).

Put x = 5ρ/12. As long as z_i ≤ h/2, z grows by a factor of at least 1+x in each step. So z_i ≥ h/2 for i = 1+α, where α = ⌈ln(1/(3.44ρ))/ln(1+x)⌉. From then on h-z shrinks by a factor of at most 1-x ≤ e^{-x} in each step. So h-z_i ≤ ρh/3 for i = 1+α+β, where β = ⌈(1/x)·ln(3/(2ρ))⌉. For this i, each point v on the side opposite to X_i has at least ρ(h-1) neighbours, and at most ρh/3 of them are not in X_i. So v has at least 0.65ρh ≥ θh neighbours in X_i. So X_{i+1} is a full side. A point on the other side has all its at least ρ(h-1) ≥ θh neighbours in X_{i+1}, so X_{i+2} is a full side too, and so on. So X_j is a full side for all j ≥ i+1 = 2+α+β.

*Number of steps.* We have 1/ln(1+x) ≤ 1/x + 1/2, ln 3.44 > 1.2 and ln(3/2) < 0.41. So

2+α+β ≤ 4 + (12/(5ρ) + 1/2)(Λ-1.2) + (12/(5ρ))(Λ+0.41) ≤ 4.8Λ/ρ + Λ/2 + 3.4 - 1.8/ρ ≤ 5Λ/ρ - 1 < s.

The last but one inequality says Λ/2 + 4.4 ≤ 0.2Λ/ρ + 1.8/ρ, and it holds as 1/ρ ≥ 250. ∎

**Lemma 3 (paths with exactly p edges).** Let H be a graph with h points and g(h) ≤ h, and let H be ρ-mixing, or bipartite and ρ-bimixing. Then there is a set R of g(h) points such that any two points a ≠ b outside R, which in the bipartite case lie on the same side, are joined by a path with **exactly p edges** and with all inner points in R.

*Proof.* For each point a take the sets X_i^a = X_i of [OE] or of Lemma 2. As p ≥ s and p is even, X_p^a is the set of all points in the mixing case, and the full side containing a in the bipartite case. Choose disjoint sets R_1, ..., R_{p-1} of q = q(h) points each at random (uniformly). Let 1 ≤ i ≤ p-1, let a be a point and v ∈ X_{i+1}^a = Γ(X_i^a). The set N(v)∩X_i^a has at least θh points, so R_i misses it with probability at most (1-θ)^q ≤ e^{-θq} ≤ 1/(h²p). There are at most h²(p-1) triples (i,a,v). So for some choice all these sets are hit. Let R be the union of the R_i.

Let a ≠ b be as in the lemma. Then b ∈ X_p^a, so b has a neighbour x_{p-1} in X_{p-1}^a ∩ R_{p-1}. This point has a neighbour x_{p-2} in X_{p-2}^a ∩ R_{p-2}, and so on down to x_1 ∈ X_1^a ∩ R_1 ⊆ N(a). The R_i are disjoint and do not contain a and b. So a x_1 ... x_{p-1} b is a path with p edges. ∎

For the odd colours we need paths with an odd total length. For them we use [OE], Lemma 2: *if H is ρ-mixing with h points and g(h) ≤ h, there is a set R of at most g(h) points such that any two points a ≠ b outside R are joined by a path with exactly s edges and with all inner points in R.* (This also follows from the proof of Lemma 3, with s in place of p.)

**Lemma 4 (no long paths).** Let H be a graph with h points.

(a) Let H be ρ-mixing, or bipartite and ρ-bimixing, without a C_{2n}, where 2n ≥ p+2 and n ≥ g(h). Then there is a set R of at most g(h) points such that H-R has no path with 2n edges. If h ≤ 2n, we can take R = ∅.

(b) Let H be ρ-mixing without a C_{2l+1}, and let L ≥ l be an integer with 2l ≥ s and L ≥ g(h). Then there is a set R of at most g(h) points such that H-R has no path with 2L+1 edges. If h ≤ 2L+1, we can take R = ∅.

(c) In case (a) every set F of points spans at most (n+g(h))·|F| edges of H, and in case (b) at most (L+g(h))·|F|.

*Proof.* (a) A path with 2n edges has 2n+1 points, so R = ∅ is possible if h ≤ 2n. Let h > 2n. Then g(h) ≤ n < h. Take R from Lemma 3. Suppose H-R has a path with 2n edges. Take a subpath with 2n-p ≥ 2 edges. This number is even, so in the bipartite case its ends lie on the same side. By Lemma 3 they are joined by a path with p edges whose inner points are in R. Together this is a C_{2n}, a contradiction.

(b) The case h ≤ 2L+1 is clear. Let h > 2L+1. Then g(h) ≤ L < h. Take R from [OE], Lemma 2. A path with 2L+1 edges in H-R has a subpath with 2l+1-s ≥ 1 edges. Close it with s edges through R. This is a C_{2l+1}, a contradiction.

(c) At most |R||F| ≤ g(h)|F| of the edges inside F meet R. By Erdős–Gallai, F\R spans at most (2n-1)|F|/2 edges in case (a), and at most L|F| in case (b). ∎

## 3. The profile of a colouring

**Words and subcubes.** For τ ∈ {0,1,∗}^r let ω(τ) be the number of stars of τ, its *weight*, and let Q(τ) be the subcube of all points of {0,1}^r that agree with τ in all places without a star. It has 2^{ω(τ)} points. Two words σ, τ are *distinguishable* if {σ_i,τ_i} = {0,1} for some i, that is, if Q(σ)∩Q(τ) = ∅. Otherwise we write σ∼τ; so σ∼σ. For real vectors x, y with index set {0,1,∗}^r put |x| = Σ|x_τ| and

Q(x,y) = Σ_{σ∼τ} x_σ·y_τ (ordered pairs), Q(x) = Q(x,x), F(x) = Q(x) - Σ (ω(τ)+1)x_τ, H(x) = Σ (ω(τ)+3)x_τ - Q(x).

For x ≥ 0 we have H(x) = 2|x| - F(x). We call x *capped* if x ≥ 0 and x_τ ≤ 1 whenever ω(τ) = 0. The 1 in ω(τ)+1 comes from the blue edges, which may lie in every class.

**The setting.** Let the edges of K_N, with set of points V, be coloured with the colours 0, ..., r, without a blue C_{2n} and without a C_{2l_i+1} of colour i, for i = 1, ..., r. Let 0 < ρ ≤ 1/250, g = g(N), and assume

(4) 2n ≥ p+2, g ≤ n, and 2l_i ≥ s for i = 1, ..., r.

Put L = max(n, l_1, ..., l_r), δ = (L-n)/n, m = n+g and M = N/(2m).

Apply Lemma 1 to the blue graph and [OE], Lemma 1, to each odd colour. Edges that are not deleted are called *kept*. Let Del be the set of deleted edges. So

(5) |Del| ≤ (2r+2.5)ρN².

For i = 1, ..., r take a 2-colouring of every bipartite part of colour i. This gives a partition V = V_0^i ∪ V_1^i ∪ V_∗^i, where V_∗^i is the union of the mixing parts of colour i. For τ ∈ {0,1,∗}^r let V_τ be the intersection of the sets V_{τ_i}^i. Let x_τ = |V_τ| and v_τ = x_τ/(2m). So v ≥ 0 and |v| = M. We call v the *profile*.

A kept edge of an odd colour i joins V_0^i to V_1^i, and then its ends lie in distinguishable classes, or it lies inside a mixing part of colour i. By Lemma 4(c), applied in each part (all parts have at most N points, so (4) gives what is needed), every set U of points spans

- at most m|U| kept blue edges, and
- at most (L+g)·|U∩V_∗^i| ≤ (1+δ)m·|U∩V_∗^i| kept edges of colour i inside mixing parts.

Put

β = (4r+5)ρM² + δrM + M/(2m).

*(a) The quadratic inequality.* The number of pairs of points in distinguishable classes is (N²-Q(x))/2. Every other pair is deleted, or kept and blue, or kept and inside a mixing part of an odd colour. As Σ_i |V_∗^i| = Σ_τ ω(τ)x_τ,

N² - N ≤ N² - Q(x) + 2mN + 2(1+δ)m·Σ ω(τ)x_τ + 2|Del|.

Divide by 4m² and use Σ ω(τ)v_τ ≤ rM. This gives **F(v) ≤ β**.

*(b) The cap.* Let ω(τ) = 0. All kept edges inside V_τ are blue, because an odd colour has no kept edge inside V_0^i or inside V_1^i. So x_τ² - x_τ ≤ 2m·x_τ + 2|Del|, that is, v_τ² ≤ v_τ + β. If v_τ > 1, this gives v_τ - 1 ≤ β/v_τ ≤ β. So **v_τ ≤ 1+β if ω(τ) = 0**.

Let y be the vector v with v_τ replaced by min(v_τ,1) for all τ of weight 0. Then y is capped, and

(6) M - 2^r·β ≤ |y| ≤ M and F(y) ≤ (2^r+1)β,

because Q does not grow and the linear term loses at most 2^r·β.

## 4. The compression lemma and Theorem 2

**Lemma 5.** H(x) ≤ 2^{r+1} for every capped x. That is, |x| ≤ 2^r + F(x)/2.

*Proof. Compression.* Call σ *free* in x if x_σ > 0 and not (ω(σ) = 0 and x_σ = 1). Let σ ≠ τ be both free with σ∼τ, and let e_σ, e_τ be the unit vectors. On the line x + t(e_σ-e_τ) the coefficient of t² in Q is 1+1-2 = 0. So H, F and |·| are affine functions of t, as long as the vector is ≥ 0. The capped vectors on this line form a segment with x in its interior. It is bounded, as both coordinates must stay ≥ 0. At each end of it at least one of σ, τ is no longer free, and no other coordinate has changed. Go to one of the two ends at random, with the probabilities that keep the expectation equal to x. Repeat this until no such pair is left. The number of free words falls in each step, so there are at most 3^r steps. The result is a random capped vector Y with finitely many values and

(7) E Y = x, E H(Y) = H(x), and any two different free words of Y are distinguishable.

We call a capped vector with the last property *terminal*.

*Terminal vectors.* Let Y be terminal, let 𝓣 be the set of all τ with ω(τ) = 0 and Y_τ = 1, and 𝓢 the set of free words of Y. We regard 𝓣 as a set of points of the cube. For σ ∈ 𝓢 let D_σ be the number of points of 𝓣 in Q(σ). Different points of the cube are distinguishable, and the cubes Q(σ), σ ∈ 𝓢, are disjoint. So

H(Y) = 2|𝓣| + Σ_{σ∈𝓢} ((ω(σ)+3-2D_σ)Y_σ - Y_σ²), and hence

(8) 2^{r+1} - H(Y) = Σ_{σ∈𝓢} t_σ + 2·(number of points neither in 𝓣 nor in a Q(σ), σ ∈ 𝓢), where t_σ = 2(2^ω-D) - (ω+3-2D)y + y²

with ω = ω(σ), D = D_σ and y = Y_σ > 0. We show that **t_σ ≥ 0**, and that t_σ = 0 only if ω = 1, D = 0 and y = 2.

- ω = 0. Then σ ∉ 𝓣, so D = 0 and 0 < y < 1, and t_σ = (1-y)(2-y) > 0.
- ω = 1 and D = 0. Then t_σ = (2-y)².
- ω = 1 and D = 1. Then t_σ = 2-2y+y² ≥ 1.
- ω = 1 and D = 2. Then t_σ = y² > 0.
- ω ≥ 2 and ω+3-2D ≤ 0. Then t_σ ≥ y² > 0, as D ≤ 2^ω.
- ω ≥ 2 and 0 ≤ D < (ω+3)/2. Then t_σ ≥ 2(2^ω-D) - (ω+3-2D)²/4. This is a concave function of D, so it is at least the smaller of its values at D = 0 and D = (ω+3)/2, which are 2^{ω+1}-(ω+3)²/4 and 2^{ω+1}-(ω+3). For ω = 2 they are 7/4 and 3. If ω grows by 1, then 2^{ω+1} doubles, and (ω+3)² and ω+3 grow by a factor of at most (6/5)² < 2. So both values are positive for all ω ≥ 2.

So H(Y) ≤ 2^{r+1} for every terminal Y, and by (7) H(x) = E H(Y) ≤ 2^{r+1}. ∎

With (6) we get in the setting of Section 3

(9) M ≤ |y| + 2^r·β ≤ 2^r + (2^r+1)β/2 + 2^r·β ≤ 2^r + 2^{r+1}·β.

*Proof of Theorem 2.* Let ρ and Λ be as in the theorem. So ρ ≤ 1/2304, Λ > 7.7, and ρ, s and p depend on r and ε only. Let n ≥ C := 2^{11}·Λ²/(ερ³) and 5Λ/(2ρ) ≤ l_i ≤ n. Then 2l_i ≥ s, 2n ≥ p+2 and n ≥ 2^{r+4}/ε.

*We have g(2^{r+2}·n) ≤ εn/8.* With h = 2^{r+2}·n and X = (4/ρ²)·ln(h²p) we have p ≤ 5Λ/ρ+1 ≤ X, so g(h) ≤ (p-1)(X+1) ≤ pX ≤ (21Λ/ρ³)·ln(h²p). So it is enough that 168Λ·ln(4^{r+2}n²p) ≤ ερ³n. As ln(4^{r+2}n²p)/n decreases with n, we may take n = C, and then this says 168·ln(4^{r+2}C²p) ≤ 2^{11}·Λ. Now 4^{r+2} ≤ 1/ρ and 1/ε ≤ 1/(2304ρ). So ln(4^{r+2}) ≤ Λ, ln p ≤ Λ+ln(5Λ+1), and 2 ln C ≤ 22 ln 2 + 4 ln Λ + 2(Λ-7.7) + 6Λ ≤ 8Λ + 4 ln Λ - 0.1. The sum is at most 10Λ + 4 ln Λ + ln(5Λ+1) ≤ 11.6Λ+0.1 ≤ 12Λ, as (4 ln Λ + ln(5Λ+1))/Λ decreases for Λ ≥ 7.7 and is less than 1.6 there. And 168·12 = 2016 < 2^{11}.

Suppose there is a colouring without the required cycles on N = ⌊(1+ε)·2^{r+1}·n⌋ points. (If there is one on more points, keep only N of them.) Then N ≤ 2^{r+2}·n, so g ≤ εn/8, and (4) holds as p ≥ s. Now L = n, so δ = 0. As m ≥ n, we have M ≤ N/(2n) ≤ 2^{r+1}. So

β ≤ (4r+5)ρ·4^{r+1} + 2^{r+1}/(2n) ≤ ε/16 + ε/16 = ε/8,

and by (9) M ≤ 2^r(1+ε/4). So N = 2mM ≤ (1+ε/8)(1+ε/4)·2^{r+1}·n ≤ (1+ε/2)·2^{r+1}·n. But N > (1+ε)·2^{r+1}·n - 1. So ε·2^r·n < 1, which is false. ∎

## 5. Stability

In this section 0 ≤ γ ≤ 1/12 and 1.58 ≤ W ≤ 1.9 are numbers with

G := (2-W)² - 2γ > 0.

Let F_γ(x) = Q(x) - Σ (1+(1+γ)ω(τ))x_τ. The idea is to count |x| with the factor 2-γ and not 2: put

H_γ(x) = (2-γ)|x| - F_γ(x) = Σ (3-γ+(1+γ)ω(τ))·x_τ - Q(x) for x ≥ 0.

Then a word of weight 1 has the coefficient 4, whatever γ is. Let x° be the vector with x°_τ = 1 for all τ of weight 0 and x°_τ = 0 for all other τ. So H_γ(x°) = (2-γ)·2^r. For a capped x put def(x) = (2-γ)·2^r - H_γ(x).

**Lemma 6 (stability).** Let x be capped with x_τ ≤ W for all τ of weight 1. Then def(x) ≥ 0 and

|x-x°| ≤ √(5·2^r·def(x)) + (40/G+10)·def(x).

So |x-x°| ≤ η as soon as def(x) ≤ min{η²/(20·2^r), Gη/(80+20G)}: this is the explicit form of the stability.

*Proof. Compression.* We compress as in the proof of Lemma 5, but now with the cap W also for words of weight 1. So σ is *free* if x_σ > 0 and σ is not a word of weight 0 with x_σ = 1 or a word of weight 1 with x_σ = W. If σ ≠ τ are free and σ∼τ, then H_γ is affine on the line x + t(e_σ-e_τ), and the same random steps give a random vector Y with finitely many values such that Y has the same caps, E Y = x, E H_γ(Y) = H_γ(x), and any two different free words of Y are distinguishable. So E def(Y) = def(x). We show for every value of Y that def(Y) ≥ 0 and

(10) |Y-x°| ≤ √(5·2^r·def(Y)) + (40/G+10)·def(Y).

The square root is concave. So taking expectations gives the lemma: |x-x°| = |E(Y-x°)| ≤ E|Y-x°|.

*Splitting def(Y) over the points of the cube.* Words of weight 0 are points c of the cube; let p_c = Y_c ∈ [0,1]. Words of weight 1 with positive value are called *edges*; an edge e has the value z_e ∈ (0,W] and two ends. Words σ of weight at least 2 with y_σ = Y_σ > 0 are called *big*. All big words are free. We use:

- Two free words are distinguishable. So the Q(σ), σ big, are disjoint. All edges at a point c have the value W, with at most one exception. If 0 < p_c < 1, then all edges at c have the value W.
- If σ is big, then every edge e∼σ has the value W, and p_c ∈ {0,1} for every c ∈ Q(σ).
- Two different edges e∼e' share exactly one end. An edge e∼σ has one or two ends in Q(σ).

For a point c let y_c = y_σ if c lies in Q(σ) for a big σ, and y_c = 0 otherwise. Put

φ_c = (2-γ) - (3-γ)p_c + p_c² - Σ_e (2z_e - z_e²/2) + 2p_c·Σ_e z_e + 2·Σ_{e,e'} z_e·z_{e'} + 2y_c·p_c + y_c·Σ_e z_e,

where e runs over the edges at c and {e,e'} over the pairs of different edges at c. For e∼σ with σ big, H_γ(Y) contains the product -2y_σz_e, and we give y_σz_e to each end of e in Q(σ). If there is only one such end, half of the product is dropped. So

(11) def(Y) ≥ Σ_c φ_c + Σ_{σ big} ( y_σ² - (3-γ+(1+γ)ω(σ))·y_σ ).

*Values with y_c = 0.* Let φ°_c be φ_c without the two terms that contain y_c, let k be the number of edges at c, and let dist_c = 1-p_c+Σ_e z_e/2, with the sum over the edges at c. So |Y-x°| = Σ_c dist_c + Σ_{σ big} y_σ. Note that for one edge with value z and p_c = 0

φ°_c = (2-γ) - 2z + z²/2 = ((2-z)²-2γ)/2 ≥ G/2.

Also note 0 < G < 1. We call c *light* if p_c = 1 and k = 1. We claim: φ°_c = z²/2 if c is light, and dist_c ≤ (4/G)·φ°_c for all other c.

- k = 0. Then φ°_c = (1-p_c)(2-γ-p_c) ≥ (1-γ)(1-p_c) = (1-γ)·dist_c.
- k = 1, p_c = 0. Then φ°_c ≥ G/2 and dist_c ≤ 1+W/2 < 2.
- k = 1, 0 < p_c < 1. Then z = W, and φ°_c ≥ G/2 + p_c² + (2W-3+γ)p_c ≥ G/2, and dist_c < 2.
- k = 1, p_c = 1. Then φ°_c = (2-γ)-(3-γ)+1-2z+z²/2+2z = z²/2.
- k ≥ 2. Add the edges one by one, an edge with value W first. By the last three cases the first edge gives a value of at least G/2 (for p_c = 1 it is W²/2 > 1). Each further edge, with value z, changes φ° by at least -2z+z²/2+2Wz ≥ (2W-2)z ≥ 1.16z ≥ 0. So φ°_c ≥ G/2 + 1.16·S, where S is the sum of the values of all edges at c but the first. As dist_c ≤ 1+W/2+S/2 ≤ 2+S/2, the claim follows.

In particular φ°_c ≥ 0 always.

*Big words.* Let σ be big, ω = ω(σ) and y = y_σ. For c ∈ Q(σ) we have φ_c ≥ m := min{2-γ, 1.58y}. Indeed, if p_c = 0 and k = 0, then φ_c = 2-γ. If p_c = 1, then φ_c ≥ φ°_c+2y ≥ 2y. If p_c = 0 and k ≥ 1, then φ_c ≥ φ°_c+Wy ≥ 1.58y. We claim

(12) 0.9·2^ω·m + y² - (3-γ+(1+γ)ω)·y ≥ y/10.

As γ ≤ 1/12, we have 3.1-γ+(1+γ)ω =: a_ω ≤ 5.184 for ω = 2 and ≤ 6.267 for ω = 3, and a_{ω+1} ≤ a_ω+1.084. *If m = 1.58y*, it is enough that 1.422·2^ω ≥ a_ω. For ω = 2 the left side is 5.688, and it doubles if ω grows by 1, while a_ω grows by a factor less than 2. *If m = 2-γ ≥ 1.916*, it is enough that 1.724·2^ω ≥ a_ω²/4, as y²-a_ω·y ≥ -a_ω²/4. For ω = 2 this says 6.896 ≥ 6.719, for ω = 3 it says 13.79 ≥ 9.82, and from ω = 2 on, a_ω² grows by a factor of at most (1+1.084/5.083)² < 1.48. So (12) is proved.

From (11), (12) and φ_c ≥ φ°_c ≥ 0 we get

(13) def(Y) ≥ (1/10)·Σ_c φ°_c + (1/10)·Σ_{σ big} y_σ ≥ 0.

*End of the proof.* For light c we have dist_c = z/2 = √(φ°_c/2). There are at most 2^r light points. So by Cauchy–Schwarz and (13) the sum of dist_c over the light points is at most √(2^r·Σ_c φ°_c/2) ≤ √(5·2^r·def(Y)). By the claim and (13) the sum over the other points is at most (4/G)·10·def(Y), and Σ y_σ ≤ 10·def(Y). Together this is (10). ∎

**Lemma 7 (two colours, the caps).** Let 0 ≤ γ ≤ 1/12, let n and L be integers with 2^{100} ≤ n ≤ L ≤ (1+γ)n, and let U_0 be a set of points. Let every pair of points of U_0 be red or blue or uncoloured, with at most 2^{-26}·n² uncoloured pairs. Suppose there is no blue path on 2n+1 points and no red path on 2L+2 points.

(i) If γ ≤ 1/20, then |U_0| < 3.3399n.

(ii) There is an absolute constant n∗ such that for n ≥ n∗ we have |U_0| < 3.1699n.

*Proof.* Put θ = 1/50000. Suppose that |U_0| ≥ 3.3399n in case (i) and |U_0| ≥ 3.1699n in case (ii). We may delete points and assume |U_0| ≤ 3.34n or |U_0| ≤ 3.17n. Remove the points on more than θn uncoloured pairs. These are at most (2/θ)·2^{-26}·n < 0.0015n points. This leaves a set U of u points, where u ≥ 3.3384n in case (i) and u ≥ 3.1684n in case (ii). Every point of U is on at most θn uncoloured pairs. "Path" and "neighbour" always refer to U.

*Notation.* Let P = p_1p_2...p_q be a longest path of one colour, over both colours, and let D = U \ P. Let "red" stand for the colour of P, for the moment also if this is the blue of the lemma. For d ∈ D let R(d) be the set of the red neighbours of d on P, and B(d) the set of its blue neighbours on P. For X ⊆ P let X⁺ be the set of all p_{j+1} with p_j ∈ X and j < q. By Erdős–Gallai, applied to the colour with more edges, q ≥ 1.5n. No path of one colour has more than q points. So the following holds for all d, d' ∈ D.

- (F1) R(d) contains no end of P and no two consecutive points of P. So R(d)⁺ is disjoint from R(d) and has |R(d)| points, |R(d)| ≤ q/2, and |B(d)| ≥ q/2-θn.
- (F2) All coloured pairs inside {d} ∪ R(d)⁺ are blue. For d and a point of R(d)⁺ this is (F1). If c, c' ∈ R(d), c before c', and c⁺c'⁺ were red, then p_1...c d c'...c⁺ c'⁺...p_q would be a red path on q+1 points (the part from c' to c⁺ is run backwards).
- (F3) If dd' is red, then R(d') is disjoint from R(d)⁺ and from R(d)⁺⁺. If c ∈ R(d) and c⁺ ∈ R(d'), we can insert d, d' between c and c⁺. If c⁺⁺ ∈ R(d'), we can replace c⁺ by d, d'. In both cases the red path gets longer.
- (F4) If dd' is red and |B(d)∩B(d')| < n/10, then |R(d)|, |R(d')| ≤ |E|, where E is the set of the points of P in neither R(d) nor R(d'), by (F1) and (F3). As |E| ≤ n/10+2θn, we get q ≤ 3|E| < n, a contradiction. So **if dd' is a coloured pair, then dd' is blue or |B(d)∩B(d')| ≥ n/10.**

**Step 1: if |D| ≥ 0.65q, there is a contradiction.** Now θn ≤ θq. All numbers below are to be rounded to integers; as q ≥ 2^{100}, this changes them by less than 10^{-20}·q, and there is always more room than this.

*The set D_1.* If at least 0.505q points of D had at least 0.505q blue neighbours on P, then Jackson's theorem with k = ⌈0.505q⌉ (and k such points as A) would give a blue cycle with 2k > q points. So at least 0.145q points of D have fewer than 0.505q blue neighbours on P. Let D_1 be a set of 0.145q such points. For e ∈ D_1 we have |R(e)| ≥ (0.495-θ)q ≥ 0.494q.

(14) *If d ∈ D, e ∈ D_1 and de is red, then |R(d)| ≤ 0.013q.* Indeed R(e)⁺ and R(e)⁺⁺ are disjoint by (F1), they have together at least 0.988q-1 points, and R(d) contains none of them by (F3).

In particular all coloured pairs inside D_1 are blue. Fix a point d_0 ∈ D_1 and a set S ⊆ R(d_0)⁺ with |S| = 0.494q. By (F2) all coloured pairs inside S ∪ {d_0} are blue. For d ∈ D let a(d) = |R(d)∩S|.

*Case 1: a(d) ≤ 0.11q for all d ∈ D.* Then every d ∈ D has at least (0.384-θ)q blue neighbours in S. Take a set A ⊆ D \ D_1 with |A| = 0.38q. By Jackson's theorem with k = 0.383q and with S as the side B there is a blue cycle C on 0.76q points in A ∪ S. The set X = S \ C has 0.114q points. By Dirac's theorem X and D_1 have blue Hamilton cycles. Take any e ∈ D_1. It has a blue neighbour x ∈ X, because it has at most (0.11+θ)q points in S which are not its blue neighbours. Let x' be a neighbour of x on the Hamilton cycle of X. The point x' has a blue neighbour s ∈ S∩C, as |S∩C| = 0.38q. Now go along C once, from a neighbour of s to s, then from x' through all of X to x, then to e and through all of D_1. This is a blue path on (0.76+0.114+0.145)q > q points, a contradiction.

*Case 2: a(d) > 0.11q for some d ∈ D.* Take d with the largest value and let α = a(d)/q, so 0.11 ≤ α ≤ 0.494. Let T = (R(d)∩S)⁺, so |T| = αq up to rounding. T is disjoint from S, because S ⊆ R(d_0)⁺ and S⁺ ⊆ R(d_0)⁺⁺. By (F2) all coloured pairs inside T ∪ {d} are blue. By (14) all coloured pairs between d and D_1 are blue. (If d ∈ D_1, take it out of D_1. If d = d_0, then a(d) = 0 by (F1). So d ≠ d_0.) We call S, D_1 and T the *clusters*. Inside each cluster every point is joined in blue to all others but at most θq.

*Extra points.* Let m = max{0, ⌈(0.363-α)q⌉} ≤ 0.254q. We choose m points f ∈ D \ (D_1 ∪ {d}), one after the other, and for each of them two blue neighbours b_f, b'\_f in the same cluster, all these points different, and different from d_0 and from one fixed blue neighbour e_1 ≠ d_0 of d in D_1. This is possible. Before each choice at most 2m+2 ≤ (0.726-2α)q+4 points of the clusters are used. If f has a red neighbour in D_1, then |R(f)| ≤ 0.013q by (14), so f has at least (0.494+α-0.013-θ)q blue neighbours in S ∪ T. Otherwise f has at least (0.145+0.494-α-2θ)q blue neighbours in D_1 ∪ S. Both numbers are larger than (0.726-2α)q+0.02q, as α ≥ 0.11. So there are 4 unused ones, and two of them lie in the same cluster. And D \ (D_1 ∪ {d}) has at least 0.505q-1 > m points.

*The path.* In a cluster we call the triples b_f f b'\_f and the single other points *units*. Start with a unit and go on as follows: from the last point, which is a point of the cluster, go to an end of an unused unit of the same cluster along a blue edge, and run through this unit. This stops only when at most θq units are left. So at most 3θq points of the cluster and extra points are lost. Do this

- in D_1, starting with d_0 and never using e_1. When it stops, delete units from the end until the last point is a blue neighbour of e_1; these are at most θq+1 units. Then add e_1 and d.
- in S, starting with a unit that has an end which is a blue neighbour of d_0.
- in T, starting with a unit that has an end which is a blue neighbour of d.

Together this gives one blue path: S backwards, d_0, D_1, e_1, d, T. It has at least (0.494+0.145+α)q + m - 13θq > 1.001q points, a contradiction. This proves Step 1.

**Step 2: if P has the red of the lemma, q ≥ 2.02n and |D| ≥ 1.0016n, there is a contradiction.** We construct a blue path on 2n+1 points.

*A reserve.* Let t = ⌈5θn⌉, so t ≤ 0.00011n. We have q ≤ 2L+1 ≤ 2.17n. Choose P_0 ⊆ P with |P_0| = p_0 = ⌊q/200⌋ points at random (uniformly). For a fixed set X ⊆ P the number |X∩P_0| differs from |X|p_0/q by more than θn with probability at most 2·e^{-2θ²n²/p_0} ≤ 2·e^{-7·10^{-8}·n} (Hoeffding's bound, which holds also for choices without repetition). We use this for the at most 12n² sets B(d) and B(d)∩B(d'). As n ≥ 2^{100}, for some choice of P_0 none of them differs by more. Let B = P \ P_0. Then for all d, d' ∈ D

- |B(d)∩B| ≥ 0.995(q/2-θn)-θn ≥ 0.4975q-2θn, and |B| ≤ 0.995q+1,
- |B(d)∩B(d')∩P_0| ≥ 0.0004n if |B(d)∩B(d')| ≥ n/10.

*Covering by few blue paths.* Let A ⊆ D be a set of n+t+1 points. Take the bipartite graph of the blue edges between A and B, and add t new points to the side of B, each joined to all points of A. Now all points of A have degree at least k := ⌈0.4975q-2θn⌉+t ≥ 1.004n ≥ |A|, and the other side has at most 0.995q+1+t ≤ 2k-2 points, because 2k-2 ≥ 0.995q-4θn+2t-2 and t ≥ 5θn ≥ 4θn+3. By Jackson's theorem there is a cycle with 2|A| points through all points of A. Delete the new points from it. If the cycle contains none of them, it is blue and has more than 2n+1 points, a contradiction. Otherwise we get f ≤ t disjoint blue paths Π_1, ..., Π_f. They contain all points of A, all their ends are in A, and together they have at least 2|A|-t = 2n+t+2 points. They do not meet P_0.

*Linking.* For j = 1, ..., f-1 we join the last point a of Π_j to the first point a' of Π_{j+1} by a blue path whose inner points are in (D \ A) ∪ P_0 and were not used before. Choose an unused point w ∈ D \ A such that aw and wa' are coloured pairs. This is possible, as |D \ A| ≥ 0.0014n, and at most 2θn+t ≤ 0.0002n points are excluded. By (F4), aw is blue, or a and w have at least 0.0004n common blue neighbours in P_0. At most 2t ≤ 0.00022n points of P_0 are used in all links together. So a and w are joined by a blue edge or by a blue path with one unused inner point in P_0. The same holds for w and a'. So we get one blue path with at least 2n+t+2 points, a contradiction.

**End of the proof of (i).** If q ≤ 2.02n, then |D| ≥ 3.3384n-q ≥ 1.3184n ≥ 0.65q, and Step 1 gives a contradiction. Let q > 2.02n. There is no blue path on 2n+1 points. So P is red, q ≤ 2L+1 ≤ 2.1n+1 and |D| ≥ 1.2n, and Step 2 gives a contradiction.

**End of the proof of (ii).** Let n∗ ≥ 2^{100} be at least n_1. The coloured pairs form a graph on U with all degrees at least u-1-θn ≥ (3u-1)/4. By the theorem of Balogh, Kostochka, Lavrov and Liu there is a cycle of one colour with at least 2u/3-1 > 2.112n points. So q > 2.112n, and P is red. We have q ≤ 2L+1 ≤ (13/6)n+1, so |D| ≥ (3.1684-2.1667)n-1 ≥ 1.0016n, and Step 2 gives a contradiction. ∎

## 6. The constants for Theorem 1

Let r ≥ 1. The constants are

| constant | value |
|---|---|
| γ, W | γ = 1/20 and W = 1.67 for part (i); γ = 1/12 and W = 1.585 for part (ii) |
| G = (2-W)²-2γ | 0.0089 in case (i), more than 0.0055 in case (ii) |
| ε | 2^{-r-23} |
| ρ | 2^{-3r-30}/r |
| Λ = ln(1/ρ) | (3r+30)·ln 2 + ln r |
| C0 | r²·2^{3r+36} |
| n0 | 2^{12r+136} (and n ≥ n∗ in case (ii)) |

s, p and g(·) are defined by ρ as in Section 2. Note that ρ ≤ 1/250.

**The setting for the rest of the proof.** Let n ≥ n0 (and n ≥ n∗ in case (ii)) and C0 ≤ l_i ≤ (1+γ)n. Suppose there is a colouring without the required cycles on N = 2^r·(2n-1)+1 points. We have N ≤ 2^{r+1}·n. Put g = g(N).

(C1) *2l_i ≥ s.* It is enough that 2C0 ≥ 5Λ/ρ, that is, Λ ≤ 25.6r. Now Λ/r = 3 ln 2 + (30 ln 2 + ln r)/r decreases with r, and Λ < 22.9 for r = 1.

(C2) *g ≤ 2^{-2r-26}·n.* Put X = (4/ρ²)·ln(N²p). Then p ≤ 5Λ/ρ+1 ≤ X, so g ≤ (p-1)(X+1) ≤ pX ≤ (21Λ/ρ³)·ln(N²p). As N ≤ 2^{r+1}n, and ln(4^{r+1}n²p)/n decreases with n for n ≥ 3, it is enough to prove 21Λ·ρ^{-3}·ln(4^{r+1}n²p) ≤ 2^{-2r-26}·n for n = n0 = 2^{12r+136}. As ρ^{-3} = r³·2^{9r+90}, this says

T(r) := 21·Λ·r³·((26r+274)·ln 2 + ln p) ≤ 2^{r+20}, where ln p ≤ Λ + ln(5Λ+1).

For r ≤ 7 this is seen from the table.

| r | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| log_2 T(r) < | 16.8 | 20.1 | 22.1 | 23.6 | 24.8 | 25.7 | 26.6 |
| r+20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 |

For larger r we use induction. The numbers Λ/r, (26r+274)/r and (Λ+ln(5Λ+1))/r decrease with r. So T(r)/r^5, with the bound for ln p put in, decreases, and T(r+1)/T(r) ≤ ((r+1)/r)^5 ≤ (8/7)^5 < 2 for r ≥ 7.

In particular g ≤ n, and 2n ≥ p+2. So (4) holds, and we can use Section 3, with 0 ≤ δ ≤ γ and M ≤ N/(2n) ≤ 2^r.

(C3) *|Del| ≤ 2^{-r-25}·n² ≤ 2^{-26}·n².* By (5) and 4r+5 ≤ 9r, |Del| ≤ (9r/2)·ρ·4^{r+1}·n² = 18·2^{-r-30}·n².

(C4) *4^r ≤ n/1000 and 2^{r+9}·r ≤ n.* This is clear.

**A sharper form of (a) and (b) of Section 3.** Put β' = (4r+5)ρM² + M/(2m). The inequality in (a), divided by 4m², where now the term with δ is kept in the linear part, says (as δ ≤ γ)

F_γ(v) ≤ β'.

In (b) let Del_τ be the number of deleted edges inside V_τ. For ω(τ) = 0 and v_τ > 1 we get v_τ-1 ≤ 2Del_τ/(4m²)+1/(2m), after division by v_τ. As |v| = M, fewer than M classes have v_τ > 1. So the sum of all the v_τ-1 with ω(τ) = 0 and v_τ > 1 is at most β'. With y as in Section 3 we get |v-y| ≤ β', |y| ≥ M-β' and F_γ(y) ≤ 2β'.

**Lemma 8 (weight one).** v_τ ≤ W for every τ of weight 1.

*Proof.* Let i be the place of the star of τ. Kept edges inside V_τ have colour i and lie in mixing parts of colour i, or they are blue: for an odd colour j ≠ i both ends lie on the same side of the bipartite parts of colour j. Fewer than N/(2n) ≤ 2^r parts of blue have more than 2n points, and at most 2^r mixing parts of colour i have more than 2L+1 points. For each of them take the set R of Lemma 4(a) or (b). (For (b) we use l = l_i, L ≥ n ≥ g and 2l_i ≥ s.) Let R∗ be the union of these sets. So |R∗| ≤ 2^{r+1}·g ≤ 2^{-r-25}·n < 0.0001n. In V_τ \ R∗ there is no path with 2n kept blue edges and no path with 2L+1 kept edges of colour i, because kept edges do not join two parts.

Suppose v_τ > W. Then |V_τ| > 2mW ≥ 2Wn, which is 3.34n in case (i) and 3.17n in case (ii). So U_0 = V_τ \ R∗ has at least 3.3399n or 3.1699n points. Let the kept edges of colour i be red, the kept blue edges blue, and the deleted edges uncoloured. By (C3) there are at most 2^{-26}·n² of them, and L ≤ (1+γ)n. This contradicts Lemma 7. ∎

**The profile is close to x°.** By Lemma 8 y satisfies the conditions of Lemma 6. We have

M = (2^r(2n-1)+1)/(2(n+g)) ≥ 2^r(1 - 1/(2n))(1 - g/n) ≥ 2^r(1 - 1/(2n) - g/n).

So def(y) = (2-γ)(2^r-|y|) + F_γ(y) ≤ 2·(2^r-M+β') + 2β' ≤ 2^r/n + 2^{r+1}·g/n + 4β'. Here

4β' ≤ 36r·ρ·4^r + 2^{r+1}/n = 36·2^{-r-30} + 2^{r+1}/n.

So def(y) ≤ 36·2^{-r-30} + 2^{-r-25} + 3·2^r/n ≤ 2^{-r-24}+2^{-r-25}+2^{-r-25} = ε, by (C2) and n ≥ n0. As 40/G+10 ≤ 7300, Lemma 6 gives

|y-x°| ≤ √(5·2^{-23}) + 7300·2^{-23-r} < 0.0008+0.0005.

With |v-y| ≤ β' ≤ ε this gives

**(P)** |v-x°| ≤ 1/400.

## 7. End of the proof of Theorem 1

We call a pair of points *bad* if its edge was deleted, and *good* otherwise. By (C3) there are at most 2^{-26}·n² bad pairs. Put μ = 1/1000. In this section τ, σ are words in {0,1}^r, that is, points of the cube, and τ⊕i is τ with the i-th place changed. As in (b) of Section 3, all good pairs inside V_τ are blue. By (P) and n ≤ m ≤ 1.0001n we have for every τ ∈ {0,1}^r

1.995n ≤ |V_τ| ≤ 2.01n, and the V_τ with τ ∈ {0,1}^r have together at least 2m(2^r-1/400) ≥ 2^{r+1}·n - 0.0051n points.

**(E1) Cores.** Remove from every V_τ the points that are on more than μn bad pairs. These are at most (2/μ)·2^{-26}·n ≤ 0.0001n points in total. Let V'\_τ be the rest. So |V'\_τ| ≥ 1.994n, and every point of V'\_τ is joined in blue to all other points of V'\_τ except at most μn.

*Any two points a ≠ b of V'\_τ are joined by a blue path with exactly n-1 edges inside V'\_τ.* Choose the points of the path one after the other, starting from a; each new point is a blue neighbour of its predecessor, and the last one before b also of b. The path has n points, so each choice excludes at most n + 2μn < 1.994n points.

**(E2) No blue edges between cores.** Let σ ≠ τ. Suppose there are blue edges aa' and bb' (deleted or not) with different a, b ∈ V'\_σ and different a', b' ∈ V'\_τ. Join a to b in V'\_σ and a' to b' in V'\_τ by blue paths with n-1 edges each. Together this is a blue C_{2n}, a contradiction. So the blue edges between V'\_σ and V'\_τ form a bipartite graph without two disjoint edges. Such a graph is a star, or has no edge. Remove the centre of the star, for each pair {σ,τ}. These are at most 4^r ≤ μn points in total. Let W_τ be the rest of V'\_τ. Then:

- 1.99n ≤ |W_τ| ≤ 3n.
- The set Z of all points in no W_τ has at most 0.0051n + 0.0001n + μn ≤ n/50 points, as N ≤ 2^{r+1}·n.
- Every point of W_τ is on at most μn bad pairs. There is no blue edge between W_σ and W_τ for σ ≠ τ.
- A good pair between W_σ and W_τ has an odd colour j with σ_j ≠ τ_j. Indeed its edge is kept and not blue. The words σ, τ have no star, so it does not lie in a mixing part of colour j. So it joins V_0^j to V_1^j.
- In particular all good pairs between W_τ and W_{τ⊕i} have colour i.

For each pair σ ≠ τ let j(σ,τ) be an odd colour which occurs most often on the good pairs between W_σ and W_τ. By the above, the places number j(σ,τ) of σ and τ are different. There are at least |W_σ|(|W_τ|-μn) ≥ 3n² good pairs, so at least 3n²/r of them have this colour.

**(E3)** *For every point v ∈ V there is a τ such that v has at least n/2 blue neighbours in W_τ.* Suppose this is false for v. Then for every τ at least |W_τ|-1-n/2 ≥ n edges from v to W_τ have odd colours. So there is an odd colour f(τ) such that v has at least n/r neighbours of colour f(τ) in W_τ.

Colour the edges of the complete graph on the 2^r+1 points {0,1}^r ∪ {v}: the edge vτ gets the colour f(τ), and the edge στ the colour j(σ,τ). If each of the r colours formed a bipartite graph, then the sides of a point in the r colours would give different words in {0,1}^r to all 2^r+1 points, which is impossible. So some colour i contains an odd cycle. On {0,1}^r colour i joins only words with different i-th places, so it is bipartite there. So the cycle goes through v. Let its points be v, τ_1, ..., τ_{2q}, in this order, with q ≥ 1. The τ_t are different, so 2q ≤ 2^r.

*A short cycle in the original colouring.* Choose a point z_1 ∈ W_{τ_1} and a point y_{2q} ∈ W_{τ_{2q}} which are joined to v in colour i, and for t = 1, ..., 2q-1 an edge y_t z_{t+1} of colour i with y_t ∈ W_{τ_t} and z_{t+1} ∈ W_{τ_{t+1}}. We choose them one after the other so that all these 4q points are different from each other and from v. This is possible: there are at least n/r choices for z_1 and for y_{2q}, and at least 3n²/r edges to choose from for each y_t z_{t+1}. Each point is on at most 3n of these edges. So fewer than 4q+1 ≤ 2^{r+1}+1 < n/r used points do not destroy all choices, by (C4).

For t = 2, ..., 2q join z_t to y_t by a path with 2 edges of colour i, whose middle point is in W_{τ_t⊕i}. For t = 1 join z_1 to y_1 by a path with d edges of colour i whose points lie alternately in W_{τ_1} and W_{τ_1⊕i}, where

d = 2l_i + 2 - 6q.

This number is even, and d ≥ 2, because l_i ≥ C0 ≥ 3·2^{r-1} ≥ 3q. All these paths are chosen point after point, and all points used before are avoided. Every point of W_{τ_t} is joined in colour i to all points of W_{τ_t⊕i} except at most μn, and the other way round. A middle point must be a neighbour of its predecessor, and the last one also of the end of its path. The path with d edges uses at most d/2+1 ≤ (1+γ)n+1 points on each side. All other points together are at most 6q+1 ≤ 3·2^r+1. So each choice excludes at most (1+γ)n + 2μn + 3·2^r + 2 < 1.1n points, and each W has at least 1.99n points.

Together with v we have a cycle of colour i. It has the 2 edges at v, the 2q-1 edges y_t z_{t+1}, 2(2q-1) edges in the short paths, and d edges in the long one. The sum is 2 + (2q-1) + (4q-2) + 2l_i + 2 - 6q = 2l_i+1. So we have a C_{2l_i+1} of colour i, a contradiction. This proves (E3).

**(E4) Conclusion.** Assign every point of W_τ to τ, and every point v ∈ Z to one τ as in (E3). There are 2^r words and 2^r·(2n-1)+1 points. So some τ gets at least 2n points. Let O be the set of the points of Z assigned to this τ. So |O| ≤ n/50, and |O|+|W_τ| ≥ 2n. Every u ∈ O has at least n/2 blue neighbours in W_τ. So we can choose for every u ∈ O two blue neighbours a_u, b_u in W_τ, all 2|O| points different. Choose a set P ⊆ W_τ with |P| = 2n-|O| that contains all these a_u and b_u. We show that **O ∪ P contains a blue cycle through all its 2n points**. This is the final contradiction.

If O = ∅, then |P| = 2n and all blue degrees inside P are at least 2n-1-μn ≥ n, and Dirac's theorem gives the cycle.

Let O = {u_1, ..., u_f}, f ≥ 1. For e = 1, ..., f-1 choose a common blue neighbour c_e ∈ P of b_{u_e} and a_{u_{e+1}}, different from each other and from all a_u, b_u. This is possible, as each of the two points misses at most μn points of P, and fewer than 3f ≤ 3n/50 points are excluded otherwise. Then

a_{u_1} u_1 b_{u_1} c_1 a_{u_2} u_2 b_{u_2} c_2 ... a_{u_f} u_f b_{u_f}

is a blue path Π. It contains all points of O and 3f-1 points of P. Let a = a_{u_1} and b = b_{u_f} be its ends, and let P' be the set of the points of P that are not on Π. So |P'| = 2n-4f+1 ≥ 1.9n. All blue degrees inside P' are at least |P'|-1-μn ≥ |P'|/2. By Dirac's theorem P' has a blue Hamilton cycle. Go around it in one direction. At most μn+1 of its points are not joined to a in blue, and for at most μn+1 of its points the successor is not joined to b in blue. As |P'| > 2μn+2, there is a point x with successor x' on this cycle such that xa and x'b are blue. Remove the edge xx' and insert Π between x and x'. This is a blue cycle through all points of O ∪ P. It has 2n points, so it is a blue C_{2n}, a contradiction.

So R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) ≤ 2^r·(2n-1) + 1 for n ≥ n0 (and n ≥ n∗ in case (ii)) and C0 ≤ l_i ≤ (1+γ)n. With the lower bound of Section 1 this proves Theorem 1. ∎

## 8. Remarks

*A lower bound on the l_i is needed.* The complete graph K_5 is not a union of two bipartite graphs, but it is a union of two cycles C_5, so of two graphs without triangles. Replace every point of this K_5 by a blue K_{2n-1}. This gives R(C_{2n}, C_3, C_3) ≥ 5(2n-1)+1, which is more than 4(2n-1)+1. (A triangle in one of the two odd colours would have its three points in three different copies, as edges inside a copy are blue.) So for r = 2 the formula is false for l_1 = l_2 = 1 and all n ≥ 2.

*Where γ comes from.* The proof needs two things for a class of weight 1 with at most 2Wn points: Lemma 7, and G = (2-W)²-2γ > 0 in Lemma 6. The colouring with one odd colour on 2L points and n-1 points joined to them in blue shows that no W below 1+1/2+γ is possible in Lemma 7. With W = 1.5+γ the condition G > 0 says γ < (3-√8)/2 = 0.0857... So 1/12 = 0.0833... is almost the best that this argument gives. Lemma 6 is then false for larger γ, but this does not mean that Theorem 1 is false there.

## 9. Related work and status

- **Two colours (r = 1).** The Ramsey numbers of all pairs of cycles were found by Faudree and Schelp and by Rosta (1973 and 1974). We know them only as quoted. For r = 1 Theorem 1 is contained in them.
- **Three colours (r = 2).** A. Figaj and T. Łuczak (The Ramsey number for a triple of large cycles, arXiv 0709.0048) found the asymptotic value for three cycles with lengths proportional to n, for all parities. D. G. Ferguson (The Ramsey number of mixed-parity cycles I, II, III, arXiv 1508.07154, 1508.07171, 1508.07176) found exact values for mixed parity and large n. For one even cycle C_a and two odd cycles C_b, C_c the third paper gives max{4a-3, a+2b-3, a+2c-3}. With a = 2n the first term is 8n-3 = 2²(2n-1)+1, in agreement with Theorem 1. With b = 2l+1 the second term is 2n+4l-1, which is the bound (1) for r = 2. So for r = 2 and lengths proportional to n much more is known than Theorem 1.
- **All cycles odd.** M. Jenssen and J. Skokan (Exact Ramsey numbers of odd cycles via nonlinear optimisation, arXiv 1608.05705) proved the exact formula for any fixed number of long odd cycles of equal length, and they state it for different odd lengths (Theorem 9.15). They mention cycles of mixed parity as a direction for further work. The description of a colouring by subcubes of {0,1}^k with sizes as weights, and the idea of moving weight between two words that are not distinguishable, are theirs. The companion page proof-cycles-odd-exact.md gives a version with an explicit condition on the length. The method here is the one of that page. Different from that page are the bipartite parts for the even colour (Lemmas 1 to 4), the weights and caps (Lemmas 5 to 8), the two-colour lemma (Lemma 7), the way the stability lemma is proved (Lemma 6), and Section 7.
- **The quoted theorems.** Erdős–Gallai (1959) and Dirac (1952); Jackson (1981); for part (ii) of Theorem 1 also Balogh, Kostochka, Lavrov and Liu (2019). For a place where the first one can be read see [OE], Section 1.
- **Fixed odd lengths, any number of odd colours.** P. Allen, G. Brightwell and J. Skokan (Ramsey-goodness—and otherwise, Combinatorica 33, 2013, arXiv 1010.5079, Corollary 26) proved R(C_n, C_{a_1}, ..., C_{a_r}) = 2^r·(n-1)+1 for all odd numbers a_i > 2^i and every sufficiently large n, even or odd. With an even n this is the formula of Theorem 1. How large n must be depends on the a_i there, and no bound is stated. In Theorem 1 and Theorem 2 the odd lengths may grow with n.

For r ≥ 3 and odd lengths that grow with n we have not found Theorem 1 or Theorem 2 in the literature. Our search was short, and we cannot exclude that they are known.

**What was checked.** The program code/cycles_one_even.py checks the inequalities t_σ ≥ 0 in the proof of Lemma 5, Lemma 5 on random vectors for r ≤ 3, the numbers in Lemma 2, the length count in (E3), and the constructions of Sections 1 and 8 for small cases, and it confirms R(C_4,C_3) = 7 by a complete search. The program code/cycles_one_even_explicit.py checks Lemma 6 (the identity (11), the inequality (12), and the bound itself on local maxima and random vectors for r ≤ 3), the numbers in Lemma 7, the statements (F1) to (F3) for longest paths in random colourings of at most 9 points, and all inequalities between the constants in Section 6 for r = 1, ..., 200. Neither program tests Lemmas 1, 3, 4 and 8, the graph arguments in Lemma 7 and Section 7, or the quoted theorems. These tests are not part of the proof, and the small cases are far below the range of Theorem 1. For r ≥ 3 we know of no independent result to compare with.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.

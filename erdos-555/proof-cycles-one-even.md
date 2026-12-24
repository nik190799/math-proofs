# Ramsey numbers of one long even cycle and several long odd cycles

## 1. Results

Graphs are finite and simple. C_q is the cycle with q edges. R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) is the least N such that every colouring of the edges of the complete graph K_N with the colours 0, 1, ..., r contains a C_{2n} with all edges of colour 0, or for some i ≥ 1 a C_{2l_i+1} with all edges of colour i. Colour 0 is called **blue**; the colours 1, ..., r are the *odd colours*.

**Theorem 1 (exact value).** For every r ≥ 1 there are n0, C0 and γ > 0, depending only on r, such that

R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) = 2^r·(2n-1) + 1

for all n ≥ n0 and all integers l_1, ..., l_r with C0 ≤ l_i ≤ (1+γ)n.

**Theorem 2 (asymptotic bound).** For every r ≥ 1 and 0 < ε ≤ 1 there is C0(r,ε) such that

R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) ≤ (1+ε)·2^{r+1}·n

for all n and l_1, ..., l_r with C0(r,ε) ≤ l_i ≤ n.

**The constants are not explicit.** The proof of Theorem 1 has one compactness step (Lemma 6), and we give no values for n0, C0 and γ. For Theorem 2 we also give no value of C0(r,ε). In both theorems C0 does not depend on n. So the odd cycles may be much shorter than the even one.

**What was known.** For r = 1 the Ramsey numbers of all pairs of cycles are classical (Faudree and Schelp, Rosta). For r = 2 the asymptotic value is due to Figaj and Łuczak and the exact value to Ferguson, for large n (lengths proportional to n). So Theorem 1 is of interest mainly for r ≥ 3. See Section 9.

**The lower bound.** Let n ≥ 2 and l_i ≥ 1. Start with K_{2n-1}, all edges blue. For i = 1, ..., r take two disjoint copies of the coloured graph we have, and give colour i to all edges between the copies. At the end there are 2^r·(2n-1) points. The blue components have 2n-1 points, so there is no blue C_{2n}. Every odd colour is bipartite, so it contains no odd cycle. So R ≥ 2^r·(2n-1) + 1 always. In particular the factor 2^{r+1} in Theorem 2 is best possible.

**The formula fails for longer odd cycles.** Let l = max l_i, say l = l_1. Take a set A of 2l points with all edges inside A of colour 1, and a set B of n-1 further points. All edges that meet B are blue. There is no C_{2l+1} of colour 1, because colour 1 has only 2l non-isolated points. Every blue edge has an end in B. In a C_{2n} every set of points that meets all edges has at least n points, and |B| = n-1. So there is no blue C_{2n}. Now double as above with the colours 2, ..., r. The new colours are bipartite, and the components of the colours 0 and 1 do not grow. So

(1) R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) ≥ 2^{r-1}·(2l+n-1) + 1, l = max l_i.

This is larger than 2^r·(2n-1) + 1 if and only if 2l+n-1 > 4n-2, that is, 2l ≥ 3n. So the formula of Theorem 1 is false as soon as max l_i ≥ 1.5n, for every r, and γ in Theorem 1 must be smaller than 1/2. We do not know the value between (1+γ)n and 1.5n for r ≥ 3.

Two or more even colours are not covered by this page.

**What is left** is the upper bound in both theorems.

**Quoted theorems.**

- **Erdős–Gallai.** A graph with h ≥ 1 points and more than (q-1)h/2 edges contains a path with q edges (q ≥ 1).
- **Kopylov.** Let u > K ≥ 3. A connected graph with u points and without a path on K+1 points has at most max{ C(K-1,2) + (u-K+1), C(⌈(K+1)/2⌉,2) + ⌊(K-1)/2⌋·(u-⌈(K+1)/2⌉) } edges. Here C(a,2) = a(a-1)/2.
- **Dirac.** A graph with h ≥ 3 points and all degrees at least h/2 has a Hamilton cycle.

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

*Proof of Theorem 2.* Put ρ = ε/((4r+5)·4^{r+3}). So ρ ≤ 1/250, and ρ, s and p depend on r and ε only. Let C0 = C0(r,ε) be so large that 2C0 ≥ p+2, C0 ≥ 2^{r+4}/ε, and g(2^{r+2}·n) ≤ εn/8 for all n ≥ C0. The last condition is possible because g(h) grows like ln h. Let C0 ≤ l_i ≤ n for all i. As r ≥ 1, this includes n ≥ C0.

Suppose there is a colouring without the required cycles on N = ⌊(1+ε)·2^{r+1}·n⌋ points. (If there is one on more points, keep only N of them.) Then N ≤ 2^{r+2}·n, so g ≤ εn/8, and (4) holds as p ≥ s. Now L = n, so δ = 0. As m ≥ n, we have M ≤ N/(2n) ≤ 2^{r+1}. So

β ≤ (4r+5)ρ·4^{r+1} + 2^{r+1}/(2n) ≤ ε/16 + ε/16 = ε/8,

and by (9) M ≤ 2^r(1+ε/4). So N = 2mM ≤ (1+ε/8)(1+ε/4)·2^{r+1}·n ≤ (1+ε/2)·2^{r+1}·n. But N > (1+ε)·2^{r+1}·n - 1. So ε·2^r·n < 1, which is false. ∎

## 5. Stability

**Lemma 6.** Let x° be the vector with x°_τ = 1 for all τ of weight 0 and x°_τ = 0 for all other τ.

(a) Let x be capped with |x| ≥ 2^r, F(x) ≤ 0, and x_τ ≤ 1.995 for all τ of weight 1. Then x = x°.

(b) For every η > 0 there is ζ = ζ(r,η) > 0 such that every capped x with 2^r - ζ ≤ |x| ≤ 2^r, F(x) ≤ ζ, and x_τ ≤ 1.995 for all τ of weight 1, satisfies |x-x°| ≤ η.

*Proof.* (a) We have H(x) = 2|x| - F(x) ≥ 2^{r+1}. With Lemma 5, H(x) = 2^{r+1}. Let Y be the random terminal vector of (7). Always H(Y) ≤ 2^{r+1}, and E H(Y) = 2^{r+1}. So H(Y) = 2^{r+1} for every value that Y takes. By (8) and the list of cases, every such value has the following form: the support of Y is a set of words whose subcubes are points and edges of the cube, and these subcubes are disjoint and cover the cube; Y is 1 on the points and 2 on the edges. (Note that a point of 𝓣 is in no Q(σ), σ ∈ 𝓢, as D_σ = 0.) So Y_σ = 2^{ω(σ)} = |Q(σ)| on the support.

Let Y' be an independent copy of Y. As E H(Y) = H(x) = H(E Y), and H is a linear function minus Q, we have E Q(Y) = Q(E Y). So E Q(Y-Y') = 2E Q(Y) - 2Q(E Y) = 0.

On the other hand, let Y and Y' be any two vectors of the form just described, and let σ ∈ supp Y. The Q(τ) with τ ∈ supp Y' and τ∼σ cover Q(σ). So the sum of Y'\_τ = |Q(τ)| over these τ is at least |Q(σ)| = Y_σ, with equality only if all these Q(τ) lie in Q(σ). Multiply by Y_σ and sum over σ: Q(Y,Y') ≥ Σ Y_σ² = Q(Y). In the same way Q(Y,Y') ≥ Q(Y'). So

-Q(Y-Y') = 2Q(Y,Y') - Q(Y) - Q(Y') ≥ 0.

If this is 0, then for all σ ∈ supp Y and τ ∈ supp Y' with Q(σ)∩Q(τ) ≠ ∅ each of Q(σ), Q(τ) lies in the other. So σ = τ, and hence Y = Y'. As the expectation of Q(Y-Y') is 0, we have Y = Y' always. So Y is constant, and x = E Y = Y has the form above. An edge in its support would give x_τ = 2 > 1.995 for a word of weight 1. So there is none, and x = x°.

(b) Suppose this is false for some η > 0. Then for ζ_j = 1/j, j = 1, 2, ..., there are vectors x^{(j)} which satisfy the conditions with ζ = ζ_j, and |x^{(j)}-x°| > η. They lie in the bounded set of all x ≥ 0 with |x| ≤ 2^r. So a subsequence converges to a vector x. All conditions are closed and F is continuous. So x satisfies the conditions of (a), and |x-x°| ≥ η. This contradicts (a). ∎

Lemma 6(b) is the only step that gives no explicit constant.

**Lemma 7 (two colours on almost 4n points).** Let n ≥ 100, let K be an integer with 3 ≤ K ≤ 2.02n, and let U_0 be a set of points with 3.98n ≤ |U_0| ≤ 4n. Let every pair of points of U_0 be red or blue or uncoloured, and let there be no red path and no blue path on K+1 points. Then more than 10^{-5}·n² pairs are uncoloured.

*Proof.* Suppose at most 10^{-5}·n² pairs are uncoloured. Fewer than 0.011n points are on more than n/500 uncoloured pairs. Remove them. This leaves a set U' of at least 3.969n points.

*One of the two colours is connected on a set U ⊆ U' with |U| ≥ 3.96n.* Consider the red components on U'. First suppose that the union A of some of them satisfies n/500 < |A| ≤ |U'|/2, and let B = U' \ A. All coloured pairs between A and B are blue. Two points of A have a common blue neighbour in B, as |B| > 2n/500. Every point of B has a blue neighbour in A, as |A| > n/500. So blue is connected on U = U'. Now suppose there is no such A. Then some component has more than |U'|/2 points. Otherwise all components would have at most n/500 points, and adding them one by one we would find a union A as above. All other components together have at most |U'|/2 points, so at most n/500 points. So we can take the large component as U, and red is connected on it.

*Count.* Let u = |U|, so 3.96n ≤ u ≤ 4n and u > K. Let c be the colour that is connected on U. By Kopylov's theorem c has at most max{T_1,T_2} edges in U, where T_1 = C(K-1,2)+(u-K+1) ≤ K²/2 + u, and T_2 = C(a,2)+b(u-a) with a = ⌈(K+1)/2⌉ and b = ⌊(K-1)/2⌋. As K/2 ≤ a ≤ K/2+1 and b ≤ K/2,

T_2 ≤ (K/2+1)(K/2)/2 + (K/2)(u-K/2) = Ku/2 - K²/8 + K/4.

By Erdős–Gallai with q = K the other colour has at most Ku/2 edges in U. At most un/1000 pairs in U are uncoloured. So u(u-1)/2 ≤ max{T_1,T_2} + Ku/2 + un/1000. We show that this is false.

- *With T_2* it would say u²/2 - Ku + K²/8 ≤ u/2 + K/4 + un/1000. The left side increases with u for u ≥ K, and decreases when K grows (K ≤ 4u). So it is at least its value for u = 3.96n and K = 2.02n, which is more than 0.35n². The right side is at most 2n + 0.505n + 0.004n² < 0.03n², as n ≥ 100.
- *With T_1* it would say u²/2 - Ku/2 - K²/2 ≤ 3u/2 + un/1000. In the same way the left side is at least 1.8n², and the right side is at most 6n + 0.004n² < 0.07n². ∎

## 6. The constants for Theorem 1

Let r ≥ 1. We choose the constants in the following order. Each one is defined by r and by constants that stand **above** it in the table.

| step | constant | choice | depends on |
|---|---|---|---|
| 1 | η | η = 2^{-r}/400 | r |
| 2 | ζ | ζ = min{ζ(r,η), η}, with ζ(r,η) from Lemma 6(b) | r, η |
| 3 | γ | γ = min{1/200, ζ/(r·4^{r+2})} | r, ζ |
| 4 | ρ | ρ = min{1/250, ζ/((4r+5)·2^{3r+4}), η²/((4r+5)·2^{2r+1})} | r, η, ζ |
| 5 | s, p, g(·) | as in Section 2 | ρ |
| 6 | C0 | C0 = max{⌈s/2⌉, 3·2^{r-1}} | r, s |
| 7 | n0 | n0 ≥ 100, n0 ≥ 400·2^{3r+4}/ζ, 2n0 ≥ p+2, and g(2^{r+1}·n) ≤ ζn/2^{r+4} for all n ≥ n0 | r, ζ, p, g |

The number 1.995 in Lemma 6 and the numbers in Lemma 7 are absolute. So they come before step 1. The last condition in step 7 can be satisfied, because g(h) grows like ln h for fixed ρ. So all constants depend on r only. The colouring, n and the l_i are chosen after step 7.

**The setting for the rest of the proof.** Let n ≥ n0 and C0 ≤ l_i ≤ (1+γ)n. Suppose there is a colouring without the required cycles on N = 2^r·(2n-1)+1 points. We have N ≤ 2^{r+1}·n. By steps 5 to 7, g = g(N) ≤ ζn/2^{r+4} ≤ n and (4) holds. So we can use Section 3, with 0 ≤ δ ≤ γ and M ≤ N/(2n) ≤ 2^r. The table gives the following.

(C1) *2^{r+1}·(β + 1/(2n) + g/n) ≤ ζ/2.* Indeed β ≤ (4r+5)ρ·4^r + γr·2^r + 2^r/(2n). Multiplied by 2^{r+1}, the first two terms are at most ζ/8 each, by steps 4 and 3. Also 2^{r+1}(2^r+1)/(2n) ≤ 2·4^r/n ≤ ζ/8 by step 7, and 2^{r+1}·g/n ≤ ζ/8.

(C2) *|Del| ≤ η²n² ≤ 10^{-5}·n².* By (5) and step 4, |Del| ≤ ((4r+5)/2)·ρ·4^{r+1}·n² ≤ η²n², and η ≤ 1/800.

(C3) *2^{r+1}·g ≤ ζn/8 ≤ 0.005n, g ≤ ηn, 4^r ≤ ηn and 2^{r+9}·r ≤ n.* The last two follow from n ≥ 400·2^{3r+4}/ζ and ζ ≤ η.

**Lemma 8 (weight one).** v_τ ≤ 1.995 for every τ of weight 1.

*Proof.* Let i be the place of the star of τ. Kept edges inside V_τ have colour i and lie in mixing parts of colour i, or they are blue: for an odd colour j ≠ i both ends lie on the same side of the bipartite parts of colour j. Fewer than N/(2n) ≤ 2^r parts of blue have more than 2n points, and at most 2^r mixing parts of colour i have more than 2L+1 points. For each of them take the set R of Lemma 4(a) or (b). (For (b) we use l = l_i and L ≥ n ≥ g, and 2l_i ≥ s by step 6.) Let R∗ be the union of these sets. So |R∗| ≤ 2^{r+1}·g ≤ 0.005n. In V_τ \ R∗ there is no path with 2n kept blue edges and no path with 2L+1 kept edges of colour i, because kept edges do not join two parts. So for K = 2L+1 no path on K+1 points exists in either colour. Here K ≤ 2(1+γ)n+1 ≤ 2.01n+1 ≤ 2.02n.

Suppose |V_τ| ≥ 3.99n. Then V_τ \ R∗ has at least 3.985n points, and it has a subset U_0 with 3.98n ≤ |U_0| ≤ 4n. In Lemma 7 let the kept edges of colour i be red, the kept blue edges blue, and the deleted edges uncoloured. So more than 10^{-5}·n² edges are deleted, which contradicts (C2). So |V_τ| < 3.99n, and v_τ < 3.99n/(2m) ≤ 1.995. ∎

**The profile is close to x°.** Let y be as in Section 3. It is capped, and y_τ = v_τ ≤ 1.995 for τ of weight 1. Moreover |y| ≤ M ≤ 2^r, and F(y) ≤ (2^r+1)β ≤ ζ by (6) and (C1). Finally

M = (2^r(2n-1)+1)/(2(n+g)) ≥ 2^r(1 - 1/(2n))(1 - g/n) ≥ 2^r(1 - 1/(2n) - g/n),

so |y| ≥ M - 2^r·β ≥ 2^r - ζ by (C1). So Lemma 6(b) gives |y-x°| ≤ η. As |v-y| ≤ 2^r·β ≤ ζ/4 ≤ η, we have **|v-x°| ≤ 2η**. With n ≤ m ≤ (1+η)n this says:

(P) |V_τ| ≥ (2-4η)n for every τ ∈ {0,1}^r, and |V_τ| ≤ 2(1+2η)(1+η)n ≤ 3n.

## 7. End of the proof of Theorem 1

We call a pair of points *bad* if its edge was deleted, and *good* otherwise. By (C2) there are at most η²n² bad pairs. In this section τ, σ are words in {0,1}^r, that is, points of the cube, and τ⊕i is τ with the i-th place changed. As in (b) of Section 3, all good pairs inside V_τ are blue.

**(E1) Cores.** Remove from every V_τ the points that are on more than ηn bad pairs. These are at most 2ηn points in total, as there are at most η²n² bad pairs. Let V'\_τ be the rest. So |V'\_τ| ≥ (2-6η)n, and every point of V'\_τ is joined in blue to all other points of V'\_τ except at most ηn.

*Any two points a ≠ b of V'\_τ are joined by a blue path with exactly n-1 edges inside V'\_τ.* Choose the points of the path one after the other, starting from a; each new point is a blue neighbour of its predecessor, and the last one before b also of b. The path has n points, so each choice excludes at most n + 2ηn < (2-6η)n points.

**(E2) No blue edges between cores.** Let σ ≠ τ. Suppose there are blue edges aa' and bb' (deleted or not) with different a, b ∈ V'\_σ and different a', b' ∈ V'\_τ. Join a to b in V'\_σ and a' to b' in V'\_τ by blue paths with n-1 edges each. Together this is a blue C_{2n}, a contradiction. So the blue edges between V'\_σ and V'\_τ form a bipartite graph without two disjoint edges. Such a graph is a star, or has no edge. Remove the centre of the star, for each pair {σ,τ}. These are at most 4^r ≤ ηn points in total. Let W_τ be the rest of V'\_τ. Then:

- |W_τ| ≥ (2-7η)n ≥ 1.99n, and |W_τ| ≤ 3n.
- The set Z of all points in no W_τ has at most 2^{r+1}·n - 2^r(2-7η)n = 7·2^r·ηn ≤ n/50 points.
- Every point of W_τ is on at most ηn bad pairs. There is no blue edge between W_σ and W_τ for σ ≠ τ.
- A good pair between W_σ and W_τ has an odd colour j with σ_j ≠ τ_j. Indeed its edge is kept and not blue. The words σ, τ have no star, so it does not lie in a mixing part of colour j. So it joins V_0^j to V_1^j.
- In particular all good pairs between W_τ and W_{τ⊕i} have colour i.

For each pair σ ≠ τ let j(σ,τ) be an odd colour which occurs most often on the good pairs between W_σ and W_τ. By the above, the places number j(σ,τ) of σ and τ are different. There are at least |W_σ|(|W_τ|-ηn) ≥ 3n² good pairs, so at least 3n²/r of them have this colour.

**(E3)** *For every point v ∈ V there is a τ such that v has at least n/2 blue neighbours in W_τ.* Suppose this is false for v. Then for every τ at least |W_τ|-1-n/2 ≥ n edges from v to W_τ have odd colours. So there is an odd colour f(τ) such that v has at least n/r neighbours of colour f(τ) in W_τ.

Colour the edges of the complete graph on the 2^r+1 points {0,1}^r ∪ {v}: the edge vτ gets the colour f(τ), and the edge στ the colour j(σ,τ). If each of the r colours formed a bipartite graph, then the sides of a point in the r colours would give different words in {0,1}^r to all 2^r+1 points, which is impossible. So some colour i contains an odd cycle. On {0,1}^r colour i joins only words with different i-th places, so it is bipartite there. So the cycle goes through v. Let its points be v, τ_1, ..., τ_{2q}, in this order, with q ≥ 1. The τ_t are different, so 2q ≤ 2^r.

*A short cycle in the original colouring.* Choose a point z_1 ∈ W_{τ_1} and a point y_{2q} ∈ W_{τ_{2q}} which are joined to v in colour i, and for t = 1, ..., 2q-1 an edge y_t z_{t+1} of colour i with y_t ∈ W_{τ_t} and z_{t+1} ∈ W_{τ_{t+1}}. We choose them one after the other so that all these 4q points are different from each other and from v. This is possible: there are at least n/r choices for z_1 and for y_{2q}, and at least 3n²/r edges to choose from for each y_t z_{t+1}. Each point is on at most 3n of these edges. So fewer than 4q+1 ≤ 2^{r+1}+1 < n/r used points do not destroy all choices, by (C3).

For t = 2, ..., 2q join z_t to y_t by a path with 2 edges of colour i, whose middle point is in W_{τ_t⊕i}. For t = 1 join z_1 to y_1 by a path with d edges of colour i whose points lie alternately in W_{τ_1} and W_{τ_1⊕i}, where

d = 2l_i + 2 - 6q.

This number is even, and d ≥ 2, because l_i ≥ C0 ≥ 3·2^{r-1} ≥ 3q. All these paths are chosen point after point, and all points used before are avoided. Every point of W_{τ_t} is joined in colour i to all points of W_{τ_t⊕i} except at most ηn, and the other way round. A middle point must be a neighbour of its predecessor, and the last one also of the end of its path. The path with d edges uses at most d/2+1 ≤ (1+γ)n+1 points on each side. All other points together are at most 6q+1 ≤ 3·2^r+1. So each choice excludes at most (1+γ)n + 2ηn + 3·2^r + 2 < 1.1n points, and each W has at least 1.99n points.

Together with v we have a cycle of colour i. It has the 2 edges at v, the 2q-1 edges y_t z_{t+1}, 2(2q-1) edges in the short paths, and d edges in the long one. The sum is 2 + (2q-1) + (4q-2) + 2l_i + 2 - 6q = 2l_i+1. So we have a C_{2l_i+1} of colour i, a contradiction. This proves (E3).

**(E4) Conclusion.** Assign every point of W_τ to τ, and every point v ∈ Z to one τ as in (E3). There are 2^r words and 2^r·(2n-1)+1 points. So some τ gets at least 2n points. Let O be the set of the points of Z assigned to this τ. So |O| ≤ n/50, and |O|+|W_τ| ≥ 2n. Every u ∈ O has at least n/2 blue neighbours in W_τ. So we can choose for every u ∈ O two blue neighbours a_u, b_u in W_τ, all 2|O| points different. Choose a set P ⊆ W_τ with |P| = 2n-|O| that contains all these a_u and b_u. We show that **O ∪ P contains a blue cycle through all its 2n points**. This is the final contradiction.

If O = ∅, then |P| = 2n and all blue degrees inside P are at least 2n-1-ηn ≥ n, and Dirac's theorem gives the cycle.

Let O = {u_1, ..., u_f}, f ≥ 1. For e = 1, ..., f-1 choose a common blue neighbour c_e ∈ P of b_{u_e} and a_{u_{e+1}}, different from each other and from all a_u, b_u. This is possible, as each of the two points misses at most ηn points of P, and fewer than 3f ≤ 3n/50 points are excluded otherwise. Then

a_{u_1} u_1 b_{u_1} c_1 a_{u_2} u_2 b_{u_2} c_2 ... a_{u_f} u_f b_{u_f}

is a blue path Π. It contains all points of O and 3f-1 points of P. Let a = a_{u_1} and b = b_{u_f} be its ends, and let P' be the set of the points of P that are not on Π. So |P'| = 2n-4f+1 ≥ 1.9n. All blue degrees inside P' are at least |P'|-1-ηn ≥ |P'|/2. By Dirac's theorem P' has a blue Hamilton cycle. Go around it in one direction. At most ηn+1 of its points are not joined to a in blue, and for at most ηn+1 of its points the successor is not joined to b in blue. As |P'| > 2ηn+2, there is a point x with successor x' on this cycle such that xa and x'b are blue. Remove the edge xx' and insert Π between x and x'. This is a blue cycle through all points of O ∪ P. It has 2n points, so it is a blue C_{2n}, a contradiction.

So R(C_{2n}, C_{2l_1+1}, ..., C_{2l_r+1}) ≤ 2^r·(2n-1) + 1 for n ≥ n0 and C0 ≤ l_i ≤ (1+γ)n. With the lower bound of Section 1 this proves Theorem 1. ∎

## 8. Remarks

*A lower bound on the l_i is needed.* The complete graph K_5 is not a union of two bipartite graphs, but it is a union of two cycles C_5, so of two graphs without triangles. Replace every point of this K_5 by a blue K_{2n-1}. This gives R(C_{2n}, C_3, C_3) ≥ 5(2n-1)+1, which is more than 4(2n-1)+1. (A triangle in one of the two odd colours would have its three points in three different copies, as edges inside a copy are blue.) So for r = 2 the formula is false for l_1 = l_2 = 1 and all n ≥ 2.

*Where γ comes from.* The only reasons for γ < 1/2 being small are Lemma 6(b), where the longer odd cycles count as an error, and the room in Lemma 7. We made no attempt to find the best range.

## 9. Related work and status

- **Two colours (r = 1).** The Ramsey numbers of all pairs of cycles were found by Faudree and Schelp and by Rosta (1973 and 1974). We know them only as quoted. For r = 1 Theorem 1 is contained in them.
- **Three colours (r = 2).** A. Figaj and T. Łuczak (The Ramsey number for a triple of large cycles, arXiv 0709.0048) found the asymptotic value for three cycles with lengths proportional to n, for all parities. D. G. Ferguson (The Ramsey number of mixed-parity cycles I, II, III, arXiv 1508.07154, 1508.07171, 1508.07176) found exact values for mixed parity and large n. For one even cycle C_a and two odd cycles C_b, C_c the third paper gives max{4a-3, a+2b-3, a+2c-3}. With a = 2n the first term is 8n-3 = 2²(2n-1)+1, in agreement with Theorem 1. With b = 2l+1 the second term is 2n+4l-1, which is the bound (1) for r = 2. So for r = 2 and lengths proportional to n much more is known than Theorem 1.
- **All cycles odd.** M. Jenssen and J. Skokan (Exact Ramsey numbers of odd cycles via nonlinear optimisation, arXiv 1608.05705) proved the exact formula for any fixed number of long odd cycles of equal length, and they state it for different odd lengths (Theorem 9.15). They mention cycles of mixed parity as a direction for further work. The description of a colouring by subcubes of {0,1}^k with sizes as weights, and the idea of moving weight between two words that are not distinguishable, are theirs. The companion page proof-cycles-odd-exact.md gives a version with an explicit condition on the length. The method here is the one of that page. Different from that page are the bipartite parts for the even colour (Lemmas 1 to 4), the weights and caps (Lemmas 5 to 8) and Section 7.
- **The quoted theorems.** Erdős–Gallai (1959), Kopylov (1977) and Dirac (1952). For places where the first two can be read see [OE], Section 1.

We have not found Theorem 1 or Theorem 2 for r ≥ 3 in the literature. Our search was short, and we cannot exclude that they are known.

**What was checked.** The program code/cycles_one_even.py checks the inequalities t_σ ≥ 0 in the proof of Lemma 5, with the cases of equality, exactly for all ω ≤ 40; Lemma 5 on random vectors for r ≤ 3; the inequality in Lemma 6(a) for all pairs of partitions of the cube into points and edges for r ≤ 3; the numbers in Lemma 2 and Lemma 7; the choice of the constants in Section 6 for r ≤ 12 and sample values of ζ; the length count in (E3); and the constructions of Sections 1 and 8 for small cases. It also confirms R(C_4,C_3) = 7 by a complete search. It does not test Lemmas 1, 3, 4 and 8 or the graph arguments in Section 7. These tests are not part of the proof, and the small cases are far below the range of Theorem 1. For r ≥ 3 we know of no independent result to compare with.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.

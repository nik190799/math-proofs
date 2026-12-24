# The multicolour Ramsey number of long odd cycles, with an explicit length

## 1. Results

Graphs are finite and simple. C_{2l+1} is the cycle with 2l+1 edges. R_k(C_{2l+1}) is the least N such that every colouring of the edges of the complete graph K_N with k colours contains a C_{2l+1} with all edges of one colour.

**Theorem 1 (exact value).** For every k ≥ 2 and every integer l ≥ 2^{12k+182},

R_k(C_{2l+1}) = 2^k·l + 1.

For 0 < ε ≤ 1 put

L(k,ε) = 1100·33³·k³·8^k·ε^{-4}·ln²(33k·2^k/ε).

**Theorem 2 (asymptotic bound).** Let k ≥ 2 and 0 < ε ≤ 1. Then R_k(C_{2l+1}) ≤ (1+ε)·2^k·l for every integer l ≥ L(k,ε).

**Theorem 3 (different odd lengths).** Let k ≥ 2, 0 < ε ≤ 1 and ρ = ε/(33k·2^k). Let l_1, ..., l_k be integers with max l_i = l ≥ L(k,ε) and min l_i ≥ 5·ln(1/ρ)/(2ρ). Then every colouring of the edges of K_N with the colours 1, ..., k, where N ≥ ⌊(1+ε)·2^k·l⌋, contains for some i a cycle C_{2l_i+1} with all edges of colour i.

The bound on min l_i does not depend on l. With this ρ we have L(k,ε) = 1100·ln²(1/ρ)/(ε·ρ³), so L(k,ε) ≥ 5·ln(1/ρ)/(2ρ), and Theorem 2 is the case l_1 = ... = l_k = l of Theorem 3.

**The lower bound (classical).** Let l_1, ..., l_k ≥ 1 and l = max l_i, say l = l_1. Start with K_{2l}, all edges in colour 1. For i = 2, ..., k take two disjoint copies of the coloured graph we have, and give colour i to all edges between the copies. At the end there are 2^{k-1}·2l = 2^k·l points. The components of colour 1 have 2l points, so there is no C_{2l+1} in colour 1. Every other colour is bipartite, so it contains no odd cycle. So R_k(C_{2l+1}) ≥ 2^k·l + 1, and the factor 2^k in Theorem 3 cannot be replaced by a smaller one.

What is left is to prove Theorem 3 (Sections 2 to 5) and the upper bound in Theorem 1 (Sections 2 to 4 and 6 to 8).

**Two quoted theorems.** All other statements are proved here.

- **Erdős–Gallai.** A graph with n ≥ 1 points and more than (q-1)n/2 edges contains a path with q edges (q ≥ 1).
- **Kopylov.** Let n > K ≥ 3. A connected graph with n points and without a path on K+1 points has at most max{ C(K-1,2) + (n-K+1), C(⌈(K+1)/2⌉,2) + ⌊(K-1)/2⌋·(n-⌈(K+1)/2⌉) } edges.

Here C(a,2) = a(a-1)/2. Kopylov's theorem is used only for Theorem 1. The statements can be read as follows. Erdős–Gallai: Z. Füredi, A. Kostochka and J. Verstraëte, Stability in the Erdős–Gallai theorem on cycles and paths, arXiv 1507.05338, Theorem 1.1. Kopylov: L.-T. Yuan, Anti-Ramsey numbers for paths, arXiv 2102.00807, Theorem 3, where it is credited to Balister, Győri, Lehel and Schelp and to Kopylov. (Paths are counted there by points. For K = 2l+1, the only case we use, the two terms are C(2l,2) + n - 2l and C(l+1,2) + l(n-l-1).) The original papers are P. Erdős and T. Gallai (1959) and G. N. Kopylov (1977); we have seen them only as quoted by later authors.

**Plan.** We delete few edges of each colour, so that every colour splits into parts that are bipartite or "mixing" (Lemma 1). In a mixing part, any two points outside a small set are joined by a path of one fixed length through this set (Lemma 2). So a long path in a mixing part can be closed to a cycle of exactly the forbidden length, and mixing parts have few edges (Lemma 3). The positions of a point in the k colours give a word in {0,1,∗}^k, that is, a subcube of the cube {0,1}^k. The sizes of the classes of points with the same word satisfy a quadratic inequality, and this bounds their sum (Lemma 4). This gives Theorem 3. For Theorem 1 we show that near equality the classes must follow a perfect matching of the cube (Lemmas 5 to 7), and then remove all errors (Sections 7 and 8).

## 2. Cutting one colour into parts

Let H be a graph on a set W of h points. For X, Y ⊆ W let E(X,Y) be the number of ordered pairs (u,v) such that uv is an edge of H and **exactly one** of the statements "u ∈ X", "v ∈ Y" is true. Put z = |X|+|Y|. We call H **ρ-mixing** if

(1) E(X,Y) ≥ ρ·z·(2h-z) for all X, Y ⊆ W.

A bipartite graph with at least one point is not ρ-mixing for any ρ > 0: if X and Y are its two sides, then E(X,Y) = 0 and z = h. If H is ρ-mixing, then (1) with X = {u} and Y = ∅ says that every point u has degree at least ρ(2h-1) ≥ ρh.

**Lemma 1.** Let G be a graph on a set V of N points and 0 < ρ < 1. One can delete at most 2ρN² edges of G and split V into parts, so that no remaining edge joins two parts, and the remaining graph on each part is bipartite or ρ-mixing.

*Proof.* Start with the single part V. As long as there is a part W on which the present graph is neither bipartite nor ρ-mixing, take X, Y ⊆ W violating (1) on W. Delete all edges uv inside W for which (u,v) or (v,u) is counted in E(X,Y). For a remaining edge uv inside W we have (u ∈ X if and only if v ∈ Y) and (v ∈ X if and only if u ∈ Y). So both ends lie in A = X∩Y, or both ends lie in B = W \ (X∪Y), or one end lies in X\Y and the other in Y\X. Replace W by the nonempty ones among the sets A, B and D = (X\Y)∪(Y\X). The remaining graph on D is bipartite, so D is never cut again.

*It stops.* As (1) fails, 0 < z < 2h, so A ≠ W and B ≠ W. So each step replaces W by smaller parts or makes W a bipartite part.

*Count.* In V×{0,1} let Z = X×{0} ∪ Y×{1} and Z' = (W×{0,1}) \ Z. So |Z| = z and |Z'| = 2h-z, and the step deletes at most E(X,Y) < ρ|Z||Z'| edges. Charge the |Z||Z'| unordered pairs {p,p'} with p ∈ Z and p' ∈ Z'. Later cuts inside W take place inside A or inside B, and A×{0,1} ⊆ Z, B×{0,1} ⊆ Z'. So no pair is charged twice. There are fewer than (2N)²/2 = 2N² pairs in V×{0,1}, so at most 2ρN² edges are deleted. ∎

## 3. Paths of one exact length through few points

From now on Λ = ln(1/ρ), s = ⌊5Λ/ρ⌋, and for n ≥ 1

r(n) = ⌈(4/ρ²)·ln(n²s)⌉, g(n) = (s-1)·r(n).

We always assume ρ ≤ 1/250; so Λ > 5.52. The number s depends on ρ only, and g(n) does not decrease when n grows. As s ≤ 5Λ/ρ ≤ 4/ρ² ≤ (4/ρ²)·ln(n²s), we have (s-1)·((4/ρ²)ln(n²s) + 1) ≤ s·(4/ρ²)ln(n²s), so

(2) g(n) ≤ (20Λ/ρ³)·ln(n²s).

**Lemma 2.** Let 0 < ρ ≤ 1/250 and let H be a ρ-mixing graph with h points and g(h) ≤ h. Then there is a set R of g(h) points such that for any two points a ≠ b outside R there is a path from a to b with **exactly s edges** and with all inner points in R.

*Proof.* Write V(H) for the set of points, r = r(h) and θ = ρ²/4. For X ⊆ V(H) let Γ(X) be the set of all points with at least θh neighbours in X. If X ⊆ X', then Γ(X) ⊆ Γ(X').

*(i) Start.* Fix a point a and let N(a) be the set of its neighbours. There are at least ρh·|N(a)| ≥ ρ²h² pairs (u,v) with u ∈ N(a) and v a neighbour of u. View them as the edges of a bipartite graph between a copy of N(a) and a copy of V(H). As long as possible, delete points on either side with fewer than θh remaining neighbours. This destroys at most θh(|N(a)|+h) ≤ ρ²h²/2 edges. So at least ρ²h²/2 edges are left, and we have nonempty sets S ⊆ N(a) and T ⊆ V(H) with S ⊆ Γ(T), T ⊆ Γ(S) and |S||T| ≥ ρ²h²/2. Hence |S|+|T| ≥ 2√(|S||T|) ≥ ρh.

Put X_1 = S and X_{i+1} = Γ(X_i). Then X_2 ⊇ T and X_3 = Γ(X_2) ⊇ Γ(T) ⊇ S = X_1. As Γ is monotone, X_{i+2} ⊇ X_i for all i ≥ 1.

*(ii) Growth.* Let z_i = |X_i|+|X_{i+1}|. So z_i does not decrease, and z_1 ≥ ρh. We bound E(X_i,X_{i+1}) from above. Pairs with u ∈ X_i, v ∉ X_{i+1}: such a v has fewer than θh neighbours in X_i, so there are at most θh(h-|X_{i+1}|) pairs. Pairs with u ∉ X_i, v ∈ X_{i+1}: if u ∉ X_{i+2} = Γ(X_{i+1}), there are fewer than θh such v, and otherwise at most h; the first case holds for h-|X_{i+2}| ≤ h-|X_i| points u. So E(X_i,X_{i+1}) ≤ θh(2h-z_i) + h·|X_{i+2} \ X_i|. By (1), and as θh = ρ·(ρh)/4 ≤ ρz_i/4,

(3) z_{i+1} - z_i = |X_{i+2} \ X_i| ≥ (ρ/(2h))·z_i·(2h-z_i).

As long as z_i ≤ h, z grows by a factor of at least 1+ρ/2 in each step. So z_i ≥ h for i = 1+α, where α = ⌈Λ/ln(1+ρ/2)⌉. From then on 2h-z shrinks by a factor of at most 1-ρ/2 in each step. So 2h-z_i ≤ ρh/2 for i = 1+α+β, where β = ⌈(2/ρ)ln(2/ρ)⌉. For this i we have |V(H) \ X_i| ≤ ρh/2. All degrees are at least ρh, so every point has at least ρh/2 ≥ θh neighbours in X_i. So X_{i+1} = V(H), and then X_j = V(H) for all j ≥ i+1, since all degrees are at least θh.

As 1/ln(1+x) ≤ 1/x + 1/2 for x > 0, we have

i+1 = 2+α+β ≤ 4 + (2/ρ + 1/2)Λ + (2/ρ)(Λ + ln 2) ≤ 5Λ/ρ - 1 < s.

The middle inequality says 5 + Λ/2 + (2 ln 2)/ρ ≤ Λ/ρ, and it holds as Λ > 5.52 and 1/ρ ≥ 250. So **X_s = V(H)**, with the same s for every a. We write X_i^a for X_i.

*(iii) Hitting.* Choose disjoint sets R_1, ..., R_{s-1} of r points each in V(H) at random (uniformly). Let 1 ≤ i ≤ s-1, a ∈ V(H) and v ∈ X_{i+1}^a. The set N(v)∩X_i^a has at least θh points, so R_i misses it with probability at most (1-θ)^r ≤ e^{-θr} ≤ 1/(h²s). There are at most h²(s-1) triples (i,a,v). So for some choice all these sets are hit. Let R be the union of the R_i.

*(iv) The path.* Let a ≠ b be points outside R. As b ∈ X_s^a, b has a neighbour x_{s-1} in X_{s-1}^a ∩ R_{s-1}. This point has a neighbour x_{s-2} in X_{s-2}^a ∩ R_{s-2}, and so on down to x_1 ∈ X_1^a ∩ R_1 ⊆ N(a). The R_i are disjoint, so a x_1 ... x_{s-1} b is a path with s edges. ∎

**Lemma 3.** Let 0 < ρ ≤ 1/250, let H be a ρ-mixing graph with h points, and let l ≥ l' be integers with 2l' ≥ s and l ≥ g(h). If H contains no C_{2l'+1}, then every set F of points of H spans at most (l+g(h))·|F| edges.

*Proof.* If h ≤ 2l, then F spans at most |F|(|F|-1)/2 ≤ l|F| edges. Let h > 2l. Then g(h) ≤ h, and Lemma 2 gives a set R with |R| = g(h). Suppose F spans more than (l+g(h))|F| edges. At most g(h)|F| of them meet R. So F\R spans more than l|F| ≥ l'·|F\R| edges, and by Erdős–Gallai it contains a path with 2l'+1 edges. Take a subpath with 2l'+1-s ≥ 1 edges. Its ends a ≠ b are outside R. By Lemma 2 they are joined by a path with s edges whose inner points are in R. Together this is a C_{2l'+1}, a contradiction. ∎

## 4. The profile of a colouring and its norm

**Words and subcubes.** For τ ∈ {0,1,∗}^k let ω(τ) be the number of stars of τ, its *weight*. Let Q(τ) be the subcube of {0,1}^k of all points that agree with τ in all places without a star. It has 2^{ω(τ)} points. Two words σ, τ are *distinguishable* if {σ_i,τ_i} = {0,1} for some i, that is, if Q(σ)∩Q(τ) = ∅. Otherwise we write σ∼τ; so σ∼σ. For real vectors x = (x_τ) and y = (y_τ) with index set {0,1,∗}^k put |x| = Σ|x_τ| and

Q(x,y) = Σ_{σ∼τ} x_σ·y_τ (ordered pairs), Q(x) = Q(x,x), F(x) = Q(x) - Σ ω(τ)x_τ, H(x) = Σ (ω(τ)+2)x_τ - Q(x).

For x ≥ 0 we have H(x) = 2|x| - F(x).

**The profile.** Let the edges of K_N be coloured with colours 1, ..., k. Let l_1, ..., l_k be integers such that colour i contains no C_{2l_i+1}, let l = max l_i, 0 < ρ ≤ 1/250, 2l_i ≥ s for all i, and let g := g(N) ≤ l. Put

m = l+g, M = N/(2m).

Apply Lemma 1 to every colour. Edges that are not deleted are called *kept*. Let Del be the set of all deleted edges; so |Del| ≤ 2kρN². For each colour i, each part of colour i is either bipartite or ρ-mixing, not both. Take a 2-colouring of every bipartite part. This gives a partition V = V_0^i ∪ V_1^i ∪ V_∗^i, where V_∗^i is the union of the mixing parts. For τ ∈ {0,1,∗}^k let V_τ be the intersection of the sets V_{τ_i}^i, i = 1, ..., k, and let x_τ = |V_τ| and v_τ = x_τ/(2m). So v ≥ 0 and |v| = M. We call v the *profile*.

A kept edge of colour i joins V_0^i to V_1^i, and then its ends lie in classes that are distinguishable, or it lies inside a mixing part. By Lemma 3, applied in each mixing part of colour i (with l' = l_i and g(h) ≤ g), at most m·|U∩V_∗^i| kept edges of the second kind lie inside a set U. Put

β = 4kρM², β' = β + M/(2m).

So 2|Del|/(4m²) ≤ β.

(a) We count all pairs of points. The sum of x_σx_τ over all unordered pairs of distinguishable words is (N² - Q(x))/2. So N² - N ≤ N² - Q(x) + 2m·Σ ω(τ)x_τ + 2|Del|. Dividing by 4m² gives **F(v) ≤ β'**.

(b) Let ω(τ) = 1. Pairs inside V_τ are deleted, or they are edges of one colour inside mixing parts. So x_τ² - x_τ ≤ 2m·x_τ + 2Del_τ, where Del_τ is the number of deleted edges inside V_τ. If v_τ > 1, dividing by 4m²v_τ gives v_τ - 1 ≤ 2Del_τ/(4m²) + 1/(2m). As |v| = M, fewer than M classes have v_τ > 1. So **Σ_{ω(τ)=1} max(0, v_τ-1) ≤ β'**.

Let **y** be the vector v with v_τ replaced by min(v_τ,1) for all τ of weight 1. Then

(4) M - β' ≤ |y| ≤ M and F(y) ≤ 2β',

because Q does not grow and the linear term loses at most β'.

**The norm bound.** We call x *capped* if x ≥ 0 and x_τ ≤ 1 whenever ω(τ) = 1. So y is capped.

**Lemma 4.** H(x) ≤ 2^k for every capped x. That is, |x| ≤ 2^{k-1} + F(x)/2.

*Proof. Compression.* Call σ *free* in x if x_σ > 0 and not (ω(σ) = 1 and x_σ = 1). Let σ ≠ τ be both free with σ∼τ, and let e_σ, e_τ be the unit vectors. On the line x + δ(e_σ-e_τ) the coefficient of δ² in Q is 1+1-2 = 0. So H, F and |·| are affine functions of δ, as long as the vector is ≥ 0. The capped vectors on this line form a segment with x in its interior. At each end of it at least one of σ, τ is no longer free, and no other coordinate has changed. Go to one of the two ends at random, with the probabilities that keep the expectation equal to x. Repeat this until no such pair is left. The number of free words falls in each step, so there are at most 3^k steps. The result is a random capped vector Y with finitely many values and

(5) E Y = x, E H(Y) = H(x), |Y| = |x| always, and any two different free words of Y are distinguishable.

We call a capped vector with the last property *terminal*.

*Terminal vectors.* Let Y be terminal, let 𝓣 be the set of all τ with ω(τ) = 1 and Y_τ = 1, and 𝓢 the set of free words of Y. For a point c of the cube let d_c be the number of τ ∈ 𝓣 with c ∈ Q(τ). For σ ∈ 𝓢 let d_σ be the number of τ ∈ 𝓣 with τ∼σ, and U_σ the number of points of Q(σ) that lie in no Q(τ), τ ∈ 𝓣. Two different edges of the cube share at most one point, so Σ_c d_c = 2|𝓣|, and Σ_c d_c² is 2|𝓣| plus the number of ordered pairs of different τ, τ' ∈ 𝓣 with τ∼τ'. The cubes Q(σ), σ ∈ 𝓢, are disjoint. So

H(Y) = Σ_c d_c(2-d_c) + Σ_{σ∈𝓢} ((ω(σ)+2-2d_σ)Y_σ - Y_σ²), and hence

(6) 2^k - H(Y) = Σ_{c: d_c≥1} (d_c-1)² + Σ_{σ∈𝓢} t_σ + (number of points in no Q(τ), τ ∈ 𝓣∪𝓢), where t_σ = U_σ - (ω+2-2d)y + y²

with ω = ω(σ), d = d_σ and y = Y_σ > 0. We show that **t_σ ≥ 0** in all cases. Each τ ∈ 𝓣 covers at most two points of Q(σ), so U_σ ≥ 2^ω - 2d. If ω = 1, then τ ≠ σ covers at most one of the two points, so U_σ ≥ 2-d.

- d = 0. Then U_σ = 2^ω. For ω = 0, t_σ = (1-y)². For ω = 1, t_σ = (1-y)(2-y) ≥ (1-y)², as y < 1. For ω = 2, t_σ = (2-y)². For ω ≥ 3, t_σ ≥ 2^ω - (ω/2+1)² ≥ 7/4.
- ω = 1 and d = 1. Then t_σ ≥ 1 - y + y² ≥ 3/4.
- d ≥ 1 and ω+2-2d ≤ 0. (This covers ω = 0, and ω = 1 with d ≥ 2.) Then t_σ ≥ U_σ + y².
- ω ≥ 2 and 1 ≤ d < ω/2+1. Then t_σ ≥ 2^ω - 2d - (ω/2+1-d)². This is a concave function of d, so it is at least the smaller of its values at d = 1 and d = ω/2+1, which are 2^ω-2-ω²/4 and 2^ω-ω-2. For ω ≥ 3 both are at least 3. For ω = 2 only d = 1 occurs, with the value 1.

So H(Y) ≤ 2^k for every terminal Y, and by (5) H(x) = E H(Y) ≤ 2^k. ∎

## 5. Proof of Theorem 3

Let ρ = ε/(33k·2^k) as in the theorem. So 1/ρ ≥ 66·2^k ≥ 264 and Λ ≥ ln 264 > 5.57. Suppose there is a colouring without the required cycles on N = ⌊(1+ε)2^k·l⌋ points; if there is one on more points, we keep only N of them. We have N ≤ 2^{k+1}·l, and 2l_i ≥ 5Λ/ρ ≥ s for all i.

*Size of g = g(N).* By (2), g ≤ (20Λ/ρ³)·ln(4^{k+1}l²s). We claim g ≤ εl/4. For this it is enough that

(7) l ≥ B·(2 ln l + ln(4^{k+1}s)), where B = 80Λ/(ερ³).

The function l/(2 ln l + c) increases for l ≥ 3 if c ≥ 0. So it is enough to check (7) with l replaced by the real number L = L(k,ε) = 1100Λ²/(ερ³). From 2^k ≤ 1/(66ρ) we get 4^{k+1}s ≤ (4/(66ρ)²)·(5Λ/ρ) = (20/4356)·Λ·ρ^{-3}, so ln(4^{k+1}s) ≤ 3Λ + ln Λ - 5.38 ≤ 3.01Λ. From 1/ε = 1/(33k·2^k·ρ) ≤ 1/(264ρ) we get L ≤ (1100/264)·Λ²·ρ^{-4}, so ln L ≤ 4Λ + 2 ln Λ + 1.43 ≤ 4.88Λ. (At Λ = ln 264 we have 2 ln Λ + 1.43 < 4.87 < 0.88Λ, and (2 ln Λ + 1.43)/Λ decreases for Λ ≥ ln 264.) So the right side of (7) at L is at most B·(9.76+3.01)Λ < 1022·Λ²/(ερ³) < L. This proves the claim. In particular g ≤ l, and Section 4 applies.

*Size of β'.* As m ≥ l, we have M ≤ N/(2l) ≤ 2^k. So β' ≤ 4kρ·4^k + 2^k/(2l) = (4/33)·ε·2^k + 2^k/(2l) ≤ ε·2^k/8, because 1/8 - 4/33 = 1/264 and l ≥ 132/ε.

*Conclusion.* By (4) and Lemma 4, M ≤ |y| + β' ≤ 2^{k-1} + 2β' ≤ 2^{k-1}(1+ε/2). So

N = 2(l+g)M ≤ (1+ε/4)(1+ε/2)·2^k·l ≤ (1+7ε/8)·2^k·l.

But N > (1+ε)2^k·l - 1. So ε·2^k·l/8 < 1, which is false. This proves Theorem 3, and Theorem 2 with it. ∎

## 6. Vectors close to the maximum

A *partition of the cube* means here a set of words whose subcubes are disjoint and cover {0,1}^k. Let O' be the set of all vectors x whose support is a partition of the cube into subcubes of dimension 0, 1 or 2, with x_τ = v(τ) := max(1,ω(τ)) on the support. (So the values are 1, 1, 2 for a point, an edge, a square.) Let O ⊆ O' be the subset of those without subcubes of dimension 0. For x ∈ O' we have

|x| = 2^{k-1} + n_0(x)/2, where n_0(x) is the number of points (subcubes of dimension 0) in the support.

So |x| = 2^{k-1} exactly for x ∈ O. For a vector a let

‖a‖ = Σ_σ 2^{ω(σ)}|a_σ|, λ(a) = max_c Σ_{τ: c∈Q(τ)} |a_τ|, where c runs over the points of the cube.

Both are convex, and both are multiplied by t if a is multiplied by t ≥ 0.

**Lemma 5.** |Q(a,b)| ≤ ‖a‖·λ(b) for all vectors a, b. In particular |Q(x,a)| ≤ 2‖a‖ for x ∈ O'.

*Proof.* If τ∼σ, then Q(τ) contains a point c of Q(σ). So |Q(a,b)| ≤ Σ_σ |a_σ| Σ_{c∈Q(σ)} Σ_{τ: c∈Q(τ)} |b_τ| ≤ Σ_σ |a_σ|·2^{ω(σ)}·λ(b). For x ∈ O' every point c lies in one subcube of the support, so λ(x) ≤ 2. ∎

**Lemma 6 (separation).** For x ≠ x' in O' we have -Q(x-x') ≥ |x-x'|/6.

*Proof.* For σ ∈ supp x let ex(σ) = (Σ v(τ) over all τ ∈ supp x' with τ∼σ) - v(σ). For τ ∈ supp x' define ex'(τ) in the same way with x and x' exchanged. As supp x is a partition, Q(x) = Σ v(σ)² and Q(x,x') = Q(x) + Σ_σ v(σ)ex(σ). The same holds for x'. So

-Q(x-x') = 2Q(x,x') - Q(x) - Q(x') = Σ_{σ∈supp x} v(σ)ex(σ) + Σ_{τ∈supp x'} v(τ)ex'(τ).

*ex ≥ 0.* The τ ∈ supp x' with τ∼σ cover Q(σ), and each has v(τ) ≥ 1. If σ is a point, there is one such τ. If σ is an edge, there is a single τ, which is σ or a square, or there are at least two. If σ is a square, there is a single τ, which is σ, or there are at least two. In all cases ex(σ) ≥ 0. By symmetry ex' ≥ 0.

Let A = supp x \ supp x' and A' = supp x' \ supp x. Let A_0 be the set of σ ∈ A with ex(σ) = 0, and A'_0 the set of τ ∈ A' with ex'(τ) = 0. We look at σ ∈ A_0.

- If σ is a point, it is covered by a single τ with v(τ) = 1 and τ ≠ σ. So τ is an edge that contains the point σ. It is not in supp x, as σ is. The other end of τ is covered by another member of supp x. So ex'(τ) ≥ 1+1-1 = 1.
- σ is not an edge: for an edge σ ∉ supp x' we have seen that the sum is at least 2, so ex(σ) ≥ 1.
- If σ is a square, the sum is 2 and σ ∉ supp x', so there are exactly two τ, with v(τ) = 1, and they cover the four points of σ. So they are two disjoint edges of σ. They are not in supp x, as σ is, and ex'(τ) = 2-1 = 1 for both.

So every σ ∈ A_0 can be mapped to an edge τ ∈ A' \ A'_0. An edge τ is hit at most twice: either by points of supp x, and τ has only two points, or by a square of supp x that contains τ, and there is at most one; not both, as supp x is a partition. So |A_0| ≤ 2|A' \ A'_0|, and by symmetry |A'_0| ≤ 2|A \ A_0|. As ex and ex' are nonnegative integers and v ≥ 1,

-Q(x-x') ≥ |A \ A_0| + |A' \ A'_0| ≥ (|A|+|A'|)/3 ≥ |x-x'|/6.

The last step uses that all values are at most 2, and that x and x' agree on supp x ∩ supp x'. ∎

**Lemma 7 (stability).** Let k ≥ 2 and η = 2^{-k-34}/k. If x is capped, H(x) ≥ 2^k - η and |x| ≤ 2^{k-1} + 1/100, then there is x∗ ∈ O with |x-x∗| ≤ 1/100.

*Proof.* Let Y be the random terminal vector of (5). Put def(Y) = 2^k - H(Y). So def(Y) ≥ 0 by Lemma 4, and E def(Y) = 2^k - H(x) ≤ η. Let Y' be an independent copy of Y.

*Step 1 (an identity).* As E H(Y) = H(x) = H(E Y), and H is a linear function minus Q, we have E Q(Y) = Q(E Y). So **E Q(Y-Y') = 2E Q(Y) - 2Q(E Y) = 0.**

Now we choose for every value of Y a vector X = X(Y) ∈ O' and put U = Y - X.

*Step 2 (good outcomes: def(Y) < 3/4).* By (6) all d_c ≤ 1, every point of the cube lies in some Q(τ) with τ ∈ 𝓣∪𝓢, and t_σ < 3/4 for all σ ∈ 𝓢. By the list of cases in the proof of Lemma 4, and as U_σ is an integer, every σ ∈ 𝓢 is of one of two kinds.

- *First kind:* d_σ = 0, ω(σ) ≤ 2 and |Y_σ - v(σ)| ≤ √t_σ.
- *Second kind:* d_σ ≥ 1, ω(σ)+2-2d_σ ≤ 0, U_σ = 0 and Y_σ ≤ √t_σ. So Q(σ) is covered by the Q(τ), τ ∈ 𝓣.

If σ is of the second kind and ω = ω(σ) ≥ 3, then 2d_σ ≥ 2^ω, as each τ covers at most two points, so t_σ ≥ (2d_σ-ω-2)Y_σ ≥ (2^ω-ω-2)Y_σ ≥ 3Y_σ.

Let X have the support 𝓣 ∪ {σ ∈ 𝓢 of the first kind}, with the values v(τ). These subcubes are disjoint, and they cover the cube, as subcubes of the second kind are covered by 𝓣. So X ∈ O'. The vector U is supported on 𝓢. The subcubes of 𝓢 are disjoint, so |𝓢| ≤ 2^k, and by Cauchy–Schwarz Σ_{σ∈𝓢} √t_σ ≤ √(2^k·def(Y)). As 2^ω/(2^ω-ω-2) ≤ 8/3 for ω ≥ 3,

‖U‖ ≤ 4√(2^k·def(Y)) + (8/3)·def(Y), |U| ≤ √(2^k·def(Y)) + def(Y)/3, λ(U) ≤ 1.

*Step 3 (bad outcomes: def(Y) ≥ 3/4).* Let X be one fixed element of O. For integers d ≥ 1 we have d ≤ 1+(d-1)². So by (6) Σ_c d_c ≤ 2^k + Σ_{c: d_c≥1} (d_c-1)² ≤ 2^k + def(Y). For σ ∈ 𝓢 we have t_σ ≥ Y_σ² - (ω(σ)+2)Y_σ, so Y_σ ≤ ω(σ)+2+t_σ (this is clear if Y_σ ≤ 1; otherwise divide by Y_σ). So

‖Y‖ ≤ Σ_c d_c + Σ_{σ∈𝓢} 2^{ω(σ)}(ω(σ)+2+t_σ) ≤ (k+3)·2^k + (2^k+1)·def(Y).

With ‖X‖ ≤ 2^{k+1} and 1 ≤ (4/3)·def(Y) we get

‖U‖ ≤ (k+5)·2^k + (2^k+1)·def(Y) ≤ (2k+12)·2^k·def(Y),
|U| ≤ |x| + 2^{k-1} ≤ 1.35·2^k·def(Y),
λ(U) ≤ λ(Y) + 2 ≤ k+5+def(Y).

In the last line we used that a point c lies in at most one Q(σ), σ ∈ 𝓢, so λ(Y) is at most the maximum of d_c + (k+2+t_σ) over c and σ, and d_c ≤ 1+(d_c-1)² if d_c ≥ 1; by (6) this is at most k+3+def(Y). Finally Q(Y,X) ≥ 0, Q(X) = Σ ω(τ)² ≤ 2^k over the support of X, and Q(Y) = Σ (ω(τ)+2)Y_τ - 2^k + def(Y). So

Q(U) ≤ Q(Y) + Q(X) ≤ (k+2)|x| + def(Y) ≤ (k+5)·2^k·def(Y).

*Step 4 (expectations).* Let ε_0 = 2^k·η = 2^{-34}/k. As E√def(Y) ≤ √η, and as the probability of a bad outcome is at most 4η/3,

E‖U‖ ≤ 4√ε_0 + (2k+15)ε_0, E|U| ≤ √ε_0 + 1.7ε_0, E λ(U) ≤ 1 + (4/3)(k+5)η + η ≤ 1.0001.

*Step 5 (expansion).* Let X' = X(Y') and U' = Y'-X'. Then Y-Y' = (X-X') + (U-U'), and Step 1 gives

E[-Q(X-X')] = 2E Q(X-X',U-U') + E Q(U-U').

By Lemma 5, |Q(X-X',U-U')| ≤ 4‖U-U'‖ ≤ 4‖U‖ + 4‖U'‖, so the first term is at most 16E‖U‖. The second term is 2E Q(U) - 2Q(E U). For good outcomes Q(U) ≤ ‖U‖λ(U) ≤ ‖U‖, so E Q(U) ≤ E‖U‖ + (k+5)ε_0. By convexity |Q(E U)| ≤ ‖E U‖·λ(E U) ≤ 1.0001·E‖U‖. Together

E[-Q(X-X')] ≤ 18.001·E‖U‖ + 2(k+5)ε_0.

*Step 6 (conclusion).* By Lemma 6 (and trivially if X = X'),

E|X-X'| ≤ 6E[-Q(X-X')] ≤ 432.1√ε_0 + (228.1k+1680.2)ε_0.

So there is a value x∗ of X with E|X-x∗| ≤ E|X-X'|. As x = E Y,

|x-x∗| ≤ E|Y-X| + E|X-x∗| ≤ 433.1√ε_0 + (228.1k+1682)ε_0 ≤ 0.003.

Here √ε_0 ≤ 2^{-17.5} < 5.4·10^{-6}, and (228.1k+1682)ε_0 = (228.1+1682/k)·2^{-34} < 10^{-6}. Finally x∗ ∈ O' and 2^{k-1} + n_0(x∗)/2 = |x∗| ≤ |x| + 0.003 < 2^{k-1} + 1/2. So n_0(x∗) = 0, that is, x∗ ∈ O. ∎

## 7. The structure of an extremal colouring

We prove the upper bound in Theorem 1. Let k ≥ 2, l ≥ 2^{12k+182} and N = 2^k·l + 1, and suppose there is a colouring of the edges of K_N with k colours and without a C_{2l+1} in one colour. Put

**ρ = 2^{-3k-38}/k²**, Λ = ln(1/ρ) = (3k+38)ln 2 + 2 ln k, **η = 2^{-k-34}/k**, g = g(N).

*Size of g.* We claim **g ≤ 2^{-2k-35}·l/k**. By (2) it is enough that (20Λ/ρ³)(2 ln N + ln s) ≤ 2^{-2k-35}·l/k. As N = 2^k·l+1, the quotient l/(2 ln N + ln s) increases with l, so we may take l = 2^{12k+182}. As ρ^{-3} = k^6·2^{9k+114}, the inequality then reads

20k^7·Λ·(2 ln N + ln s) ≤ 2^{k+33}.

Now N ≤ 2^{13k+183}, and s ≤ 5Λ/ρ ≤ 1/ρ², so ln s ≤ 2Λ. So the left side is at most

T(k) = 20k^7·Λ·(2(13k+183)ln 2 + 2Λ).

For 2 ≤ k ≤ 13 the inequality T(k) ≤ 2^{k+33} is seen from the following table.

| k | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| log_2 T(k) < | 24.8 | 29.1 | 32.2 | 34.7 | 36.7 | 38.4 | 39.9 | 41.2 | 42.4 | 43.5 | 44.5 | 45.4 |
| k+33 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 |

For larger k we use induction. Λ/k = 3 ln 2 + (38 ln 2 + 2 ln k)/k decreases with k, since the derivative of the last term has the sign of 2 - 38 ln 2 - 2 ln k < 0. Also (13k+183)/k decreases. So T(k)/k^9 decreases, and for k ≥ 13

T(k+1)/T(k) ≤ ((k+1)/k)^9 ≤ (14/13)^9 < 1.95 < 2.

So T(k) ≤ 2^{k+33} for all k ≥ 2, and the claim is proved. In particular g ≤ l. As 2l ≥ s and ρ ≤ 1/250, Section 4 applies with l_1 = ... = l_k = l. We use its notation: m, M, β', v, y, V_τ.

*Closeness to O.* We have 2^{k-1} - 2^{k-1}g/l ≤ 2^{k-1}·l/(l+g) ≤ M ≤ N/(2l) = 2^{k-1} + 1/(2l). So

β' ≤ 1.1·kρ·4^k + 2^k/(2l) = (1.1/16)·η + 2^k/(2l) ≤ 0.07η + 0.01η < η/8,

and by (4)

2^k - H(y) = 2^k - 2|y| + F(y) ≤ 2^k - 2M + 4β' ≤ 2^k·g/l + 4β' ≤ η/2 + η/2 = η.

Also |y| ≤ M ≤ 2^{k-1} + 1/100. So Lemma 7 gives x∗ ∈ O with |y-x∗| ≤ 1/100. As |v-y| ≤ β', we have **|v-x∗| ≤ 0.0101**. Note that 2l ≤ 2m ≤ 2.001l. Also |Del| ≤ 2kρN² ≤ 2^{-k-36}·l²/k.

*Cleaning.* Every colour has at most 2^{k-1} mixing parts with more than 2l points, as N < 2^{k-1}(2l+1). For each of them, with h points say, we have g(h) ≤ g ≤ l < h; take the set R of Lemma 2. Let R∗ be the union of all these sets R, over all colours. So |R∗| ≤ k·2^{k-1}·g ≤ 10^{-6}·l. Let Bad be the set of points on more than l/1000 deleted edges. So |Bad| ≤ 2000·|Del|/l ≤ 10^{-6}·l. Put V' = V \ (R∗∪Bad).

**(P0)** *For every colour i there is no path with 2l+1 kept edges of colour i inside V'∩V_∗^i.* No kept edge of colour i joins two parts, so such a path would lie in one mixing part, which has at least 2l+2 points. Cut the path to 2l+1-s ≥ 1 edges. Its two ends are outside the set R of this part. So by Lemma 2 they are joined by a path with s edges of colour i and with all inner points in R. Together this is a C_{2l+1} of colour i, a contradiction.

**(P1)** *The support of x∗ has no word of weight 2.* Suppose x∗_τ = 2 and let i, j be the places of the two stars of τ. Then |V_τ| = 2m·v_τ, so 3.979l ≤ |V_τ| ≤ 4.03l. A kept edge inside V_τ cannot have a colour c with τ_c ∈ {0,1}, since then both ends lie on the same side of the bipartite parts of colour c. So all kept edges inside V_τ have colour i or j. Let U' = V_τ∩V'. So |U'| ≥ 3.978l, and every point of U' is on at most l/1000 deleted edges.

*One of the two colours is connected (by kept edges) on a set U ⊆ U' with |U| ≥ 3.977l.* Consider the components of colour i on U'. First suppose that the union A of some of them satisfies l/1000 < |A| ≤ |U'|/2, and let B = U' \ A. All kept edges between A and B have colour j. Two points of A have a common neighbour in B in colour j, as |B| > 2l/1000, and every point of B has a neighbour in A in colour j, as |A| > l/1000. So colour j is connected on U = U'. Now suppose there is no such A. Then some component has more than |U'|/2 points. Otherwise all components would have at most l/1000 points, and adding them one by one we would find a union A as above. All other components together have at most |U'|/2 points, so at most l/1000 points. So the large component is the set U.

By symmetry let colour i be connected on U, and let u = |U|. By (P0) it has no path on 2l+2 points in U. By Kopylov's theorem with K = 2l+1 it has in U at most

max{ C(2l,2) + u - 2l, C(l+1,2) + l(u-l-1) } ≤ max{ 2l² + 2.1l, lu - l²/2 } ≤ 3.54l²

edges. By (P0) and Erdős–Gallai with q = 2l+1, colour j has at most lu kept edges in U. At most u·l/2000 pairs inside U are deleted. So u(u-1)/2 ≤ 3.54l² + lu + ul/2000. But u(u/2-l) increases for u ≥ l, so

u(u/2-l) - u/2 - ul/2000 ≥ 3.977·0.988·l² - 0.003·l² > 3.92l².

This is a contradiction, and (P1) is proved.

So 𝓜 := supp x∗ is a partition of the cube into 2^{k-1} edges, that is, a **perfect matching** of the cube, and x∗_τ = 1 for τ ∈ 𝓜. For τ ∈ 𝓜 let c(τ) be the colour i with τ_i = ∗. We have |V_τ| ≥ 1.979l for τ ∈ 𝓜, and all other classes together have at most 0.0203l points.

*Making the edges between classes robust.* Start with W_τ = V_τ∩V' for τ ∈ 𝓜. As long as there are σ ≠ τ in 𝓜 and a colour j such that there is a kept edge of colour j between W_σ and W_τ, but no matching of 2^{k+2} such edges, take a maximal matching of such edges and remove its points from W_σ and W_τ. Afterwards there is no such edge left. So this happens at most once for each triple ({σ,τ},j), and at most k·4^k·2^{k+3} ≤ 10^{-6}·l points are removed in total. At the end we have the following.

(Q1) |W_τ| ≥ 1.978l for τ ∈ 𝓜, and the set Z of all points of V in no W_τ has at most 0.021l points. Every point of every W_τ is on at most l/1000 deleted edges.

(Q2) All kept edges inside W_τ have colour c(τ). The reason is the same as in (P1).

(Q3) *All kept edges between W_σ and W_τ, σ ≠ τ in 𝓜, have colours in Δ(σ,τ) := {j : {σ_j,τ_j} = {0,1}}.* Suppose a kept edge ab, a ∈ W_σ, b ∈ W_τ, has a colour j not in Δ(σ,τ). Then it does not join V_0^j to V_1^j, so it lies in a mixing part of colour j, and σ_j = τ_j = ∗, that is, j = c(σ) = c(τ). By (Q1) and (Q2) every point of W_σ is joined in colour j to all other points of W_σ except at most l/1000, and the same holds for W_τ. So, choosing the points one after the other, we find a path with l kept edges of colour j in W_σ that ends in a, and one in W_τ that starts in b. With ab this is a path with 2l+1 edges in V'∩V_∗^j, against (P0).

(Q4) For σ ≠ τ in 𝓜 and every colour j, there is no kept edge of colour j between W_σ and W_τ, or there is a matching of 2^{k+2} such edges.

Let Γ_j be the graph on the set 𝓜 in which στ is an edge if the second case of (Q4) holds for the colour j. By (Q1) there are kept edges between any two W_σ and W_τ. So any two σ ≠ τ in 𝓜 are joined in at least one Γ_j. If στ is an edge of Γ_j, then j ∈ Δ(σ,τ) by (Q3). So the value τ_j is a proper 2-colouring of Γ_j on the points that are not isolated, and every τ with c(τ) = j is isolated in Γ_j.

(Q5) *Zigzags. Let σ ∈ 𝓜 and j ≠ c(σ). Then there is π ∈ 𝓜, π ≠ σ, with the following property. For any two points a ≠ a' of W_σ, every even t with 2 ≤ t ≤ 2l and every set of at most l/100 forbidden points not containing a, a', there is a path with t edges from a to a', all of colour j, whose points lie alternately in W_σ and W_π and avoid the forbidden points.* Change the j-th coordinate of σ. This gives another edge of the cube, disjoint from Q(σ). Some π ∈ 𝓜 meets it, so π ≠ σ. In every coordinate other than j, σ and π agree or one of them has a star. As Q(σ) and Q(π) are disjoint, Δ(σ,π) = {j}. So by (Q3) all kept edges between W_σ and W_π have colour j. Choose the points of the path one after the other, starting from a; the last one before a' must be a neighbour of both its predecessor and a'. At most l+1 points on each side are used. So each choice excludes at most (l+1) + l/100 + 2l/1000 points, and there are at least 1.978l points on each side.

## 8. End of the proof of Theorem 1

This section follows the last section of the paper of Jenssen and Skokan (see Section 10).

**(E1)** *All edges of K_N inside W_σ, also the deleted ones, have colour c(σ).* Suppose an edge xy inside W_σ has a colour j ≠ c(σ). By (Q5) with t = 2l there is a path from x to y with 2l edges of colour j. With xy this is a C_{2l+1} of colour j, a contradiction.

**(E2)** *For every point w ∈ Z there is σ ∈ 𝓜 such that all edges from w to W_σ have colour c(σ).* Suppose this is false for w. Then for each σ ∈ 𝓜 we can choose u_σ ∈ W_σ such that the colour j_σ of the edge w u_σ is not c(σ).

*Claim: there are a colour j and σ, τ in one component of Γ_j with j_σ = j_τ = j and σ_j ≠ τ_j.* Suppose not. We call a map φ from 𝓜 to the set of words of weight 1 *admissible* if φ(σ) has its star at the place c(σ) for all σ ∈ 𝓜, and j ∈ Δ(φ(σ),φ(τ)) for every j and every edge στ of Γ_j. The identity is admissible. If φ is admissible, then for σ ≠ τ the subcubes of φ(σ) and φ(τ) are disjoint, since σ and τ are joined in some Γ_j. So φ(𝓜) consists of 2^{k-1} disjoint edges of the cube, and it is again a perfect matching.

Let φ be admissible, and let D be a component of Γ_j in which no τ has c(τ) = j. If we change the j-th coordinate of φ(τ) for all τ ∈ D, we get an admissible map again: an edge of Γ_j has both ends in D or none, and for edges of Γ_i, i ≠ j, the i-th coordinates do not change.

Now let j be a colour and D a component of Γ_j that contains some τ with j_τ = j. Then c(τ) ≠ j. As every word of 𝓜 with its star at j is isolated in Γ_j, no word in D has its star at j. As the claim is false, all τ ∈ D with j_τ = j have the same value τ_j. If this value is 1, change the j-th coordinate for all words in D. Do this for all j and all such D, starting with the identity. (A change for the colour j affects only j-th coordinates, so the changes do not disturb each other.) At the end we have an admissible φ with φ(τ)_i = 0 for all τ ∈ 𝓜, where i = j_τ. But φ(𝓜) is a perfect matching, so some φ(τ) contains the point (1,...,1). For this τ we have φ(τ)_i = 1 for all i ≠ c(τ), in particular for i = j_τ. This is a contradiction, and the claim is proved.

*The cycle.* Take j, σ, τ as in the claim, and a shortest path σ = ρ_0, ρ_1, ..., ρ_t = τ in Γ_j. (These ρ_i are words; the number ρ does not occur any more.) The j-th coordinate changes in every step, and σ_j ≠ τ_j, so t is odd, and t < 2^{k-1}. All ρ_i have c(ρ_i) ≠ j, as they are not isolated in Γ_j. Put b_0 = u_σ and a_t = u_τ. By (Q4) we can choose, one after the other for i = 0, ..., t-1, kept edges a_i b_{i+1} of colour j with a_i in the set W of ρ_i and b_{i+1} in the set W of ρ_{i+1}, such that all the points a_0, ..., a_t, b_0, ..., b_t are different: there are 2t+2 ≤ 2^k points, and each point excludes at most one of the 2^{k+2} edges of a matching.

By (Q5), for i = 1, ..., t join b_i to a_i by a path with 2 edges of colour j, and at last join b_0 to a_0 by a path with 2l-1-3t edges of colour j. The number 2l-1-3t is even and lies between 2 and 2l. As the forbidden points we take each time all the other chosen points and all points of the paths found before. These are fewer than 2^{k+2} ≤ l/100 points. So together we get a path from u_σ to u_τ with t + 2t + (2l-1-3t) = 2l-1 edges of colour j. The point w is not on it, as w ∈ Z. With the edges w u_σ and w u_τ we get a C_{2l+1} of colour j, a contradiction. This proves (E2).

**(E3)** *Conclusion.* Assign every w ∈ Z to one σ as in (E2), and let U_σ be the union of W_σ and the points assigned to σ. These 2^{k-1} sets partition the N = 2^{k-1}·2l + 1 points. So |U_σ| ≥ 2l+1 for some σ. In colour c(σ), W_σ is a complete graph by (E1), has at least 1.978l points, and is completely joined to U_σ \ W_σ by (E2). Choose 2l+1 points of U_σ, as many as possible in W_σ. At most 0.022l + 1 of them are not in W_σ. So the 2l+1 points can be put on a cycle in which no two points outside W_σ are neighbours. This is a C_{2l+1} of colour c(σ), a contradiction.

So R_k(C_{2l+1}) ≤ 2^k·l + 1. With the lower bound of Section 1 this proves Theorem 1. ∎

## 9. Remarks

*Where the condition l ≥ 2^{12k+182} comes from.* Lemma 7 needs a defect η of about 2^{-k}/k. The deleted edges enter this defect with the weight kρ4^k, so ρ is about 8^{-k}/k². The set R of Lemma 2 has about ρ^{-3} points, up to logarithms, and it must be smaller than ηl/2^k. This gives 2^{11k} times a power of k; the rest of the exponent pays for that power and for the constants. We made no attempt to find the best constants.

*A condition on l is needed.* Day and Johnson (Multicolour Ramsey numbers of odd cycles, arXiv 1602.07607, Theorem 4) proved: for every odd r there is a constant δ = δ(r) > 0 such that R_k(C_r) > (r-1)(2+δ)^{k-1} for all sufficiently large k. So for every fixed l the formula of Theorem 1 is false for large k. The next statement is not in their paper in this form; it is our reading of it. Their Corollary 6 says that there is a constant c ≈ 4.7685 such that for f ≥ c·2^{(t²-3t+2)/2} the graph K_{2^f+1} has a colouring with f colours in which every odd cycle of one colour is longer than 2^t. Let 2l+1 ≤ 2^t and k ≥ f+1. Replace every point of this K_{2^f+1} by a copy of the coloured graph of Section 1 with 2^{k-f}·l points and k-f new colours. This gives R_k(C_{2l+1}) > 2^k·l·(1+2^{-f}). So the formula fails for l up to about 2^{√(2 log_2 k)}. Between this and 2^{12k+182} we do not know for which l it holds.

## 10. Related work and status

- **Bondy and Erdős** (Ramsey numbers for cycles in graphs, J. Combin. Theory Ser. B 14 (1973), 46–54): the conjecture that R_k(C_{2l+1}) = 2^k·l + 1. They also proved R_k(C_n) ≤ (k+2)!·n for odd n (as quoted in arXiv 1005.3926); Theorem 2 has the factor 2^k, but only for long cycles. For shorter cycles see the companion page proof-cycles-odd.md. The lower bound construction is classical; Day and Johnson quote it from Erdős and Graham.
- **Two colours.** R_2(C_{2l+1}) = 4l+1 for all l ≥ 2 is classical (Bondy and Erdős, Faudree and Schelp, Rosta). So Theorem 1 says nothing new for k = 2.
- **Three colours.** Łuczak (1999) proved R_3(C_n) = 4n + o(n) for odd n → ∞. Kohayakawa, Simonovits and Skokan (2005) proved R_3(C_{2l+1}) = 8l+1 for all sufficiently large l. We know both only as quoted. A. J. D. Russell (github.com/AlexxRussell/erdos-556 and Zenodo record 25295771, December 2026) claims this for all l ≥ 2, and a second text (Zenodo record 25523638) claims the same bound. Both say that they come with a formal proof in Lean 4. Both are unrefereed, and we have checked neither the texts nor the formal proofs. If one of them is right, it contains the case k = 3 of Theorem 1, without a condition on l. So Theorem 1 is of interest for k ≥ 4.
- **Łuczak, Simonovits and Skokan** (On the multi-coloured Ramsey numbers of cycles, arXiv 1005.3926): R_k(C_n) ≤ k·2^k·n + o(n) for fixed k ≥ 4, n odd, n → ∞.
- **Jenssen and Skokan** (Exact Ramsey numbers of odd cycles via nonlinear optimisation, arXiv 1608.05705): R_k(C_{2l+1}) = 2^k·l + 1 for every fixed k ≥ 2 and all sufficiently large l. So the formula of Theorem 1 is their theorem; what we add is an explicit condition on l. They write that because of the compactness arguments in their proof they "obtain no effective bound on how large n must be with respect to k". They also prove more than we do about the structure of extremal colourings, and they state (Theorem 9.15) the exact value 2^k·l + 1 for different odd lengths, for fixed k ≥ 3, when all the lengths are sufficiently large and 2l+1 is the largest. Theorem 3 is weaker than this by the factor 1+ε, but its conditions are explicit.

  Our proof owes much to theirs. The description of a colouring by subcubes of {0,1}^k with sizes as weights, the set O of extremal vectors, the bound 2^{k-1} for the norm, the idea of moving weight between two words that are not distinguishable, and the role of perfect matchings of the cube are theirs. The end of our proof (Section 8, with the preparations (Q1) to (Q5)) follows the last section of their paper. What is different is the rest: they use the regularity lemma, compactness and convex optimisation. We cut the original graph directly (Lemma 1), close paths by Lemma 2, and have short proofs of the norm bound and of its stability with explicit constants (Lemmas 4 to 7).
- **Short cycles and many colours.** The result of Day and Johnson is quoted in Section 9. A recent preprint of R. Steiner (Locally bipartite subgraphs via multicolor Ramsey numbers, arXiv 2608.02522, version 2, which replaces the withdrawn arXiv 2608.02537) states that for every fixed l the number R_k(C_{2l+1}) grows faster than every exponential function of k.

We have not found Theorem 1 for general k, or Theorems 2 and 3, with an explicit condition on l in the literature. Our search was short, and we cannot exclude that they are known.

The program code/cycles_odd_exact.py tests Lemmas 1, 4, 5 and 6, single steps of the proof of Lemma 2 and the claim in (E2) on small cases, and checks the numerical inequalities for a range of k. It does not test Lemma 3, Lemma 7 or Section 7 beyond their constants. These tests are not part of the proof, and the small cases are far below the range of l in Theorem 1.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.

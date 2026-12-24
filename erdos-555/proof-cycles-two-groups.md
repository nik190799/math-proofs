# Many colours between two groups of points: loops of length 6 and 10

Worked out with the help of an AI assistant.

**Status.** Not peer reviewed; no human expert has read this document. These are results about complete bipartite graphs K_{A,B}. They are relatives of problem 555, which asks about complete graphs, and settle no case of it. The graphs used are known constructions (Section 6).

## 0. Statements

"k-colouring" = colouring of the edges with k colours; "good" = no one-coloured copy of the cycle in question. A good colouring restricts to every subgraph, so if K_{A,B} has one, so has K_{A',B'} for A' ≤ A, B' ≤ B.

**Theorem 1.** Let B_k be the least N such that every k-colouring of K_{N,2N} has a one-coloured C6. Then B_k = (1+o(1)) k^(3/2).

**Theorem 2.** Let N_k(C) be the least N such that every k-colouring of K_{N,N} has a one-coloured C. Then
- (a) liminf N_k(C6)/k^(3/2) ≥ (6(√5−2))^(3/2)/(√5−1)² = 1.10331…, and limsup ≤ √2;
- (b) liminf N_k(C10)/k^(5/4) ≥ (10s)^(5/4)/(√7−1)^(3/2) = 1.23490…, s = (√7−2)/3.

**Theorem 3.** Let f(A,B) be the least number of colours in a good (C6) colouring of K_{A,B}. As n → ∞ over all integers,
- f(n³,2n³) ~ n²;
- f(n⁵,2n⁴) ~ f(2n⁵,n⁴) ~ n³;
- f(n⁷,2n⁸) ~ f(2n⁷,n⁸) ~ n⁵.

**Outside results.**
- **(FNV)** Z. Füredi, A. Naor, J. Verstraëte, *On the Turán number for the hexagon*, Adv. Math. 203 (2006) 476–496, Theorem 1.2: for all positive integers m, n, a bipartite graph with parts of size m, n and without C6 has fewer than 2^(1/3)(mn)^(2/3) + 16(m+n) edges. We write E(m,n) = 16(m+n). (A preprint version has the larger error term O(m^(2/9)n^(8/9)+n^(2/9)m^(8/9)+m+n), which would also be enough everywhere below.) The same theorem shows that the bound is asymptotically sharp for n = 2m.
- **(K)** Kahn's theorem, only through Lemma 1 of [proof-cycles-6-10.md](proof-cycles-6-10.md), where it is quoted from a survey, and only for Section 3 (Theorem 2 and 3.6).
- Prime number theorem: consecutive primes have ratio → 1.

Lemmas and sections marked [cited] are those of [proof-cycles-6-10.md](proof-cycles-6-10.md).

**Upper bound used throughout.** If K_{A,B} has a good k-colouring for C6, some class has ≥ AB/k edges, so

(0.1) k ≥ AB / (2^(1/3)(AB)^(2/3)+E(A,B)).

## 1. Theorem 1

*Upper bound.* Let K_{N,2N} have a good k-colouring. By (0.1), k ≥ 2N²/(2N^(4/3)+O(N)) = (1−o(1))N^(2/3), so N ≤ (1+o(1))k^(3/2). Hence B_k ≤ (1+o(1))k^(3/2).

*Lower bound.* Let q be prime, X = F_q³, Y = F_q³×{1,2}. Give the pair (x,(y,i)) the colour

λ(x,y) = (x1y1−x2−y2, x1²y1−x3−y3) ∈ F_q².

These are q² colours on K_{q³,2q³}. In class (A,B) replace y2, y3 by y2+A, y3+B: the class is Γ3(F_q) with every line taken twice. Γ3 has no C4, C6 (Lemma 6 [cited]), and with at most two copies of each line there is still no C6 (Lemma 3 [cited], c = 3). So the colouring is good.

For given k let q be the largest prime with q² ≤ k. Then B_k > q³ = (1−o(1))k^(3/2). ∎

## 2. The star rule

Let Γ be a graph and c ≥ 3. Give each vertex v of Γ a set F(v) of at most c−1 *clones*, disjoint for different v. Call v *heavy* if |F(v)| ≥ 2. For every edge uv of Γ allow edges between F(u) and F(v) as follows: all of them if u or v is not heavy; if both are heavy, choose one of the two ends, say u, and one clone u₀∈F(u), and allow only the edges from u₀ to F(v). There are no other edges. The choices for different edges uv are unrelated.

**Lemma A (star rule).** If Γ has no cycle of length ≤ 2c, the resulting graph has no C_{2c}.

*Proof.* Let Z be a C_{2c} in it. Z projects to a closed walk of length 2c in Γ. The edges of the walk form a connected subgraph T with at most 2c edges and no cycle, so T is a tree. Let n_v be the number of vertices of Z in F(v), and e_uv the number of edges of Z between F(u) and F(v), for an edge uv of T.

1. *e_uv = 2.* A closed walk crosses each edge of a tree an even number of times, so e_uv ≥ 2. If u is not heavy, all these edges meet the only element of F(u), which has degree 2 in Z. If u, v are both heavy, all these edges meet one vertex, the centre of the star. So e_uv ≤ 2.
2. *n_v = deg_T(v).* Count the edges of Z at F(v): 2n_v = Σ_u e_uv = 2deg_T(v). Also 2c = Σe_uv = 2|E(T)|, so T has c edges.
3. *T has an edge uv whose two ends both have degree ≥ 2.* Otherwise T is a star with c edges, and its centre has n = c > c−1 clones on Z.
4. By 2, n_u, n_v ≥ 2, so u and v are heavy. Let u₀∈F(u) be the centre chosen for uv (the other case is symmetric). Both Z-edges between F(u) and F(v) meet u₀, so both Z-edges at u₀ go to F(v). Remove these two edges from Z. What remains is the isolated vertex u₀ and a path P through all other vertices of Z. No edge of P lies over uv, so P projects into one component of T−uv; it contains the Z-neighbours of u₀ in F(v), so this is the component of v. Hence u₀ is the only vertex of Z over the component of u, and n_u = 1. Contradiction. ∎

Lemma 3 of the cited page is the special case in which one side has no heavy vertex.

## 3. Theorem 2

| | c | σ | graph Γ | block 𝔅 |
|---|---|---|---|---|
| C6 | 3 | 2 | Γ3(F_q) | F_q²×{0,…,l−1} |
| C10 | 5 | 4 | Γ5(F_q) | F_q³×{0,…,l−1}×F_q |

**3.1 Blocks and placements.** Fix r ≥ 2 and 0 ≤ m, m' ≤ r. Let q > r be prime, l = ⌊q/r⌋, M = r+(c−2)m, M' = r+(c−2)m'. The host has left side [M]×𝔅 and right side [M']×𝔅, so its sides are Mlq^σ and M'lq^σ, where lq^σ ≥ (q^(σ+1)/r)(1−r/q).

A *left scheme* is a map c_L from [M] onto {0,…,r−1} under which m values (the *heavy* values) have c−1 preimages and the others one, and for each heavy value the choice of a *first* preimage. A *right scheme* is a map c_R from [M'] onto {0,…,r−1} with m' heavy values (no first preimage needed). S = (left, right). The pair (a,b)∈[M]×[M'] is *kept* by S unless c_L(a) and c_R(b) are both heavy and a is not first. The number of kept pairs is, for every S,

(3.1) h = (r−m)(r−m') + (c−1)[m(r−m')+m'(r−m)+mm'] = r²+(c−2)(r(m+m')−mm') ≥ r² ≥ 2.

A placement π consists of S and free *shifts*:
- C6: u∈F_q^M, v∈F_q^(M'), w∈F_q;
  φ(a,x) = (x1, x2+u_a, x3+c_L(a)l), φ(b,y) = (y1, y2+v_b, y3+c_R(b)l+w).
- C10: u, z∈F_q^M, v, z'∈F_q^(M'), τ, w∈F_q;
  φ(a,x) = B(u_a)(x1,x2,x3,x4+c_L(a)l,x5+z_a), φ(b,y) = B(−v_b)T(τ)(y1,y2,y3,y4+c_R(b)l+w,y5+z'_b),
  with B, T of Section 3.7 [cited].

Left vertices are sent to points, right vertices to lines. G(π): (a,x) and (b,y) are joined iff (a,b) is kept and φ(a,x) ~ φ(b,y).

**Lemma B.** G(π) has no C_{2c}.

*Proof.* φ is injective on each block. The slabs il+{0,…,l−1}, 0 ≤ i < r, are disjoint in F_q as rl ≤ q. A point φ(a,x) determines c_L(a): its third coordinate (C6), or its fourth (C10; B does not change p4), lies in slab c_L(a). A line determines c_R(b): l3−w (C6) or l4−τl1−w (C10; T(τ) adds τl1 to l4, B changes neither l1 nor l4) lies in slab c_R(b). So a vertex of Γ in slab i has at most one preimage in each block of value i and none elsewhere: at most c−1 if i is heavy, at most one otherwise. If a point and a line that are joined both have ≥ 2 preimages, both values are heavy, and the only kept block on the left is the first one of that value, which contains at most one preimage of the point. So G(π) is a subgraph of a graph as in Lemma A, with all stars centred on the left. Γ3 has no cycle of length ≤ 6 and Γ5 none of length ≤ 10 (Lemma 6, Theorem 7 [cited]). ∎

**3.2 Labels.** For x, y∈𝔅 (x left, y right) let λ(x,y)∈F_q^σ be the label of (4.1) [cited]: for C6 (x1y1−x2−y2, x1²y1−x3−y3), for C10 that of Lemma 9. Then

(3.2) φ(a,x) ~ φ(b,y) iff λ(x,y) = Λ_ab(π),
- C6: Λ_ab = (u_a+v_b, (c_L(a)+c_R(b))l+w);
- C10: Λ_ab = (u_a+v_b, τ, (c_L(a)+c_R(b))l+w, z_a+z'_b).

For C6 this is read off the equations; for C10 it is (3.5) [cited] with u = u_a, u' = v_b, κ = c_L(a)l, κ' = c_R(b)l+w, z = z_a, z' = z'_b.

Every pair of the host has a left and a right end, so no choice of directions is needed (Lemma 2 of the cited page is not used), no polarity is needed, and there are no pairs inside blocks.

**3.3 Packing hypotheses.** V = [M]×[M']×F_q^σ, n = MM'q^σ. To π belongs the set e(π) = {(a,b,Λ_ab(π)) : (a,b) kept}, of exactly h elements. F is the family of all e(π).

- *Degrees.* Let n1 be the number of schemes S keeping (a,b). Permuting [M] and [M'] permutes the schemes, so n1 does not depend on (a,b); and n1/n_S = h/(MM') > 0, n_S the number of schemes. For each such S and each λ, Λ_ab(π) = λ is: C6, one linear condition on (u,v), and w is determined; C10, one on (u,v), one on (z,z'), and τ, w are determined. So **every** degree equals D = n1·q^(M+M'−1) (C6), D = n1·q^(2(M+M'−1)) (C10). (C1) holds with g = 0.
- *Codegrees.* Two elements of V with the same (a,b) and different λ are never in one e(π). If (a,b) ≠ (a',b'), the forms u_a+v_b and u_{a'}+v_{b'} are linearly independent, as they do not have the same variables; the same holds for z, z'. So the codegree is at most n_S·q^(M+M'−2) (C6), n_S·q^(2(M+M'−2)) (C10), that is at most (n_S/n1)D/q. Since n^(−1/5) = (MM')^(−1/5)q^(−σ/5) and σ/5 < 1, this is ≤ n^(−1/5)D for q large: (C2).



**3.4 Colouring.** Fix α∈(0,1). By Lemma 1 [cited; rests on (K)], for q large at most (1+α)n/h placements have sets covering V. Colour the pair (a,x),(b,y) by one of these placements whose set contains (a,b,λ(x,y)). By (3.2) the pair is an edge of that G(π), so by Lemma B the colouring is good. Therefore, for all large primes q:

(3.3) K_{A,A'} with A = Mlq^σ, A' = M'lq^σ has a good colouring with at most κq^σ colours, κ = (1+α)MM'/h.

**3.5 From primes to all k.** Take m = m'. For large k let q be the largest prime with κq^σ ≤ k; then q = (1−o(1))(k/κ)^(1/σ), and N_k > Mlq^σ ≥ (M/r)(1−r/q)q^(σ+1). With β = (σ+1)/σ:

liminf_k N_k/k^β ≥ (M/r)κ^(−β).

The left side does not depend on r, m, α. Let m = ⌊sr⌋, r → ∞, α → 0. Then M/r → 1+(c−2)s, and h/r² → 1+(c−2)(2s−s²), so

(3.4) liminf N_k/k^β ≥ (1+(c−2)(2s−s²))^β / (1+(c−2)s)^(2β−1), 0 ≤ s ≤ 1.

- C6 (c = 3, β = 3/2): (1+2s−s²)^(3/2)/(1+s)². At s = √5−2: s²+4s = 1, so 1+2s−s² = 6s. Value 1.10331…
- C10 (c = 5, β = 5/4): (1+6s−3s²)^(5/4)/(1+3s)^(3/2). At s = (√7−2)/3: 3s²+4s = 1, so 1+6s−3s² = 10s and 1+3s = √7−1. Value 1.23490…

Both s are the maxima on [0,1].

*Upper bound in (a).* (0.1) with A = B = N gives k ≥ (1−o(1))N^(2/3)/2^(1/3), so N ≤ (√2+o(1))k^(3/2). ∎

**3.6 Extra: all ratios between 1 and 2 (C6).** Let 1 ≤ λ ≤ 2 be fixed and N_k(λ) the least N such that every k-colouring of K_{N,⌊λN⌋} has a one-coloured C6. Let 1 ≤ A ≤ 2/λ, M = ⌊Ar⌋ and M' = ⌈λM⌉ ≤ 2r. By (3.1), h/r² → 2(1+λ)A−λA²−2, hence

liminf N_k(λ)/k^(3/2) ≥ (2(1+λ)A−λA²−2)^(3/2)/(λ^(3/2)A²), limsup ≤ √(2/λ).

The best A is the positive root of λA²+(1+λ)A = 4 if λ ≤ 3/2, and A = 1 if λ ≥ 3/2, where the lower constant is 1. The bounds meet only at λ = 2.

**3.7 What this method cannot do.** For λ = 1, take unequal shares s ≤ t of heavy values on the left and right and keep only a share (1+s)/(1+t) of the right vertices, spread evenly over all blocks. This gives (1+s+t−st)/((1+s)(1+t)) in place of (1+2s−s²)/(1+s)²; the derivative in t has the sign of −2s ≤ 0, so t = s is best. This says nothing about uneven choices or other patterns.

## 4. Theorem 3

**Lemma C.** Let E be a finite group of order s²t. Let A_1,…,A_t be subgroups of order s and C a subgroup of order st such that
- (i) A_i ∩ C = {1} for all i;
- (ii) A_i ∩ A_j = {1} for i ≠ j;
- (iii) a_i a_j a_k = 1 with a_i∈A_i, a_j∈A_j, a_k∈A_k and i, j, k distinct implies a_i = a_j = a_k = 1.

Then K_{s²t,st²} splits into st graphs, each without C4 and C6.

*Proof.* Points: the s²t elements of E. Lines: the cosets gA_i, i = 1,…,t; there are t·st of them (counted with i). Since |A_i||C| = |E| and A_i ∩ C = {1}, every element of E is ac with unique a∈A_i, c∈C. So for a point x and a line gA_i exactly one c∈C has g^(−1)x∈A_i c, that is xc^(−1)∈gA_i; this depends only on the coset. Colour the pair by c. The map x ↦ xc^(−1) carries class c to class 1, in which x is joined to gA_i iff x∈gA_i. In class 1 two lines through a point have different i. A C4 would give x, x' distinct with x^(−1)x'∈A_i∩A_j, i ≠ j, against (ii). A C6 with points x, x', x'' has x^(−1)x'∈A_i, x'^(−1)x''∈A_j, x''^(−1)x∈A_k, all ≠ 1, with product 1, and i, j, k are pairwise different because any two of the three lines share a point of the cycle. This contradicts (iii). ∎

By Lemma 3 [cited] (it is symmetric in the two sides), doubling all points, or all lines, keeps every class free of C6. Hence

(4.1) f(2s²t, st²) ≤ st, f(s²t, 2st²) ≤ st.

By (0.1), as AB = 2s³t³ and 2^(1/3)(2s³t³)^(2/3) = 2s²t², (4.1) is asymptotically best as soon as E(A,B) = o(s²t²). For (s,t) = (q²,q) or (q,q²) E(A,B) is of order q⁵ against q⁶; for (q²,q³) or (q³,q²), q⁸ against q^10; for (q,q), q³ against q⁴. The passage from primes q to all integers n is monotonicity with the least prime q ≥ n, q = (1+o(1))n. It remains to give the splittings.

**4.1 (s,t) = (q²,q).** Here a direct colouring is shorter than a group. Points x = (α,x2,x3), α, x2∈F_{q²}, x3∈F_q; lines y = (y1,y2,y3), y1, y3∈F_q, y2∈F_{q²}; N(α) = α^(q+1). Colour

(y1α−x2−y2, y1N(α)−x3−y3) ∈ F_{q²}×F_q.

This splits K_{q⁵,q⁴} into q³ classes, each a translate (in y2, y3) of class 0. Two neighbours of a point with equal y1 coincide; two neighbours of a line with equal α coincide. C4: y1(α−α') = y1'(α−α') gives y1 = y1', contradiction. C6: let α, α', α'' be the (pairwise different) first coordinates of the points and y1, y1', y1'' those of the lines, and let d1, d2, d3 be the successive differences of the vectors (α,N(α))∈F_q³. Then y1d1+y1'd2+y1''d3 = 0 and d1+d2+d3 = 0, so (y1−y1'')d1+(y1'−y1'')d2 = 0. As y1 ≠ y1'', d1 and d2 are dependent over F_q, so the three points (α,N(α)) lie on a line of F_q³. But on a line α₀+tβ, β ≠ 0, N(α₀+tβ) is a polynomial in t of degree 2 with leading coefficient N(β) ≠ 0, so it meets a non-vertical line at most twice; a vertical line meets the graph once. Contradiction. So (4.1) holds with st = q³: hosts K_{q⁵,2q⁴} and K_{2q⁵,q⁴}.

**4.2 (s,t) = (q²,q³).** Let V = F_{q²}³ with h(v,w) = Σv_i w_i^q, and E = {(v,z)∈V×F_{q²} : z+z^q = h(v,v)} with (v,z)(w,y) = (v+w, z+y+h(v,w)). This is closed, since h(v,w)+h(v,w)^q = h(v,w)+h(w,v), and associative, since h is biadditive; |E| = q⁶·q = q⁷ = s²t. The form has q³+1 isotropic one-dimensional subspaces ⟨w⟩ (standard count for a Hermitian curve). Fix one, ⟨w_∞⟩, and for the other q³ put A_w = {(ξw,0) : ξ∈F_{q²}}, a subgroup of order q² since h(ξw,ηw) = 0. Let C = {(v,z)∈E : h(v,w_∞) = 0}, a subgroup of order q⁴·q = q⁵ = st.
- *(i), (ii).* Two independent isotropic vectors are not orthogonal: otherwise their span U of dimension 2 would satisfy U ⊆ U^⊥, but dim U^⊥ = 1. So h(ξw,w_∞) = 0 only for ξ = 0, which is (i). (ii) is clear.
- *(iii).* Let (u1,0)(u2,0)(u3,0) = 1 with u_i in three different isotropic lines. Then u1+u2+u3 = 0 and h(u1,u2)+h(u1+u2,u3) = 0. The last term is −h(u3,u3) = 0, so h(u1,u2) = 0, hence u1 = 0 or u2 = 0; then the other two are opposite and in different lines, so all are 0.

Lemma C gives K_{q⁷,q⁸} in q⁵ classes.

**4.3 (q,q)** is Theorem 1. ∎

## 5. Verification by computer

The proofs do not depend on a computation. The program [code/cycles_two_groups.py](code/cycles_two_groups.py) (Python 3, standard library) checks small cases: every class of the colourings in Theorem 1 for q = 2, 3, 5; the star rule on trees; the graphs G(π) for C6 with q = 5, 7, 11 (also with m ≠ m' for q = 5, 7) and, partly, for C10 with q = 3; the degrees and codegrees in 3.3 for q = 2; every class in 4.1 for q = 2, 3 and in 4.2 for q = 2; and the two constants. Planted errors (three copies of a class, no star rule, a wrong form) are detected. These checks say nothing about large q.

## 6. Known results used, and what is open

- The doubled quadrangle graph in Theorem 1, and copying a share √5−2 of the vertices with one orientation per edge, are from the paper (FNV), Section 2, for the largest number of edges in one graph without C6. Here all edges of the host are divided into such graphs.
- That K_{N,N} can be divided into graphs without C6 or C10 with constant 1 in place of 1.1033 and 1.2349 follows from Y. Li and K.-W. Lih, *Multi-color Ramsey numbers of even cycles*, European J. Combin. 30 (2009) 114–118; see also F. Lazebnik and A. J. Woldar, J. Graph Theory 38 (2001) 65–86.
- Lemma C is the standard coset geometry of a Kantor family; the graph in 4.1 comes from a generalised quadrangle of order (q²,q).
- We found no earlier statement of Theorems 1 to 3, after a limited search.
- For K_{N,N} and C6 the gap between 1.1033 and √2 is open. For C10 we give no upper constant.

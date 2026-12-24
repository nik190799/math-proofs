# Loops of length 10: a better lower bound for infinitely many numbers of colours

Worked out with the help of an AI assistant.

**Status.** Not peer reviewed; no human expert has read this document. The proof is by hand and rests on one quoted theorem (Kahn), as explained below. The order of growth k^(5/4) was known (Li and Lih 2009). We found no published constant.

**Theorem.** limsup_{k→∞} R_k(C10)/k^(5/4) ≥ max_{0≤ρ≤1} (1+6ρ−3ρ²)^(5/4)/(1+3ρ)^(3/2) = (10(√7−2)/3)^(5/4)/(√7−1)^(3/2) = **1.234905…**, attained at ρ = (√7−2)/3 = 0.215250….

This improves, for infinitely many k, the constant 1.2033 of [proof-cycles-6-10.md](proof-cycles-6-10.md), which holds for all k.

**What is used from there.** Two lemmas of [proof-cycles-6-10.md](proof-cycles-6-10.md):
- *Lemma 1 (covering)*, which rests on Kahn's theorem as quoted there from a survey; the original paper was not opened. For h ≥ 2, α∈(0,1) there are g, n0 such that a nonempty finite family of h-subsets of an n-set V, n ≥ n0, with (C1) all degrees in [(1−g)D,(1+g)D] and (C2) all codegrees ≤ n^(−1/5)D, has at most (1+α)n/h members covering V.
- *Lemma 5(a)* for C10: if N_q ≥ (ν−o(1))q^5 and f(N_q) ≤ κq^4 for q in an infinite set, then limsup R_k(C10)/k^(5/4) ≥ νκ^(−5/4).

Nothing else is quoted. In particular no fact about generalised polygons is used: the graph is given by four equations and its properties are proved here.

**Related work.** Dense graphs without C10 from polarities of generalised hexagons are due to F. Lazebnik, V. A. Ustimenko and A. J. Woldar, *Polarities and 2k-cycle-free graphs*, Discrete Math. 197/198 (1999) 503–513. Copying part of the vertices of a polarity graph, with one orientation per edge between copied vertices, is from Z. Füredi, A. Naor and J. Verstraëte, *On the Turán number for the hexagon*, Adv. Math. 203 (2006) 476–496, for C6; a preprint version of that paper mentions the case C10 with about 0.592·n^(6/5) edges. The constant above is what a nearly perfect packing of graphs of that density gives. We expect that the graph below is that polarity graph without a small part, but do not prove or use it.

f(N) is the least number of colours in an edge colouring of K_N with no one-coloured C10. It is nondecreasing, and f(N) ≤ k implies R_k(C10) > N. C(M,2) = M(M−1)/2.

## 1. The bipartite graph Δ(F) in characteristic 3

F is a field of characteristic 3. Δ(F) is the bipartite graph with both classes equal to F⁵, x ~ l iff

  (1.1) x2+l2 = x1l1, x3+l3 = x1l1², x4+l4 = x1l1³, x5+l5 = x1²l1³.

**Lemma A.** Δ(F) has no cycle of length 4, 6, 8, 10.

*Proof.* A vertex is determined by one neighbour and its own first coordinate. So different neighbours of one vertex have different first coordinates. Let P_0L_0P_1L_1…P_{m−1}L_{m−1} be a cycle of length 2m, 2 ≤ m ≤ 5, indices mod m; let x_i, y_i be the first coordinates of P_i, L_i, and w_i = x_{i+1}−x_i. Then w_i ≠ 0 and y_i ≠ y_{i+1} cyclically. Subtract (1.1) for P_i from (1.1) for P_{i+1}, both with L_i, and add over i:

  (1.2) Σ w_iy_i^e = 0 (e = 0,1,2,3), (1.3) S := Σ y_i³(x_{i+1}²−x_i²) = 0.

*Rewriting S.* x_{i+1}²−x_i² = w_i(2x_i+w_i) and x_i = x_0+Σ_{j<i}w_j. By (1.2) with e = 3 the part with x_0 vanishes, so S = Σy_i³w_i²+2Σ_{j<i}y_i³w_iw_j. Subtract 0 = (Σw_j)(Σy_i³w_i) = Σy_i³w_i²+Σ_{j<i}(y_i³+y_j³)w_iw_j. In characteristic 3,

  (1.4) S = Σ_{j<i} w_iw_j(y_i³−y_j³) = Σ_{j<i} w_iw_j(y_i−y_j)³.

*Which y_i coincide.* Let W(t) be the sum of the w_i with y_i = t. If at most four different values t occur, (1.2) and an invertible Vandermonde matrix give W(t) = 0 for each, so every value occurs at least twice (w_i ≠ 0), never at cyclically adjacent positions. For m = 2, 3 any two positions are adjacent: impossible. For m = 5 some value would occur three times, but a 5-cycle has no three pairwise non-adjacent positions: impossible. For m = 4 it leaves y = (a,b,a,b), a ≠ b, w = (d,ε,−d,−ε), d, ε ≠ 0.

*m = 4.* In (1.4) the pairs (i,j) = (1,0),(3,0),(2,1),(3,2) contribute dε(b−a)³, −dε(b−a)³, −dε(a−b)³, dε(b−a)³ and the others 0. So S = 2dε(b−a)³ ≠ 0, contradicting (1.3).

*m = 5.* Now y_0,…,y_4 are distinct. Put a_i = Π_{l≠i}(y_i−y_l)^(−1). By Lagrange interpolation

  (1.5) Σa_iy_i^e = 0 for e = 0,1,2,3,

and (1.2) has rank 4, so w_i = c·a_i with c ≠ 0. Hence S = c²E with E := Σ_{0≤j<i≤4} a_ia_j(y_i−y_j)³. We show, as an identity of rational functions over ℤ in variables y_0,…,y_4,

  (1.6) E·Π = −2, Π := (y_0−y_2)(y_0−y_3)(y_1−y_3)(y_1−y_4)(y_2−y_4).

The only denominators are products of differences, so (1.6) may be evaluated in F at distinct elements; −2 = 1 ≠ 0 there, so S ≠ 0, a contradiction.

*Proof of (1.6).* The y_i−y_j (i<j) are pairwise non-associated primes of ℤ[y_0,…,y_4].
(i) E is invariant under the cyclic shift y_i ↦ y_{i+1}: only the pairs {i,0} change, from a_ia_0(y_i−y_0)³ to its negative, and the difference 2a_0Σ_i a_i(y_i−y_0)³ is 0 by (1.5).
(ii) E has no pole along y_0 = y_1. Only a_0, a_1 contain this factor, once each. The term (1,0) has the numerator (y_1−y_0)³. For i ≥ 2 the terms (i,0),(i,1) add up to a_i(G(y_0)−G(y_1))/(y_0−y_1) with G(t) = (y_i−t)³/((t−y_2)(t−y_3)(t−y_4)), and the numerator of G(y_0)−G(y_1) is divisible by y_0−y_1. The other terms do not contain the factor. By (i) there is no pole along any y_i = y_{i+1} (mod 5).
(iii) Along y_i = y_j, i, j not adjacent, the pole is at most simple: a_i and a_j contain the factor once each, and the only term with a_ia_j has (y_i−y_j)³.
So E·Π is a polynomial. It is homogeneous of degree −8+3+5 = 0, hence constant.
(iv) Multiply E by y_0−y_2 and put y_0 = y_2 = u, y_1 = b, y_3 = v, y_4 = z. Then (y_0−y_2)a_0, (y_0−y_2)a_2 become H, −H with H = 1/((u−b)(u−v)(u−z)), and a_1 becomes A = 1/((b−u)²(b−v)(b−z)). The pairs (3,0),(3,2) cancel, so do (4,0),(4,2); (2,0) and the pairs without 0 and 2 give 0. There remain (1,0) and (2,1): HA(b−u)³−HA(u−b)³ = 2HA(b−u)³ = 2H(b−u)/((b−v)(b−z)) = −2/((u−v)(u−z)(b−v)(b−z)). The other factors of Π become (u−v)(b−v)(b−z)(u−z). The product is −2. ∎

**Lemma B (pairs inside blocks).** There is a constant K with f(N) ≤ K·N^(4/5) for all N ≥ 1.

*Proof.* Let N ≥ 2, m = ⌈N/2⌉, and let Q = 3^j, j ≥ 1, be the least such power with Q⁵ ≥ m; then Q ≤ 3m^(1/5). Split the points into two parts of size ≤ m and embed each in F_Q⁵. Colour a pair x, l between the parts by (x2+l2−x1l1, x3+l3−x1l1², x4+l4−x1l1³, x5+l5−x1²l1³)∈F_Q⁴. A translation of l2,…,l5 maps each class into Δ(F_Q), so it has no C10. Colour both parts with the same f(m) further colours. So f(N) ≤ f(m)+81m^(4/5). After i halvings the size is at most N/2^i+1, and after ⌈log2N⌉ it is 1. Summing, f(N) ≤ 81Σ_{i=1}^{⌈log2N⌉}((N/2^i)^(4/5)+1) ≤ K·N^(4/5). ∎

## 2. The symmetric graph

Let e ≥ 0, p = 3^e, q = 3p² = 3^(2e+1), F = F_q. The maps t ↦ t^p and t ↦ t^(3p) are additive and multiplicative bijections of F, and they are inverse to each other because t^(3p²) = t. For x, y∈F⁵ let ψ(x,y)∈F⁴ be

  ( x2+y4^p−x1y1^p, x3+y5^p−x1y1^(2p), x4+y2^(3p)−x1y1^(3p), x5+y3^(3p)−x1²y1^(3p) ).

**Lemma C (label swap).** If ψ(x,y) = (A,B,C,E), then ψ(y,x) = (C^p, E^p, A^(3p), B^(3p)). In particular ψ(x,y) = 0 iff ψ(y,x) = 0.

*Proof.* C^p = x4^p+y2−x1^py1; E^p = x5^p+y3−x1^(2p)y1; A^(3p) = x2^(3p)+y4−x1^(3p)y1; B^(3p) = x3^(3p)+y5−x1^(3p)y1². These are the coordinates of ψ(y,x). ∎

**Translations ("exactly one d").** Let D = F⁴ act on F⁵ by x+(0,d). The first coordinates of x and y do not change and the p-th and 3p-th powers are additive, so

  (2.1) ψ(x+(0,d), y+(0,d′)) = ψ(x,y)+(d_1+d′_3^p, d_2+d′_4^p, d_3+d′_1^(3p), d_4+d′_2^(3p)).

With d′ = 0: for all x, y there is exactly one d∈D with ψ(x+(0,d),y) = 0, namely d = −ψ(x,y).

Let G0 be the graph on F⁵ in which X, Y are adjacent iff X ≠ Y and ψ(X,Y) = 0; by Lemma C it is well defined. *Absolute points*, those with ψ(X,X) = 0, just get no loop.

**Lemma D.** G0 has no cycle of length 3, 4, 5, 6, 8, 10. (C7 and C9 are not excluded, and both do occur for q = 3.)

*Proof.* Let G′ be the bipartite graph on F⁵×{1,2} with (X,1) ~ (Y,2) iff ψ(X,Y) = 0. The bijection Y ↦ l = (Y1^p, Y4^p, Y5^p, Y2^(3p), Y3^(3p)) turns ψ(X,Y) = 0 into (1.1): l1² = Y1^(2p), l1³ = Y1^(3p). So G′ ≅ Δ(F) has no C4, C6, C8, C10. An even cycle X_1X_2… of G0 lifts to (X_1,1)(X_2,2)(X_3,1)…, of the same length. A cycle of odd length n lifts, going round twice, to a cycle of length 2n, with 2n different vertices; so C3 gives C6 and C5 gives C10. ∎

**Lemma E (closed 10-walks).** The edges of a closed walk of length 10 in G0 form a tree H with at most 5 edges, and each edge of H is used an even number of times.

*Proof.* The edges used an odd number of times form a graph O with all degrees even, so O is an edge-disjoint union of cycles; and |E(O)| ≤ 10 is even, since 10 is. By Lemma D cycles in G0 with at most 10 edges have 7 or 9 edges. Two of them have at least 14 edges, so O has 0, 7 or 9 edges, hence 0. So every edge is used at least twice, H has at most 5 edges, and then no cycle by Lemma D. H is connected. ∎

## 3. Blocks, schemes, clones

Fix a power r ≥ 3 of 3 and an integer 0 ≤ m ≤ r. Let q ≥ r be as in Section 2, 𝔗 an additive subgroup of F of index r, M = r+3m,

  𝔅 = {x∈F⁵ : x2∈𝔗}, W = [M]×𝔅, |W| = Mq⁵/r.

(In terms of D: 𝔅 = F×T with T = 𝔗×F³. By (2.1) a shift d′ of the second point changes the label by θ(d′) = (d′_3^p, d′_4^p, d′_1^(3p), d′_2^(3p)). Here θ(T) = {third coordinate in 𝔗^(3p)}, so **T+θ(T) = D**, though T ≠ D. This only motivates the choice of 𝔅; the proof that labels are uniform is (C1) in Section 4.)

A *scheme* S consists of a map c_S from [M] onto F/𝔗 under which m cosets have four preimages ("quadruple") and the others one; a linear order of the quadruple cosets; and for each quadruple coset the choice of one of its four blocks as "first". A *placement* is π = (S,σ,u,v,w) with σ_a∈c_S(a) for a∈[M] and u, v, w∈F^M. Put

  φ(a,x) = x+(0,σ_a,u_a,v_a,w_a).

φ maps block a bijectively onto {X : X2∈c_S(a)}. So every point of F⁵ has one or four preimages in W, in different blocks.

*Kept pairs.* {a,b} is kept by S if c_S(a) ≠ c_S(b) and, in case both cosets are quadruple and c_S(a) comes before c_S(b), a is first. So between two quadruple cosets four pairs are kept, the star from the first block of the earlier coset to all blocks of the later one. **Pairs of blocks in the same coset (clones of one class) are never kept by S**; they get their colours from other schemes, see (C1). This is also what makes it harmless that the shifts of different clones are independent. G(π) is the graph on W in which (a,x), (b,y) are joined iff {a,b} is kept and ψ(φ(a,x),φ(b,y)) = 0.

**Lemma F (clone rule).** G(π) has no C10.

*Proof.* If (a,x), (b,y) are joined, their images lie over different cosets, so they are different and adjacent in G0. (So absolute points and same-coset pairs play no role.) Let Z be a C10 in G(π). Its image is a closed 10-walk in G0; let H be the tree of Lemma E. For a vertex X of H let μ(X) be the number of vertices of Z mapped to X, that is the number of visits of the walk. The vertices of Z are different, so μ(X) ≤ 4, and μ(X) ≥ 2 only if the coset of X is quadruple.

*(a) If X, Y are adjacent in H, then μ(X) = 1 or μ(Y) = 1.* Suppose both are at least 2. The cosets of X and Y are quadruple, and different since kept pairs join different cosets. All pairs kept between them share a block, say a, in the coset of X (otherwise exchange X and Y). So every edge of Z over XY contains the one preimage z of X in block a. The number of edges of Z over XY is even and positive, and z has degree 2 in Z; so there are exactly two, both at z. Remove z from Z: the remaining path of nine vertices starts and ends over Y and never uses XY, so it stays in the component of H−XY containing Y and does not visit X. So μ(X) = 1, a contradiction.

*(b) If μ(X) = 1, then X is a leaf of H.* The two edges of Z at the only preimage of X are the only ones over edges of H at X. Every edge of H is used at least twice, so H has only one edge at X.

By (a) and (b) every edge of the tree H contains a leaf, so H is a star (possibly a single edge). The walk visits the centre at every second step, so μ(centre) = 5 > 4. Contradiction. ∎

(The same proof gives the rule with c−1 clones for C_{2c}, for every c ≥ 2, whenever closed 2c-walks in the base live on trees with every edge used an even number of times.)

*Number of kept pairs.* For every S it is

  h = C(r−m,2)+4m(r−m)+4C(m,2) = (r²+6rm−3m²−r−3m)/2,

and h ≥ 2: it is C(r,2) ≥ 3 for m = 0, at least 4m(r−m) ≥ 8 for 0 < m < r, and 4C(r,2) ≥ 12 for m = r.

## 4. Labels and hypergraph

For a < b, by (2.1), ψ(φ(a,x),φ(b,y)) = ψ(x,y)+(σ_a+v_b^p, u_a+w_b^p, v_a+σ_b^(3p), w_a+u_b^(3p)). So for a kept pair a < b, (a,x) and (b,y) are joined iff

  (4.1) ψ(x,y) = Λ_ab(π) := −(σ_a+v_b^p, u_a+w_b^p, v_a+σ_b^(3p), w_a+u_b^(3p)).

By Lemma C nothing depends on listing the pair as (a,b): the other order renames labels by a bijection. Let V be the set of all ({a,b},λ), a < b, λ∈F⁴; n = |V| = C(M,2)q⁴. Let 𝓕 be the family, with repetition, of the h-sets e(π) = {({a,b},Λ_ab(π)) : a < b, {a,b} kept by S} over all placements π.

**(C1), with all degrees equal.** Fix ({a,b},λ), a < b, a scheme S keeping {a,b}, and any σ. The four coordinates of Λ_ab(π) = λ determine, in turn, v_b; then w_b from u_a; then v_a; then w_a from u_b. All other values are free. So exactly q^(3M−4) triples (u,v,w) work, whatever λ and σ are: each kept pair has a uniform label. The degree is d₀ = n1|𝔗|^M q^(3M−4), n1 the number of schemes keeping {a,b}. The set of schemes is invariant under permutations of [M], so n1 does not depend on {a,b}, and n1/n_S = h/C(M,2) > 0, n_S being the number of schemes. So 𝓕 is nonempty and (C1) holds with D = d₀ for every g > 0. In particular every pair of blocks is kept by some scheme.

**(C2).** Two elements of V with the same block pair and different labels are in no common e(π). Let e ≠ f be two block pairs with given labels, both kept by S; fix σ. Choose b∈e∖f and b′∈f∖e. The labels of e fix v on both blocks of e. Moreover, for given values of u and w on all blocks other than b, b′, the second and fourth coordinates of the label of e determine u_b and w_b (they link u of one block of e with w of the other, and the other block of e is not b′; if e and f share a block, the conditions may also contradict each other, and then no triple works); likewise f determines u_{b′}, w_{b′}. So at most q^(M−2)·q^(2M−4) = q^(3M−6) triples work, and the codegree is at most n_S|𝔗|^M q^(3M−6) = (C(M,2)/h)·d₀/q². Since n^(−1/5) = C(M,2)^(−1/5)q^(−4/5), this is at most n^(−1/5)d₀ for q large, r and m being fixed.

## 5. Count and limits

Fix r, m and α∈(0,1). By Lemma 1, for large e at most (1+α)n/h placements cover V. An edge of K_W between (a,x) and (b,y), a < b, has exactly one element ({a,b},ψ(x,y)) of V. Colour it with a placement π of the cover whose set contains this element; then {a,b} is kept by the scheme of π and by (4.1) the edge is in G(π). So each of these colour classes is a subgraph of some G(π) and has no C10 by Lemma F. Every edge between different blocks is coloured, also when a and b are clones in some schemes or the points are absolute.

Pairs inside blocks: every block has q⁵/r points; colour all blocks with the same at most K·r^(−4/5)q⁴ new colours (Lemma B). Blocks are disjoint and C10 is connected, so no one-coloured C10 arises. Hence for all large e

  f(Mq⁵/r) ≤ κq⁴, κ = (1+α)C(M,2)/h+K·r^(−4/5).

Lemma 5(a) with ν = M/r = 1+3m/r gives limsup R_k(C10)/k^(5/4) ≥ (1+3m/r)κ^(−5/4). The left side does not depend on r, m, α. Let ρ∈[0,1], r → ∞ through powers of 3, m = ⌊ρr⌋, α → 0. Then C(M,2)/h → (1+3ρ)²/(1+6ρ−3ρ²), so

  limsup R_k(C10)/k^(5/4) ≥ (1+3ρ)·((1+6ρ−3ρ²)/(1+3ρ)²)^(5/4) = (1+6ρ−3ρ²)^(5/4)/(1+3ρ)^(3/2).

The logarithmic derivative (15/2)(1−ρ)/(1+6ρ−3ρ²)−(9/2)/(1+3ρ) has the sign of 1−4ρ−3ρ², so on [0,1] the maximum is at ρ = (√7−2)/3. There 3ρ² = 1−4ρ, so 1+6ρ−3ρ² = 10ρ, and 1+3ρ = √7−1. The value is (10(√7−2)/3)^(5/4)/(√7−1)^(3/2) = 1.234905…. ∎

Only k near κ·3^(4(2e+1)) are reached, so this is a limsup, not a bound for all k.

## 6. Verification by computer

The proof does not depend on a computation. The program [code/cycles_10_limsup.py](code/cycles_10_limsup.py) (Python 3, standard library; exact arithmetic except for the value of the constant) checks small cases:
- the swap in Lemma C, all pairs for q = 3 and random pairs for q = 27; the translation rule (2.1) with d′ = 0, all pairs for q = 3;
- the identity (1.6) at rational points;
- Lemmas A and D and the clone rule on whole graphs for q = 3;
- uniform labels, h, (4.1) and the ranks used in (C1), (C2) for small parameters;
- the value of the constant.

Planted errors are detected each time. These checks say nothing about large q or about Lemma 1.

# An explicit cubic bound for points with all distances different

## Abstract

Let f₂(n) be the least m such that any m distinct points of the plane contain n points whose C(n,2) pairwise distances are all different. We prove f₂(n) ≤ 240·n³·ln n for every n ≥ 5. For n ≥ 1100 this is smaller than the bound 8.8·n^3.75 of [all-n.md](all-n.md). The order n³ log n is not new, and for very large n a better order is known without a constant; new is only the explicit constant, valid for every n ≥ 5. The proof makes the method of Guth and Katz explicit: if Q is the number of four-point subsets of N points that contain two disjoint pairs with equal distances, then Q ≤ N³(154.74·ln N − 1162)/8 for every N ≥ 2·10¹². The proof is computer-assisted; the main program, in the folder [verify/cubic](verify/cubic/), uses interval arithmetic and whole numbers and runs in a few seconds; a second program confirms its numbers.

## 1. Results and earlier work

All point sets are finite sets of distinct points, ln is the natural logarithm, and C(a,b) is a binomial coefficient. A set is *good* if all its pairwise distances are different.

**Theorem Q** (computer-assisted). Let P be a set of N ≥ 2·10¹² points of the plane, and let Q be the number of four-point subsets of P that contain two disjoint pairs with equal distances. Then

Q ≤ N³·(154.74·ln N − 1162)/8 ≤ 19.35·N³·ln N.

**Theorem C** (computer-assisted). f₂(n) ≤ 240·n³·ln n for every n ≥ 5.

For 5 ≤ n ≤ 1099 Theorem C is weaker than the bound f₂(n) ≤ 8.8·n^3.75 (Theorem 3 of all-n.md), and we deduce it from there. For n ≥ 1100 it is stronger:

| n | 1200 | 2000 | 5000 | 10⁴ | 10⁵ | 10⁶ |
|---|---|---|---|---|---|---|
| 8.8·n^3.75 divided by 240·n³·ln n | 1.05 | 1.44 | 2.56 | 3.98 | 17.9 | 83.9 |

**Earlier work.**

- Clemen, Führer and Roche-Newton (*Geometric Sidon problems*, arXiv 2606.05841) prove that every N points of the plane contain a good subset of size at least cN^(1/3), so f₂(n) = O(n³). They give no value of the constant. For very large n their theorem is stronger than Theorem C, by the logarithm.
- The order n³ log n was known before that: Conlon, Fox, Gasarch, Harris, Ulrich and Zbarsky (*Distinct volume subsets*, arXiv 1401.6734) have good subsets of size at least cN^(1/3)/(log N)^(1/3). They attribute this bound to Charalambides, whose proof gives it after a careful analysis. Charalambides (*A note on distinct distance subsets*, arXiv 1211.1776) states cN^(1/3)/log N, and Lefmann and Thiele (*Point sets with distinct distances*, 1995) had cN^(1/4). None of them gives a value of c. (Of the paper by Lefmann and Thiele I could read only the abstract.)
- The result of Charalambides rests on Guth and Katz (*On the Erdős distinct distances problem in the plane*, arXiv 1011.4105), and so does ours. They prove that the number of quadruples (a,b,c,d) of points of P with |ab| = |cd| is O(N³ log N), without computing the constant. We follow their proof: rotations become lines in space, a polynomial partition is used for the points on many lines, and ruled surfaces are treated separately. We differ in the bookkeeping. The points on few lines are treated all at once by one random choice of lines, and the points on many lines by one inequality that is summed over j.
- Kollár (*Szemerédi–Trotter-type theorems in dimension 3*, arXiv 1405.2243) has an explicit constant for one part, the points on at least two lines. His Theorem 6 says: if at most c√m of m lines in ℂ³ lie in a plane and at most 2c√m in a quadric, then Σ(r−1) ≤ (29.1 + c/2)·m^(3/2), where the sum is over all points that lie on r ≥ 2 of the lines. This would give a smaller value of the number B₂ below (about 30 instead of 53.82). The coefficient of N³ ln N does not depend on B₂, so we do not use it. He also remarks that the constants which follow from the paper of Guth and Katz for such bounds had not been computed.
- We use a theorem of Ackerman on crossings of graphs (*On topological graphs with at most four crossings per edge*, arXiv 1509.01932).

I know of no earlier explicit constant for the theorem of Guth and Katz on pairs of equal distances, or in a bound of the form C·n³·log n for f₂(n). My search was not exhaustive.

### What is quoted

The proof uses the following theorems without proof.

(R) *If a simple graph with v vertices and e edges has a drawing with x crossings, then e ≤ (ρv²x)^(1/3) + σv, with ρ = 29 and σ = 3.2711.* This follows from Theorem 6 of Ackerman, see Section 4.2 of all-n.md.

(HS) *Let S₁, …, S_M be finite sets of points in ℝ³ and let C(D+3,3) > M. Then there is a nonzero real polynomial f of degree at most D such that for every i at most |S_i|/2 points of S_i satisfy f > 0 and at most |S_i|/2 satisfy f < 0.* This is the polynomial ham sandwich theorem of Stone and Tukey for finite sets, Corollary 4.4 in the paper of Guth and Katz.

(L) *A surface of degree d in complex projective space ℂP³ without ruled irreducible components contains at most d(11d − 18) lines.* This is due to Monge, Salmon and Cayley; Kollár, Theorem 13 and Corollary 21 (1). (Kollár states it with 24 in place of 18 and proves the form with 18. We need only 11d².)

(S) *Let V be an irreducible ruled surface of degree d in ℂP³ that is not a plane, not a smooth quadric and not a cone.* Kollár calls V a non-special ruled surface; we call it a *scroll*. *A line in V is* special *if it meets every line of the ruling. Then V contains at most two special lines, and a line in V that is not special meets at most d − 2 other lines in V that are not special.* This is Kollár, Proposition 55 (4) and (5).

(B) *Two different irreducible surfaces of degrees d and d′ have at most dd′ lines in common* (Bézout; Kollár, Proposition 14 (1)). *A line that is not contained in a surface of degree d meets it in at most d points.*

A surface is ruled if it is covered by lines. Every surface of degree 1 or 2 is ruled over ℂ, so the surfaces in (L) have only components of degree at least 3. In (S) the word cone includes cylinders, whose vertex is at infinity, and the cones of degree 2. On a cone that is not a plane, every line passes through the vertex: otherwise the cone would contain the plane spanned by the line and the vertex.

### Notation

P is a set of N points, and N ≥ N₀ = 2·10¹². We write

C₀ = (ρ/2)^(1/3), so C₀³ = 14.5, and K = 6^(1/3)/(2^(1/3) − 1) = 6.9910….

## 2. Rotations as lines

We use complex numbers for the points of the plane. A rotation g by an angle θ with 0 < θ < 2π and with centre q is given by the point (q, z) of ℂ×ℝ = ℝ³, where z = cot(θ/2). This is a bijection between all rotations other than the identity and ℝ³. For a, c ∈ P let ℓ_ac be the set of all rotations g with g(a) = c. As e^(iθ) = (z+i)/(z−i), we have g(0) = q(1 − e^(iθ)) = 2q/(1+iz). So for a = 0 the condition g(a) = c is q = c(1+iz)/2, and in general

ℓ_ac = { ( (a+c)/2 + (z/2)·i(c−a), z ) : z ∈ ℝ }.

This is a line. Its direction determines c − a and its point with z = 0 determines a + c. So we get N² different lines, none of them horizontal. A point g of ℝ³ lies on exactly k_g = |{a ∈ P : g(a) ∈ P}| of them. We call the number of lines through a point its *richness*. It is at most N, since a point g lies on at most one line ℓ_ac for each a.

Let rot = Σ_g k_g(k_g − 1), the sum over all points of ℝ³.

**Lemma C1.** Q ≤ (rot + N³)/8.

*Proof.* Let {a,b} and {c,d} be disjoint pairs in P with |ab| = |cd|. There is exactly one orientation-preserving motion with a → c and b → d. It is not the identity. It is a rotation or a translation. Two unordered pairs give eight quadruples (a,b,c,d), from the order of the two pairs and the order inside each of them. The number of quadruples that belong to rotations is at most rot, because k_g(k_g − 1) is the number of ordered pairs (a,b), a ≠ b, with g(a), g(b) ∈ P. For a translation d is determined by a, b and c, so there are at most N³ quadruples. ∎

**Lemma C2.** (a) A plane in ℝ³ contains at most N of the lines ℓ_ac. (b) Each of the two rulings of a smooth quadric (with a real equation) contains at most 2N of the lines ℓ_ac.

*Proof.* (a) Two lines ℓ_ac and ℓ_ac′ with c ≠ c′ are disjoint, and they are not parallel, because their directions (i(c−a)/2, 1) and (i(c′−a)/2, 1) are different. So a plane contains at most one line ℓ_ac for each a.

(b) If the ruling contains at most two lines ℓ_ac for each a, we are done. Otherwise it contains ℓ_ac₁, ℓ_ac₂, ℓ_ac₃ for some a. We may assume a = 0. Let Γ be the circle or the line through c₁, c₂, c₃. A rotation (q,z) maps 0 to 2q/(1+iz). So the condition that g(0) lies on the circle |c − m| = r is

|2q − m(1+iz)|² = r²(1+z²),

and the condition for a line Re(ūc) = s is Re(2ūq(1−iz)) = s(1+z²). Both are equations of degree 2 in the three real coordinates. The three lines are pairwise skew, and only one quadric contains three pairwise skew lines. So the given quadric is the set of all (q,z) with g(0) ∈ Γ. In other words, its real points are the points of the lines ℓ_0c with c ∈ Γ, where c runs through all points of Γ, not only those in P. These lines are pairwise disjoint and have different directions, so they all belong to the same ruling, and every real point of the quadric lies on one of them. If the ruling contains a line ℓ_bd of our set, then ℓ_bd meets one of the lines ℓ_0c, and so it is equal to it, because different lines of one ruling are disjoint. As different pairs give different lines, b = 0. So the ruling contains at most N of our lines, one for each c ∈ P ∩ Γ. ∎

From now on F is any subset of the N² lines ℓ_ac, and L = |F| ≤ N². The richness k_x of a point x is the number of lines of F through x. For j ≥ 2 let s_j(F) be the number of points with richness at least j. We write s_j if F is clear. We have s_j = 0 for j > N, and trivially

(1) s_j ≤ L²/(j(j−1)),

because Σk_x(k_x − 1) ≤ L²: two lines have at most one common point.

## 3. Lines in a surface

Let Z be the zero set of a nonzero real polynomial of degree at most d. We may assume that the polynomial has no multiple factors. We consider Z as a surface over ℂ and split it into irreducible components of degrees d₁, d₂, …, so Σd_i ≤ d. A *Z-line* is a line of F that lies in Z. We call a Z-line *exceptional* if

- it lies in two or more components, or
- it lies in a component that is not ruled, or
- it is a special line of a component that is a scroll.

By (B), (L) and (S) their number is at most Σ_{i<i′} d_i d_i′ + Σ 11d_i² ≤ 11d²; for a scroll note that 2 ≤ 11d_i². So

(2) *there are at most 11d² exceptional lines.*

(A component that is not real is different from its complex conjugate. A line of F is real, so if it lies in the first it also lies in the second, and it is exceptional.)

A Z-line ℓ that is not exceptional lies in exactly one component, say number i, and this one is ruled. We call a point x of ℓ *pure* if x lies in no other component. The other components together have degree at most d − d_i and do not contain ℓ, so at most d − d_i points of ℓ are not pure.

An *incidence* is a pair of a point x and a line ℓ ∈ F through x. We call it *counted* in the following cases:

- ℓ does not lie in Z;
- ℓ is a Z-line that is not exceptional, and x is not pure;
- ℓ is a Z-line that is not exceptional, x is pure, the component of ℓ is a cone or a scroll, and there is another Z-line through x.

(A cone is here never a plane.) Let c_x be the number of counted incidences at x, e_x the number of exceptional lines through x, and unc_x = k_x − c_x.

**Lemma C3.**

(a) A Z-line has at most d counted incidences.

(b) If e_x > 0, then unc_x = e_x.

(c) If e_x = 0 and unc_x ≥ 2, then x lies in only one component, and this is a plane or a smooth quadric. The unc_x lines are Z-lines in this component, and for a smooth quadric unc_x = 2. We call such points *flat*.

(d) Σ unc_x(unc_x − 1) ≤ min(2NL, 4dN²), where x runs through the flat points.

*Proof.* (a) Exceptional lines have no counted incidences. Now let ℓ be a Z-line in component i that is not exceptional. At most d − d_i points of ℓ are not pure. Let x be a pure point of ℓ whose incidence with ℓ is counted. The other Z-line through x lies in component i too. If this component is a cone, x is its vertex; this gives at most one point, and 1 ≤ d_i. If it is a scroll, the other line is one of at most two special lines, or one of at most d_i − 2 lines that are not special, by (S). This gives at most d_i points. For a plane or a smooth quadric no such incidence is counted. In all cases the sum is at most d.

(b) Incidences with exceptional lines are not counted. Let ℓ be another line of F through x. If ℓ is not in Z or x is not pure for ℓ, the incidence is counted. Otherwise let component i be the one that contains ℓ. It is ruled. An exceptional line ℓ′ through x lies in Z, and so in component i and in no other, since x lies in no other. As component i is ruled and ℓ′ is exceptional, component i is a scroll with the special line ℓ′. So there is another Z-line through x, and the incidence of x and ℓ is counted.

(c) Let ℓ₁ and ℓ₂ be two different lines whose incidences with x are not counted. They are Z-lines, not exceptional, and x is pure for them. So both lie in the one component that contains x. If this were a cone or a scroll, both incidences would be counted. So it is a plane or a smooth quadric. A smooth quadric has exactly two lines through each of its points.

(d) Each Z-line that is not exceptional lies in one component. This component is real, as remarked above. Consider a component that is a plane and contains n such lines. Its flat points contribute at most n(n−1), the number of ordered pairs of lines. By Lemma C2 (a) this is at most Nn, and at most N². For a smooth quadric with n₁ and n₂ such lines in its rulings, the contribution is at most 2n₁n₂. By Lemma C2 (b) this is at most 2N(n₁+n₂), and at most 8N². The sum over all components is at most 2NL. If there are p planes and q smooth quadrics, then p + 2q ≤ d, and the sum is at most pN² + 8qN² ≤ 4dN². ∎

If only points with unc_x ≥ 3 are considered, only planes matter in (d).

## 4. Two ways to choose the surface

**Lemma C4** (choice by lines). Let 0 < p < 1 with pL ≥ 2·10¹⁰, let d₀ = ⌊√(6.006·pL)⌋ and h(k) = 1 − (1−p)^(k−1). There is a surface Z as in Section 3, of degree at most d₀, such that

(3) Σ_x h(k_x)·c_x ≤ 1.011·d₀·L.

By (2) it has at most 11d₀² ≤ 66.066·pL exceptional lines.

*Proof.* We choose each line of F with probability p, independently. Let X be the number of chosen lines. Its mean is pL, and by Chernoff's inequality Pr(X > (1+t)pL) ≤ exp(−t²pL/(2+t)). For t = 1/1000 this is less than e^(−9000).

Suppose X ≤ 1.001·pL. A polynomial of degree at most d₀ has C(d₀+3,3) coefficients. It vanishes on a line if it vanishes in d₀ + 1 points of it. So there is a nonzero polynomial of degree at most d₀ that vanishes on all chosen lines, because C(d₀+3,3) > (d₀+1)·(d₀+1)²/6 > (d₀+1)·1.001·pL. We fix one such polynomial for each choice of lines and take its zero set Z.

Let ℓ ∈ F. For a point x of ℓ with k_x ≥ 2 let E_x be the event that at least one line through x other than ℓ is chosen. Its probability is h(k_x). For different points x of ℓ these events depend on disjoint sets of lines, so they are independent. Let H be the number of points x of ℓ for which E_x occurs, and m = Σh(k_x) its mean. All these points lie in Z. So if H > d₀, then ℓ lies in Z.

Let Y be the sum of h(k_x) over the counted incidences of ℓ. We claim that the mean of Y, restricted to the event X ≤ 1.001·pL (so Y is replaced by 0 if this event does not occur), is at most 1.01·d₀. If m ≤ 1.01·d₀, this holds because always Y ≤ m. Let m > 1.01·d₀. If H > d₀, then ℓ is a Z-line, and Y ≤ d₀ by Lemma C3 (a), because h ≤ 1. If H ≤ d₀, we use Y ≤ m. By Chernoff's inequality for the lower tail, Pr(H ≤ d₀) ≤ exp(−(m−d₀)²/(2m)). The function m·exp(−(m−d₀)²/(2m)) decreases for m ≥ 1.01·d₀, because its logarithm has the derivative 1/m − (1 − d₀²/m²)/2 and d₀ ≥ 3.4·10⁵. At m = 1.01·d₀ the exponent is less than −16, so the value is less than 10⁻⁶·d₀. So the mean is at most d₀ + 10⁻⁶·d₀.

We add this over all ℓ. The mean of Σ_x h(k_x)c_x, restricted to X ≤ 1.001·pL, is at most 1.01·d₀L. This event has probability at least 1 − e^(−9000). So for some choice of lines in this event the sum is at most 1.011·d₀L. ∎

**Lemma C5** (choice by points). Let S be a set of s ≥ 1 points in ℝ³, let J ≥ 0 be a whole number and d = K·2^(J/3). There is a surface Z of degree at most d such that for every subset S′ of S

(4) Σ_{x∈S′} c_x ≤ C₀K(1+1/d)^(2/3)·(sL)^(2/3)·d^(−1/3) + σ|S′| + (2d+1)L.

*Proof.* We start with the one set S and do J steps. Before step i, i = 0, …, J−1, there are 2^i sets. By (HS) there is a polynomial f_i of degree at most D_i = ⌈(6·2^i)^(1/3)⌉ − 1 that bisects all of them, since C(D_i+3,3) > (D_i+1)³/6 ≥ 2^i. We replace every set by its part with f_i > 0 and its part with f_i < 0. As D_i < (6·2^i)^(1/3), the product of all f_i has degree less than 6^(1/3)·Σ_{i<J} 2^(i/3) = 6^(1/3)·(2^(J/3) − 1)/(2^(1/3) − 1) < d. Let Z be its zero set. The points of S outside Z are divided into 2^J cells, given by the signs of the f_i, and each cell contains at most s/2^J points of S.

A line of F that does not lie in Z has at most d points in Z, and these points cut it into at most d + 1 pieces. Each piece lies in one cell. For a cell γ let s_γ be the number of points of S′ in it and L_γ the number of pieces in it that contain a point of S′. So ΣL_γ ≤ (d+1)L. We join points of S′ that are consecutive on a piece, and project the cell to a plane in general position. We get a simple graph, because two points lie on at most one line. If I_γ is the number of incidences in the cell, the graph has at least I_γ − L_γ edges. Two pieces give at most one crossing, so there are at most L_γ²/2 crossings. By (R)

I_γ ≤ C₀(s_γL_γ)^(2/3) + σs_γ + L_γ.

We sum over the cells. By Hölder's inequality and s_γ ≤ s/2^J

Σ(s_γL_γ)^(2/3) ≤ (s/2^J)^(1/3)·Σ s_γ^(1/3)·L_γ^(2/3) ≤ (s/2^J)^(1/3)·s^(1/3)·((d+1)L)^(2/3) = K·(1+1/d)^(2/3)·(sL)^(2/3)·d^(−1/3),

because 2^(−J/3) = K/d. The sums of the other two terms are at most σ|S′| and (d+1)L. Finally we add the counted incidences in Z. A line that does not lie in Z has at most d of them, and so has a Z-line by Lemma C3 (a). ∎

**Lemma C6** (projection). Let S be a set of s points in ℝ³, each of which has richness at least j > σ. Then the number of incidences of S with F is at most

(5) C₀(sL)^(2/3) + σs + L,

and for every η with 0 < η < 1

(6) s ≤ (ρ/2)·L²/((1−η)(j−σ))³ + L/(η(j−σ)).

In a plane that contains n lines of F, (6) holds for these lines, with n in place of L.

*Proof.* (5) is the inequality for one cell in the proof of Lemma C5. It gives (j−σ)s ≤ C₀(sL)^(2/3) + L. If L ≥ η(j−σ)s, then s is at most the second term of (6). Otherwise (1−η)(j−σ)s < C₀(sL)^(2/3), so s is less than the first term. The last sentence is the special case where F consists of the n lines. ∎

## 5. Points of richness at least j

**Lemma C7** (computer-assisted). For every j ≥ 2 and every F we have s_j(F) ≤ B_j·N·L, where the B_j for j ≤ 10⁶ are the numbers of the table in `data.json`, and B_j = 430/j² for j > 10⁶. Also B_j ≤ 430/j² for all j ≥ 2.

Some of the values are B₂ = 53.8151, B₃ = 21.9735, B₁₀ = 1.97936 and B₁₀₀ = 0.0219323. The table has 1716 entries: for all j ≤ 200, and then with steps of at most 0.6 per cent up to j = 10⁶. If j lies between two entries, B_j is the entry for the next smaller j; this is allowed because s_j decreases when j increases. The table satisfies j²B_j ≤ 428.85 for all j ≤ 10⁶, also between the entries.

*Proof.* We use induction on j, and for j = 2 on L.

*Few lines.* If L < 95N, then (1) gives s_j ≤ 95·NL/(j(j−1)) ≤ 190·NL/j². All entries of the table satisfy j²B_j ≥ 190. So let L ≥ 95N.

*Three kinds of points.* Let S be the set of all points with richness at least j. We choose a whole number u with 2 ≤ u < j, or u = 2 if j = 2, and a surface Z. Let d be a bound for its degree and E the set of its exceptional lines.

- Points of S with e_x ≥ u. They have richness at least u with respect to E. So there are at most B_u·N·|E| of them, by induction. (If j = u = 2, we need |E| < L, see below.)
- Points of S with e_x < u and unc_x ≥ u. By Lemma C3 (b) they have e_x = 0, so they are flat. There are at most w(u)·NL of them, where w(2) = 1 and, for u ≥ 3,

 w(u) = min( 1/(u(u−1)), (ρ/2)/((1−η)(u−σ))³ + 1/(η(u−σ)N₀) ).

 The second expression may be used for u > 10 and any η; the program takes the best of η = 0.001, 0.003, 0.01, 0.03. For u = 2 this is Lemma C3 (d). For u ≥ 3 only planes matter. In a plane with n lines there are at most n(n−1)/(u(u−1)) ≤ Nn/(u(u−1)) such points, and by (6) at most n²(ρ/2)/((1−η)(u−σ))³ + n/(η(u−σ)). Here n ≤ N and N ≥ N₀. The sum of n over all planes is at most L.
- All other points of S have unc_x ≤ u − 1, so c_x ≥ j + 1 − u. Let S′ be the set of these points.

*Kind S of the entries* (choice by lines). We take Z from Lemma C4 with some p ≥ 1.2·10⁻⁴; then pL ≥ 1.2·10⁻⁴·95·N₀ > 2·10¹⁰. As h(k_x) ≥ h(j) on S′, (3) gives |S′| ≤ 1.011·d₀L/(h(j)(j+1−u)). Here d₀ ≤ √(6.006·p)·√L ≤ √(6.006·p)·N. So

(7) s_j/(NL) ≤ 66.066·p·B_u + w(u) + 1.011·√(6.006·p)/(h(j)·(j+1−u)).

For j = 2 we take u = 2. If 66.066·p < 1, then |E| < L, and we may use induction on L. Then s₂ ≤ B₂·NL holds if B₂ is at least the sum of the other two terms divided by 1 − 66.066·p.

*Kind P of the entries* (choice by points), for 800 < j ≤ 10⁶. If L ≤ 20jN, then (6) with η = 0.01 gives

j²s_j/(NL) ≤ 290/(0.99·(1−σ/801))³ + 1.01·j/(0.01·N₀) < 303,

and these entries satisfy j²B_j ≥ 303. Now let L > 20jN. As L ≤ N², we have j < N/20. We take the set S and a number δ ≥ 27 and choose J in Lemma C5 such that

d = δ′·√L/j with δ ≤ δ′ < 2^(1/3)·δ.

This is possible with J ≥ 0, since √L/j > √(20N/j) > 20 and so δ√L/j ≥ 540 > K. As d ≥ 540, we have (1+1/d)^(2/3) ≤ 1.0013 and 2d + 1 ≤ 2.002·d. We write s_j = x·NL/j². The first two kinds of points are at most r·NL/j² points, where

r = j²w(u) + 11·B_u·δ′²,

because |E| ≤ 11d² = 11δ′²L/j². So |S′| ≥ (x−r)·NL/j². On S′ we have c_x ≥ j + 1 − u, and (4) gives

|S′|·(j + 1 − u − σ) ≤ 1.0013·C₀K·(s_jL)^(2/3)·d^(−1/3) + 2.002·dL.

Now (s_jL)^(2/3)·d^(−1/3) = x^(2/3)·δ′^(−1/3)·N^(2/3)·L^(7/6)/j ≤ x^(2/3)·δ′^(−1/3)·NL/j, and dL = δ′·L^(3/2)/j ≤ δ′·NL/j, both because L ≤ N². We divide by NL/j:

(8) (x − r)·(1 − (u−1+σ)/j) ≤ 1.0013·C₀K·x^(2/3)·δ′^(−1/3) + 2.002·δ′.

The right side minus the left side is a convex function of δ′, because r is a quadratic polynomial in δ′ with a positive leading coefficient. So (8) also holds, with the same x, for δ′ = δ or for δ′ = 2^(1/3)·δ. For fixed δ′ the left side minus the right side is a convex function of x that is not positive at x = 0. If it is positive at x = X, it is positive for all x ≥ X. So if (8) fails at x = j²B_j for both values of δ′, then s_j ≤ B_j·NL. For δ the table uses 27, 29, …, 37.

The table contains for each entry the kind, u, and p or δ, and the program checks (7) or (8).

*The case j > 10⁶.* If L ≤ 20jN, then (6) with η = 0.1 and j ≤ N gives j²s_j/(NL) ≤ 290/0.729·1.00002 + 10.0001 < 409. Let L > 20jN. Then j < N/20. We argue as for kind P, now with u = ⌈j/50⌉ and δ = 32. By induction B_u ≤ 430/u² ≤ 430·2500/j², so the second term of r is at most 11·430·2500·δ′²/10¹² < 0.02. For the first term we use u − σ ≥ (j/50)(1 − 50σ/10⁶) and get

j²w(u) ≤ 1.0005·( 14.5·50³/((1−η)³·j) + 50·j/(ηN) ).

This is less than 3.69: take η = 0.05 if j ≤ N/10⁵, η = 0.3 if N/10⁵ < j ≤ N/1000, and η = 0.9 if N/1000 < j < N/20. So r ≤ 3.7 + 0.02. The factor on the left of (8) is at least 1 − 1/50 − σ/10⁶. With these numbers (8) fails at x = 333 for δ′ = 32 and for δ′ = 32·2^(1/3). So s_j ≤ 333·NL/j². ∎

## 6. Sums over all points

For a whole number R ≥ 2 let τ_R(k) = (k−1)·min(k,R), and let Φ_R be the least upper bound of Σ_x τ_R(k_x)/(NL) over all sets P with N ≥ N₀ points and all nonempty F.

**Lemma C8** (computer-assisted). Φ₂₂₀₀ ≤ 233.94.

*Proof.* *The start.* We have Σ_x τ_R(k_x) = Σ_{j≥2} (τ_R(j) − τ_R(j−1))·s_j. The difference is 2(j−1) for j ≤ R, and R for j > R. As Σ_{j>R} 430/j² ≤ 430/R, Lemma C7 gives

Φ_R ≤ 2·Σ_{j=2}^{R} (j−1)B_j + 430, in particular Φ₁₃₀ ≤ 2002.18.

*A step from R′ to R.* Let R′ < R ≤ 2200, p = 1.6/R, h(k) = 1 − (1−p)^(k−1), and let M and λ be numbers with

(9) M·h(k) ≥ k for 2 ≤ k ≤ R, λ ≥ R/R′, and

(10) k(k−1) ≤ M·h(k)·(k−e) + λ(e−1)·min(e,R′) for 2 ≤ e ≤ k ≤ R.

If V′ is a number with Φ_{R′} ≤ V′, then

(11) Φ_R ≤ V for every V with V ≥ 100 and V ≥ 1.011·M·√(6.006·p) + λ·(66.066·p·V′ + 2).

To prove this, let first L < 100N. Then Σ_x τ_R(k_x) ≤ Σ_x k_x(k_x−1) ≤ L² < 100·NL ≤ V·NL. Let L ≥ 100N. Then pL ≥ (1.6/2200)·100·N₀ > 2·10¹⁰, and we take Z from Lemma C4. We claim that for every point x with k = k_x ≥ 2 and e = unc_x

(12) τ_R(k) ≤ M·h(k)·c_x + λ·max(e−1,0)·min(e,R′).

For e ≤ 1 we have c_x ≥ k − 1, and M·h(k) ≥ min(k,R) by (9), because h increases. For 2 ≤ e ≤ k ≤ R this is (10). Let k > R. If 2 ≤ e ≤ R, then

(k−1)R − M·h(k)(k−e) ≤ (k−1)R − M·h(R)(k−e) ≤ (R−1)R − M·h(R)(R−e),

because M·h(R) ≥ R, and we can use (10) for k = R. If R < e ≤ k, then the left side is at most (k−1)R − R(k−e) = (e−1)R ≤ λ(e−1)R′. This proves (12).

Now we add (12) over all x. The first terms are bounded by (3), where d₀L ≤ √(6.006·p)·NL. Among the points with e = unc_x ≥ 2, those with e_x > 0 have e = e_x, their richness with respect to E. So their second terms give at most λ·Φ_{R′}·N|E| ≤ λ·V′·66.066·p·NL. The other ones are flat, and Lemma C3 (d) gives at most 2λ·NL. This proves (11).

*The numbers.* We go from 130 to 2200 in nine steps. The program checks (9), (10) and (11).

| R | R′ | M | λ | Φ_R ≤ |
|---|---|---|---|---|
| 170 | 130 | 304.44 | 1.3077 | 1703.82 |
| 220 | 170 | 393.94 | 1.2942 | 1145.33 |
| 280 | 220 | 501.34 | 1.2728 | 646.79 |
| 350 | 280 | 626.64 | 1.2501 | 351.68 |
| 430 | 350 | 769.83 | 1.2286 | 225.03 |
| 520 | 430 | 835.45 | 1.4533 | 184.21 |
| 640 | 520 | 1028.21 | 1.454 | 174.53 |
| 800 | 640 | 1207.81 | 1.7675 | 178.13 |
| 2200 | 800 | 3062.93 | 2.7728 | 233.94 |

For (10) with fixed k, the right side minus the left side is a convex quadratic polynomial in e for e ≤ R′ and linear for e ≥ R′. So it is enough to look at the end points and at the two whole numbers next to the vertex of the parabola. ∎

## 7. The bound for rot

Now F is the set of all N² lines, so L = N². We put

R = 7000, M₀ = ⌊N/11⌋, μ = 0.95, w = 1/(1 − μ/2) = 40/21,

and I_j = Σk_x, the sum over all points with k_x ≥ j.

### 7.1 The points with R < j ≤ M₀

Let R < j ≤ M₀, let S be the set of the s_j points with richness at least j, and choose Z by Lemma C5 with

d = δN/j, 18 ≤ δ < 18·2^(1/3).

This is possible, since 18N/j ≥ 18·11 = 198 > K. Let ν = 1.6/√j and u = ⌈νj⌉ + 1. As νj = 1.6·√j > 133, we have u ≥ 3. We need the uncounted incidences, too:

Σ_{x∈S} unc_x ≤ (u−1)s_j + Σ_{e_x≥u} e_x + Σ_{x flat, unc_x≥u} unc_x.

For the first sum on the right side we use Lemma C7 for the exceptional lines E: it is u·s_u(E) + Σ_{i>u} s_i(E) ≤ 430·N|E|·(1/u + 1/u) ≤ 860·11d²·N/u. In the second sum only planes matter, and unc_x ≤ unc_x(unc_x−1)/(u−1). There are at most d planes, each with at most N lines, so the sum is at most dN²/(u−1). We have u − 1 ≥ νj and u − 1 ≤ νj + 1. Together with (4) for S′ = S,

I_j ≤ C₀K(1+1/d)^(2/3)·(s_jN²)^(2/3)·d^(−1/3) + (σ + νj + 1)·s_j + (2d+1)N² + 9460·d²N/(νj) + dN²/(νj).

We write s_j = g·N³/j² and insert d = δN/j. In units of N³/j the five terms are

C·g^(2/3) with C = C₀K(1+1/d)^(2/3)·δ^(−1/3), (σ+νj+1)·g/j, (2+1/d)·δ, 9460·δ²/(νj²), δ/(νj).

Let m_j = μ − ν − (σ+1)/j. Then the second term is μg − m_jg, and C·g^(2/3) − m_j·g ≤ 4C³/(27m_j²) for all g ≥ 0. As μg is μ·j·s_j in units of N³/j, we get

(13) I_j ≤ μ·j·s_j + κ_j·N³/j, where

κ_j = max over δ ∈ {18, 18·2^(1/3)} of (4/27)·(ρ/2)·K³·(1+1/d)²/(m_j²·δ) + (2+1/d)·δ + δ/(νj) + 9460·δ²/(νj²).

For the maximum note that the expression is a convex function of δ if the factors (1+1/d)² and 2 + 1/d are replaced by constants that are not smaller. We use the constants 1.0002 and 2.0001 for j ≤ N/1000, where d ≥ 18000, and 1.0102 and 2.0051 for N/1000 < j ≤ N/11, where d ≥ 198. With such constants κ_j decreases when j increases.

### 7.2 The points with j > M₀

By (5), I_j ≤ C₀(s_jL)^(2/3) + σs_j + L. The inequality between the arithmetic and the geometric mean gives

C₀(s_jL)^(2/3) = (j·s_j)^(2/3)·((ρ/2)·L²/j²)^(1/3) ≤ (2/3)·j·s_j + (ρ/2)·L²/(3j²).

As j·s_j ≤ I_j, we get I_j ≤ (ρ/2)·N⁴/j² + 3σs_j + 3N². In the same way s_j ≤ I_j/j, and 3σ/j < 10⁻¹⁰, so I_j·(1 − 10⁻¹⁰) ≤ 14.5·N⁴/j² + 3N². As N/j ≤ 11.0001, the first term is less than 1755·N², and so

I_j ≤ (ρ/2)·N⁴/j² + 3.001·N².

There are fewer than N numbers j to consider, and Σ_{j>M₀} 1/j² ≤ 1/M₀. As N/M₀ ≤ 11·(1 + 10⁻¹¹),

(14) Σ_{j>M₀} I_j ≤ (14.5·11 + 3.01)·N³ = 162.51·N³.

### 7.3 The weights

We multiply (13) by w and add these inequalities for R < j ≤ M₀ and also (14):

(15) w·Σ_{R<j≤M₀} (I_j − μ·j·s_j) + Σ_{j>M₀} I_j ≤ w·Σ_{R<j≤M₀} κ_j·N³/j + 162.51·N³.

The left side is a sum over all points x. A point with k_x ≤ R contributes 0. A point with R < k = k_x ≤ M₀ contributes

cred(k) = w·Σ_{j=R+1}^{k} (k − μj) = w·( k(k−R) − μ·(k(k+1) − R(R+1))/2 ).

A point with k > M₀ contributes w·Σ_{j=R+1}^{M₀}(k − μj) + k(k−M₀). This is more than cred(k): the difference is

(k−M₀)·( k − wk + wμ(k+M₀+1)/2 ) = (k−M₀)·wμ(M₀+1)/2,

because 1 − w + wμ/2 = 0. So the sum of cred(k_x) over all points with k_x > R is at most the right side of (15).

Put cred(k) = 0 for k ≤ R, and t(k) = k(k−1) − cred(k). Let W = w(R + μ/2) = 13334.238…. For k > R the terms with k² cancel, and

(16) t(k) = (W−1)·k − wμR(R+1)/2 for k > R, and t(k) = k(k−1) for k ≤ R.

So rot is at most the right side of (15) plus Σ_x t(k_x), and the last sum is linear in k for the rich points. We bound it with Lemma C4 for

p = 0.8/7000, h(k) = 1 − (1−p)^(k−1), and with M = 13600.93 (which is about 1.02·W), λ = 6.4094, R′ = 2200.

Let def(2) = 0.4457 and def(k) = 0 for k ≥ 3. We claim

(17) t(k) ≤ M·h(k)·(k−e) + def(k) + λ(e−1)·min(e,R′) for k ≥ 2 and 1 ≤ e ≤ k.

For 2 ≤ k ≤ 5R = 35000 the program checks this, in the same way as (10). Let k₁ = 35000 and k > k₁. The program also checks M·h(k₁) ≥ W − 1. So for 1 ≤ e ≤ k₁

t(k) − M·h(k)(k−e) ≤ t(k₁) + (W−1)(k−k₁) − M·h(k₁)(k−e) ≤ t(k₁) − M·h(k₁)(k₁−e),

and (17) for k follows from (17) for k₁. For k₁ < e ≤ k we get in the same way t(k) − M·h(k)(k−e) ≤ t(e) ≤ (W−1)e − W ≤ W(e−1), since wμR(R+1)/2 > W, and W ≤ λR′ = 14100.68. This proves (17).

We apply (17) with e = unc_x if unc_x ≥ 1. If unc_x = 0, then c_x = k_x, and we use (17) for e = 1. So

Σ_x t(k_x) ≤ M·Σ_x h(k_x)c_x + 0.4457·s₂ + λ·Σ_{unc_x≥2} (unc_x−1)·min(unc_x,R′).

(The middle term is Σdef(k_x), and at most s₂ points have richness 2.) Lemma C4 may be used, as pL = pN² is very large, and now d₀ ≤ √(6.006·p)·N. The points with e_x > 0 give at most Φ₂₂₀₀·N·|E| ≤ 233.94·66.066·p·N³ in the last sum. For the flat points we now take the second bound of Lemma C3 (d), 4d₀N² ≤ 4√(6.006·p)·N³. So

(18) Σ_x t(k_x)/N³ ≤ 1.011·M·√(6.006·p) + 0.4457·B₂ + λ·(66.066·p·233.94 + 4√(6.006·p)) ≤ 396.3.

(The three terms are about 360.3, 24.0 and 12.0.)

### 7.4 The sum over j

It remains to bound w·Σκ_j/j. The program divides 7001 ≤ j ≤ 10⁹ into blocks a ≤ j < b with b − a ≤ a/100. In each block κ_j ≤ κ_a and Σ1/j ≤ ln((b−1)/(a−1)). For 10⁹ < j ≤ N/1000 it uses κ_j ≤ κ′ and Σ1/j ≤ ln(N/10¹²), where κ′ is the value for j = 10⁹. For N/1000 < j ≤ M₀ it uses the value κ″ for j = 10⁹ with the second pair of constants, and Σ1/j ≤ ln(1000/11) + 10⁻⁸. The result, together with (14) and (18), is

rot/N³ ≤ 154.7283·ln N − 1164.89.

The coefficient of ln N is w·κ′. For j → ∞ it would be w·( (4/27)·14.5·K³/(μ²·δ) + 2δ ) with δ = 18·2^(1/3) and K³ = 341.68…, which is about 154.70 (for δ = 18 the value is smaller, about 154.63). For N ≥ 2·10¹² we have ln N > 28.3 and so

(19) rot ≤ N³·(154.74·ln N − 1163).

Lemma C1 now gives Q ≤ N³(154.74·ln N − 1162)/8, and 154.74/8 < 19.35. This proves Theorem Q. ∎

## 8. Proof of Theorem C

For 5 ≤ n ≤ 1099 we have 8.8·n^3.75 ≤ 240·n³·ln n (checked by the program for each n), so Theorem C follows from Theorem 3 of all-n.md.

Let n ≥ 1100, l = ln n > 7, and N = ⌊240·n³·l⌋. Then N ≥ 2.2·10¹². (If Theorem C holds for sets of exactly N points, it holds for larger sets.) Let P be a set of N points. We use the notation of Sections 4.1 and 4.3 of all-n.md: T is the number of pairs (a, {b,c}) with |ab| = |ac| and b ≠ c, and κ_k and b_k are the averages over the good k-subsets A of P of the number of points v for which A + v is not good, respectively contains two disjoint pairs with equal distances, one of which contains v. We must show κ_k < N − k for 2 ≤ k ≤ n − 1; then P contains a good n-set.

*The start.* Section 4.3 of all-n.md shows T ≤ 5.471·N^2.2 and κ₂ ≤ A, where A = 32.836·N^0.2 + 3.02. The derivation of these two bounds uses only N^(1/5) > 274, and here N^(1/5) > 290. Let q = (154.74·ln N − 1162)/8, so Q ≤ qN³ by Theorem Q. By Lemma 7 of all-n.md

b₃ ≤ 4Q/(C(N,3) − T) ≤ B with B = 24·(1+10⁻⁷)·q, and κ₃ ≤ 3A + B,

because T/N³ ≤ 5.471·N^(−0.8) < 10⁻⁹. (This is where we gain: in all-n.md, b₃ is bounded by A.)

*The recursion.* Put b\*₃ = B and κ\*₃ = 3A + B. For k ≥ 4 let b\*_k and κ\*_k be the numbers that the first two inequalities of the second part of Lemma 7 give, read as equalities:

b\*_k = (k/(k−3))·b\*_{k−1}·(D − b\*_{k−1})/(D − κ\*_{k−1}) with D = N − k + 1, and (k−2)κ\*_k = kκ\*_{k−1} + b\*_k.

They are upper bounds for b_k and κ_k as long as b\*_i ≤ (N−i)/2 and κ\*_i < N − i for all earlier i. Let a_k = κ\*_k − b\*_k. Then a₃ = 3A. All a_k are ≥ 0: if 0 ≤ b\*_{k−1} ≤ κ\*_{k−1} ≤ D/2, then b\*_{k−1}(D − b\*_{k−1}) ≤ κ\*_{k−1}(D − κ\*_{k−1}), so (k−3)b\*_k ≤ kκ\*_{k−1}, and so (k−2)a_k = kκ\*_{k−1} − (k−3)b\*_k ≥ 0. As (k−3)b\*_k ≥ k·b\*_{k−1}, we have (k−2)a_k = kκ\*_{k−1} − (k−3)b\*_k ≤ k·a_{k−1}, and so a_k ≤ C(k,2)·A. Further, (D − b\*_{k−1})/(D − κ\*_{k−1}) = 1 + a_{k−1}/(D − κ\*_{k−1}), and so

b\*_k ≤ C(k,3)·B·exp( Σ_{3≤i<k} a_i/(N − i − κ\*_i) ).

*Up to m = ⌈n^(3/4)⌉.* Let X = C(m,3)·A/(0.98·N). We claim κ\*_k ≤ N/100 for 3 ≤ k ≤ m. If this holds for all smaller indices, then the exponent is at most Σ_{i<k} C(i,2)·A/(0.98·N) ≤ X, and

(20) κ\*_k ≤ C(k,2)·A + C(k,3)·B·e^X.

The right side is less than N/100: it is largest for k = m, and C(m,3) ≤ (n^(3/4)+1)³/6, so that divided by N it is of order n^(−3/4); at n = 1100 it is about 0.0052. The exact statement is checked by the program at l = 7, and all expressions decrease for larger l.

*From m to n − 1.* Here we use only κ_k ≤ (k/(k−3))·κ_{k−1}, which holds as long as κ_{k−1} < N − k + 1. The product of these factors is C(k,3)/C(m,3), and C(m,2)/C(m,3) = 3/(m−2). So (20) for k = m gives for m ≤ k ≤ n − 1

κ_k ≤ C(k,3)·( B·e^X + 3A/(m−2) ) ≤ n³·( 4q(1+10⁻⁷)·e^X + A/(2(m−2)) ).

*The numbers.* As ln N ≤ ln 240 + 3l + ln l,

4q/l ≤ 232.11 + ( 77.37·(ln l + ln 240) − 581 )/l.

The right side increases for l ≤ 20.6 and decreases for l ≥ 20.7, and its maximum is less than 235.9. With N ≤ 240·n³·l and m ≥ n^(3/4) we see that X is at most a constant times n^(−0.15)·l^(−0.8), up to smaller terms that decrease as well, and the same holds for A/(2(m−2)l). At l = 7 the two are less than 0.0053 and 3.75. So we divide l ≥ 7 into three parts, take 4q/l at the right end (its maximum in the last part), and the other two expressions at the left end:

| | 7 ≤ l ≤ 9 | 9 ≤ l ≤ 12 | l ≥ 12 |
|---|---|---|---|
| κ_k/(n³·l) ≤ | 238.5 | 238.0 | 237.4 |

So κ_k ≤ 0.9952·240·n³·l ≤ 0.9952·(N+1) < N − n. By induction on k this holds for all k ≤ n − 1, and P contains a good n-set. ∎

## 9. What was checked, and how

| statement | program | second check |
|---|---|---|
| Lemma C7: conditions of all 1716 entries, (7) and (8), j²B_j ≤ 430, the case j > 10⁶ | `cubic.py` | `second.py` |
| Lemma C8: (9), (10), (11) | `cubic.py` | `second.py`, which goes through all pairs (k,e) |
| (17), (18), the sum in Section 7.4, (19) | `cubic.py` | `second.py`, all pairs (k,e) with e ≤ 2200, other blocks |
| the numbers in Section 8 | `cubic.py` | `second.py`, on a fine division of l; also the recursion itself for five values of n |
| Lemma C1, Lemma C2, (5), (6) | proved in the text | `test_sets.py`, on ten sets with 16 to 81 points, in exact arithmetic |
| the programs | | `test_damage.py`: eleven changed copies of `data.json` are refused by both programs |

`cubic.py` uses interval arithmetic (the module `iv` of mpmath, 30 digits) and whole numbers. No decision in the proof depends on ordinary floating point numbers; only the last comparison of printed values with the text uses them. `second.py` was written from this text. It uses decimal numbers with 40 digits and a safety margin; for (9), (10), (17) and for the numbers of Section 8 it uses ordinary floating point numbers, with a margin. How the table was found plays no role for the proof, because every entry is checked.

**Weak points.** The theorems quoted in Section 1 are used without a check of their proofs, above all the theorem of Ackerman and the facts (L) and (S) on surfaces. Lemmas C4 and C5 cannot be tested well on real point sets, because they are used for N ≥ 2·10¹² only; they rest on their proofs. The two programs read the same file `data.json`, and both follow this text; an error in the text itself they would not find. For 5 ≤ n ≤ 1099 Theorem C depends on Theorem 3 of all-n.md with its programs. For n ≥ 1100 it uses Lemma 7 and the bound for T from Sections 4.1 to 4.3 of all-n.md. The constants are certainly far from the truth: for the sets in `test_sets.py` rot/N³ is at most 3, and max j²s_j/N³ is less than 1, while the proof has 154.74·ln N − 1163 and 430.

**How to run.** With Python 3 and the packages mpmath and numpy,

    python3 verify/cubic/cubic.py
    python3 verify/cubic/second.py
    python3 verify/cubic/test_sets.py
    python3 verify/cubic/test_damage.py

Each program ends with a line that begins with `CLOSED` and exit code 0 if everything holds; otherwise it prints `NOT CLOSED` with the reason and ends with exit code 1. `cubic.py` alone is enough for the proof. Together they take less than one minute.

No human expert has read this text, and nothing here is formalised.

Worked out with the help of an AI assistant.

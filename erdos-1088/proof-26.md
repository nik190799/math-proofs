# Any 26 points of the plane contain four with six different distances: a computer-assisted proof with one randomised step

**Correction (2026-12-24).** The run of Claim C9 in Section 8.5 does not cover a few shapes on the edges of its charts. They have since been checked separately and the bound stands; see [README.md](README.md#correction-2026-12-24).

## Abstract

Let f₂(4) be the least m such that any m distinct points of the plane contain four points whose six pairwise distances are all different. We give a computer-assisted proof that f₂(4) ≤ 26. One step is randomised: certain stored orders of vanishing are verified by evaluation at random points modulo random primes, and we prove that this verification accepts a wrong order with probability at most 2⁻⁸⁰ (Appendix A). So the result is a proof up to an error probability of at most 2⁻⁸⁰, and up to the correct running of the programs. Arguments by hand reduce the statement to finitely many claims, each checked by programs that accompany the paper. Several claims rest on a single program; Section 11 lists them, and it says which programs use exact arithmetic, which use interval arithmetic with directed rounding, and which use ordinary floating-point arithmetic with padded comparisons. The proof has not been read by a human expert. The regular 11-gon with its centre gives f₂(4) ≥ 13.

## 1. Statement, background and credit

**Theorem 1** (computer-assisted). Any 26 distinct points of the plane contain four whose six pairwise distances are all different.

The proof uses the programs listed in Section 11. One of their results, the statement (O) of Section 8.5 (finitely many stored orders of vanishing are not larger than the true ones), is verified by a randomised computation; Appendix A proves that this computation accepts tables in which (O) fails with probability at most 2⁻⁸⁰. All other computations on which the proof depends are deterministic. (O), and the statement (E′) deduced from it by an interval computation, are used only for Claim C9, and through it in Lemma 27, Proposition 28 and Theorem 1. So Theorem 1 is proved up to an error probability of at most 2⁻⁸⁰ in the random choices and up to the correct running of the programs.

Call a set S of points of the plane *tame* if among any four distinct points of S two of the six pairwise distances are equal. Every subset of a tame set is tame, and sets with at most three points are tame. The conclusion of Theorem 1 is equivalent to: *every tame set has at most 25 points.* An infinite tame set would contain a tame set of 26 points, so finite sets suffice. *From now on all tame sets are finite.*

Write f₂(4) for the least m such that any m distinct points of the plane contain four points whose six pairwise distances are all different. Theorem 1 says f₂(4) ≤ 26.

**Lower bound.** The regular 11-gon together with its centre is tame. Four vertices of the polygon determine at most 5 different distances, because the 11-gon has only 5 chord lengths; three vertices and the centre repeat the radius. So f₂(4) ≥ 13.

**Earlier work.** The question belongs to Erdős problem 1088. The analogous number for three points is f₂(3) = 7, a result that goes back to P. Erdős and L. M. Kelly (Problem E 735, Amer. Math. Monthly 54 (1947), 227–229); we prove the part that we need (Lemma 16). For four points we know of no published bound below the one that follows, apart from an earlier version of this work, which proved f₂(4) ≤ 30. Yitzchak Shmalo, *Structural bounds and exact cube certificates for rainbow distances* (repository github.com/yspennstate/rainbow-distance-cube-certificates, Zenodo record 24733737), proved R₂(4) ≤ 280, in the present notation f₂(4) ≤ 280. His proof uses the same covering idea as this paper: once three points with three different mutual distances are fixed, all other points of a tame set lie on a short list of perpendicular bisectors and circles. What is added here is a set of strong bounds on how many points of a large tame set one line, one short arc or one circle can carry, a count of pairs of points relative to a longest edge, and a search over the positions of two further points, one of them on the bisector of that edge.

**Order of the argument.** Suppose S is tame and has at least 26 points. Each line uses only the lines before it.

1. No line contains five points of S, since otherwise |S| ≤ 19 (Lemma 7).
2. No open semicircle contains six points of S, since otherwise |S| ≤ 23 (Lemma 8).
3. By 1, the hypothesis of Lemma 9 holds. No line contains four points of S, since otherwise |S| ≤ 24.
4. By 2 and 3, the hypotheses of Lemma 10(b) hold. No open semicircle centred at a point of S contains five points of S, since otherwise |S| ≤ 24 (Lemma 10(b), symmetric position) or |S| ≤ 25 (Lemma 11, asymmetric position).
5. By 3 and 4, the hypotheses of Proposition 21 hold. No circle centred at a point of S contains five points of S, since otherwise |S| ≤ 23: the five points and the centre form a regular pentagon with its centre (|S| ≤ 11, Lemma 18), or the five points are in mirror-symmetric position (|S| ≤ 22 by Lemma 19, except for two shapes, for which |S| ≤ 23 is shown in the proof of Proposition 21), or they belong to one of 43 one-parameter families (|S| ≤ 23, Lemma 20).
6. By 3 and 5, the hypothesis (H) of Section 8 holds: at most 3 points on a line, at most 4 on a circle centred at a point of S. No open semicircle centred at a point of S contains four points of S, since otherwise |S| ≤ 25 (Proposition 28; this step uses (O) and (E′)).
7. So a line contains at most 3 points of S, an open semicircle centred at a point of S at most 3, and a circle centred at a point of S at most 4. Take a suitable longest edge ab of S. At most 20 points p of S have three different numbers |pa|, |pb|, |ab|, and at most two points other than a, b are at distance |ab| from a or b (Section 9). Section 10 shows that no point of S is on the bisector of ab if |S| ≥ 25. So |S| ≤ 2 + 2 + 20 = 24, a contradiction (Proposition 37).

The caps in 1–6 are statements about a tame set with at least 26 points. They are false for small tame sets and are never used outside this hypothesis.

## 2. Notation and the covering principle

For points p, q write |pq| for their distance. (p, r) is the circle with centre p and radius r > 0. bis(p, q) is the perpendicular bisector of pq. A triple of distinct points is *scalene* if its three mutual distances are different; it may be collinear. "Open semicircle" means an open half of some circle; its *centre* is the centre of that circle. A finite set in an open semicircle lies in an arc strictly shorter than a semicircle.

**Lemma 2 (covering principle).** Let S be tame, let {p, q, r} ⊂ S be scalene and let z ∈ S be a fourth point. Then z lies on one of the three bisectors bis(p,q), bis(q,r), bis(r,p), or on one of the nine circles with centre p, q or r and radius |pq|, |qr| or |rp|.

*Proof.* Two of the six distances of {p,q,r,z} are equal. The three distances inside {p,q,r} are different, so at least one of the two equal distances involves z. If both do, z is on a bisector. If one does, z is on one of the circles. ∎

We call "z ∈ bis(p,q)" or "z ∈ (p, g)" a *condition*, and say that it *serves* the scalene triple if it is one of the twelve conditions of Lemma 2 for that triple. Thus for a fixed set P ⊂ S every z ∈ S∖P satisfies, for each scalene triple of P, a condition serving it.

Two points z, z′ ∉ P are *compatible* (with respect to P) if every four-point set {z, z′, p, p′} with p, p′ ∈ P repeats a distance. If S ⊃ P is tame, any two points of S∖P are compatible.

**Conditions are linear.** For a line, take coordinates in which P lies on the first axis. For z = (u, h) put s = u² + h². Then for t on the axis

  |z − t|² = s − 2tu + t²,

so each condition is a linear equation in (u, s): the bisector of t, t′ is 2u = t + t′, the circle (t, g) is s − 2tu + t² = g². A pair (u, s) with s > u² gives exactly the two points (u, ±√(s − u²)), a pair with s = u² a point of the line, a pair with s < u² none.

For a circle, take it as the unit circle in the complex plane with centre O = 0. For z put U = |z|² + 1. Then for |p| = 1

  |z − p|² = U − z p̄ − z̄ p,

so each condition is linear in (U, z, z̄): the bisector of p, p′ passes through O and is z = p p′ z̄, and the circle about p with radius the chord of angular length γ is U − z p̄ − z̄ p = 2 − 2cos γ. A solution (U, w, w′) of linear conditions belongs to a point only if w′ = w̄ and U = w w′ + 1.

**Lemma 3 (independence).** Let p₁, p₂, … be different points of the unit circle.
(a) Two circle conditions with different centres pᵢ are independent; three with three different centres are independent.
(b) The bisector condition of p, p′ and circle conditions centred at two points x ≠ y are dependent only if the lines pp′ and xy are parallel or equal.
(c) Two different bisectors through O meet only in O; two circles with the same centre and different radii do not meet. Two independent conditions, not both bisectors, have at most two common points.

*Proof.* (a) The coefficient vectors are (1, −p̄ᵢ, −pᵢ). A linear relation between three of them says that the three centres are collinear, which is impossible for three points of a circle; two are proportional only if equal. (b) The difference of the two circle rows is (0, ȳ − x̄, y − x), the equation of a line with normal y − x; it is proportional to the bisector row only if y − x is parallel to p′ − p. (c) The conditions describe a line and a circle, or two circles with different centres. ∎

**Finite reduction for one parameter.** Several claims below concern a configuration P depending on one real parameter: r in a real interval, or t with q = e^{it}. The conditions are then linear equations with coefficients in ℤ[x], where x = r or x = q (after multiplication by a power of q). Take any finite list of conditions.

*In the line case* a point off the line satisfying two independent conditions Cᵢ, Cⱼ has (u, s) equal to a quotient of 2×2 minors, and it satisfies Cₖ iff the 3×3 determinant of Cᵢ, Cⱼ, Cₖ vanishes at the parameter.

*In the circle case* let D, D₁, D₂, D₃ be the 3×3 minors of three conditions, so that (U, w, w′) = (D₁, D₂, D₃)/D if D ≠ 0, and let Q = D₂D₃ − (D₁ − D)D. If the three conditions have a common point at some parameter value, then Q vanishes there: for D ≠ 0 this is U = ww′ + 1, and for D = 0 all four minors vanish by consistency.

Hence there is a finite list 𝓛 of irreducible polynomials (all factors of those determinants, polynomials Q, minors, residuals and differences of chord lengths that are not identically zero) such that at every parameter value that is not a root of a member of 𝓛 the points and their incidences with the conditions are the same as over the rational function field; and at a root of f ∈ 𝓛 every incidence is decided exactly by divisibility by f. So a claim "for every parameter value there are at most n points" is a finite exact computation: one generic case and one case for each f ∈ 𝓛 having a root in the range. We call the roots *special* values.

The lists are as follows. *C2:* the 3×3 determinants of all triples of conditions and the differences of the squared chord lengths; the second program adds all 2×2 minors. *C3:* the factors of Q for the triples of conditions; in the first program all triples with at least two circles, no two about the same centre, and, where Q ≡ 0, the factors of D; in the second the triples that arise by serving the scalene triples one after another, where the program asserts that D ≠ 0 at each root. *C8:* the factors of Q for all triples of conditions; where Q ≡ 0, the factors of D (of D₁, D₂, D₃ if D ≡ 0) and the residuals of these solutions in all other conditions.

**Terms.** A *cap* is an upper bound for the number of points of S on a line, on an arc, or in a small disc. A *cell* is a short arc of one of the finitely many circles considered. A parameter value is *special* if it is a root of a member of the list 𝓛, and *generic* otherwise. A *system* is a minimal set of conditions serving all scalene triples; it is *isolated* if it is solvable only at isolated parameter values. A *chart* is a coordinate map from a rectangle to the parameter set. A *blow-up* is a chart that maps an edge of a rectangle to one point.

## 3. Tame sets on a line and on a short arc

**Lemma 4.** (a) A tame set on a line has at most 6 points, and a tame set of 6 points on a line is equally spaced.
(b) A tame set of 5 points on a line is, up to similarity, either *symmetric*, {−1, −r, 0, r, 1} with 0 < r < 1, or one of the five *asymmetric* sets
{0,1,2,3,5}, {0,1,2,3,6}, {0,1,2,4,5}, {0,1,2,4,7}, {0,2,4,5,8}.

*Proof (computer-assisted).* Consider n points on a line with consecutive gaps g₁, …, gₙ₋₁ > 0. Four points with consecutive gaps x, y, z repeat a distance iff x = y, y = z, x = z, x = y + z or z = x + y, since the other coincidences among x, y, z, x+y, y+z, x+y+z contradict positivity or are among these. So the tame n-sets are the positive points of a finite union of linear subspaces of ℝⁿ⁻¹, one for each choice of an equation for every four-point subset.

> **Claim C1.** For n = 5 the maximal such subspaces having a positive point are the plane g₁ = g₄, g₂ = g₃ and, up to reflection, the five rays belonging to the asymmetric sets. For n = 6 there is just the ray g₁ = … = g₅. For n = 7 there is none.
> *Programs:* `1_line_sets/second/max_on_line.py`, `1_line_sets/second/five_point_shapes.py` (linear algebra over ℚ as described). Independently, `1_line_sets/first/max_on_line.py` and `1_line_sets/first/five_point_shapes.py`: a tame set with at least four points has least element 0, greatest element 1 after scaling, and a third point x that is not the midpoint 1/2 (at most one of the at least two inner points is the midpoint); {0, 1, x} is scalene, so by Lemma 2 on the line every other point is one of finitely many forms p + qx with p, q rational; all special x and one rational x in every interval between them are searched exactly. ∎

**Lemma 5 (short arcs).** Let T be a finite set in an open semicircle, and let α(p), p ∈ T, be the angular positions in an interval of length less than π. Then T is tame iff the set {α(p)} ⊂ ℝ is tame. So Lemma 4 holds for T with "equally spaced", "symmetric" and "asymmetric" read in terms of angles.

*Proof.* On a circle of radius ρ the chord belonging to an angular difference δ ∈ (0, π) is 2ρ sin(δ/2), which is strictly increasing in δ. So two chords are equal iff the angular differences are equal. ∎

The restriction to an open semicircle is essential: the 11 vertices of a regular 11-gon form a tame set.

## 4. Rich configurations that need no cap

**Lemma 6 (no curve of solutions).** Let P be a tame set of five or six collinear points. No single condition serves all scalene triples of P. The same holds for five or six points in an open semicircle.

*Proof (finite check).* A circle centred at p ∈ P does not serve a triple without p, and for every p ∈ P there is a scalene triple of P∖{p}. The bisector of two points of P serves a triple only if it bisects a pair contained in it, and for every bisector there is a scalene triple containing no pair bisected by it. Both statements depend only on the order type of the set and on coincidences among its differences. They are verified by assertions in `line5.py`, `symmetric_family.py` and `line_ref.py` (Claim C2), `3_six_on_arc/second/six_on_arc.py` (Claim C3) and `6_rigid_arcs/first/rigid_arc.py` (Claim C8): for the five asymmetric sets, for six equally spaced points, and for the symmetric family with generic r and with every special r. By Lemma 5 the statement for arcs follows from the one for lines. ∎

Consequently, in the situations of Lemmas 7, 8 and 11, every point z ∈ S∖P off the line (respectively different from O) satisfies two different conditions, which have at most two common points; so the number of possible z is finite for each P.

**Lemma 7.** If S is tame and some line contains at least five points of S, then |S| ≤ 19.

*Proof (computer-assisted).* Let ℓ be the line. By Lemma 4, |S ∩ ℓ| is 5 or 6. Each z ∈ S∖ℓ gives a pair (u, s) satisfying, for every scalene triple of P = S ∩ ℓ, a condition serving it. By Lemma 6 z satisfies two different conditions; being consistent they are independent, so (u, s) is determined by them.

> **Claim C2.** The number of pairs (u, s) that satisfy a condition for every scalene triple of P is
> (i) at most 7 with s > u², for each of the five asymmetric sets;
> (ii) at most 7 with s ≠ u² for {−1, −r, 0, r, 1} with 0 < r < 1, r ≠ 1/2, 1/3;
> (iii) 7 with s > u² for r = 1/3;
> (iv) 22 with s > u² for r = 1/2, that is P = {0,1,2,3,4}; among the 44 points obtained, a set of pairwise compatible points has at most 6 elements;
> (v) 4 with s > u² for P = {0,1,2,3,4,5}; among the 8 points obtained, a set of pairwise compatible points has at most 2 elements.
> *Programs:* `2_five_on_line/first/` (`line5.py`, `symmetric_family.py`, `equal_spacing_clique.py`) and, independently, `2_five_on_line/second/` (`line_ref.py`, `line_clique.py`). Arithmetic is exact in ℚ, ℚ(r) and ℚ[r]/(f); the special r are roots of 167 (first) or 173 (second) irreducible polynomials of degree at most 3. In the first program the generic case of (ii) is computed at the single rational number r = 1000003/3141592, which is not a root of any of the 167 polynomials. There the condition s ≠ u² could fail by accident only if a nonzero polynomial s − u² of small degree and with small integer coefficients had this root; its constant coefficient would be divisible by the prime 1000003, and this is excluded by the second program, which computes over ℚ(r) itself. The first program finds 4 pairs with s ≠ u² for generic r, and at most 7 at the special r other than 1/2 and 1/3; the second one finds at most 6 pairs with s ≠ u² at special r other than 1/2, 1/3, 1/4, and 7 at r = 1/4.

A pair with s = u² is a point of ℓ, and a pair with s < u² gives no point. Each pair with s > u² gives two points. If |S ∩ ℓ| = 5, then |S| ≤ 5 + 2·7 = 19 in the cases (i), (ii) and (iii), and at most 5 + 6 = 11 in case (iv). If |S ∩ ℓ| = 6, then |S| ≤ 6 + 2 = 8. (A set of pairwise compatible points need not form a tame set with P; compatibility is used only for an upper bound.) ∎

**Lemma 8.** If S is tame and some open semicircle contains at least six points of S, then |S| ≤ 23. The centre of the semicircle need not belong to S.

*Proof (computer-assisted).* By Lemmas 4 and 5 the semicircle contains exactly six points of S, and after scaling and rotation they are P = {q⁰, …, q⁵} with q = e^{it}, 0 < 5t < π.

> **Claim C3.** For every t with 0 < 5t < π there are at most 16 points z ∉ P ∪ {O} that satisfy, for each of the 14 scalene triples of P, a condition serving it. Points z on the unit circle itself are included in the count. (By Lemma 6 such a point satisfies two different conditions, not both bisectors since z ≠ O; so it is determined by three independent conditions or is one of two points given by two of them.)
> *Programs:* `3_six_on_arc/second/six_on_arc.py` treats the generic case over ℚ(q) (12 points) and each of the 80 irreducible polynomials with a root in the range by divisibility; `3_six_on_arc/first/six_on_arc.py` uses another selection of conditions (159 polynomials) and certified balls, and merges two points when they agree to 500 digits. Both give the maximum 16. The first program also lists t = 36°, which lies outside the open range.

Hence |S| ≤ 6 + 1 + 16 = 23. ∎

## 5. Two more rich configurations, using caps already proved

**Lemma 9.** Let S be tame, let no line contain five points of S, and let some line ℓ contain four points of S. Then |S| ≤ 24.

*Proof (computer-assisted).* 

*Step 1: two families.* Let the gaps on ℓ be x, y, z. By the list in the proof of Lemma 4, either x = z, or three of the four points are equally spaced. So after a similarity P = S ∩ ℓ is one of

- (A) {−1, −t, t, 1}, 0 < t < 1;
- (B) {0, t, 2t, 1}, 0 < t < 1, t ≠ 1/2.

In (B) the three equally spaced points are put at 0, t, 2t, and by reflection the fourth point is to the right of the middle one; scaling it to 1 gives 0 < t < 1, and t ≠ 1/2 because the points are different. The set {0,1,2,3} is (A) with t = 1/3 and (B) with t = 1/3; the set {0,1,2,4} is (B) with t = 1/4, and its mirror image is (B) with t = 2/3.

*Step 2: conditions serving all scalene triples.* Call a curve *free* if it is given by one condition serving every scalene triple of P.

In (A) with t ≠ 1/3 all four triples are scalene: the gaps are 1−t, 2t, 1+t for {−1,−t,t} and its mirror image, and 1−t, 1+t, 2 for the other two. A circle centred at p does not serve the triple without p, so no circle is free. A bisector serves all four triples only if it bisects two disjoint pairs; this happens only for the axis u = 0.

In (B) with t ≠ 1/4, 1/3, 2/3 the three triples containing the point 1 are scalene, with gaps {t, 1−t, 1}, {t, |1−2t|, 1−t}, {2t, |1−2t|, 1}. A free circle would be centred at 1, with a radius occurring in all three lists; the first two have only t and 1−t in common (and |1−2t| = t or 1 − t only at excluded values), and t or 1−t occurs in the third only for t = 1/3 or t = 2/3. A free bisector would have to bisect two disjoint pairs, since each pair is missing from one of the three triples; the only possible coincidence is 0 + 1 = t + 2t, that is t = 1/3. So there is no free curve.

For {0,1,2,3} the scalene triples are {0,1,3} and {0,2,3}. The free curves are the axis u = 3/2 and the six circles with centre 0 or 3 and radius 1, 2 or 3. For {0,1,2,4} they are {0,1,4} and {1,2,4}; the free curves are the axis u = 5/2 and the four circles with centre 1 or 4 and radius 1 or 3.

A free axis is a line, so by hypothesis it contains at most 4 points of S.

*Step 3: the families without free circles.* 

> **Claim C4.** For t ≠ 1/3 in family (A), let V(t) be the set of points z ∉ ℓ, not on the axis u = 0, satisfying a condition for each of the four triples. A set of pairwise compatible points of V(t) has at most 8 elements. For t ≠ 1/4, 1/3, 1/2, 2/3 in family (B), let V(t) be the set of points z ∉ ℓ satisfying a condition for each of the three scalene triples; then the bound is 6.
> *Programs:* `4_four_on_line/second/all_parameters.py` and, independently, `4_four_on_line/first/` (`special.py`, `sweep.py`).

The method of the first-named program is as follows. By Step 2 each z ∈ V(t) lies on two different curves, so u and s are rational functions of t from a finite list. For two of them, z = (u, h) and z′ = (u′, h′), and for a pair p, p′ ∈ P, the four-set {z, z′, p, p′} repeats a distance iff one of the 15 differences of squared distances vanishes; for the differences involving |zz′|² = s + s′ − 2uu′ − 2hh′ and a squared distance R this implies (s + s′ − 2uu′ − R)² = 4h²h′². Let G be the greatest common divisor over the six pairs p, p′ of the products of these 15 polynomials. If G = 0 the pair is treated as compatible for all t; otherwise it can be compatible only at roots of G. So there are finitely many special t (321 roots for (A), 4100 for (B)); the largest compatible sets are computed for generic t (8 and 4) and at every special t (8 and 6). The special t are enclosed in certified balls. Vanishing at a special t is tested in a homomorphic image 𝔽ₚ, where a nonzero image proves that the element is nonzero; so an incidence can only be added, never lost. The other program (`sweep.py`) decides compatibility at one rational t in each interval between special values, in double precision with tolerance 10⁻⁹. A pair accepted there is treated as joined on the whole interval; a pair rejected there is followed to all roots of the polynomials that could make it compatible, and the largest compatible set is recomputed there. Because of the floating-point decision this program is a check; the proof is the first-named program.

So |S| ≤ 4 + 4 + 8 = 16 in case (A), t ≠ 1/3, and |S| ≤ 4 + 6 = 10 in case (B), t ≠ 1/4, 1/3, 2/3.

*Step 4: P = {0,1,2,3} and P = {0,1,2,4}.* A point z ∈ S∖ℓ not on the free axis lies on a free circle, or it is one of finitely many further points: those given by 10 pairs (u, s) for {0,1,2,3} and 22 pairs for {0,1,2,4}. Cut the upper and the lower half of each free circle into cells (short arcs, the points of ℓ excluded). Join two cells, or a cell and a further point, if interval arithmetic does not exclude that they contain compatible points.

> **Claim C5.** (i) The largest clique of this graph has 16 vertices for {0,1,2,3} and 12 vertices for {0,1,2,4}.
> (ii) A cell can contain two different compatible points only if it is one of the first two cells at the point 2 on the circle (0, 2), at the point 1 on (3, 2) (for {0,1,2,3}), or at the point 1 on (4, 3) (for {0,1,2,4}), all within an angle of less than 2° from ℓ.
> *Programs:* `4_four_on_line/first/circle_clique.py` with 240 and 500 cells per half circle (squared distances to points of P are exact; |zz′|² is computed in double precision from numbers of absolute value at most 10 by additions, multiplications and square roots, with an error below 2·10⁻¹², and is padded by 10⁻¹¹) and, independently, `4_four_on_line/second/circles.cpp` with 240 cells per half circle.

The exceptional cells contain at most one point of S each. Let z, z′ be two compatible points of such a cell, at angles φ > φ′ > 0 from ℓ, seen from the centre of the circle; they are on the same side of ℓ. We use only φ < 19°.

- *Circle (0,2) at the point 2.* Here |z−2| = 4 sin(φ/2), |zz′| = 4 sin((φ−φ′)/2), |z−3|² = 1 + 12(1 − cos φ), |z−1|² = 1 + 4(1 − cos φ), and the same with φ′. In {z, z′, 2, 3} the distances |z−2|, |z′−2|, |zz′| are less than 1, while |z−3| > |z′−3| > 1 = |23|. So two of the three small ones are equal; since |z−2| exceeds the other two, |zz′| = |z′−2| and φ = 2φ′. In {z, z′, 1, 3} we have |13| = 2, |zz′| < 1, and |z−1|, |z′−1|, |z−3|, |z′−3| lie strictly between 1 and 2. As |z−1| ≠ |z′−1|, |z−3| ≠ |z′−3|, |z−1| ≠ |z−3| and |z′−1| ≠ |z′−3|, either 1 − cos φ = 3(1 − cos φ′) or 1 − cos φ′ = 3(1 − cos φ). The latter contradicts φ > φ′. In the former put c = cos φ′; then 2(1 − c²) = 3(1 − c), so c = 1/2, φ′ = 60°, a contradiction.
- *Circle (3,2) at the point 1:* the mirror image of the previous case under u ↦ 3 − u.
- *Circle (4,3) at the point 1.* Here |z−1| = 6 sin(φ/2) < 1, |zz′| < 1, |z|² = 1 + 24(1 − cos φ), |z−2|² = 1 + 12(1 − cos φ). In {z, z′, 0, 1} the same argument as before (with |01| = 1 < |z′| < |z|) gives φ = 2φ′. In {z, z′, 0, 2} we have |02| = 2, |zz′| < 1 and the other four distances strictly between 1 and 2, so either 1 − cos φ = 2(1 − cos φ′) or 1 − cos φ′ = 2(1 − cos φ); the latter contradicts φ > φ′, and the former gives 2(1 − c²) = 2(1 − c), so c = 0 or c = 1, a contradiction.

Assign to each point of S∖ℓ off the free axis a cell containing it (or itself, if it is a further point). Different points get different vertices, and the vertices form a clique. Hence |S| ≤ 4 + 4 + 16 = 24 for {0,1,2,3} and |S| ≤ 4 + 4 + 12 = 20 for {0,1,2,4}. ∎

**Lemma 10 (mirror-symmetric fives).** Let S be tame, O ∈ S, and let S contain five points of a circle about O at angles −a, −b, 0, b, a with 0 < b < a < 180°, (a, b) ≠ (144°, 72°). Take the circle as the unit circle, call the five points P₋ₐ, P₋_b, P₀, P_b, Pₐ, call the line OP₀ the *axis*, and let N be the number of points of S that lie neither on the unit circle nor on the axis.

(a) N ≤ 12, except that for (a, b) = (108°, 36°) and (135°, 45°) this bound holds after leaving out the points of S on the two circles about P₀ through P_b and through Pₐ; at most 4 points then remain.
(b) If a < 90°, no line contains four points of S and no open semicircle centred at a point of S contains six points of S, then |S| ≤ 24.
(c) If no line contains four points of S, no open semicircle centred at a point of S contains five points of S, and (a, b) is neither (108°, 36°) nor (135°, 45°), then |S| ≤ 22.

*Proof (computer-assisted).*

*Step 1: conditions and special lines.* The chords of the five points have the angular lengths b, a, a−b, a+b, 2b, 2a. Two chords are equal iff their angular lengths are equal or add up to 360°. All bisectors pass through O; the bisector of two points with the angles x, y has the direction (x+y)/2 modulo 180°, so two bisectors are equal iff the sums of the angles agree modulo 360°; this also says that the two chords are parallel or equal. The sums are ±(a+b), ±a, ±b, ±(a−b) and, for the two pairs {P₋ₐ, Pₐ}, {P₋_b, P_b}, 0. Going through all pairs one finds that, for 0 < b < a < 180°, two different chord lengths in the list, or two different sums, agree only on one of the following ten *special lines*:

 a = 2b, a + 2b = 360°, 2a + b = 360°;
 a = 3b, a + 3b = 360°, 3a + b = 360°, 3a − b = 360°;
 a + b = 180°;
 a = 120°, b = 120°.

(For example 2a − b = 360° and a + b = 360° do not occur in the range.) The three lines in the first row form the family AP = {0, ±t, ±2t}, the four in the second row the family T3 = {0, ±t, ±3t}, the line a + b = 180° the family PI = {0, ±t, ±(180°−t)}, and the last two the family TW = {0, ±120°, ±t}, each with 0 < t < 180°. Two special lines meet in ten points (a, b) of the range, namely (108°, 36°), (120°, 40°), (120°, 60°), (120°, 80°), (135°, 45°), (144°, 72°), (160°, 120°) and the three points with 7a, 7b ∈ 360°ℤ; (144°, 72°) is the regular pentagon. (The programs treat a = 90° and b = 90° as special lines as well, where nothing changes; this adds five points, (90°, 30°), (90°, 45°), (120°, 90°), (135°, 90°), (150°, 90°). We call all these the 15 *isolated shapes*.)

Let z be a point counted by N. Then z ≠ O and z is not on the axis, so z lies on at most one bisector, which is not the axis, and on at most one circle about each of the five points.

*Step 2: off the special lines.* The scalene triples are the eight triples other than {P₋ₐ, P₀, Pₐ} and {P₋_b, P₀, P_b}. If z is on the bisector of Pᵢ and Pⱼ, then the circles (Pᵢ, g) and (Pⱼ, g) are the same condition for z; we count them as one condition, which serves the triples served by either. With this convention the set of conditions satisfied by z contains a minimal *system* serving all eight. Every system contains three independent conditions: a finite enumeration shows that no two conditions suffice. If there is no bisector, there are three circles with different centres, and Lemma 3(a) applies. If there is a bisector of Pᵢ, Pⱼ, there are at least two circles. If all of them were about Pᵢ or Pⱼ, the triple formed by the other three points would not be served, so it would not be scalene, and {i, j} would be one of the two pairs symmetric to the axis, which is excluded. So there are circles about two points P_k, P_l with {k, l} ≠ {i, j}; as we are off the special lines the chords P_iP_j and P_kP_l are not parallel, and Lemma 3(b) applies. So for each system z is a rational function of A = e^{ia}, B = e^{ib}, and the existence of z requires the vanishing of one polynomial in A, B from U = z z̄ + 1 and of one from each further condition.

> **Claim C6.** (i) Each system has at least three conditions; there are 1184 systems. For each system the denominator of z has only irreducible factors that have no zero in the range or vanish on a special line only. (ii) For 12 systems all the polynomials vanish identically, and the 12 points obtained lie on the unit circle or the axis. (iii) At every (a, b) with 0 < b < a < 180° off the special lines, the number of different points z off the unit circle and the axis obtained from all systems is at most 12.
> *Programs:* `5_mirror_fives/plane/`: `names.py`, `curves.py`, `denominators.py`, `cand.py`, `count_exact.py`, `special_lines.py` (exact polynomials, resultants, certified balls).

*How (iii) is checked.* The polynomials have, besides the special lines, 116 irreducible factors to consider and factors which have no zero in the range, namely A, B, A−1, B−1, A+1, B+1, A−B, AB−1, A+B², A²−B; a denominator can also contain A+B. Indeed |A| = |B| = 1; the quantities a, b, a−b, a+b, 2a−b are strictly between 0° and 360°, a − b < 180°, and −180° < 2b − a < 180°. On each of the 116 curves there are at most 6 different points z, equality being tested by division modulo the curve. All points where two of the curves meet, or where a system with at least four conditions has an isolated solution, are enclosed by resultants and certified root balls: 6404 candidates. At each of them the numbers of points over all curves and isolated systems not excluded by ball arithmetic are added. For the 6277 candidates whose enclosure does not meet a special line the sum is at most 12, attained at (90°, 60°). Of the other 127 candidates, 123 are proved to lie on a special line, and at the remaining 4 the sum is at most 12 too.

*Step 3: on one special line.* Now one parameter t is left. The scalene triples are determined anew, with equal chords identified. If z is on a bisector, the circles (Pᵢ, g) and (Pⱼ, g) about two points interchanged by it are again counted as one condition. With this convention some minimal systems consist of only two conditions; they are independent and have at most two solutions each (Lemma 3(c)). A point z that satisfies no two-condition system satisfies a minimal system with at least three conditions. The programs check that such a system contains three independent conditions and, unless its solution lies on the circle or the axis for every t, or is one of two points in the family TW which are counted for every t, is solvable only at finitely many t.

> **Claim C7.** (i) For every t of the family AP, T3, PI other than the values that belong to the 15 isolated shapes, the number of pairwise compatible points z off the circle and the axis given by two-condition systems, plus the number of points given by the other systems, is at most 11, 8, 8 respectively. In the family TW there are no two-condition systems, and the number of points is at most 6.
> (ii) For the 14 isolated shapes other than (144°, 72°), a single condition serves all scalene triples only for (108°, 36°) and (135°, 45°), where it is one of the two circles about P₀ through P_b and through Pₐ. Apart from the points on these circles, the number of pairwise compatible points z off the circle and the axis is at most 10 for (120°, 60°), and at most 4 for the other 13.
> *Programs:* `5_mirror_fives/families/`: `lines.py` and `refine.py` for AP, T3, PI, `tw.py` for TW, `torsion.py` for (ii). Coefficients are exact, in ℚ(q) with q = e^{it}, in ℚ(ω)(q), or in cyclotomic fields, with square roots adjoined; ball arithmetic decides whether a point is real and whether two points can be compatible, and it can only add incidences. Two points are identified, or a point is discarded as lying on the circle or the axis, only when the equality is proved exactly.

In `lines.py` a pair of points is joined at a special t if for each of the ten pairs of the five points the norm of one of the 15 differences vanishes there; the norm of a nonzero difference is asserted to be nonzero. Taking norms can only add edges. This proves (a).

*Step 4: conclusion.* Choose a diameter of the unit circle whose ends are not in S. It cuts the circle into two open semicircles centred at O ∈ S. So the unit circle carries at most 10 points of S under the hypothesis of (b), and at most 8 under that of (c). The axis contains at most 3 points of S, two of which are O and P₀; so it adds O and at most one more point.

(b) As a < 90°, the two exceptional shapes do not occur, and |S| ≤ 10 + 1 + 1 + 12 = 24.

(c) Here |S| ≤ 8 + 1 + 1 + 12 = 22. ∎

**Lemma 11 (asymmetric five-point arcs).** Let S be tame and let an open semicircle contain five points of S whose angular positions are similar to one of the five asymmetric sets of Lemma 4. Then |S| ≤ 25. No cap is assumed, and the centre need not belong to S.

*Proof (computer-assisted).* A reflection being allowed, let P = {q^T : T ∈ 𝒯}, q = e^{it}, where 𝒯 is one of the five sets, L = max 𝒯 and 0 < Lt < π. Let O be the centre. Let z ∈ S∖P, z ≠ O. Two bisectors belonging to different sums T₁ + T₂ are different lines through O, because half the difference of the sums times t is less than π in absolute value. By Lemma 6 z satisfies two different conditions, not both bisectors since z ≠ O. So they are independent by Lemma 3. Either three independent conditions hold at z, and z is determined by them, or all conditions holding at z are consequences of two of them, and z is one of the at most two common points of these.

> **Claim C8.** For every t with 0 < Lt < π the number of points z ∉ P ∪ {O} (points of the unit circle included) satisfying a condition for every scalene triple of P is at most 19, 4, 18, 4, 2 for 𝒯 = {0,1,2,3,5}, {0,1,2,3,6}, {0,1,2,4,5}, {0,1,2,4,7}, {0,2,4,5,8} respectively.
> *Programs:* `6_rigid_arcs/first/rigid_arc.py` and, independently, `6_rigid_arcs/second/` (`special_angles.py`, `generic_count.py`, `special_count.py`). The two share no code and use different algorithms; they give the same five numbers.

*How the first program works.* The generic case is computed over ℚ(q), and for each irreducible polynomial f with a root in the range all incidences are decided by divisibility by f (Section 2). This gives a list of solutions (U, w, w′) given by three independent conditions, and a list of pairs of independent conditions not forced to satisfy a third one. (The program also tests for solutions of the first kind whether a certified ball shows w′ ≠ w̄; since the system is invariant under conjugation, a unique solution always has w′ = w̄, so this test never removes anything, and the improvement over a plain count comes only from the discriminant test that follows.) For two conditions the number of common points is 2, 1 or 0 according to the sign of a discriminant, which is a polynomial in q and q⁻¹: for circles about p, p′ with squared radii r, s and d = |pp′|² it is 4dr − (d + r − s)², and for a circle about q^T with radius the chord of m steps and the bisector with sum σ it is 6 − 8cos(mt) + 2cos((2T − σ)t), up to a positive factor. Its sign is taken from a certified ball, and it is taken to be zero only if f divides it. Whatever is not decided is counted. For generic t no solution is dropped, so the generic counts are upper bounds for all t that are not special. The second program lists the special t exactly and counts the real points at each of them with 80 digits.

Hence |S| ≤ 5 + 1 + 19 = 25. ∎

## 6. The largest distance

In this section S is a finite set with at least two points and D is its largest distance. If |pq| = D for p, q ∈ S we call p, q *D-neighbours* and the segment pq a *D-edge*. A point is *active* if it has a D-neighbour.

**Lemma 12.** (a) An active point p is not in the convex hull of S∖{p}. All of S∖{p} lies in an open half plane whose boundary passes through p. No three active points are collinear.
(b) Two D-edges without a common end cross at a point interior to both, and the ends of each lie strictly on different sides of the line through the other.
(c) The D-neighbours of a point v lie in an arc of at most 60° of (v, D).

*Proof.* (a) Let |pq| = D. The disc of radius D about q contains S, and p is on its boundary circle. A disc is strictly convex, so p is not a convex combination of other points of the disc. The set S∖{p} is finite, so p can be strictly separated from its convex hull by a line; the parallel line through p is as required. If three active points were collinear, the middle one would be in the convex hull of the other two.
(b) Let ab, cd be D-edges with four different ends. By (a) the four points are the vertices of a convex quadrilateral. If ab and cd were not its diagonals, they would be opposite sides, and the diagonals, which are ac, bd or ad, bc, would cross in an interior point x. In the first case |ab| + |cd| < |ax| + |xb| + |cx| + |xd| = |ac| + |bd| ≤ 2D, a contradiction; the second case is the same. The inequality is strict because a, b, x are not collinear. So ab and cd are the diagonals.
(c) If x, y are D-neighbours of v and θ = ∠xvy ∈ [0, π], then 2D sin(θ/2) = |xy| ≤ D, so θ ≤ 60°. All neighbours are in an open half plane at v by (a), so the two outermost ones span an arc of at most 60° that contains the others. ∎

**Lemma 13.** Let v have at least three D-neighbours, let x, y be the outermost ones, and let w be another one. Then v is the only D-neighbour of w.

*Proof.* Suppose wz is a D-edge with z ≠ v. The angle between vw and vx is less than 60°, so |wx| < D and z ≠ x; likewise z ≠ y. So wz has no common end with vx or vy, and by Lemma 12(b) it crosses both, at points p, p′ interior to the segments vx, vy. These are different from v, hence different from each other. The point w lies strictly inside the angle xvy, which is less than 180°, and p, p′ lie on its two sides. The line pp′ meets the open angle exactly in the open segment pp′, so w is strictly between p and p′. But p and p′ belong to the segment wz, and w is an end of it, a contradiction. ∎

**Lemma 14 (choice of a, b).** There is a D-edge ab such that either b is the only D-neighbour of a, or a and b have exactly two D-neighbours each.

*Proof.* If some active point has only one D-neighbour, take it as a. Otherwise every active point has at least two, and by Lemma 13 none has three or more. ∎

**Lemma 15 (forest).** Let ab be a D-edge and let Y be a set of points of S none of which is a, b or a D-neighbour of a or b. Let G be the graph whose vertices are the points of Y having a D-neighbour in Y, and whose edges are the D-edges with both ends in Y.
(a) The two ends of an edge of G lie strictly on different sides of the line ab.
(b) G has no cycle. So if G has h ≥ 1 vertices, it has at most h − 1 edges.

*Proof.* (a) An edge pq of G has no end in common with ab, so this is Lemma 12(b).
(b) By (a) the graph is bipartite. Suppose v₁v₂…v_m is a cycle; m is even and m ≥ 4. The edges v₂v₃ and v_mv₁ have no common end, so they cross at a point x, which is different from v₁, v₂. By Lemma 12(a) neither v₃ nor v_m is on the line g = v₁v₂. The point x is on the segment v₂v₃ and x ≠ v₂, so it is on the same side of g as v₃; and it is on the segment v₁v_m and x ≠ v₁, so it is on the same side of g as v_m. So v₃ and v_m are on the same side of g. On the other hand, each of the edges v₃v₄, v₄v₅, …, v_{m−1}v_m has no common end with v₁v₂, so its ends are on different sides of g. Hence m − 3 is even and m is odd, a contradiction. ∎

**Lemma 16 (three points).** Let M be a finite set of points of the plane such that every three points of M repeat a distance; the three points may be collinear. Then |M| ≤ 6, and if |M| = 6, then some point of M has the same distance from the five others.

*Proof.* We first note two small facts. A line contains at most three points of M: three points on a line repeat a distance only if they are equally spaced, and if a < b < c < d were on a line, then b would be the midpoint of a, c and of a, d. The same holds for an open semicircle, by the monotonicity of chords used in Lemma 5; so an open semicircle contains at most three points of M, and three of them are equally spaced.

Let |M| ≥ 2 and let the largest distance in M be D = 1. Suppose first that some point a of M has at least three D-neighbours. By Lemma 12(c) they are on an arc of at most 60° of (a, 1), so there are exactly three, equally spaced. Take coordinates in which a = (−1/2, 0), the middle one is b = (1/2, 0), and the others are p = a + e^{iu}, q = a + e^{−iu}, 0 < u ≤ 30°. By Lemma 13 b has no D-neighbour other than a. Let y ∈ M be another point. As {a, b, y} repeats a distance and y is not a D-neighbour of a or of b, y is on bis(a, b), y = (0, h), and by reflection h ≥ 0; so |qy| ≥ |py|, and |ay| < 1. In {a, p, y} we get |py| = 1 or |py| = |ay|, and in {a, q, y} |qy| = 1 or |qy| = |ay|. If |py| = |qy|, then h = 0 and |py|² = 5/4 − cos u < 1, so |py| = |ay| = 1/2, that is cos u = 1, a contradiction. So |py| < |qy|, hence |py| = |ay| and |qy| = 1. Now |py|² = 5/4 − cos u + h² − 2h sin u and |ay|² = 1/4 + h² give 2h sin u = 1 − cos u, that is h = tan(u/2)/2 < 0.14, and |qy|² = 5/4 − cos u + h² + 2h sin u = 1 gives 2 cos u = 5/4 + h² < 1.3, against u ≤ 30°. So there is no such y, and |M| = 4.

Now let every point of M have at most two D-neighbours, and let |ab| = 1 with a, b ∈ M, a = (−1/2, 0), b = (1/2, 0). For any other p ∈ M the triple {a, b, p} repeats a distance, so p is on the line β = bis(a, b), or a D-neighbour of a, or a D-neighbour of b. Let A′ be the set of D-neighbours of a different from b and not on β, and B′ the set of D-neighbours of b different from a and not on β. Then |A′|, |B′| ≤ 1 and |M| ≤ 2 + |M ∩ β| + |A′| + |B′|.

*Three points on β.* They are equally spaced, with heights m − g, m, m + g, g > 0, and by reflection m ≥ 0. The triple of a and two points of heights y, y′ repeats a distance iff y′ = −y or y² + 1/4 = (y − y′)² or y′² + 1/4 = (y − y′)². For the heights m, m + g this leaves only m² + 1/4 = g². For the heights m − g, m + g it says m = 0, or (m−g)² + 1/4 = 4g², or (m+g)² + 1/4 = 4g²; with 1/4 = g² − m² the last two give m = −g, respectively m = g, and both are impossible, since m ≥ 0 and since g² − m² > 0. So m = 0 and g = 1/2, and the midpoint 0 of ab is in M. A point p of A′ has |ap| = 1, |a0| = 1/2 and |0p|² = 5/4 − cos θ with 0 < θ ≤ 60°, which is in (1/4, 3/4]; so {a, 0, p} would be scalene. Hence A′ is empty, B′ is empty by symmetry, and |M| = 5.

*At most two points on β.* Then |M| ≤ 6. Let |M| = 6. Then A′ = {p}, B′ = {w}, and β contains two points of M. Here p ≠ w, since p is not on β. The D-edges ap and bw have no common end, so they cross by Lemma 12(b), and p, w are on the same side of the line ab; let it be the upper one. So p = a + e^{iθ}, w = b − e^{−iφ} with 0 < θ, φ < 60° (60° would put the point on β). The distance |pw| is less than 1, since otherwise pw would be a D-edge without a common end with ab, and p, w would be on different sides of the line ab. In {a, p, w} we have |ap| = 1, |aw| = 2 sin(φ/2) < 1 and |pw| < 1, so |pw| = |aw|; in {b, p, w} likewise |pw| = |bp| = 2 sin(θ/2). So φ = θ and 2 cos θ − 1 = |pw| = 2 sin(θ/2). The left side decreases and the right side increases in θ, so θ = 36° is the only solution, and a, b, p, w are four vertices of a regular pentagon with the diagonal 1. Put τ = 2 sin 18° = 0.6180….

Let y = (0, h) ∈ M. In {a, p, y} one of |ay| = 1, |py| = 1, |ay| = |py| holds; the heights are ±0.8660…, respectively 1.5388… and −0.3632…, respectively 0.1624…. In {a, w, y} one of |ay| = τ, |wy| = τ, |ay| = |wy| holds; the heights are ±0.3632…, respectively 1.1230… and 0.0525…, respectively 0.1624…. So h = −0.3632…, the fifth vertex of the pentagon, or h = 0.1624…, its centre. Both are in M, and the centre has the same distance from the five vertices. ∎

## 7. Five points on a circle

In this section S is a tame set such that

(H₀) every line contains at most 3 points of S, and every open semicircle centred at a point of S contains at most 4 points of S;

and O ∈ S, and a circle about O contains five points of S. We take O = 0 and the radius 1, and denote the five points by P. Angles are measured in units of a full turn, so the chord belonging to an angular difference x ∈ (0, 1) is 2 sin(πx). Two chords are equal iff their angular differences are equal or have the sum 1. The five points cut the circle into five *arcs* α₀, …, α₄ > 0 with the sum 1, given up to rotation and reflection.

**Lemma 17 (fives on a circle).** Either P is *mirror-symmetric*, that is, there is a line through O and a point of P in which P is symmetric; or (α₀, …, α₄) belongs, up to rotation and reflection, to one of 43 one-parameter families α(t) = v + ts, where v ∈ ℚ⁵, s ∈ ℤ⁵ and t runs through an open interval with rational ends.

*Proof (computer-assisted).* Each of the five four-point subsets of P repeats a chord. An equality of two chords is one of two linear equations with rational coefficients for the arcs, u = v or u + v = 1. So the possible (α₀, …, α₄) are the points with positive coordinates of a finite union of affine subspaces, obtained by choosing an equation for each four-point subset.

> **Claim C13.** (i) Up to rotation and reflection the maximal such subspaces with a positive point are one plane, consisting of the sets with the arcs (1−2x−2y, y, x, x, y), and 43 lines.
> *Programs:* `11_other_fives/first/enumerate_fives.py` and, independently, `11_other_fives/second/enumerate_fives.py` (exact arithmetic in ℚ, positivity by the vertices); `11_other_fives/compare.py` checks that both give the same list.

The arcs (1−2x−2y, y, x, x, y) belong to the angles 0, ±x, ±(x+y), and P is mirror-symmetric. ∎

**Lemma 18 (pentagon).** If a tame set S contains the vertices of a regular pentagon and its centre, then |S| ≤ 11. No cap is assumed.

*Proof (computer-assisted).* Let k_j = e^{2πij/5}, 0 ≤ j ≤ 4, be the vertices, O = 0 the centre, and P′ = {O, k₀, …, k₄}. No three points of P′ are scalene, so a single further point is subject to no condition. We consider pairs. For z, z′ ∈ S∖P′ the 15 four-point sets consisting of z, z′ and two points of P′ repeat a distance.

*Step 1: linear form.* Put g = 2 cos 72° = (√5−1)/2 and consider the seven numbers z·k₀, z·k₁, R = |z|², z′·k₀, z′·k₁, R′ = |z′|² and W = |z−z′|². As k_{j+1} = g k_j − k_{j−1} and |z − k_j|² = R + 1 − 2 z·k_j, all squared distances in P′ ∪ {z, z′} are affine linear in these seven numbers with coefficients in ℚ(√5). So every equality of two distances is one linear equation. Besides there are three quadratic relations: R = (2/5) Σ (z·k_j)², the same for z′, and W = R + R′ − 2 z·z′.

*Step 2: types.* A point z ∉ P′ is off the five axes Ok_j and off the unit circle, or off the axes and on the circle, or on one axis and off the circle, or the antipode −k_j of a vertex. (Two axes meet only in O.) Up to the ten symmetries of the pentagon and the exchange of z and z′ this gives 15 types of pairs. For a point that is on no axis the five distances |z − k_j| are different, and for a point off the circle |z| ≠ 1; such equalities are deleted from the lists in the following step. A point on an axis, on the circle, or both, satisfies further linear equations.

*Step 3: search.* Start with the subspace given by the type. As long as there is a four-point set, among the 15, for which no equality holds identically on the present subspace, branch over its at most 15 equalities. A subspace is dropped if the equations are inconsistent, if a deleted equality or z = z′ holds identically on it, or if it has dimension at most 1 and the quadratic relations have certainly no common solution on it. Every pair of points of S∖P′ lies on one of the subspaces where the search ends.

> **Claim C12.** (i) On all but nine of the subspaces where the search ends, the quadratic relations have finitely many solutions. The real solutions are enclosed in balls; up to symmetry there are 424 of them. On each of the nine others, z′ is identically the image of z under one of the ten symmetries of the pentagon; if z is on no axis, a rotation by ±72° occurs only for |z| = (1+√5)/2, and one by ±144° only for |z| = (√5−1)/2.
> (ii) Let G be the graph whose vertices are the points of the listed solutions and all their images under the ten symmetries (1120 points), and whose edges are the images of the listed pairs together with the pairs of points in the same orbit that (i) allows. The largest clique of G has 5 vertices.
> *Programs:* `7_pentagon/exact_pairs.py` (exact arithmetic in ℚ(√5), elimination, ball arithmetic with 400 bits; a solution is discarded only if a relation is certainly violated, or if a deleted equality is proved to hold) and `clique.py`. For the main type a second program, `flats.cpp`, repeats the search modulo the prime 2⁶¹−1 with its own code, and `compare.py` finds the same solutions. `random_test.py` is a test with random pairs.

In `clique.py` two solutions are identified if they agree to 10⁻⁶⁰; the enclosures are narrower than 10⁻⁹⁸, and different vertices are more than 0.007 apart, so different points of S are different vertices.

*Step 4: conclusion.* Suppose that some pair of points of S∖P′ is one of the finitely many listed pairs. Every point of S∖P′ forms a pair with a point z of this listed pair, and this pair is either listed or consists of two points in one orbit. In both cases the point is a vertex of G. So S∖P′ is a clique of G and |S∖P′| ≤ 5. Otherwise every two points of S∖P′ are in the same orbit of the ten symmetries, so S∖P′ lies in one orbit. An orbit on the axes has 5 points. If z is on no axis, the orbit has 10 points, five in each of two classes under rotation. In one class two points of S differ by a rotation by ±72° only for one value of |z|, and by ±144° only for another value; so the points of S in one class form a clique in a 5-cycle, and there are at most 2 of them. Hence |S∖P′| ≤ 5 and |S| ≤ 11. ∎

The bound is attained: a regular pentagon, its centre and a concentric pentagon in the same position form a tame set.

**Lemma 19.** If P is mirror-symmetric, not a regular pentagon, and not one of the two *exceptional shapes* {0, ±36°, ±108°} and {0, ±45°, ±135°}, then |S| ≤ 22.

*Proof.* The angles are −a, −b, 0, b, a with 0 < b < a < 180°, and (a, b) is none of (144°, 72°), (108°, 36°), (135°, 45°). By (H₀) the hypotheses of Lemma 10(c) hold. ∎

**Lemma 20 (the 43 families).** If P is not mirror-symmetric, then |S| ≤ 23.

*Proof (computer-assisted).* By Lemma 17 the arcs belong to one of the 43 families. By (H₀) no arc is longer than 1/2, since otherwise P would lie in an open semicircle centred at O. So only parameters t in a closed interval I with rational ends matter, on which all arcs are at most 1/2.

> **Claim C13.** (ii) For each of the 43 families and each t ∈ I for which the five arcs are positive and P is not mirror-symmetric, S contains at most 17 points outside P ∪ {O}.
> *Programs:* `11_other_fives/first/cover.py` with `bound.cpp`, and `zeros.py` with `zeros_den.py`.

So |S| ≤ 1 + 5 + 17 = 23. ∎

**Method for Claim C13(ii).** A point z ∈ S∖(P ∪ {O}) satisfies a condition for every scalene triple of P. Bisectors are given by the sum of two angles and circles by a centre and an angular difference, so for a given family the conditions are finitely many curves depending on t, and equality of two curves for all t is decided exactly.

*Candidates.* Fix a scalene triple T₁. No single curve serves all scalene triples of P, neither for general t in any of the 43 families nor at the parameters treated separately. This is a finite exact check (the program would count the points of such a curve separately; none occurs, and `cover.py` asserts this for the main intervals, the sides and the separate parameters). So for each curve C of T₁ there is a scalene triple T₂ which C does not serve. The point z is on one of the 12 curves of T₁; for each curve C of T₁ take such a T₂; then z is on C and on a curve of T₂. For an interval J of t these at most two intersection points of two curves are enclosed in interval arithmetic with outward rounding. A candidate is dropped only if for some scalene triple all 12 curves certainly miss it. Two candidates are identified only if this is proved: the two curves that define one of them pass through the other one for all t, which follows from an identity between 3×3 minors in ℤ[ζ][q, q⁻¹] with a root of unity ζ, q = e^{2πit}. The program proves such an identity by evaluation modulo primes p that are 1 modulo the order of ζ, at more values of q than the degree, for so many primes that their product exceeds the norm of every coefficient that could occur; and an enclosure separates the candidate from the second intersection point. Two candidates z, z′ are joined unless for some pair x, y of points of P ∪ {O} the set {z, z′, x, y} certainly repeats no distance. The bound for J is the size of the largest clique. If it is more than 17, J is halved.

*Special parameters.* A parameter t₀ is *special* if two chords are equal there that are not equal for all t. There are finitely many, and they are found exactly. The bound for J ∋ t₀ is valid only for t ≠ t₀, since there may be fewer scalene triples at t₀. So P is treated separately at each special t₀ in I, with the equality of curves decided in ℤ/L, L a common denominator of the angles; the largest clique found has 7 vertices. (Special t₀ at which P is mirror-symmetric belong to Lemma 10, and at the ends of I where an arc vanishes there is nothing to prove.)

*Sides.* The halving ends everywhere except in 88 short intervals, each contained in the 10⁻⁴-neighbourhood of a rational number t₀, where several candidates run together. Each such t₀ is also treated separately as above. On each side, for t ∈ [t₀, t₀ + 10⁻⁴] or [t₀ − 10⁻⁴, t₀], the program proceeds as follows. Let f be a difference that decides an incidence or an equality of distances. The Taylor coefficients of f of order up to 4 are enclosed on the whole side, also with respect to the variable √|t − t₀|, which occurs when two intersection points run together at t₀. If f and its derivatives of order less than k vanish at t₀, and the enclosure of the k-th Taylor coefficient does not contain 0, then f has no zero on the side except t₀. With this rule the bound is at most 8 on each of the 107 sides.

*The vanishing at t₀* is a claim about finitely many explicit numbers. The program writes each of them to a file: the vanishing of the Taylor coefficients used in the rule above, and also every place where it takes the square root of a radicand that it assumes to vanish at t₀ (D(t₀) = 0, or D(t₀) = D′(t₀) = 0), and then may exclude an equality without a further claim. `zeros.py` checks all of them with formulas of its own, as follows. A Taylor coefficient of f at t₀ is a power of π times an algebraic number v, which is built from roots of unity of some order n and at most two square roots of elements of ℚ(ζₙ). For every k prime to n and every choice of the signs of the square roots, let v(k, ε) be the number obtained from the conjugation ζₙ ↦ ζₙᵏ and the signs ε. The program computes all v(k, ε) with 6800 bits and finds that each has absolute value less than 10⁻¹⁸⁰⁰ or more than 10⁻³⁰; call it *small* in the first case. It checks that the number of small values for each k is at least the number m for k = 1, and that the value v in question is small. Then v = 0 exactly. Indeed, let e_j be the elementary symmetric functions of the numbers v(1, ε); they are in ℚ(ζₙ), and the conjugates of e_j are the same functions of the v(k, ε). If there are s choices of signs and j > s − m, then every product in e_j has a small factor, for each k. Multiplied by a common denominator, e_j is an algebraic integer all of whose conjugates have absolute value less than 1, so it is 0. So the polynomial ∏(X − v(1, ε)) is divisible by Xᵐ, and exactly the m small values are 0. The argument needs that the decisions which `zeros.py` takes from the values at k = 1 (the order of vanishing of a radicand, the shift of a divisor whose leading coefficients vanish) are the same at every conjugate; the program asserts this. A common denominator is a product of powers of 2, 3 and 5, of the leading coefficients l₀ of the divisors and of the leading coefficients E₀ of the radicands. It is computed by a separate program, `zeros_den.py`, which follows every Taylor coefficient through the same operations as `zeros.py`, not as a number but as a monomial in these generators (sums take the larger exponent, products add exponents, a division by a series with leading coefficient l₀ and the square root of a series with leading coefficient E₀ add one power of l₀, respectively of 2E₀, per order), and bounds all conjugates of each generator by its largest value at the conjugates times the bound for its own denominator. It checks for every claim that 6 · Den^s · max(1, M)^{s−1} · 10⁻¹⁸⁰⁰ < 1, where s ≤ 4 is the number of choices of signs, Den the common denominator and M the largest absolute value at the conjugates; then every e_j, multiplied by Den^s, is an algebraic integer all of whose conjugates are less than 1. The largest value of the left side is about 10^{−1617.8}.

**Proposition 21.** Let S be a tame set satisfying (H₀). If some circle centred at a point of S contains five points of S, then |S| ≤ 23.

*Proof.* Suppose |S| ≥ 24. Consider any five points of S on a circle centred at a point of S. They are not the vertices of a regular pentagon, by Lemma 18. By Lemma 17 and Lemma 20 they are mirror-symmetric, and by Lemma 19 they form, up to a rotation, one of the two exceptional shapes Σ₁ = {0, ±36°, ±108°} and Σ₂ = {0, ±45°, ±135°}. We use this for all circles centred at points of S.

*No circle centred at a point of S contains six points of S.* Suppose six points of S lie on such a circle. Every five of them form Σ₁ or Σ₂. All differences of angles are multiples of 36° in Σ₁ and of 45° in Σ₂. Two of the five-point subsets have four points in common, and these have a difference that is not a multiple of 180°, so it is not a multiple both of 36° and of 45°. Hence all six five-point subsets have the same shape.

Shape Σ₁: measure angles in units of 36°. Then five of the points are 0, 1, 9, 3, 7 in ℤ/10, and the sixth one is x ∈ {2, 4, 5, 6, 8}. The gaps of Σ₁ in cyclic order are 1, 1, 2, 4, 2. Omit the point 0. For x = 5 there remains {1, 3, 5, 7, 9}, a regular pentagon. For x = 2 there remains {1, 2, 3, 7, 9} with the gaps 1, 1, 4, 2, 2, and for x = 4 there remains {1, 3, 4, 7, 9} with the gaps 2, 1, 3, 2, 2. Neither is Σ₁. The cases x = 8 and x = 6 are the mirror images.

Shape Σ₂: measure angles in units of 45°. Then five of the points are 0, 1, 7, 3, 5 in ℤ/8, and the sixth one is x ∈ {2, 4, 6}. All gaps of Σ₂ are 1 or 2. For x = 2 omit 7; there remains {0, 1, 2, 3, 5} with a gap 3. For x = 6 omit 1, the mirror image. For x = 4 omit 1; there remains {0, 3, 4, 5, 7} with a gap 3. So neither is Σ₂. This proves the statement.

*End of the proof.* By hypothesis there are O ∈ S and five points of S on a circle about O; by the above they form Σ₁ or Σ₂, and the circle contains no further point of S. We use the notation of Lemma 10, with (a, b) = (108°, 36°) or (135°, 45°). The axis contains at most 3 points of S by (H₀), two of which are O and P₀. The circle about P₀ through P_b contains at most 5 points of S, two of which are P_b and P₋_b, so at most 3 others; the same holds for the circle about P₀ through Pₐ. Besides the points on these two circles at most 4 points of S are off the unit circle and the axis, by Lemma 10(a). So |S| ≤ 5 + 2 + 3 + 3 + 4 = 17, a contradiction. ∎

(The finite check for six points on a circle is repeated by the program `5_mirror_fives/six_on_circle.py`. The proof does not depend on it.)

## 8. Four points on a short arc

Throughout this section S is a finite tame set such that

(H) every line contains at most 3 points of S, and every circle centred at a point of S contains at most 4 points of S;

and O ∈ S, p₁, p₂, p₃, p₄ ∈ S are points of a circle about O, in this order on an open semicircle. We take O = 0 and the radius 1, and denote by 𝓛 ∈ (0, π) the angle from p₁ to p₄. By (H) p₁, …, p₄ are the only points of S on this circle, and an open semicircle centred at a point of S contains at most 4 points of S. We shall show |S| ≤ 25.

**Lemma 22 (reduction).** Let Z be the set of points z ∈ S∖{O} that are not on the unit circle and not on any bisector of two of the points pᵢ. Let β be the number of different bisectors of the six pairs. Then |S| ≤ 5 + 2β + |Z|. If z ∈ Z and {pᵢ, pⱼ, p_k} is scalene, then one of |zpᵢ|, |zpⱼ|, |zp_k| is equal to one of the distances |pᵢpⱼ|, |pⱼp_k|, |pᵢp_k|.

*Proof.* By (H) exactly 4 points of S are on the unit circle. Every bisector of two points pᵢ passes through O, so by (H) it contains at most 2 more points of S. Together with O this gives the first statement. For the second one, two of the six distances of {z, pᵢ, pⱼ, p_k} are equal. The three distances between the p's are different, and |zpᵢ| = |zpⱼ| is excluded because z is on no bisector. ∎

### 8.1 Very short arcs

**Lemma 23.** If 𝓛 < 2 arcsin(1/8) = 0.2506…, then |Z| ≤ 8 and |S| ≤ 25.

*Proof.* Put c = |p₁p₄| = 2 sin(𝓛/2) < 1/4, the largest of the six chords.

*Step 1: size.* Some triple is scalene. On a short arc |pᵢp_k| is strictly the largest distance of pᵢ, pⱼ, p_k, i < j < k. If {p₁,p₂,p₃} and {p₁,p₂,p₄} both repeated a distance, then |p₂p₃| = |p₁p₂| = |p₂p₄| > |p₂p₃|, which is absurd. Fix a scalene triple. For z ∈ Z Lemma 22 gives an index m with |zp_m| ≤ c. So |zpᵢ| ≤ 2c for all i, and |z| ≥ 1 − c. For z, z′ ∈ Z with indices m, n we get |zz′| ≤ |zp_m| + |p_mp_n| + |p_nz′| ≤ 3c. As c < 1/4, 1 − c > 3/4 > 3c. So each of |z|, |z′|, 1 is larger than each of |zz′|, |zpᵢ|, |z′pᵢ|.

*Step 2: mirror images.* Let z, z′ ∈ Z with |z| ≠ |z′|. For each i the set {O, z, z′, pᵢ} repeats a distance. The numbers |z|, |z′|, |Opᵢ| = 1 are different, and larger than the other three. So |zpᵢ| = |z′pᵢ|, or |zpᵢ| = |zz′|, or |z′pᵢ| = |zz′|. The four numbers |zpᵢ| are different, since z is on no bisector; so the second equation holds for at most one i, and likewise the third. The first one says pᵢ ∈ bis(z, z′), and this line meets the unit circle in at most two points. As there are four indices, exactly two of the p's lie on bis(z, z′). So z′ is the mirror image of z in one of the six lines pᵢpⱼ.

*Step 3: counting.* Divide Z into classes according to |z|. All of Z is in the disc of radius 2c < 1/2 about p₁, which is seen from O in an angle of 2 arcsin(2c) < 60°. So a class is contained in an open semicircle centred at O and has at most 4 points. By Step 2 the points outside the class of z are among six mirror images of z. So |Z| ≤ n + 6 for the size n of every class. If there are at most two classes, |Z| ≤ 8. Let there be at least three, and let n be the smallest size. Then 3n ≤ |Z| ≤ n + 6, so n ≤ 3. If n ≤ 2, |Z| ≤ 8. If n = 3, then |Z| = 9 and all classes have 3 points. Then each z ∈ Z has six points outside its class, so all six mirror images of z are in Z. Hence Z is invariant under the reflections in the six lines pᵢpⱼ, and its centroid is on all these lines. But p₁p₂ and p₁p₃ meet only in p₁, which is not on p₂p₃, a contradiction. So |Z| ≤ 8.

By Lemma 22 with β ≤ 6, |S| ≤ 5 + 12 + 8 = 25. ∎

### 8.2 The shapes

**Lemma 24.** After a rotation, and possibly a reflection, the angular positions of p₁, …, p₄ are 𝓛 times one of the following.

- (sym) 0, (1−t)/2, (1+t)/2, 1 with 0 < t < 1;
- (in) 0, t, 1/2, 1 with 0 < t < 1/2;
- (out) 0, t, 2t, 1 with 0 < t < 1/2.

Two of the six chords with different lengths as functions of t are equal only for t = 1/3 in (sym), t = 1/4 in (in), t = 1/4, 1/3 in (out). For these *rigid* values the positions are proportional to 0,1,2,3 or, up to reflection, to 0,1,2,4. For all other t:

(a) the scalene triples are all four in (sym), and the three triples other than {0, 1/2, 1} in (in) and other than {0, t, 2t} in (out);

(b) no point pᵢ and chord length c have the property that every scalene triple contains pᵢ and has a side of length c;

(c) β ≤ 5 in (sym), and β ≤ 6 in (in) and (out).

*Proof.* {p₁, …, p₄} is tame. By Lemma 5 and the list in the proof of Lemma 4 the consecutive gaps x, y, z satisfy x = z, x = y, y = z, z = x + y or x = y + z. The first is (sym). The second is (out) with gaps t, t, 1 − 2t, and the third its reflection. The fourth is (in) with gaps t, 1/2 − t, 1/2, and the fifth its reflection.

By Lemma 5 chords are equal iff the gaps are. The gaps are (1−t)/2, t, (1+t)/2, 1 in (sym); t, 1/2−t, 1/2, 1−t, 1 in (in); t, 1−2t, 2t, 1−t, 1 in (out). In the given ranges two of these are equal only as follows: t = (1−t)/2, so t = 1/3; t = 1/2 − t, so t = 1/4; t = 1 − 2t, so t = 1/3; 2t = 1 − 2t, so t = 1/4; 2t = 1 − t, so t = 1/3. The positions are then in proportion 0,1,2,3 for (sym) and for (out) with t = 1/3; 0,1,2,4 for both cases t = 1/4.

(a) A triple is not scalene iff its two gaps are equal; (a) follows by inspection.

(b) In (sym) no point is in all four triples. In (in) only the point t is in all three; the gaps in the triples are {t, 1/2−t, 1/2}, {t, 1−t, 1}, {1/2−t, 1/2, 1−t}. The first two have only t in common, and t is not in the third. In (out) only the point 1 is in all three; the gaps are {t, 1−t, 1}, {2t, 1−2t, 1}, {t, 1−2t, 1−t}. The first and the third have t and 1−t in common, and neither is in the second for a t that is not rigid.

(c) In (sym) the pairs p₁, p₄ and p₂, p₃ have the same bisector. ∎

### 8.3 Shapes with a rigid ratio

**Lemma 25.** Let the four points be e^{ikt}, k ∈ T, with T = {0,1,2,3}, 0 < 3t < π, or T = {0,1,2,4}, 0 < 4t < π. Then |S| ≤ 25.

Write p_k = e^{ikt} for k ∈ T, now with k ∈ T as index, cₙ = 2 sin(nt/2) for the chord of n steps, and (a, n) for the circle with centre p_a and radius cₙ. Let B = {O} ∪ {p_k : k ∈ T}. No three points of B are collinear, because the arc is shorter than a semicircle.

*Step 1: curves.* The scalene triples of T are {0,1,3}, {0,2,3}, respectively {0,1,4}, {1,2,4}. Every z ∈ S∖B satisfies a condition for each of them (Lemma 2). A condition that serves both is one of these: the bisector of p₀, p₃ and the circles (0,n), (3,n) with n = 1, 2, 3; respectively the bisector of p₁, p₄ and the circles (1,1), (1,3), (4,1), (4,3). We call the bisector the *axis*. No p_k is on the axis: its directions are 3t/2, respectively 5t/2, modulo 180°, and no k ∈ T satisfies kt ≡ 3t/2 or 5t/2 modulo 180°, because |k − 3/2|t ≤ 3t/2 < 90°, respectively |k − 5/2|t ≤ 5t/2 < 180°, and the difference is not 0. As O is on the axis, the axis contains O and at most two points of S∖B. A point z ∈ S∖B off the axis satisfies one condition for each triple. They are not both bisectors, since two different bisectors meet only in O. So z lies on one of the circles about a point of a scalene triple with radius a chord of this triple. These are the 12 circles (a, n), 0 ≤ a ≤ 3, 1 ≤ n ≤ 3 for T = {0,1,2,3}, and the 14 circles (0;1,3,4), (1;1,2,3,4), (2;1,2,3), (4;1,2,3,4) for T = {0,1,2,4}. If the circle does not serve the other triple, z satisfies a second condition, which serves it.

Let 𝒩 be the set of points of S∖{O} off the axis at distance less than 0.05 from O, and 𝒦 the set of points of S∖B off the axis at distance at least 0.05 from O. Then

 (1) |S| ≤ 5 + 2 + |𝒩| + |𝒦|.

*Step 2: points near O.* We show |𝒩| ≤ 4 if T = {0,1,2,4}, or if T = {0,1,2,3} and t ≤ 1.0138.

If 𝒩 is not empty, a circle (a, n) comes closer than 0.05 to O, so |cₙ − 1| < 0.05 for some n ≤ 3, respectively n ≤ 4. For T = {0,1,2,4} we have t < π/4, so c₁ < 0.77, and |cₙ − 1| < 0.05 for n = 2, 3 or 4 implies t < 0.56. So every line p_ip_j has distance cos((j−i)t/2) ≥ cos 1.12 > 0.05 from O. For T = {0,1,2,3} and t ≤ 1.0138 this distance is at least cos(1.5207) > 0.05.

Let M consist of O and of all points of S at distance less than 0.05 from O, the axis included. Let X be a set of three points of M. We claim that X repeats a distance. Suppose not. For each k ∈ T the set X ∪ {p_k} repeats a distance. Its three distances inside X are less than 0.1 and different, and the other three are more than 0.95. So p_k is on the bisector of two points of X. There are three such bisectors and four points p_k, so two of these are on the same bisector, which is then the line p_ip_j. This line contains the midpoint of two points of X, which is at distance less than 0.05 from O, a contradiction. So the claim holds, and |M| ≤ 6 by Lemma 16. If |M| = 6, some point of M ⊂ S has the same distance from five points of S, against (H). So |M| ≤ 5. As O ∈ M ∖ 𝒩, |𝒩| ≤ 4.

*Step 3: points far from O.*

> **Claim C10.** |𝒦| ≤ 14 for T = {0,1,2,4} and 0.0625 ≤ t ≤ 0.7853982 (this is more than π/4), and for T = {0,1,2,3} and t in one of the intervals [0.0833, 0.523589], [0.523608, 0.88], [0.92, 1.047188]. For T = {0,1,2,3} and 0.88 ≤ t ≤ 0.92, |𝒦| ≤ 17.
> *Programs:* `9_rigid_ratios/first/cells.cpp` and `9_rigid_ratios/second/cells2.cpp`. The two share no code.

For T = {0,1,2,3} this leaves out two short windows about t = π/6 = 0.5235987… and below t = π/3 = 1.0471975…, where more cells than points come together; they are treated by a third program, see Claim C14.

The method is this. The circles are cut into arcs (*cells*) and the t-range into intervals. For a cell and an interval of t all distances are enclosed by first-order expressions in t and in the position on the cell, with a bound for the second-order error; lengths are divided by c₁, so that t = 0 is an ordinary value. A cell is discarded if its points are certainly closer than 0.05 to O, or certainly do not satisfy the second condition of Step 1. Two cells are joined unless they certainly contain no two different points z, z′ of S. The test for this is as follows.

(i) For all x, y ∈ B, x ≠ y, the set {z, z′, x, y} repeats a distance. Let E = {x ∈ B : |zx| = |z′x|}. The points of E are on bis(z, z′), so |E| ≤ 2, and if |E| = 2, then z′ is the mirror image of z in the line through the two points of E. So two cells are joined only if there is a set E with these properties, all equalities being possible within the enclosures, that contains x or y for each pair x, y for which no other equality in {z, z′, x, y} is possible.

(ii) Equalities on a circle (a, n) are decided by angles where this can be done exactly. Two points of (a, n) are equidistant from x iff the mean of their directions from p_a is the direction of x modulo 180°. The points z of (a, n) with |z| = 1 are e^{i(a±n)t}. If p_j is on (a, n), the only points z of (a, n) with |zp_k| = |p_jp_k| are p_j and its mirror image in the line p_ap_k.

Each cell gets a weight, an upper bound for the number of points of 𝒦 in it. The weight is 1 if by the test (i) it cannot contain two points of S. It is 2 if two such points must be mirror images in one fixed line through the centre; then there cannot be three. Otherwise it is 4, which is correct by (H), as the cell is shorter than a semicircle and its centre is in S. There is one exception, which gives weight 2:

(iii) Let T = {0,1,2,3}, t ≥ 0.3, and let a cell of length at most 0.05 on (0,2), for t in an interval of length at most 0.05, contain p₂ for some t of the interval. Then S contains at most two points of the cell different from p₂. The same holds for (3,2) and p₁, by reflection. *Proof.* Let z, z′ be two such points and let φ, φ′ be their angles from p₂, seen from p₀, positive on the side of p₃; |φ|, |φ′| ≤ 0.1. In {z, z′, p₁, p₃} we have |p₁p₃| = c₂ ≥ 1.73 c₁, and |zp₂| ≤ 0.1c₂ ≤ 0.2c₁, so that the distances of z and z′ from p₁ and p₃ are between 0.8c₁ and 1.2c₁, while |zz′| ≤ 0.05c₂ ≤ 0.1c₁. So two of the four middle distances are equal. The directions of p₁ and p₃ from p₀ make the angle t/2 ≥ 0.15 with that of p₂, on different sides. So |zp₁| is strictly increasing in φ and |zp₃| strictly decreasing, and for φ = 0 both are c₁. Therefore |zp₁| ≠ |z′p₁|, |zp₃| ≠ |z′p₃|, and |zp₁| = |zp₃| would give φ = 0. There remain |zp₁| = |z′p₃| and |z′p₁| = |zp₃|, and in both cases φ and φ′ have different signs. So no two points of S in the cell are on the same side of p₂. ∎

By (H) a circle (a, n) contains at most 4 points of S, the points p_k included. So the first program counts the cells of one circle (a, n) with at most 4 − m points in all, m being the number of the p_k on this circle.

The second program uses the test (i) and the weights 1, 2 and 4 above, but not the exception (iii). Cells on one circle that lie together in an arc shorter than a semicircle are counted with at most 4 points in all, by (H). In addition it uses three caps, each proved by hand.
(a) If the cells lie in an arc A of a circle about p_a, of angular length at most 0.05, and some x ∈ B has distance to every point of A larger than the length of A and its direction from p_a is not that of a point of A modulo 180°, then A contains at most 3 points of S. Indeed, |zx| is strictly monotone for z moving along A, so the points of A have different distances from x, and each of these is larger than every chord of A. Hence for three points of S ∩ A the set of them and x repeats a distance only among the three chords, so the middle point is at equal arc length from the other two. If z₁, z₂, z₃, z₄ ∈ S ∩ A in this order, the triples z₁z₂z₃ and z₁z₂z₄ give z₃ = z₄, a contradiction.
(b) If the cells lie in a disc D and the points of B whose distance from D exceeds the diameter of D are not contained in any three lines meeting D, then |S ∩ D| ≤ 7. Indeed, for three points of S ∩ D the three bisectors of their pairs meet D, so one of those points x of B is on none of them; then the three distances from x are different and larger than the mutual distances, and the three points repeat a distance among themselves. Lemma 16 gives |S ∩ D| ≤ 6, so 7 is correct. (The program asks for more than this: it uses only points of B whose distance from the centre of D is at least four times the radius, and t ≥ 0.1.)
(c) For T = {0,1,2,4} a point e^{iJt} with 0 < J < 4, J ≠ 1, 2, that is J = 3, is not in S: otherwise e^{i0t}, …, e^{i4t} would give five points of S on a short arc centred at O ∈ S, which (H) forbids.

Assign to each point of 𝒦 a cell containing it. The cells obtained are pairwise joined, and |𝒦| is at most the sum of their weights. Let g be the bound to be shown, 14 or 17. The program shows by a branch and bound search that no set of pairwise joined cells is counted with more than g points; where this fails, cells and t-interval are halved, and cells that are in no set with a count of more than g are dropped. In the finer subdivisions the search also uses that {z, z′, z″, x}, x ∈ B, and sets of four points of 𝒦 repeat a distance.

*Step 4: conclusion.* If T = {0,1,2,4}, or T = {0,1,2,3} and t ≤ 1.0138, then |𝒩| ≤ 4 by Step 2. If T = {0,1,2,3} and 1.0138 ≤ t < π/3, then |𝒩| ≤ 4 by Lemma 26 below. The bound for |S| is as follows.

| T | t | bound | reason |
|---|---|---|---|
| {0,1,2,4} | t < 0.0625 | 25 | Lemma 23, as 4 · 0.0625 < 0.2506 |
| {0,1,2,4} | t ≥ 0.0625 | 5 + 2 + 4 + 14 = 25 | (1), C10 |
| {0,1,2,3} | t < 0.0833 | 25 | Lemma 23, as 3 · 0.0833 < 0.2506 |
| {0,1,2,3} | the three intervals of Claim C10 with the bound 14 | 5 + 2 + 4 + 14 = 25 | (1), C10 |
| {0,1,2,3} | 0.88 ≤ t ≤ 0.92 | 5 + 2 + 0 + 17 = 24 | (1), C10; 𝒩 is empty, because no cₙ is within 0.05 of 1 |
| {0,1,2,3} | 0.523589 ≤ t ≤ 0.523608 | 5 + 2 + 13 = 20 | (1), C14(i) |
| {0,1,2,3} | 1.047188 ≤ t < π/3 | 5 + 2 + 15 = 22 | (1), C14(ii) |

So |S| ≤ 25 in all cases. ∎

**The two windows.** They are treated by a third program, which shares no code with the two others.

> **Claim C14.** Let T = {0,1,2,3}. (i) If |t − π/6| ≤ 10⁻⁵, then |𝒩| + |𝒦| ≤ 13. (ii) If π/3 − 10⁻⁵ ≤ t < π/3, then |𝒩| + |𝒦| ≤ 15.
> *Programs:* `12_windows/clusters.cpp` and `search.py`; tests: `test_pairs.cpp` with `pairs.py`, and `random_sets.py`.

The method is this. Take the axis as the first coordinate axis, so that p_k has the angle (k − 3/2)t. The 12 circles are cut into cells, and each cell is replaced by a disc that contains it for all t of the window. A cell is dropped if it is certainly closer than 0.05 to O, or if it lies on a circle about p₁ or p₂ and certainly satisfies no condition for the other scalene triple. Two cells are joined by the test (i) above; in addition |z| = 1 is impossible for z ∈ 𝒦, since the unit circle contains only the four points p_k of S. By (H) a circle (a, n) contains at most four points of S, of which some are among the p_k; so it contains at most 3 points of 𝒦 for a = 0, 3 and for n = 2, a = 1, 2, at most 2 for n = 1, a = 1, 2, and at most 4 for n = 3, a = 1, 2. Fix a number g. Cells and joins that cannot belong to a set of g pairwise joined points under these caps are deleted, and the remaining cells are halved, nine times. So if |𝒦| ≥ g, then 𝒦 lies in the remaining cells. For g = 10 at 30° they form 71 small clusters, for g = 12 at 60° they form 124.

A cluster is enclosed in a disc q. If two points z, z′ of S lie in q and x, y ∈ S are such that the distances of q from x and from y, |xy| and |zz′| are certainly different, then x or y is on bis(z, z′), a line that meets q (*cover rule*). Only 3 of the 71 clusters and 4 of the 124 can contain two points of 𝒦, and each of them, together with a point p_k that it may contain, contains at most 3 points of S. This is seen as follows. If the cover rule for x, y ∈ B shows that one point c ∈ B is on the bisector of any two points of S in q, then these points are on one circle about c, on a short arc. Three of them that repeat no distance would put every point of B that is far from q on a bisector through c and q, and some point of B is certainly not on such a line. So every three of them repeat a distance, and as in the proof of Lemma 16 there are at most three. At 60°, for the clusters at p₁ and p₂, the cover rule shows that the bisector of any two points of S in q contains p₀ or p₃. No bisector contains both, because the two points would be mirror images in the line p₀p₃, which does not meet q. Among three points of S in q, two of the three bisectors contain the same one of p₀, p₃, and then all three do. So all points of S in q are on one circle about p₀ or on one circle about p₃, and one concludes as before.

The disc of radius 0.05 about O is treated as one more cluster with at most 4 points of 𝒩 (Step 2 and Lemma 26). A branch and bound search over the clusters, which uses the joins, the condition that {z, z′, z″, x}, x ∈ B, and every four points of 𝒦 repeat a distance, and the cover rule for every cluster with more than one point against all points chosen, finds that |𝒩| + |𝒦| is at most 13 in (i) and at most 12 in (ii) if all of 𝒦 lies in the clusters. Otherwise |𝒦| ≤ 9 in (i) and |𝒦| ≤ 11 in (ii), so |𝒩| + |𝒦| ≤ 13 and 15.

### 8.4 Four equally spaced points, step near 60°

**Lemma 26.** Let T = {0,1,2,3} and 1.0138 ≤ t < π/3. Then |𝒩| ≤ 4.

*Proof.* Put c = c₁ = 2 sin(t/2) < 1, e = 1 − c, d = π/3 − t, and let ℓ be the line p₀p₃.

> **Claim C11.** For 1.0138 ≤ t ≤ π/3: 2 sin t > 1.05, 2 sin(3t/2) > 1.05, e < 0.03, cos t > 0.05, c² + c − 1 > 0, c⁶ − 6c⁴ + 9c² − 1 > 0, e ≥ 0.86 d, √(1.72c)·cos 3d > 3√d, and the inequalities marked (∗) below hold.
> *Programs:* `10_near_60/first/inequalities.py` (interval arithmetic), `10_near_60/second/balls.py` (ball arithmetic). The two share no code.

*Step 1: where 𝒩 lies.* A point of a circle (a, n) has distance at least |cₙ − 1| from O, and c₂, c₃ > 1.05. So 𝒩 is contained in the circles (a, 1). Let z ∈ 𝒩 be on (1,1) but not on (0,1) or (3,1). This circle does not serve {0,2,3}, so z satisfies a condition for this triple. The bisector of p₀, p₃ is the axis, which is excluded. The bisector of p₀, p₂ is the line Op₁; it gives the point z₁ = e p₁, since the other intersection is far from O. The bisector of p₂, p₃ passes through O and has distance sin(3t/2) from p₁. With s = sin(t/2) < 1/2 we have sin(3t/2) = 3s − 4s³ > 2s = c, so it does not meet the circle. A circle of radius c₂ or c₃ has no point near O. The circle (2,1) meets (1,1) on the axis. So z = z₁. In the same way a point of 𝒩 on (2,1) but not on (0,1) or (3,1) is z₂ = e p₂. Hence

 𝒩 = A ∪ B ∪ (a subset of {z₁, z₂}), A ⊂ (0,1), B ⊂ (3,1).

The reflection in the axis exchanges p_k and p₃₋ₖ, the two circles, and z₁ and z₂.

Points of A are written a(f) = 1 − c e^{−if} = (1 − c cos f, c sin f), with f > 0 on the side of p₁. We put

 F(f) = |a(f)|² = e² + 4c sin²(f/2), Δ(f − f′) = |a(f) − a(f′)|² = 4c² sin²((f − f′)/2).

From |a(f)| < 0.05 and c > 0.97 we get |f| ≤ 0.0513.

*Step 2: triples.* Let X be a set of three points of 𝒩 ∪ {O} that repeats no distance. Then the three pairs of X can be numbered so that ℓ is the bisector of the first, p₁ is on the bisector of the second and p₂ on the bisector of the third.

As in Step 2 of Lemma 25, each of p₀, …, p₃ is on the bisector of a pair of X. This bisector contains a point at distance less than 0.05 from O. The lines p_ip_j with |i − j| = 1, 2 have the distances cos(t/2), cos t > 0.05 from O. So a bisector containing two of the p's is ℓ. As there are three bisectors and four points, one of them is ℓ. It contains neither p₁ nor p₂, and p₁, p₂ are not on the same bisector.

*Step 3: mirror images in ℓ.* If two points of 𝒩 ∪ {O} are mirror images in ℓ, then both are in A or both in B. To see this, compare the distances from p₀ and from p₃.

| | from p₀ | from p₃ |
|---|---|---|
| a ∈ A | c | > 1 |
| z₁ | between c and 1 | > 1 |
| O | 1 | 1 |
| z₂ | > 1 | between c and 1 |
| b ∈ B | > 1 | c |

Here |z₁ − p₀|² = 1 + e² − 2e cos t is less than 1 as e < 2 cos t, and larger than c² = 1 + e² − 2e. Next, |z₂ − p₀|² = 1 + e² − 2e cos 2t > 1 as cos 2t < 0. Finally |b − p₀| ≥ c₃ − c and c₃ − c − 1 = 4s − 8s³ − 1 = (1 − 2s)(4s² + 2s − 1) > 0, because 4s² + 2s − 1 = c² + c − 1. The second column follows by reflection. Two points that agree in both columns are both in A or both in B.

With Step 2 we get: (I) *every triple in 𝒩 ∪ {O} with at most one point of A and at most one point of B repeats a distance.*

*Step 4.* (II) *For a, a′ ∈ A the triple {O, a, a′} repeats a distance; the same holds for B.* Suppose not. By Steps 2 and 3, bis(a, a′) = ℓ, and after exchanging names |a − p₁| = |O − p₁| = 1 and |a′ − p₂| = 1. Consider directions from p₀, measured as angles from the direction of O. The directions of p₁, p₂, p₃ are 90° − t/2, 90° − t, 90° − 3t/2, all on the same side. The triangle p₀p₁a has the sides c, c at p₀ and the opposite side 1; so its angle u at p₀ satisfies cos u = 1 − 1/(2c²) < 1/2, and u > 60°. As the direction of a differs from that of O by at most 0.0513, it is 90° − t/2 − u. The triangle p₀p₂a′ has the sides c₂, c at p₀ and the opposite side 1; so the direction of a′ is 90° − t − v with cos v = (c² + c₂² − 1)/(2cc₂). Put U = c². Then c₂² = U(4 − U), and cos² v < 3/4 is equivalent to (5U − U² − 1)² < 12U² − 3U³, that is, to

 U⁴ − 7U³ + 15U² − 10U + 1 = (U − 1)(U³ − 6U² + 9U − 1) < 0,

which holds by Claim C11. So v > 30°. Since a and a′ are mirror images in ℓ, their directions add up to 2(90° − 3t/2). So u + v = 3t/2 < 90°, a contradiction.

(III) *|A| ≤ 3 and |B| ≤ 3.* Three points of A repeat a distance: otherwise by Step 2 p₁ would be on the bisector of two of them; this bisector passes through p₀, so it would be the line p₀p₁, whose distance from O is more than 0.05. So three points of A are equally spaced on their short arc, and as in the proof of Lemma 16 there cannot be four.

*Step 5: if z₁ or z₂ is in S, then |A| ≤ 1 and |B| ≤ 1*, and so |𝒩| ≤ 4. By reflection it is enough to prove |A| ≤ 1, for z₁ ∈ S and for z₂ ∈ S.

Let z₁ ∈ S and a = a(f) ∈ A. By (I) {O, z₁, a} repeats a distance, and |z₁| = e. There are three cases.

- |a| = e. Then f = 0.
- |a − z₁| = |a|, that is, g(f) := a·p₁ − e/2 = 0. Here a·p₁ = (1 − c cos f) cos t + c sin f sin t, so g′(f) = c sin(t + f) > 0, and g′ > 0.79 on [−0.04, 0] (∗). Also 0 < g(0) = e(cos t − 1/2) < 0.79 · 0.04 e (∗). So g has exactly one zero, and it is in (−0.04e, 0).
- |a − z₁| = e, that is, h(f) := F(f) − 2e a·p₁ = 0. The function h is convex, as h″ = 2c cos f − 2ec cos(t + f) > 0, and h(0) = −e²(2 cos t − 1) < 0. For m = 0.04e we have h(−m) = h(0) + 2ec sin t sin m + 2c(1 − cos m)(1 − e cos t) ≥ h(0) + 2ec sin t sin m > 0, the last term being ≥ 0 as e cos t < 1, since sin m ≥ m(1 − m²/6), m = 0.04e ≤ 0.0012, and 0.08 c sin t − (2cos t − 1) > 0.008 (∗), while 0.08 c sin t · m²/6 < 10⁻⁷. So one zero is in (−0.04e, 0). Further h(1.2e) < 0 < h(3e) (∗), so the other zero w satisfies 1.2e < w < 3e.

Suppose A has two points a(f), a(f′). By (II) |a(f)| = |a(f′)|, or Δ(f − f′) is F(f) or F(f′). If both f, f′ are in (−0.04e, 0], then f′ ≠ −f and Δ ≤ (0.04e)² < e² ≤ F(f), F(f′), a contradiction. Otherwise one of them is w, and the other, called u, is in (−0.04e, 0]. Then |u| ≠ |w|. We have Δ(w − u) ≥ Δ(1.2e) ≥ 1.44 · 0.999 c²e² > 1.002e² ≥ F(u) (∗). On the other hand Δ(w − u) ≤ (w + 0.04e)² ≤ w² + 0.2416e², and by sin²x ≥ x² − x⁴/3

 F(w) ≥ e² + cw² − w⁴/12 ≥ w² + e²(1 − 9e − 0.007) > w² + 0.2416e² (∗),

as w < 3e and 81e²/12 < 0.007. So Δ(w − u) is neither F(u) nor F(w), a contradiction.

Let z₂ ∈ S and a = a(f) ∈ A. Again there are three cases.

- |a| = e. Then f = 0.
- |a − z₂| = e. This is impossible: as cos 2t < 0, |a − z₂|² − e² = F(f) − 2e a·p₂ ≥ e² + 4cσ² − 4ec|σ| sin 2t with σ = sin(f/2), and the right side is at least e²(1 − c sin² 2t) > 0 (∗).
- |a − z₂| = |a|, that is, a·p₂ = e/2. The left side (1 − c cos f) cos 2t + c sin f sin 2t has the derivative c sin(2t + f) > 0 and is negative at f = 0. So there is at most one solution v, and v > 0.

So if |A| ≥ 2, then A = {a(0), a(v)}. Let f* > 0 be defined by Δ(f*) = e². Then c sin f* ≤ 2c sin(f*/2) = e and 1 − c cos f* ≥ e, so a(f*)·p₂ ≤ e(cos 2t + sin 2t) < e/2 (∗). Hence v > f* and Δ(v) > e² = F(0). Also Δ(v) < F(v), as c < 1, and F(v) > F(0). So {O, a(0), a(v)} repeats no distance, against (II).

*Step 6: if neither z₁ nor z₂ is in S, then |A| = 3 implies that B is empty.* By reflection |B| = 3 implies that A is empty. So |𝒩| ≤ max(3, 2 + 2) = 4, which completes the proof.

Let A consist of the points with parameters b − g, b, b + g, where g > 0. The reflection in the line Op₀ changes the signs of the parameters. It preserves the statements used below about A ∪ {O}, and the inequality (4) below is symmetric under it; so we may take b ≥ 0. Two of the triples in (II) give equations.

The pair b, b + g: here F(b) < F(b + g), and F(b + g) > 4c sin²(g/2) > Δ(g). So

 (2) Δ(g) = F(b).

The pair b − g, b + g, if b > 0: from (2), 4c² sin²(g/2) = e² + 4c sin²(b/2), so b < g and

 F(b − g) = e² + 4c sin²((g − b)/2) ≤ 4c(c + 1) sin²(g/2) < 16c² sin²(g/2) cos²(g/2) = Δ(2g),

since c + 1 < 4c cos²(g/2) (∗). As F(b − g) ≠ F(b + g), we get

 (3) Δ(2g) = F(b + g) if b > 0.

*Scalar products.* Suppose b′ ∈ B. For a ∈ A the triple {O, a, b′} repeats a distance by (I). So |a| = |b′|, or 2a·b′ = |a|², or 2a·b′ = |b′|². Hence: *if a·b′ < 0, then |a| = |b′|.* Let (x, y) be the coordinates of a with respect to p₀ and the unit vector orthogonal to it, and (x′, y′) those of b′ with respect to p₃ in the same way. The angle between p₀ and p₃ is 3t = π − 3d, so

 (4) a·b′ ≤ −xx′ cos 3d + |yy′| + (x|y′| + x′|y|) sin 3d.

If f is the parameter of a, then x = e + 2c sin²(f/2) and |y| = c|sin f| ≤ 2c|sin(f/2)|, so x ≥ e + y²/(2c) ≥ √(2e/c)·|y|. The same holds for x′, y′.

*Case b = 0.* Here a(0) = e p₀ and y = 0. By (4) a(0)·b′ ≤ e(−x′ cos 3d + |y′| sin 3d) < 0, because √(2e/c) cos 3d > sin 3d; this follows from e ≥ 0.86d and √(1.72c) cos 3d > 3√d. So |b′| = |a(0)| = e, and b′ = e p₃. Now consider a = a(g). By the same inequality with the roles exchanged, a(g)·b′ < 0, while |a(g)|² = F(g) > e² = |b′|². This is a contradiction. So B is empty.

*Case b > 0.* Put P = 2√c sin(b/2), Q = 2√c sin(g/2), R = P/Q. As Q² ≤ F(b + g), Q ≤ 0.05. Equation (2) reads P² = cQ² − e². In (3) the left side is 4cQ² − Q⁴, and the right side is e² + P² + Q² − P²Q²/(2c) + 2PQ cos(b/2) cos(g/2). Dividing by Q² we get

 (5) 0 = 3c − 1 − Q² + P²/(2c) − 2R cos(b/2) cos(g/2).

*Upper bound for e.* We have R = √(c − e²/Q²) ≤ √c − e²/(2√c Q²), P²/(2c) = Q²/2 − e²/(2c) and 3c − 1 − 2√c ≥ −2e. So (5) gives e²/Q² ≤ 2e + Q²/2 + e²/(2c). With x = e/Q² this is x² ≤ 2x + 1/2 + xe/(2c) ≤ 2.016x + 0.5, so x ≤ 2.24 (∗). Hence e ≤ 2.24 · 0.05² = 0.0056, and R² = 1 − e − ex ≥ 0.99² (∗), so b ≥ 0.98g. As b + g ≤ 0.0513, Q ≤ g ≤ 0.0513/1.98, and e ≤ 2.24Q² < 0.0016 (∗).

*Lower bound for e.* As b < g, cos(b/2) cos(g/2) ≥ cos²(g/2) = 1 − Q²/(4c). Let ω = e + e²/Q² = e(1 + x) ≤ 3.24e. Then R = √(1 − ω) ≥ 1 − ω/2 − ω²/2 and R ≤ 1. With P² ≤ cQ², (5) gives

 0 ≤ 3c − 1 − Q²/2 − 2R + RQ²/(2c) ≤ −3e + ω + ω² + eQ²/(2c).

So e²/Q² ≥ 2e − 10.5e² − 0.52eQ² ≥ 1.98e (∗). Hence 1.98 ≤ x ≤ 2.24, and Q = q√e with 0.668 ≤ q ≤ 0.711 (∗).

*The points b and g are close.* Put n = g − b > 0. From (2), sin²(g/2) − sin²(b/2) = e²/(4c) + e sin²(g/2), and the left side is sin((g + b)/2) sin(n/2). Further sin((g + b)/2) ≥ sin(g/2) cos(g/2)(1 + R) ≥ 1.997 sin(g/2) (∗). Therefore

 c sin n ≤ 2c sin(n/2) ≤ √c (e² + eQ²)/(1.997Q) ≤ (q + 1/q) e^{3/2}/1.997 ≤ 1.09 e^{3/2} (∗);

the function q + 1/q is convex, so its values at the ends of the interval suffice.

*Small ordinates.* If a ∈ A, b′ ∈ B and |y| ≤ 1.1e^{3/2} or |y′| ≤ 1.1e^{3/2}, then a·b′ < 0. Indeed, divide the last three terms of (4) by xx′ and use x, x′ ≥ e and the bounds |y|/x, |y′|/x′ ≤ √(c/(2e)). Their sum is at most

 1.1/√2 + 3d/√(2e) + 3d · 1.1√e < cos 3d (∗).

*End of the proof.* Let b′ ∈ B. The point a(b − g) has the ordinate |y| = c sin n ≤ 1.09e^{3/2}, so a(b − g)·b′ < 0 and |b′| = |a(b − g)|. The distance of a point of A or B from O determines the absolute value of its parameter, so the parameter of b′ is ±n, and |y′| = c sin n ≤ 1.09e^{3/2}. Hence also a(b)·b′ < 0 and |a(b)| = |b′| = |a(b − g)|, so b = n = g − b. But b ≥ 0.98g, a contradiction. So B is empty. ∎

### 8.5 All other shapes

In this subsection the shape is (sym), (in) or (out) with t not rigid, and 𝓛 ≥ 1/4. We bound |Z|, Z as in Lemma 22.

**Names.** By a *circle* (i, γ) we mean the circle about pᵢ whose radius is the chord of the gap γ, where pᵢ is a point and γ a gap of a common scalene triple; it *serves* the triples of this kind. There are 16 circles in (sym) and 19 in (in) and (out). For z ∈ Z let C(z) be the set of circles through z. By Lemma 22 the circles in C(z) together serve all scalene triples. Two of them have different centres, since circles with the same centre have different radii. They have different gaps, since otherwise z would be on a bisector. By Lemma 24(b), C(z) has at least two members.

Let 𝒫 be the list of all pairs {κ, κ′} of circles with different centres and different gaps that serve all scalene triples together, or do so after adding one or two circles about the other points. It has 72 members in (sym) and 108 in (in) and (out). *Every pair of members of C(z) is in 𝒫*, since the other members of C(z) complete it. Fix an order of 𝒫. The *name* of z is (κ, κ′, ±), where {κ, κ′} is the first pair of 𝒫 contained in C(z), and the sign tells which of the at most two common points of κ and κ′ is meant. Different points of Z have different names. If z has the name (κ, κ′, ±), then z is not on a circle (k, γ) if {κ, (k, γ)} or {κ′, (k, γ)} is a pair of 𝒫 earlier than {κ, κ′}, and not if γ is the gap of κ or κ′.

For 20, 24 and 24 pairs in (sym), (in), (out) one common point of κ and κ′ is on the unit circle for all (𝓛, t). It is not in Z. The other common point is its mirror image in the line of the centres, and gives only one name.

**Compatibility.** Let z, z′ ∈ Z be different. For all x ≠ y in {O, p₁, …, p₄} the set {z, z′, x, y} repeats a distance. Of the 15 possible equalities two are excluded by the definition of Z: for x, y ∈ {p₁, …, p₄} these are |zx| = |zy| and |z′x| = |z′y|, and for x = O they are |z| = |Oy| = 1 and |z′| = 1. So one of 13 equalities holds, for each of the 10 pairs x, y. We define a graph Γ(𝓛, t). Its vertices are the names whose point exists, and is on a circle for each scalene triple, not contradicting the exclusions just described. Two vertices are joined if for each of the 10 pairs one of the 13 equalities holds. Then Z is mapped injectively onto a set of pairwise joined vertices, and |Z| is at most the size of the largest clique of Γ(𝓛, t).

> **Claim C9.** For all 𝓛 ∈ [1/4, π) and all t in the open range of Lemma 24 that are not rigid, Γ(𝓛, t) has no clique with more than 10 vertices in the case (sym), and none with more than 8 vertices in the cases (in) and (out).
> The proof of this claim uses (O) and (E′), stated below; (O) is verified with error probability at most 2⁻⁸⁰ (Appendix A).
> *Programs:* `8_generic_arcs/first/` (`names.py`, `certificate.cpp`, `driver.py`, `covering.py`, `edges_check.py`, and in `orders/` the randomised verification of (O)); the list 𝒫 is computed independently by `8_generic_arcs/second/names_check.py`. There is no second program for the main part of this claim.

**Method for Claim C9.** The parameter set is covered by 85 rectangles in suitable coordinates (*charts*). A chart is a map (U, T) ↦ (𝓛, t). Most charts have 𝓛 = U and t = t₀ ± T, where t₀ is an end of the t-range or a rigid value, or t₀ = 0 for the middle of the range. Near 𝓛 = 2π/3 and 𝓛 = π, at an end or at a rigid value of t, several curves of special parameters meet; there the charts are monomial, 𝓛 = 𝓛₀ ± U^α T^β, t = t₀ ± U^γ T^δ, in two cases with a term that follows the curve 𝓛(1 − T²) = 2π/3 or 𝓛(1 − T²/2) = 2π/3. Eight charts are small neighbourhoods of (𝓛, t) = (5π/6, 1/5) in (sym) and (π/2, 1/3) in (out). The program `covering.py` proves in rational arithmetic that the images of the charts cover all (𝓛, t) of the claim; it also checks that none of the 77 charts other than the last eight can be omitted. It uses the following facts. Near a corner (𝓛₀, t₀) write x = 𝓛 − 𝓛₀ and d = |t − t₀|. The charts x = ±U², d = U²T with 0 ≤ U ≤ A, 0 ≤ T ≤ B cover all points with 0 < |x| ≤ A², d ≤ B|x|. The charts x = ±UT², d = T² cover the points with x/d = ±U. The charts that follow a curve have x/d = 𝓛₀/(1−d) ± U², respectively (𝓛₀/2)/(1−d/2) ± U², with d = T²; for d₁ ≤ d ≤ d₂ they cover all x/d between k𝓛₀/(1−kd₂) − A² and k𝓛₀/(1−kd₁) + A², k = 1 respectively 1/2. The program checks in rational arithmetic that these sets cover a neighbourhood of each corner.

In each chart rectangles are subdivided. On a rectangle all coordinates and squared distances are computed in interval arithmetic with outward rounding, as Taylor polynomials in (U, T) with interval coefficients. An equality is regarded as possible unless the interval of the difference, or its mean value form about the centre of the rectangle, or the form of second order, excludes 0. Equality of two of the chords |pᵢpⱼ| is decided exactly by Lemma 24. (Lemma 24 is used in the closed rectangles also where they touch a rigid value of t, although two different chords are equal there. This is allowed, because C9 is claimed only for t that are not rigid; for these the graph Γ(𝓛, t) is contained in the graph of the rectangle.) Two names are joined unless for one of the 10 pairs all 13 equalities are impossible. The clique number of this larger graph is bounded by colouring and branch and bound. If the bound is at most 10, respectively 8, the rectangle is done; otherwise it is halved. In all charts this process ends, with the exception of four rectangles in two charts, which are checked to lie inside the eight small neighbourhoods.

*Edges.* On an edge U = 0 or T = 0 of a chart points merge, or circles touch, and many differences vanish there identically. For rectangles near an edge a difference that vanishes to the order k on the edge is divided by U^k or T^k; this is done by using the Taylor coefficient of order k and higher. The division is legitimate for any k not larger than the true order of vanishing; a value of k that is too small can only add edges to the graph. One order k is stored for each edge, each pair of names and each equality, and for each name and each circle about a third point; and one order for each discriminant, for its companion (the numerator of the coordinate along the line of centres), and for each chord |pᵢpⱼ|. The last three do not depend on a sign. Each order is used on the whole edge.

*How the orders are found.* Interval evaluation at points of the edge gives a number k₁ such that a coefficient of order k₁ is certainly not zero, so the order at a general point of the edge is at most k₁. The same formulas are evaluated in a field with p² elements at a point of the edge, for two primes p near 2⁶¹; this gives a number k₂. In the field the two names of one pair of circles may be matched with those of the interval run in either order. So k₁ is kept only if the sums of k₁ and of k₂ over all possible matchings agree; otherwise the minimum of k₁ and of the values of k₂ over all matchings is used, and at least 0. For discriminants, numerators and chords the program demands k₁ ≤ k₂ and uses k₁. The tables are made separately with each prime and must agree; they agree in all 78 charts that have tables (the other seven use no orders). This is only how the tables are produced; their correctness is verified separately, as follows.

*What is used.* The stored orders are used at every point of the edge where the points concerned are real and the divided discriminant, that is, the discriminant divided by its power of U or T, is positive. In a rectangle that touches both edges the discriminant and the differences are divided by the powers of U and of T; this is legitimate at the corner too, since an analytic function that has order at least a on U = 0 and at least b on T = 0 is divisible by UᵃTᵇ. A name whose divided discriminant is not positive on a rectangle has no real point there; it is not used, and no difference involving it is divided. This is justified by two statements, proved in this order: (O) for discriminants, companions and chords; (E′); (O) for the differences.

(O) *Every stored order 0 < k ≤ 8 is not larger than the order of vanishing of the corresponding difference (or discriminant, numerator, chord) at a general point of the edge,* that is, at all but finitely many points of the interval of the edge on which the names concerned are used. (Stored values above 8 are not used as orders.)

(E′) *On every edge and for every pair of circles, the set of points of the edge where the divided discriminant is positive is empty or an interval.* In particular the divided discriminant has no zero inside this set, and it does not touch 0 between two parts of it.

Given (E′), the sign in a name means the same analytic branch at all points of the edge where the point is used, and the coordinates of a named point are analytic along the interval, apart from poles; so is every Taylor coefficient of a difference, and for a difference involving two names this holds on the intersection of two intervals. A coefficient that is zero at a general point is zero on the whole interval. So the order at a special point is never smaller than the general one, and with (O) every stored order is at most the order at every point where it is used. For pairs whose discriminant has odd order on the edge the points are not analytic in U or T, and no difference involving them is divided. So (O) and (E′) together imply Claim C9, by the certificate.

*How (O) is verified.* Each compared coefficient is the value of an explicit algebraic expression in the edge coordinate, one exponential and one constant, with a proved bound for the degree and the length of a nonzero polynomial whose vanishing at a point is necessary for the vanishing of the coefficient there (Appendix A, Lemma N). The program `orders/certificate_deg.cpp` evaluates the formulas of `certificate.cpp` at a random point modulo a random prime p ≡ 1 mod 144 in [2⁶¹, 2⁶²) and records these bounds; four independent such runs are made for every chart, and a stored order is accepted only by the rules (r1), (r2) of Appendix A, which are sound in every run in which none of finitely many explicit polynomials vanishes at the random point or modulo the prime. Appendix A proves that the probability of accepting a table that violates (O) is at most 2⁻⁸⁰; the count of primes needed for this is taken from an explicit form of the prime number theorem for arithmetic progressions. In the recorded run all 78 charts with tables are accepted, with no entry rejected. The verification uses the tables produced by `driver.py`; the program checks that each table has the recorded hash.

*Proof of (E′) (computer-assisted).* The discriminants, companions and chords contain no square root, so for them the verification of (O) does not use (E′): their part of Lemma N is the case ns = 0, in which no branch is chosen, and their interval orders are upper bounds at every point of the edge. The program `edges_check.py`, which uses the formulas of `certificate.cpp`, starts from these orders (it recomputes them by the same interval evaluation, compares them with the stored ones, and stops if one of them differs or exceeds 8); they are equal to the interval orders (the verification asserts this), so with (O) they are the true orders. Each edge is cut into pieces on which the divided discriminant, or its derivative along the edge, is shown by interval arithmetic to have constant sign; from the sequence of these signs the program bounds the number of intervals. At a corner U = T = 0 let a and b be the orders of the discriminant on U = 0 and on T = 0. The discriminant is 4|pᵢpⱼ|²r² − (|pᵢpⱼ|² + r² − r′²)², where r, r′ are the radii of the two circles; all squared chords are analytic functions of (U, T) in a neighbourhood of the closed rectangle, so the discriminant is analytic at the corner, and it is divisible by Uᵃ and by Tᵇ. So the divided discriminant on U = 0 has the coefficients 0 at Tʲ, j < b, and likewise on T = 0. The program takes the first coefficient whose enclosure does not contain 0 as the leading one and demands that its index is at most the order on the other edge; so all coefficients before it are exactly 0. (This happens at 740 corners, on 26 charts (this count is not printed by the program), always with the index equal to that order, which is at most 8.) On all 108 edges of the 78 charts the result is at most one interval for every pair of circles, with nothing undecided (`verify/output/8a_edges_check.txt`). There is no second program for this step.

As a further test, `components.py` recomputes interval orders at one point of every part of an edge on which the set of real names, seen at 1500 equally spaced points, is constant, and finds no stored order above them (`verify/output/8a_components.txt`). An interval order is only an upper bound for the true order at the point, so this is a necessary condition and not a proof.

All other steps in the proof of Claim C9 are rigorous under the usual assumptions on the arithmetic of the machine. The output of a complete run of the present programs is in `verify/output/8a_certificate.txt`. The tables checked in Appendix A are those listed by hash in `orders/stored_tables.sha256`.

**Lemma 27.** In the situation of this subsection |S| ≤ 25.

*Proof.* By Claim C9, |Z| ≤ 10 in the case (sym), where β ≤ 5, and |Z| ≤ 8 in the other cases, where β ≤ 6. By Lemma 22, |S| ≤ 5 + 10 + 10 = 25 or |S| ≤ 5 + 12 + 8 = 25. ∎

**Proposition 28.** Let S be a finite tame set satisfying (H). If some open semicircle centred at a point of S contains four points of S, then |S| ≤ 25.

*Proof.* If 𝓛 < 2 arcsin(1/8), use Lemma 23. Otherwise 𝓛 > 1/4, since sin(1/8) < 1/8. The positions are as in Lemma 24; a reflection of S does not matter. If t is rigid, the points are as in Lemma 25 up to a rotation or reflection, and |S| ≤ 25. If t is not rigid, use Lemma 27. ∎

## 9. The longest-edge count

In this section S is a tame set such that

(H₁) every line contains at most 3 points of S, every open semicircle centred at a point of S contains at most 3 points of S, and every circle centred at a point of S contains at most 4 points of S;

D is the largest distance of S, and we take D = 1. Let ab be a D-edge as in Lemma 14, chosen once for all, and put

 Y = {p ∈ S∖{a, b} : |pa|, |pb| and 1 are different}.

For p ∈ Y we call |pa| and |pb| the *radii* of p. They are different and less than 1.

The results of the section are |S| ≤ 7 + |Y|, and |S| ≤ 4 + |Y| if no point of S is on bis(a, b) (Lemma 29), and |Y| ≤ 20 (Lemma 33).

**Lemma 29.** (a) Each circle about a or about b contains at most 3 points of S.
(b) At most two points of S∖{a, b} are D-neighbours of a or of b.
(c) |S| ≤ 7 + |Y|, and |S| ≤ 4 + |Y| if no point of S is on bis(a, b).

*Proof.* (a) Let p ∈ S∖{a} and r = |ap| ≤ 1. From |pb| ≤ 1,

 cos ∠bap = (r² + 1 − |pb|²)/(2r) ≥ r/2 > 0.

So the points of S on any circle about a lie in an open semicircle centred at a ∈ S, and there are at most 3 of them. The same holds for b.

(b) If b is the only D-neighbour of a, the D-neighbours of b other than a are at most 3 − 1 = 2 by (a). Otherwise a and b have exactly two D-neighbours each (Lemma 14), which gives at most 1 + 1.

(c) A point p ∈ S∖(Y ∪ {a, b}) satisfies |pa| = |pb|, so that it is on bis(a, b), which contains at most 3 points of S, or it is a D-neighbour of a or of b. So |S| ≤ 2 + 3 + 2 + |Y|, and the 3 is absent if no point of S is on bis(a, b). ∎

Let Y₀ be a subset of Y and S₀ = Y₀ ∪ {a, b}. The hypothesis (H₁), the tameness, and the largest distance 1 = |ab| pass to S₀. No point of Y₀ is a D-neighbour of a or b. We call p ∈ Y₀ *active* if it has a D-neighbour in Y₀, and let h be the number of active points of Y₀. By Lemma 15 there are at most max(h − 1, 0) D-edges with both ends in Y₀.

**Pairs.** Let p, q ∈ Y₀ be different. In {a, b, p, q} two of the six distances are equal. The distances |ab| = 1, |pa|, |pb| are different, and so are 1, |qa|, |qb|. So at least one of the following holds:

 (i) p and q have a common radius;
 (ii) |pq| = 1;
 (iii) |pq| is a radius of p or a radius of q.

**Lemma 30 (four points on a circle).** Let p ∈ Y₀, and put s = |pb|, r = |pa|. If the circle (p, s), which passes through b, contains 4 points of S₀, then p is not active, S₀∖{p} is in no open half plane whose boundary passes through p, and

 s ≤ 1/√3, r² + s² ≤ 1, and 2r + √(4s² − 1) ≤ √3 if s ≥ 1/2.

The same holds with a and b exchanged.

*Proof.* The four points do not lie in an open semicircle of (p, s), by (H₁); this gives the first two statements, the first one by Lemma 12(a). Moreover p is in the convex hull of the four points, so two of them are seen from p under an angle of at least 120°, and their distance is at least s√3. So s√3 ≤ 1.

Let θ = ∠apb ∈ (0°, 180°]. For a point x of (p, s) in a direction that makes the angle ψ ∈ [0°, 180°] with the direction of a, |xa|² = r² + s² − 2rs cos ψ is increasing in ψ. As |xa| ≤ 1 = |ba| for the four points x, they all lie on the arc of (p, s) that is symmetric to the line pa and has half the angular length θ, and b is an end of this arc. If θ < 90°, this arc is contained in an open semicircle, a contradiction. So θ ≥ 90° and 1 = r² + s² − 2rs cos θ ≥ r² + s².

Let s ≥ 1/2, and let α = 2 arcsin(1/(2s)) ∈ (0°, 180°] be the angle of a chord of length 1. Measure angles φ ∈ [0°, 2θ] along the arc from b. The last of the four points has φ ≥ 180°, since otherwise all four are in an open semicircle; its distance 2s sin(φ/2) from b is at most 1, so φ ≥ 360° − α. Hence θ ≥ 180° − α/2 and cos θ ≤ −cos(α/2) = −√(1 − 1/(4s²)). So 1 ≥ r² + s² + r√(4s² − 1), that is (r + ½√(4s² − 1))² ≤ 3/4. ∎

For p ∈ Y₀ let bon(p) ∈ {0, 1, 2} be the number of the two circles (p, |pa|), (p, |pb|) that contain 4 points of S₀. A radius is called *small* if it is at most 1/√3, and *large* otherwise. By Lemma 30, bon(p) is at most the number of small radii of p, and bon(p) = 0 if p is active or if p is a vertex of the convex hull of S₀.

The circle (p, |pa|) contains a, and not b. So at most 2 points q ∈ Y₀ satisfy |pq| = |pa|, or 3 if the circle contains 4 points of S₀; the same holds for |pb|. So the number of pairs with (iii) is at most Σ_p (4 + bon(p)).

**Lemma 31 (lens).** If p, q ∈ Y₀ are different and all four radii of p and q are small, then p and q have a common radius.

*Proof.* We show |pq| < |pa|, |pb|, |qa|, |qb|. As these numbers are less than 1, (ii) and (iii) are then impossible, and (i) holds. Put σ = 1/√3, a = (0, 0), b = (1, 0), and let W be the lens of all points at distance at most σ from a and from b. The two *tips* of W are the points (1/2, ±σ/2); they are on bis(a, b) and so not in Y. For x, y ∈ W put g(x, y) = x·y − |y|²/2, so that |x − y|² = |x|² − 2g(x, y). We show that g ≥ 0 on W × W, with equality only if x and y are the two different tips. This gives |pq| < |pa|, and the other inequalities follow by exchanging a, b and p, q.

The function g is linear in x and strictly concave in y. So it is enough to consider points x and y on the two arcs that bound W, and equality for a pair (x, y) requires that y is on the boundary and that equality holds for boundary points x whose convex hull contains the given one.

*Let x be on the arc about a.* Then |x| = σ. For y in W on the arc about a, |y − (1/2, 0)|² = 1/3 + 1/4 − y₁ ≤ 1/12, since y₁ ≥ 1/2; the same holds for the other arc. So W lies in the disc with the two tips as the ends of a diameter, of length σ, and touches its boundary only in the tips. So |x − y| ≤ σ = |x|, that is g(x, y) ≥ 0, with equality only if x, y are the two tips.

*Let x be on the arc about b,* x = b − σ(cos t, sin t), |t| ≤ 30°. For y = σ(cos u, sin u), |u| ≤ 30°, we get g = σ cos u − cos(t − u)/3 − 1/6, with the second derivative −σ cos u + cos(t − u)/3 ≤ −1/2 + 1/3 < 0 in u. For y = b − σ(cos u, sin u), |u| ≤ 30°, we get g = 1/3 − σ cos t + cos(t − u)/3, with the second derivative −cos(t − u)/3 < 0. So on each arc g(x, y) is strictly concave in u, and its minimum is attained only at a tip y = (1/2, ±σ/2). There 2g(x, y) = 2/3 − (2/3) cos(t ∓ 30°) ≥ 0, with equality only for t = ±30°, when x is the other tip.

So for a tip y the only boundary point x with g(x, y) = 0 is the other tip, and for all other y there is none. ∎

(`13_longest_edge/lens_identities.py` checks the formulas of this proof symbolically, and `lens.py` checks g > 0 away from the tips by a subdivision in padded floating-point arithmetic. The proof does not depend on them.)

Call the points of Y₀ with two small radii the *lens points*, and let w be their number.

**Lemma 32.** (a) The lens points all have one common radius, or their radii belong to three values; so w ≤ 9, and w ≤ 6 in the first case.
(b) Let q ∈ Y₀ be active, and let p ∈ Y₀, p ≠ q, be on the same side of the line ab as q. Then |pa| < |qa| or |pb| < |qb|.

*Proof.* By Lemma 29, a number ρ is a radius of at most 3 + 3 = 6 points of Y₀.

(a) Regard a lens point as the pair of its two radii. By Lemma 31 any two of these pairs meet. A family of pairwise meeting two-element sets has a common element or consists of subsets of a set of three elements. In the first case w ≤ 6. In the second one, each of three values is a radius of at most 6 lens points and each lens point has two radii, so 2w ≤ 18.

(b) Suppose |pa| ≥ |qa| and |pb| ≥ |qb|. Let q′ ∈ Y₀ be a D-neighbour of q. By Lemma 15(a) q′ is strictly on the other side of ab, so the segment pq′ meets the line ab in a point x different from p and q′. The closed half plane of the points at least as near to q as to p contains a and b. We have |q′p| ≤ 1 = |q′q|, so q′ is at least as near to p as to q, while p is strictly nearer to p. So all points of the segment pq′ other than q′, x among them, are strictly nearer to p, and x is not on the segment ab. So one of a, b, say b, is strictly between the other one and x on the line ab. Then b is in the convex hull of a, p, q′. This contradicts Lemma 12(a), since b is active in S₀. ∎

So on one side of the line ab the active points can be numbered so that |·a| strictly decreases and |·b| strictly increases.

**Lemma 33.** |Y| ≤ 20.

*Proof (computer-assisted in one case).* Suppose |Y| ≥ 21, and let Y₀ ⊂ Y have 21 points. There are 210 pairs. Let ρ₁, …, ρ_R be the different radii of points of Y₀, dᵢ ≤ 6 the number of points of Y₀ with the radius ρᵢ, and m_{ij} the number of points with the two radii ρᵢ, ρⱼ. Then Σ dᵢ = 42, so R ≥ 7. The number of pairs with (i) is Σ C(dᵢ, 2) − pen, where pen = Σ_{i<j} C(m_{ij}, 2) counts the pairs with two common radii. Put B = Σ_p bon(p). So

 (1) 210 ≤ Σᵢ C(dᵢ, 2) − pen + 84 + B + max(h − 1, 0).

A point contributes to B + h at most 1 if it is active, and otherwise at most the number of its small radii. If h = 0, let c ∈ Y₀ be a vertex of the convex hull of S₀; it exists, since otherwise S₀ would lie on the segment ab. Then bon(c) = 0. So

 (2) B + h ≤ 21 + w, and B ≤ 20 + w if h = 0; in both cases B + max(h − 1, 0) ≤ 20 + w.

*Case R ≥ 9.* Each dᵢ is between 1 and 6. By convexity Σ C(dᵢ, 2) is largest for R = 9 and the values 6, 6, 6, 6, 6, 6, 4, 1, 1, and it is at most 90 + 6 = 96. By (2) and w ≤ 9 the right side of (1) is at most 96 + 84 + 29 = 209, a contradiction.

*Case R = 8.* Put eᵢ = 6 − dᵢ ∈ {0, …, 5}, Σ eᵢ = 6. The loss 15 − C(6 − e, 2) is 0, 5, 9, 12, 14, 15 for e = 0, …, 5; it is concave, so the sum of the losses is at least 15 + 5 = 20 and Σ C(dᵢ, 2) ≤ 100. By (1) and (2), 210 ≤ 100 − pen + 84 + 20 + w, that is w − pen ≥ 6. For lens points, w is the sum of the numbers m_{ij} over the pairs of small radii, and m − C(m, 2) ≤ 1 for every integer m ≥ 0. So there are at least 6 different pairs of radii of lens points. By Lemma 32(a) they have a common radius, w = 6, and there are six different other radii, all of them small. So at least 7 of the 8 radii are small. The 15 points that are not lens points have a large radius, but the only large one is a radius of at most 6 points, a contradiction.

*Case R = 7.* Now all dᵢ are 6, and Σ C(dᵢ, 2) = 105. Let k be the number of small radii and h′ the number of active points with two large radii. The sum of the numbers of small radii over all points is 6k. Let lost be the sum, over all points with at least one small radius, of the number of small radii minus the contribution to B + h; it is not negative. Then B + h = 6k − lost + h′, and by (1)

 (3) 6k + h′ − lost − pen ≥ 22 if h > 0, 6k − pen ≥ 21 if h = 0.

The number of points with two large radii is 21 − 6k + w. By Lemma 32(b) and since the two radii of a point are different, at most 7 − k active points with two large radii are on one side of ab if 7 − k is even, and at most 6 − k if it is odd.

> **Claim C15.** (i) For k ≠ 3 no numbers m_{ij} satisfy (3) together with these bounds and Lemma 32(a); for k = 3 there are none with h = 0.
> (ii) For k = 3 and h > 0 there is no set Y₀ with 21 points as described.
> *Programs:* (i) `13_longest_edge/multiplicities.py`, integers. (ii) `13_longest_edge/radii_boxes.py`, integer interval arithmetic with outward rounding, and the SAT solver CaDiCaL.

*(i)* The program runs through all possible multiplicities of the pairs of small radii (a common radius with up to k − 1 others, or three radii). For each of them it takes the smallest value of pen, with the remaining points distributed as evenly as possible. The largest value of the left side of (3) for h > 0 is 12, 18, 20, 24, 21, 9 for k = 0, …, 5, and for h = 0 it is 0, 6, 12, 18, 19, 9; for k = 6, 7 the number of points with two large radii would be negative.

*(ii)* For k = 3, (3) says h′ ≥ 4 + lost + pen. The seven radii form a point of the box [0, 1/√3]³ × [1/√3, 1]⁴. A point of Y₀ is determined by |pa|, |pb| and the side of the line ab. (A point on the line ab may be assigned to either side: it cannot be active, and since |pa| + |pb| = 1 it cannot violate Lemma 32(b).) So there are 2·7·6 = 84 possible places, and each radius is |pa| for exactly 3 points and |pb| for exactly 3 points. For a box of radii the program sets up a propositional formula with a variable for each place that is occupied and one for each active point. It says: the numbers of points for each radius are 3 and 3; Lemma 32(b) holds; two points for which |pq| > 1 is certain are not both present; two points without a common radius for which neither (ii) nor (iii) is possible are not both present; an active point has a D-neighbour on the other side of ab; and h′ ≥ 4 + lost + pen, where a small radius of a point counts as lost if the point is not active and Lemma 30 excludes four points on the circle. "Certain" and "possible" are decided in integer interval arithmetic: the places are enclosed in rectangles, after a subdivision of the two radii into 8 parts. If the formula has a solution, the box is halved. The process ends with 457 boxes, 182 of them without a solution, and none left.

So in all cases there is a contradiction, and |Y| ≤ 20. ∎

## 10. The bisector of the longest edge

In this section S is a tame set satisfying (H₁), a, b and Y are as in Section 9, and the largest distance is 1 = |ab|. We show that S has no point on bis(a, b) if |S| ≥ 25. We take a = (0, 0), b = (1, 0). All points of S have distance at most 1 from a and from b. We write B(x, r) for the closed disc with centre x and radius r.

*Outline.* Suppose m ∈ S is on bis(a, b), and let c ∈ Y. Then the triangle abc is scalene, and unless there are coincidences so are amc and bmc. Lemma 2 gives twelve curves for each of the scalene triples, and any other point of S must be on one of the twelve for each of them. For nearly all positions of m and c a search shows that there is no room for 21 further points (|S| ≥ 25, and four of the points are a, b, m, c). The positions that remain have c very close to a, b, m or a few other places, and there a short argument by hand gives a contradiction.

We use only the following properties of a and b, which are symmetric in a and b: |ab| = 1 is the largest distance of S, and

 (F) at most two points of S∖{a, b} are D-neighbours of a or of b (Lemma 29(b)).

That circles about a and b contain at most 3 points of S (Lemma 29(a)) follows from the first property.

### 10.1 Four base points

Suppose m = (1/2, y) ∈ S. After a reflection in the line ab we have y ≥ 0, and |am| ≤ 1 gives y ≤ √3/2 < 0.8661. Let c ∈ Y. We call a, b, m, c the *base points*, and the numbers |ab| = 1, |am| = |bm|, |ac|, |bc|, |mc| the *base distances*; some of them may be equal, but 1, |ac|, |bc| are different.

**Lemma 34 (caps).** (a) For any two base points X, X′ the bisector bis(X, X′) contains at most 3 points of S.
(b) At most 2 points of S∖{a, b} are on (a, 1) ∪ (b, 1), and at most 3 points of S are on a circle about a or b.
(c) At most 4 points of S are on a circle about m or c, and at most 3 if the radius is larger than 1/√3.

*Proof.* (a), (b) and the first part of (c) are (H₁), (F) and Lemma 29(a). Let four points of S be on (x, r), x ∈ S. By (H₁) they are in no open semicircle of (x, r), so x is in their convex hull, hence in the convex hull of at most three of them. Two of these are seen from x under an angle between 120° and 180°, so their distance is at least r√3, and r√3 ≤ 1. ∎

In (a), (c) and the second part of (b) the base points themselves count: if one of them is on the curve, the number of the other points of S on it is smaller by one. In the first part of (b) a and b do not count, but m does if |am| = 1.

**Two further points.** Let p, q be two different points of S other than the base points. For any two base points X ≠ X′ the set {X, X′, p, q} repeats a distance. For each of the six pairs X, X′ this is an equality between two of the numbers |XX′|, |pX|, |pX′|, |qX|, |qX′|, |pq|.

*Normal rule.* Let P ≠ R be two of the points a, b, m, c, p, q. If |WP| = |WR| for another one of them, W, then W − (P+R)/2 is perpendicular to P − R. If |UP| = |VP| and |UR| = |VR| for two others U, V, then P and R are both on bis(U, V), and U − V is perpendicular to P − R. So all vectors obtained in this way for one pair P, R are parallel.

**The claim.** Put h₁ = 0.8661 · 1/224 = 0.00386…, h₂ = 0.8661 · 73/224 = 0.28225…, h₃ = 0.8661 · 76/224 = 0.29385…, and

 R(y) = B(a, 0.014) ∪ B(b, 0.014) ∪ B(m, 0.12), m = (1/2, y),
 T₁ = B((3/4, √3/4), 0.0041), T₂ = B((1/4, √3/4), 0.0041), T₃ = B((3/4, −√3/4), 0.0041), T₄ = B((1/4, −√3/4), 0.0041),
 E± = B((1/2, ±1/2), 0.004), E₁ = B((1/2, −0.2887), 0.01).

> **Claim C16.** Let S be a tame set satisfying (H₁) with |S| ≥ 25, let a = (0, 0) and b = (1, 0) be points of S at the largest distance 1 for which (F) holds, let m = (1/2, y) ∈ S with 0 ≤ y ≤ 0.8661, and let Y be the set of the points p ∈ S for which |pa|, |pb|, 1 are different and p ≠ a, b.
> (i) If h₁ ≤ y ≤ h₂ or y ≥ h₃, then Y ⊂ R(y).
> (ii) If 0 ≤ y ≤ h₁, then Y ⊂ R(y) ∪ T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ E₊ ∪ E₋; and if moreover no point of Y is in T₁ ∪ T₂ ∪ T₃ ∪ T₄, then Y ⊂ R(y).
> (iii) If h₂ ≤ y ≤ h₃, then Y ⊂ R(y) ∪ E₁.
> *Programs:* (first) `14_bisector_point/bisector_point.cpp`; `14_bisector_point/cover.py` checks in integers that the boxes in its output cover what is needed. (second) `14_bisector_point/second/bisector_point2.cpp`, with its own check `second/cover2.py`. The two programs share no code, but they use the same mathematical rules, those stated in this section.

**Method for Claim C16.** We describe the first program. *Boxes.* A *box* is a pair (J, Q) of a closed interval J for y and a closed square Q in the half plane x ≥ 1/2. Let Z be a closed set that is symmetric in the line x = 1/2. The box is *closed relative to Z* if there are no S, a, b, m as in the claim with y ∈ J and with no point of Y in Z, together with a point c ∈ Y ∩ Q. Let (J, Q₁), …, (J, Q_n) be boxes with the same J, let Z₀ be a set known to contain no point of Y, and let Z_i be the union of Z₀, Q₁, …, Q_i and the images of these squares under (x, y) ↦ (1 − x, y). If (J, Q_i) is closed relative to Z_{i−1} for each i, then no point of Y is in Z_n when y ∈ J. This follows by induction on i, for all sets S at once, because the reflection exchanges a and b, fixes m, and leaves all properties in the claim unchanged. The program starts with a union Z₀ of squares of a grid all points of which have distance more than 1 from a or from b.

The interval [0, 0.8661] is cut into 56 equal parts J. For each of them the squares Q have half side 1/128 at first; a square that cannot be closed is cut into four, down to the half side 1/512. If squares are left, J is cut into 4 equal parts (224 in all), and the squares left are treated again for each of them, down to the half side 1/2048 and at last with larger limits for the search (in this last step a square that is not closed at once is cut into four, at most twice, and counts as closed if all its parts are closed relative to the same set Z); for the first of these parts, [0, h₁], the last step uses 8 smaller intervals. Squares inside B(b, 0.014), or inside B(m, 0.12) for all y ∈ J, or for h₂ ≤ y ≤ h₃ inside E₁, are left out. For [0, h₁] the squares that remain before the last step lie in T₁, T₃, E₊ and E₋; those in E₊ and E₋ are closed in the last step relative to a set Z that contains the squares in T₁ and T₃ and their images. This gives (ii).

*One box.* The unknowns are y and the two coordinates of c. First all partitions of the five base distances into classes of equal numbers are listed that are possible in the box, for which 1, |ac|, |bc| are in different classes, and which obey the normal rule. For each partition the following shows that 21 further points do not exist; |S| ≥ 25 requires at least 21.

The twelve curves of one scalene triple of base points are cut into arcs (*cells*) of length about 0.1; on a circle the position is given by an angle, on a bisector by the distance from the midpoint. The *type* of a further point p is the exact partition of the numbers |pa|, |pb|, |pm|, |pc| and the base distances into classes of equal numbers. For each cell all types are listed that are possible in the box and that satisfy the condition of Lemma 2 for every scalene triple of base points and the normal rule for the five points; p is assigned to the first of the twelve curves on which it lies. A cell that lies in Z cannot contain a point of Y, so only types with |pa| = |pb|, |pa| = 1 or |pb| = 1 are kept there. A cell all points of which have distance more than 1 from a base point is dropped.

The vertices of a graph are the pairs (cell, type). Two vertices are joined unless two different points p, q of these cells and types are impossible. They are regarded as possible if |pq| ≤ 1 is possible and there is a partition of all distances between the six points that extends the two types, in which any two numbers in one class can be equal within the enclosures, in which each of the six sets {X, X′, p, q} has two distances in one class, and which obeys the normal rule. Vectors are regarded as parallel unless their cross product is certainly not 0. A vertex is taken as often as the smallest cap of Lemma 34 for a curve on which its points lie allows, but only once if it is not joined to itself by this test.

If 21 further points existed, they would give 21 pairwise joined vertices (with multiplicity) that satisfy all caps of Lemma 34, diminished by the base points on the curves. To bound the size of such a set, each vertex is assigned to one of the curves on which its points lie. The vertices assigned to a curve are divided greedily into classes of pairwise unjoined vertices; a set of pairwise joined vertices contains at most one vertex of each class. So it has on each curve at most as many vertices as the smaller one of the cap and the number of classes, and in all at most the sum of these numbers over the curves. A vertex is removed if this bound, applied to its neighbours, shows that it is in no such set with 21 elements; this is repeated. If the bound is still at least 21, the cells that have a vertex left are halved. When the cells are small enough a branch and bound search with the same bound is made. A search that reaches its limit of nodes or time counts as "not closed".

*Enclosures.* Every quantity is a function of five variables, which run through [−1, 1]: the position of y in J, those of the two coordinates of c in Q, and the positions of p and q on their cells. It is stored as its value at the centre together with intervals that contain its five partial derivatives on the whole box. By the mean value theorem two quantities can be equal only if the difference of the central values is at most the sum of the largest absolute values of the differences of the derivatives. This is computed in double precision without directed rounding, and 2·10⁻⁹ is added to the right side of each such comparison.

*Result.* All boxes are closed: the 56 intervals need 144333 closed boxes, and `cover.py` ends with `COVERED`. (The number depends slightly on the machine, since limits are in computing time.) That program reads the list of closed boxes and checks, in integers, that for each interval of y every square of side 1/1024 that contains a point c with x ≥ 1/2 and |ac| < 1 is in a closed box or in one of the exceptional discs named in Claim C16. A point c ∈ Y with x < 1/2 is covered by the reflection, and x = 1/2 is impossible for c ∈ Y.

*Second program.* It cuts [0, 0.8661] into 55 intervals, takes its cells always on the twelve curves of the triangle abc, and encloses all quantities by first-order Taylor models with remainder, with comparisons padded by 10⁻¹⁰. It needs 52444 closed squares, and `cover2.py` ends with `COVERED`. It confirms the claim, and (ii) for the discs E₊ and E₋ without the assumption on T.

*Test.* The program can also be run on known tame sets that contain a point on the bisector of a longest edge. They are thinned until they satisfy the caps, a random box around the true position (y, c) is taken, and the true points are followed through all steps. In the recorded run no cell, type or pair of true points was excluded, and no box was closed with the target set to the number of points that exist. The test is made with Z empty, so the rule that uses Z is not tested, and the thinned sets have at most 3 points on each circle about a base point. These sets have at most 8 points besides the base points, so the target 21 itself cannot be tested in this way. As a control, a wrong rule is planted (|pq| is never equal to 1 or to |am|), and the test finds it. The second program has the same kind of test, with three planted rules, which are all found.

### 10.2 Clusters

**Lemma 35 (clusters).** Let C, F ⊂ S, let |C| ≥ 6, and let every distance between a point of C and a point of F be larger than the diameter of C. Then |F| ≤ 9.

*Proof.* Some three points of C have three different distances. Otherwise |C| ≤ 6 by Lemma 16, and if |C| = 6 some point of C has the same distance from the five others, against (H₁). Let u, v, w ∈ C be such points and let x ∈ F. The set {u, v, w, x} repeats a distance. The three distances between u, v, w are different and smaller than those from x. So x is on one of the three bisectors of u, v, w. Each of them contains at most 3 points of S. ∎

**Lemma 36.** If |S| ≥ 25, then S has no point on bis(a, b).

*Proof.* Suppose m ∈ S is on bis(a, b). We take m = (1/2, y) with 0 ≤ y ≤ √3/2 as above. By Lemma 29(c) |Y| ≥ |S| − 7 ≥ 18. For p ∈ Y the numbers 1, |pa|, |pb| are different; we call |pa|, |pb| the radii of p. Each number is a radius of at most 3 + 3 = 6 points of Y, by Lemma 29(a).

*Step 0: a family of points with common radii.* Let K ⊂ Y be such that any two points of K have a common radius. Then |K| ≤ 9. Indeed the pairs of radii are pairwise meeting two-element sets. If all have one common element, then |K| ≤ 6. Otherwise all are contained in a set of three numbers, and 2|K| ≤ 3 · 6.

*Step 1: the disc about m.* Assume that every point of Y outside B(m, 0.12) is at distance more than 0.24 from all points of B(m, 0.12). We show that B(m, 0.12) contains at most 4 points of Y. Let C = S ∩ B(m, 0.12); it contains m. For p, q ∈ Y ∩ C the four radii are at least 1/2 − 0.12 = 0.38 and less than 1, while |pq| ≤ 0.24. As {a, b, p, q} repeats a distance, p and q have a common radius. So |Y ∩ C| ≤ 9 by Step 0. If |C| ≥ 6, let F consist of a, b and the points of Y outside C. Their distances from the points of C are larger than 0.24, which is at least the diameter of C. So |F| ≤ 9 by Lemma 35. But |F| ≥ 2 + 18 − 9 = 11, a contradiction. So |C| ≤ 5, and C contains m ∉ Y.

*Step 2: the discs about a and b.* Assume that one of the discs B(a, 0.014), B(b, 0.014) contains at least 5 points of Y, and that all points of Y are in these two discs, in B(m, 0.12) or at distance more than 0.38 from both a and b. We derive a contradiction. By symmetry let B(b, 0.014) contain at least 5 points of Y. For a number r ∈ {0.014, 0.042, 0.126} consider the ring r < |x − b| ≤ 3r. The three rings are disjoint. By (F) there are at most two points of S∖{a, b} on (a, 1) ∪ (b, 1), so for one of the three numbers r the ring contains none of them. The ring contains no other point of S either. Indeed, 0.014 ≤ r and 3r ≤ 0.378; the points of Y in B(b, 0.014) are not in the ring; a and the points of B(a, 0.014) have distance at least 0.986 from b; the points on bis(a, b) at least 0.5; those of B(m, 0.12) at least 0.38; and the other points of Y more than 0.38.
Let C′ = S ∩ B(b, r). It contains b and at least 5 points of Y, so |C′| ≥ 6. All other points of S have distance more than 3r from b, so more than 2r from every point of C′, and 2r is at least the diameter of C′. By Lemma 35 |S∖C′| ≤ 9, hence |C′| ≥ 25 − 9 = 16.
On the other hand, the points of C′ have distance at least 1 − 0.126 = 0.874 from a, and at most 0.252 from each other. Let M ⊂ C′ contain exactly one point for each number that occurs as a distance |ap|, p ∈ C′. For three points p, q, r′ of M the set {a, p, q, r′} repeats a distance; the distances from a are different and larger than the three others, so p, q, r′ repeat a distance. By Lemma 16 |M| ≤ 6, and |M| = 6 is impossible as in the proof of Lemma 35. So |M| ≤ 5. A circle about a contains at most 3 points of S, so |C′| ≤ 15, a contradiction.

*Step 3: the case Y ⊂ R(y), for any y.* A point of the discs about a and b has distance at least 1/2 − 0.12 − 0.014 = 0.366 from the points of B(m, 0.12). So Step 1 applies, and at least 18 − 4 = 14 points of Y are in the discs about a and b, at least 7 in one of them. This contradicts Step 2. By Claim C16(i) this settles all y with h₁ ≤ y ≤ h₂ or y ≥ h₃.

*Step 4: h₂ ≤ y ≤ h₃.* By Claim C16(iii) Y ⊂ R(y) ∪ E₁. All points of E₁ have distance between 0.567 and 0.588 from a and from b, and at least 0.28 + 0.28 − 0.01 − 0.12 = 0.43 from the points of B(m, 0.12). So Step 1 applies: at most 4 points of Y are in B(m, 0.12). Let C = S ∩ E₁. Two points of Y ∩ C have a distance of at most 0.02 from each other, so they have a common radius, and |Y ∩ C| ≤ 9 by Step 0. If |C| ≥ 6, Lemma 35 applies to C and the set F of a, b and the points of Y outside C, which are all at distance more than 0.4 from C, and gives 11 ≤ |F| ≤ 9, a contradiction. So |C| ≤ 5. Hence at least 18 − 4 − 5 = 9 points of Y are in the discs about a and b, at least 5 in one of them. This contradicts Step 2.

*Step 5: 0 ≤ y ≤ h₁.* If no point of Y is in T = T₁ ∪ T₂ ∪ T₃ ∪ T₄, then Y ⊂ R(y) by Claim C16(ii), and Step 3 gives a contradiction. So let t₀ ∈ Y ∩ T. In the following, "≈" means an error of less than 0.02. The centres of the discs T_i have the distances √3/2 = 0.866… and 1/2 from a and b, in one order or the other; T₁, T₄ are opposite to each other with respect to (1/2, 0), as are T₂, T₃, and their centres have the distance 1.

(a) *No point of Y is in E₊ ∪ E₋.* Let p be such a point. Then |pa| ≈ |pb| ≈ 0.707, and these two numbers are different. The distances of t₀ from a and b are ≈ 0.866 and ≈ 0.5, and |pt₀| is ≈ 0.259 or ≈ 0.966, in each case with an error of at most 0.0081. So the six distances of {a, b, p, t₀} are different, a contradiction.

(b) *B(a, 0.014) and B(b, 0.014) contain at most 2 points of Y each.* Let p, q ∈ S ∩ B(a, 0.014) be different; one of them may be a. In {b, t₀, p, q} the distances |pb|, |qb| are at least 0.986, the distances |pt₀|, |qt₀| are both ≈ |at₀|, |bt₀| is ≈ 0.5 or ≈ 0.866, and |pq| ≤ 0.028. The numbers |at₀| and |bt₀| are ≈ 0.866 and ≈ 0.5 in one order or the other. So |pb| = |qb| or |pt₀| = |qt₀|. Hence S ∩ B(a, 0.014) is a set with two equivalence relations, "same distance from b" and "same distance from t₀", such that any two elements are equivalent for one of them. Then one of the two relations holds for all pairs: if p, q are not equivalent for the first one, no z is equivalent to both of them for the first one, so every z is equivalent to p or to q for the second one, for which p and q are equivalent; so all elements are equivalent for the second one. So all points of S ∩ B(a, 0.014) are on one circle about b or about t₀, on a short arc, and by (H₁) there are at most 3 of them. One of them is a. The same holds for b.

(c) *Y ∩ (T₁ ∪ T₄) has at most 3 points, and so has Y ∩ (T₂ ∪ T₃).* Let p, q ∈ Y ∩ T₁ be different. In {a, b, p, q} we have |pa| ≈ |qa| ≈ 0.866, |pb| ≈ |qb| ≈ 0.5, |ab| = 1 and |pq| < 0.01, so |pa| = |qa| or |pb| = |qb|. As in (b), all points of Y ∩ T₁ are on one circle about a or about b, on a short arc, so there are at most 3. The same holds for the other T_i. Now suppose that there are two different points p, q ∈ Y ∩ T₁ and a point t ∈ Y ∩ T₄. In the same way {a, b, p, q} gives a ∈ bis(p, q) or b ∈ bis(p, q). In {a, t, p, q} we have |at| ≈ 0.5, |pa| ≈ |qa| ≈ 0.866, |pt| ≈ |qt| ≈ 1, |pq| < 0.01, so a or t is on bis(p, q). In {b, t, p, q} we have |bt| ≈ 0.866, |pb| ≈ |qb| ≈ 0.5, |pt| ≈ |qt| ≈ 1, |pq| < 0.01, so b or t is on bis(p, q). So two of the three points a, b, t are on bis(p, q). This line contains the midpoint of p and q, which is in T₁. But the lines ab, at and bt have distances ≈ 0.433, ≈ 0.866 and ≈ 0.5 from the centre of T₁, so they do not meet T₁, a contradiction. (The points a, (3/4, √3/4), b, (1/4, −√3/4) are the vertices of a rectangle with the sides √3/2 and 1/2, and t differs from the last one by less than 0.0042.) So if T₁ contains two points of Y, T₄ contains none, and by the symmetry in the point (1/2, 0) also conversely. Hence T₁ ∪ T₄ contains at most 3 points of Y. The statement for T₂ ∪ T₃ is its mirror image.

(d) The points of T have distance at least 0.36 from those of B(m, 0.12), as |m − (1/2, 0)| ≤ 0.0039, and so have the points of the discs about a and b. So Step 1 applies, by (a), and B(m, 0.12) contains at most 4 points of Y. Together |Y| ≤ 4 + 2 + 2 + 3 + 3 = 14, against |Y| ≥ 18. ∎

**Proposition 37.** If S is a tame set satisfying (H₁), then |S| ≤ 24.

*Proof.* Suppose |S| ≥ 25. By Lemma 36 no point of S is on bis(a, b), so |S| ≤ 4 + |Y| by Lemma 29(c), and |Y| ≤ 20 by Lemma 33. So |S| ≤ 24, a contradiction. ∎

### 10.3 Proof of Theorem 1

Suppose there is a set of 26 points without four points as described. It is a tame set S with |S| = 26.

By Lemma 7 no line contains five points of S. By Lemma 8 no open semicircle contains six points of S. So the hypothesis of Lemma 9 is satisfied, and since 26 > 24 no line contains four points of S.

Suppose an open semicircle centred at O ∈ S contains at least five points of S; it contains exactly five. By Lemmas 4 and 5 their angular positions are symmetric or similar to an asymmetric set. In the first case the angles are −a, −b, 0, b, a with 0 < b < a < 90° for a suitable direction 0, the hypotheses of Lemma 10(b) hold, and |S| ≤ 24. In the second case |S| ≤ 25 by Lemma 11. Both contradict |S| = 26. So every open semicircle centred at a point of S contains at most 4 points of S.

Now S satisfies (H₀). By Proposition 21, |S| ≤ 23 if some circle centred at a point of S contains five points of S. So every such circle contains at most 4 points of S, and S satisfies (H). By Proposition 28, |S| ≤ 25 if some open semicircle centred at a point of S contains four points of S. So every open semicircle centred at a point of S contains at most 3 points of S, and S satisfies (H₁). By Proposition 37 |S| ≤ 24, a contradiction. ∎

## 11. What is computer-assisted, and what is trusted

**By hand:** Lemmas 2, 3, 5, 12–16, 19, 22–24, 27, 29–32, 34 and 35, Lemma 36 apart from Claim C16, the arguments of Appendix A (independence, Lemma N, the acceptance rules and the probability bound), Propositions 21, 28 and 37, Lemma 26 apart from the numerical inequalities of Claim C11, Steps 1, 2 and the treatment of the exceptional cells in Lemma 9, Steps 1 and 4 of Lemma 10, Steps 1, 2 and 4 of Lemma 18, Steps 1, 2 and 4 and the cap (iii) of Step 3 of Lemma 25, the caps (a)–(c) used by the second program for Claim C10, Lemma 33 apart from the case of seven radii, and all reductions to finite claims.

**By computer:** Claims C1–C16, the finite check in Lemma 6, the interval computation in the proof of (E′), and the randomised verification of (O) with the lattice check of Appendix A. All programs are in the folder `verify/`. `verify/README.md` gives the order, the expected output and the running times.

| claim | used in | bound for \|S\| | programs | nature of the arithmetic |
|---|---|---|---|---|
| C1 | Lemma 4 | – | two | exact, ℚ (one positivity test by a linear programme in floating point, in the second program only) |
| C2 | Lemma 7 | 19 | two | exact, ℚ, ℚ(r), ℚ[r]/(f); certified balls to locate roots |
| C3 | Lemma 8 | 23 | two | second program exact, ℤ[q] and division by factors; first program 2000-bit balls with identification of points at 500 digits |
| C4 | Lemma 9 | 16 | two | second program exact over ℤ and 𝔽ₚ, certified balls for real roots and signs, double precision only to choose between two signs, with a tolerance that can only add incidences; first program exact polynomials, with compatibility decided in double precision at tolerance 10⁻⁹ |
| C5 | Lemma 9 | 24 | two | first program exact comparisons for distances to P, double precision with +, −, ×, √ and an error bound for the distance between two cells; second program padded double precision with sine and cosine |
| C6 | Lemma 10 | 24, 22 | **one** | exact polynomials, resultants, certified balls |
| C7 | Lemma 10, Proposition 21 | 24, 22, 17 | **one** (and a floating-point test) | exact in ℚ(q), ℚ(ω)(q) and cyclotomic fields with square roots; certified balls for reality and compatibility |
| C8 | Lemma 11 | 25 | two | first program exact, certified balls for roots, reality and signs; second program 80-digit numerics at an exact list of special values |
| C9 | Lemma 27 | 25 | **one** (two for the list 𝒫) | interval arithmetic in double precision with outward rounding and proved bounds for sine and cosine; covering in ℚ; orders of vanishing on chart edges: (O) **verified by a randomised computation with error probability at most 2⁻⁸⁰** (Appendix A); (E′): interval arithmetic, one program, starting from (O) for the discriminants |
| C10 | Lemma 25 | 25 | two | double precision with sine and cosine, second-order error bounds, all comparisons padded by 10⁻⁷; no directed rounding |
| C11 | Lemma 26 | 25 | two | interval arithmetic; ball arithmetic |
| C12 | Lemma 18 | 11 | **one** (for the main type of pairs a second one modulo a prime) | exact in ℚ(√5); certified balls for the real solutions |
| C13(i) | Lemma 17 | – | two | exact, ℚ |
| C13(ii) | Lemma 20 | 23 | **one** | interval arithmetic in double precision with outward rounding, sine and cosine of the library padded by 3·10⁻¹⁵; identities modulo primes with proved bounds; the vanishing at rational parameters by ball arithmetic at all conjugates |
| C14 | Lemma 25, two windows | 22 | **one** | double precision with +, −, ×, ÷, √ and, in the last search, arcsine; comparisons padded by 10⁻¹⁰ and 10⁻⁹; no directed rounding |
| C15 | Lemma 33 | 24 | (i) one, integers; (ii) **one** | (ii) integer interval arithmetic with outward rounding, and a SAT solver |
| C16 | Lemma 36 | 24 | two | double precision with sine and cosine; enclosures by central value and interval derivatives, comparisons padded by 2·10⁻⁹ (first), and by Taylor models with remainder, padding 10⁻¹⁰ (second); no directed rounding |

The column "bound for |S|" gives the bound in the case where the claim is used.

For C3 to C5 and C8 only one of the two programs is rigorous, and the other one is a check. The rigorous one is the second for C3 and C4 and the first for C5 and C8.

**The claims with the weakest support** are C9, C16, C10 with C14, and those that rest on one program: C6, C7, C9 (main part), C12, C13(ii), C14 and C15.

*C9.* There is no independent program for the main part, nor for the verification of (O); (O) is verified by a randomised computation whose error probability is at most 2^{−81.5} < 2⁻⁸⁰ (Appendix A.7; the simpler form of the bound gives only 2^{−79.38}) but not zero, and the programs for (O) and (E′) have no counterpart. This is the only randomised step on which the proof depends.

*C16.* The bound for |S| in the last case of the proof rests on this claim. There are two programs for it, but both use the same mathematical rules, so an error in a rule would affect both. The compared quantities are squared distances and cross products of size at most about 10, obtained by some dozens of operations, except the parameter on the bisector of two base points that are close to each other, which can be larger; we estimate the rounding errors at 10⁻¹⁴ to 10⁻¹², against a padding of 2·10⁻⁹ in the first and 10⁻¹⁰ in the second program. This is an estimate and not a proof. The library functions sin and cos are used. The test with known tame sets can detect a rule or an enclosure that is too strong, but these sets are small: they have at most 8 points besides the four base points, so the number 21, the counting with caps near their limits and the rule that uses Z are not tested by them. `cover.py` and `cover2.py` check that the closed boxes cover the region of the claim; that each box is really closed is trusted to the two search programs.

*Rounding in C10 and C14.* In C10 the compared quantities are distances and squared distances in units of c₁ or of t, and angles. The squares are at most 256, except that |z|² divided by t² can reach several hundred. Each is computed from t and a cell end by a few hundred operations. We estimate the accumulated error to be below 10⁻⁹; this is an estimate, not a proof. Every comparison on which the claim depends is padded by 10⁻⁷; the only tests without padding are those on the size and grouping of cells and on t which decide where a cap is applied; the proofs of the caps have room for this. The first program gives the same bounds when all its paddings are raised to 10⁻⁵. In the windows about 30° and 60° the bound of Lemma 25 rests on C14, a single program. In C14 all numbers are of size at most 10 and are obtained by a few dozen operations; the error is estimated to be about 10⁻¹⁴.

*C6 and C7.* The proof needs N ≤ 13 in Lemma 10(b) and N ≤ 15 in Lemma 10(c), and the programs give 12.

*C13(ii).* Interval enclosures of Taylor coefficients that are larger than 10¹⁰⁰ or undefined are replaced by the interval [−10¹⁰⁰, 10¹⁰⁰]; that the true coefficients are smaller is an estimate by hand. The common denominators in the check of the zeros are bounded by a program (`zeros_den.py`, Section 7).

*C15.* This claim gives |Y| ≤ 20; the proof needs |Y| ≤ 21. The rules on which the propositional formula depends are proved by hand in Section 9. That the formula expresses them is a matter of reading the program, and that the SAT solver reports "no solution" correctly is trusted; no proof certificates were kept.

**Trusted without proof:** the Python interpreter and the GNU C++ compiler, in particular its treatment of the rounding mode in `certificate.cpp`, `edges_check.py` and `bound.cpp` (GCC documents its support for changed rounding modes as incomplete; the charts 21, 77 and 78 of Claim C9 were therefore repeated with clang++, with identical results, the other charts were not); IEEE double precision; python-flint/FLINT (factorisation, resultants, gcd, certified complex roots, ball arithmetic); CaDiCaL (through PySAT); SymPy, SciPy, NumPy, mpmath and NetworkX (enumeration of maximal cliques) where they are used; for Appendix A, that `/dev/urandom` supplies independent uniform bits, and the explicit bound for primes in arithmetic progressions quoted there. Some programs, among them both programs for C10, both programs for C16 and the program for C13(ii), also rely on the accuracy of the library functions sin, cos, tan within the stated paddings.

**Margins.** The contradiction needs |S| ≤ 25 at each step. The bounds are 19, 23, 24, 25 and 23 for the cases 1 to 5 of Section 1, 25 in case 6 and 24 in case 7. So there is no slack in case 4, where 25 comes from the asymmetric fives (Lemma 11, Claim C8), and none in case 6, where 25 comes from Lemma 23, from four points in the positions 0,1,2,3 or 0,1,2,4 (Lemma 25, Claim C10) and from the other shapes (Lemma 27, Claim C9).

**Status.** No human expert has read or checked this proof, and no human has checked the programs line by line. No part of it has been formalised in a proof assistant. No claim is made that 26 is best possible; the lower bound 13 is proved here, and the upper bound 26 is proved up to an error probability of at most 2⁻⁸⁰ in the randomised verification of (O), and up to the correct running of the programs.

## Appendix A. The randomised verification of the stored orders

This appendix proves the bound for the probability that the computation described in Section 8.5 accepts a table containing a stored order larger than the true one. The programs are in `verify/8_generic_arcs/first/orders/` (part `8orders` of `run_all.sh`); the logs of the recorded run are in its folder `logs/`.

**A.1 The model.** Fix a chart and one of its edges, U = 0 or T = 0, and let x be the coordinate that is free on the edge. Every Taylor coefficient compared by the program is built by the same formulas as in `certificate.cpp`, by +, −, ×, inversion and square roots, from

- x;
- at most one exponential E = e^{i d(x)/24}, where d is the non-constant part of 𝓛 along the edge (d = 𝓛, or d = 𝓛 − 𝓛₀ with 𝓛₀ = 2π/3, π or qπ/360); E is absent where d ≡ 0 on the edge;
- the constant y = 𝓛₀, wherever it enters polynomially;
- constants in ℤ[ζ][1/N₀], where ζ = e^{2πi/144} and N₀ = 2·3·5·7·11·13·17·19. (All constants of the name lists and charts are dyadic rationals or 1/3 or 1/5.)

Sines and cosines enter only as powers of E times roots of unity: every angle that occurs is, identically on the edge, n₁·𝓛₀/24 + n₂·d/24 (or n₁·𝓛/24, or n₁·15𝓛₀/q on the charts at the points 𝓛₀ = qπ/360) with integers |n₁| ≤ 60, |n₂| ≤ 120. This is checked for all 108 edges by `lattice_claim.py` from the structure of the formulas (an angle is h·𝓛·τ with h ∈ {1, 1/2} and τ affine in the parameter t; on each edge either 𝓛 ≡ 0, or τ is constant, or the chart follows the curve 𝓛(1 − T²) = 2π/3 or 𝓛(1 − T²/2) = 2π/3, and in each case the integers are read off; largest values |n₁| = 48, |n₂| = 72). The program stops if the value of an angle does not determine (n₁, n₂) uniquely, so the identification of sine and cosine is deterministic.

Let K′ = ℚ(ζ)(x, E, y), with x, E, y independent variables. Each compared coefficient is an element

 c = P / (Δ · ∏_f F_f^{m_f}),  P ∈ ℤ[ζ][x, E, y][σ₁, …, σ_ns],

where σ_s² = r_s is a *radicand*: if the shifted discriminant of a name is P/(ΔQ) with Q a product of the F_f, then r_s = PΔQ ∈ ℤ[ζ][x, E, y], and the square root of the discriminant is σ_s/(ΔQ). Here Δ is a product of the primes dividing N₀, and the F_f are the numerators of the quantities that were inverted; E itself is one of the F_f, so negative powers of E are allowed. In all runs ns ≤ 2.

**A.2 Algebraic independence.** *Let x be the coordinate function on an open interval of the edge. The map x ↦ x, E ↦ e^{i d(x)/24}, y ↦ 𝓛₀ from ℚ̄[x, E, y] to the analytic functions on the interval is injective, so it extends to ℚ̄(x, E, y) with values in the meromorphic functions.*

*Proof.* First, x and e^{i d(x)/24} are algebraically independent over ℂ when d is a non-constant rational function. Otherwise let Tⁿ + a_{n−1}Tⁿ⁻¹ + … + a₀ be the minimal polynomial of E over ℂ(x). Differentiating E^n + … + a₀ = 0 with E′ = (i d′/24)E and comparing with the minimal polynomial gives a₀′ = n·(i d′/24)·a₀. A logarithmic derivative a₀′/a₀ of a rational function has only simple poles with integer residues, while d′, the derivative of a rational function, has no residues; so a₀′/a₀ has no poles, a₀ is constant, and d′ = 0, a contradiction. Second, y = 𝓛₀ is a rational multiple of π. A polynomial relation Σ c_{ijk} xⁱEʲπᵏ = 0 with algebraic c_{ijk} gives Σ_k c_{ijk} πᵏ = 0 for all i, j by the first step, so all c_{ijk} are 0 because π is transcendental. ∎

Consequently a Taylor coefficient of the true analytic function vanishes identically on the edge if and only if the corresponding element of the field component through which the specialisation factors (with σ_s mapped to the branch of the name, which by (E′) is the same at all points where the name is used) is zero. Write s(e) for the true order at a general point of the edge of an entry e of the tables.

**A.3 Lemma N.** Let dgh be the bound for the weighted total degree of P recorded by the program (each σ_s carrying the weight deg(r_s)/2) and Λ_c the bound for log₂ of its length (sum of the absolute values of the coefficients; each σ_s carrying the length √L(r_s)). Let F be the field component of K′[σ₁, …, σ_ns] through which the specialisation factors, and let h = Σ_S c_S σ_S, S ⊆ {1, …, ns}, be a compared coefficient that is nonzero in F.

> **Lemma N.** *There is a nonzero polynomial G_h ∈ ℤ[ζ][x, E, y] with deg G_h ≤ 2^ns·dgh and log₂ L(G_h) ≤ 2^ns·Λ_c such that at every point at which all inverted quantities are nonzero, and for the signs of the σ_s that belong to the branches of the names: if the value of h is 0 modulo a prime ideal 𝔭 above an odd prime, then G_h(point) ≡ 0 mod 𝔭.*

Here "zero" and "nonzero" always mean the image under the quotient map φ: K′[σ₁, …, σ_ns] → F, never the formal element. Write F′ for the field component of the subalgebra K′[σ₂, …, σ_ns] through which φ restricted to that subalgebra factors, and φ′ for that restriction; F′ ⊆ F.

*Proof*, by induction on ns. For ns = 0 take G_h = P. For ns ≥ 1 write h = A + σ₁B with A, B in the subalgebra generated by σ₂, …, σ_ns; A, σ₁B obey the bounds dgh, Λ_c. Put W = A² − r₁B², again in that subalgebra, of weighted degree ≤ 2dgh and log-length ≤ 2Λ_c.
If φ′(W) ≠ 0, apply the induction hypothesis to W, with F′ in place of F, and take G_h = G_W; its bounds are 2^{ns−1}·2dgh and 2^{ns−1}·2Λ_c, and the value of h being 0 implies that the value of W = (A + σ₁B)(A − σ₁B) is 0, hence G_W ≡ 0.
If φ′(W) = 0, then, F′ being a field, φ(A) = φ(σ₁B) or φ(A) = −φ(σ₁B); since φ(h) ≠ 0, the first holds and φ(h) = 2φ(A) ≠ 0, so φ′(A) ≠ 0. Apply the induction hypothesis to A and take G_h = G_A; the value of h at the point is 2A(point), and 𝔭 lies above an odd prime, so the value of h being 0 implies that of A is 0, hence G_A ≡ 0. ∎

**The compatible assignment.** The program does not compute in F. It evaluates the representation of A.1 at the point, with some choice τ of a square root in 𝔽_{p²} for every σ_s; write ψ_τ for this evaluation. There is always a *compatible* τ, that is, one for which ψ_τ kills the kernel of φ, so that the value computed is the specialisation of the element of F. Indeed ker φ is generated by the relations σ_a − ε·g_a, for those radicands with r_a = g_a², and σ_aσ_b − ε·g, for those pairs with r_ar_b = g², with signs ε = ±1 and with g_a, g in the localisation of ℤ[ζ][x, E, y] at Δ and the F_f, which is a normal ring (in the mixed case, r_ar_b = g² with neither a square, the kernel is generated by σ_aσ_b − εg because r_a is invertible at the point); so these relations bring no further bad primes, and each of them maps to 0 under ψ_τ for a suitable choice of the square roots, which exists because no radicand is 0 at the point (a zero radicand stops the run, A.4). Finally the compatible τ differs from the τ actually used only by signs of the σ_s, that is, by an exchange of the two names of one or of both pairs of circles involved; so it belongs to the orbit O(e) of A.5, over which the acceptance rules quantify.

No assumption is made on whether a radicand, or a product of two, is a square in K′. (Both cases occur: on the 108 edges, of 6748 radicands 2505 are proved non-squares by a Legendre symbol −1 at a sample point, and the others show symbol +1 at every sample; `logs/squares.txt`.)

**A.4 Bookkeeping.** The program `certificate_deg.cpp` is `certificate.cpp` compiled for the field 𝔽_{p²} with, for every value, the bounds dgh and Λ_c of the representation of A.1, the list of factors F_f with multiplicities, the radicands σ_s, and a flag for coefficients that depend on truncated data. The rules are the usual ones: for a sum the degree is the maximum and the length the sum, after bringing both terms to a common denominator; for a product degrees and lengths add; an inverse makes its numerator a new factor F_f; a square root makes a new σ_s with weight half the degree and length the square root of the length of the radicand; E^n has degree |n| and length 1. An angle inverse is shared between two angles only if they have the same integers (n₁, n₂) in the same coefficient computation, which by A.1 means that the angles are equal in K′. The program stops (`INVERSE OF ZERO`, `SQRT OF ZERO`, `NESTED SQRT`, `ODD`, `LATTICE NOT UNIQUE`, …) if any inverted quantity or radicand is 0 at the point, so that every value is the true specialisation of its representation. A coefficient beyond the truncation of the Taylor series is marked and is treated as nonzero, so the order found can only be lowered. Each run reports D, the largest of 2^ns·dgh, and Λ, the largest of 2^ns·Λ_c (`DEGREPORT`).

For a pair of circles whose discriminant has odd order on the edge the coordinate of the two points carries, besides the square root of the shifted discriminant, the square root of the edge coordinate itself, and that factor is 0 on the whole edge. It is not a radicand in the sense of A.1, and the two points are not analytic in the edge coordinate; such a pair enters no table entry and no compared coefficient (A.5). The program therefore gives it its true value 0 on the edge and marks it, like a coefficient beyond the truncation; a compared coefficient that used it would be counted among the marked ones and treated as nonzero. In every recorded run the number of marked compared coefficients that use such a value is 0, and the number of these names is reported (`ODDNAMES`); on the charts 77 to 80 there are eight of them, the pairs of tangent circles at the point to which the edge is blown down, and on every other chart none.

**A.5 Runs and acceptance rules.** A run chooses, from `/dev/urandom`, a prime p ≡ 1 (mod 144) in [2⁶¹, 2⁶²) (a uniform number in the interval, rounded down to the class 1 mod 144 and rejected unless it is a prime; Miller–Rabin with the bases up to 37 is exact in this range), and independent uniform values of x, E and y in 𝔽_p. Every prime of the class is chosen with probability at most 1/(N_pr − 2), where N_pr is the number of these primes. The run reports for every entry e its order m(e), the index of the first coefficient that is nonzero modulo p, or a marked one.

For an entry e let O(e) be its *orbit*: e and the entries obtained by exchanging the two names (the two common points) of one or both pairs of circles involved; the mod-p run cannot tell which name is which. Let v(e) be the order from the interval run, the index of the first coefficient whose enclosure excludes 0 at a real point of the edge; by A.2 and (E′), v(e) ≥ s′(e) = min(s(e), 9). For discriminants, companions and chords there is no σ_s, and (E′) is not needed here; (E′) is deduced from their orders (Section 8.5). A stored order k(e) with 0 < k ≤ 8 is *accepted* only if, in each of R independent runs, one of the following holds:

- **(r1)** k(e) ≤ min over O(e) of m, and all these m are ≥ 0;
- **(r2)** v ≥ 0 and m ≥ 0 on O(e), Σ_{O(e)} v = Σ_{O(e)} min(m, 9), and k(e) ≤ v(e).

The cap 9 is the number of Taylor coefficients of the interval run; a run may carry more.

For the discriminants, their companions and the chords the program also asserts that the stored order equals v. A stored value 0 needs nothing, and a value above 8 is not used as an order (the equality is regarded as possible). Recorded result, with Taylor coefficients up to order 12 in T for the charts 61 to 69, and also in U for 62, 65 and 66, and up to order 8 otherwise (9 coefficients, as in the interval run): R = 4 runs for each of the 78 charts that have tables; 17.2 million positive entries, none rejected (`logs/summary.txt`). With coefficients only up to order 8 in U the charts 62, 65 and 66 would be rejected, because coefficients beyond the truncation count as nonzero; this is why more coefficients are used there. The recorded runs are a complete run of the check with the present programs. Not every run that was made is a recorded one: including earlier and test runs, every chart was run at most 100 times. A wrongly accepted entry needs the four recorded runs of its chart to fail for it (A.6, A.7); the probability that some four of at most 100 runs fail for a given entry is at most C(100, 4) = 3921225 < 2^{21.91} times the bound for four given runs. This holds although the programs changed between runs: each run draws fresh random values, so its probability of failing is bounded whatever the earlier runs gave, and only runs with the present programs are among the recorded ones. This factor is included in A.7. `check.py` exits with an error if it is given fewer run dumps than it expects, so that a chart whose runs did not finish cannot be reported as "nothing rejected" (`logs/check_no_runs.txt`). As a test of the rules, on five charts of different kinds one stored order was raised by one at 60 places, one at a time; every modified table was rejected and the unmodified ones accepted (`logs/planted.txt`, `logs/planted_77_80.txt`). On the charts 77 and 80 the test was repeated with the equality assertion for the discriminants switched off, so that the four runs alone had to reject; they did (`logs/planted_noassert_77_80.txt`).

**A.6 Bad events.** Call a run *clean* for e if none of the following polynomials vanishes at its point modulo 𝔭, a prime ideal of ℤ[ζ] above p:

1. the polynomials G_h of Lemma N for the coefficient of order s at the at most 4 elements of O(e);
2. the same for the orders of the discriminants, companions and chords of the names of e (at most 6), which fix the shape of the expressions;
3. the numerator of any angle that is nonzero in K′ but 0 at the point (then the program would take the branch for a zero angle); there are at most 160 angles in a run, and this event concerns the run, not the entry.

*In a clean run, m(g e′) ≤ s(e′) for the compatible assignment g of A.3, which lies in O(e), and for every e′ ∈ O(e).* Indeed the coefficients of order below s are zero in F, hence their values vanish modulo 𝔭 (all denominators are nonzero at the point), and the coefficient of order s is nonzero modulo 𝔭 by Lemma N; a marked coefficient can only stop the count earlier. Then (r1) gives k(e) ≤ min_{O(e)} m ≤ m(ge) ≤ s(e). For (r2) note that min(m(ge′), 9) ≤ s′(e′) for e′ ∈ O(e), and g permutes O(e), so Σ_O min(m, 9) ≤ Σ_O s′ ≤ Σ_O v = Σ_O min(m, 9); hence v = s′ on O(e) and k(e) ≤ v(e) = s′(e) ≤ s(e). *So a wrongly accepted entry needs all R runs to be unclean for it.*

**A.7 The bound.** Let G be a nonzero polynomial over ℤ[ζ] of degree ≤ D and log₂ length ≤ Λ. In one run:

- *G reduces to 0 modulo 𝔭.* Take a nonzero coefficient a ∈ ℤ[ζ]. Then p divides the norm N(a), and |N(a)| ≤ L(G)^48 since every conjugate of a has absolute value at most L(G) and [ℚ(ζ):ℚ] = 48. A number of absolute value ≤ 2^{48Λ} has at most 48Λ/61 prime factors ≥ 2⁶¹. So the probability is at most (48Λ/61)/(N_pr − 2).
- *G reduces to a nonzero polynomial that vanishes at the point.* By the Schwartz–Zippel lemma the probability is at most D/p for a uniform point; the residues of `/dev/urandom` modulo p are uniform up to a factor ⌈2⁶⁴/p⌉/(2⁶⁴/p) < 1.25. So at most 1.25·D/2⁶¹.

Hence one polynomial spoils a run with probability at most ε₁ = 1.25·D/2⁶¹ + 48Λ/(61(N_pr − 2)), with D, Λ the largest values reported for the chart. (D and Λ do not depend on the random choices, except in a run in which an angle, or an order of a discriminant, companion or chord, is found wrongly. In the recorded runs the four values of each chart are equal, so if they were not the true ones all four runs would be spoiled in this way.) A positive entry is unclean in a run with probability at most 10ε₁ (events 1 and 2), and a run is spoiled by event 3 with probability at most 160ε₁. So a given run fails for a given entry, in one way or the other, with probability at most 170ε₁, and the runs are independent. A wrongly accepted entry needs all R runs to fail for it, in any combination of the two ways, so

 P(some accepted order of the chart exceeds the true one) ≤ (#positive entries)·(170ε₁)^R,

and the probability for the whole table is at most the sum over the charts. (Splitting the R runs into the t spoiled by an angle and the R − t unclean for the entry gives the sharper bound Σ_t C(R,t)·(160ε₁)^t·min(1, #positive·(10ε₁)^{R−t}), which `summarize.py` prints as well.)

*The number of primes.* By M. A. Bennett, G. Martin, K. O'Bryant and A. Rechnitzer, *Explicit bounds for primes in arithmetic progressions*, Illinois J. Math. 62 (2018), Corollary 1.6: *let 1 ≤ q ≤ 1200 be an integer, and let a be an integer that is coprime to q. For all x ≥ 50q²:*

 x/(φ(q) log x) < π(x; q, a) < x/(φ(q) log x)·(1 + 5/(2 log x)).

Take q = 144, a = 1, φ(q) = 48; then 50q² = 1036800, which is far below 2⁶¹. With x₁ = 2⁶¹ and x₂ = 2⁶² the lower bound at x₂ is x₂/(48 log x₂) = 2.23563…·10¹⁵ and the upper bound at x₁ is x₁/(48 log x₁)·(1 + 5/(2 log x₁)) = 1.20332…·10¹⁵, the second factor being 1.0591…. Hence the number of primes p ≡ 1 (mod 144) in [2⁶¹, 2⁶²) is

 N_pr ≥ 2.2356·10¹⁵ − 1.2034·10¹⁵ > 1.032·10¹⁵ > 2^{49.87} > 2⁴⁹.

*Arithmetic.* The reported maxima are D ≤ 15624, Λ ≤ 5787 and at most 639228 positive entries per chart, with 17.2 million positive entries in all. With R = 4 and N_pr − 2 ≥ 2^{49.87}, the sum over the 78 charts for four given runs of each chart is at most 2^{−101.29}, and 2^{−103.50} in the sharper form (`summarize.py`, `logs/summary.txt`; the file also gives the sum for several other values of N_pr; N_pr ≥ 2^{44.6} would give 2^{−80} for this sum). This has to be multiplied by the factor C(100, 4) = 3921225 < 2^{21.91} of A.5 for the repeated runs (the last line of `logs/summary.txt`):

 plain form: 2^{−101.29} · 2^{21.91} = 2^{−79.38};
 sharper form: 2^{−103.50} · 2^{21.91} = 2^{−81.59} < 2^{−81.5}.

So the plain form alone does not reach 2⁻⁸⁰; the sharper form does, with a margin of 1.5 in the exponent (it would reach 2⁻⁸⁰ for N_pr ≥ 2^{49.5}). The probability that the verification accepts a table with a stored order above the true one is therefore at most 2^{−81.5} < 2⁻⁸⁰.

**A.8 What this does not cover.** The bound is a statement about the random choices of the program, assuming that `/dev/urandom` supplies independent uniform bits and that the programs and the compiler work as written; the bookkeeping of `certificate_deg.cpp` (A.4) has been tested against a computer algebra system on random expressions, but not checked line by line. (E′) is used in A.2 for the choice of the branch and in v ≥ s′ for the differences; it is proved in Section 8.5 from the orders of the discriminants.

# Any 30 points of the plane contain four with six different distances: a computer-assisted proof with one randomised step

Nikhil Kadalge

Worked out with the help of an AI assistant. Not peer reviewed; no human expert has read it yet.

## Abstract

Let f₂(4) be the least m such that any m distinct points of the plane contain four points whose six pairwise distances are all different. We give a computer-assisted proof that f₂(4) ≤ 30. One step is randomised: certain stored orders of vanishing are verified by evaluation at random points modulo random primes, and we prove that this verification accepts a wrong order with probability at most 2⁻⁸⁰ (Appendix A). So the result is a proof up to an error probability of at most 2⁻⁸⁰, and up to the correct running of the programs. Arguments by hand reduce the statement to finitely many claims, each checked by programs that accompany the paper. These parts rest on a single program: the main part of Claim C9, with the randomised verification and the statement (E′) belonging to it, and Claim C10 for 0.523598 < t < 0.523599. Claim C10 uses ordinary floating-point arithmetic; every comparison on which it depends is padded by 10⁻⁷, and the rounding error is estimated, not bounded by a proof. The proof has not been read by a human expert. The regular 11-gon with its centre gives f₂(4) ≥ 13.

## 1. Statement, background and credit

**Theorem 1** (computer-assisted). Any 30 distinct points of the plane contain four whose six pairwise distances are all different.

The proof uses the programs listed in Section 9. One of their results, the statement (O) of Section 7.5 (finitely many stored orders of vanishing are not larger than the true ones), is verified by a randomised computation; Appendix A proves that this computation accepts tables in which (O) fails with probability at most 2⁻⁸⁰. All other computations are deterministic. (O), and the statement (E′) deduced from it by an interval computation, are used only for Claim C9, and through it in Lemma 22, Proposition 23 and Theorem 1. So Theorem 1 is proved up to an error probability of at most 2⁻⁸⁰ in the random choices and up to the correct running of the programs.

Call a set S of points of the plane *tame* if among any four distinct points of S two of the six pairwise distances are equal. Every subset of a tame set is tame, and sets with at most three points are tame. The conclusion of Theorem 1 is equivalent to: *every tame set has at most 29 points.* An infinite tame set would contain a tame set of 30 points, so finite sets suffice. *From now on all tame sets are finite.*

Write f₂(4) for the least m such that any m distinct points of the plane contain four points whose six pairwise distances are all different. Theorem 1 says f₂(4) ≤ 30.

**Lower bound.** The regular 11-gon together with its centre is tame. Four vertices of the polygon determine at most 5 different distances, because the 11-gon has only 5 chord lengths; three vertices and the centre repeat the radius. So f₂(4) ≥ 13.

**Earlier work.** The question belongs to Erdős problem 1088. The analogous number for three points is f₂(3) = 7, a result that goes back to Erdős and Kelly; we do not use it, but prove the weaker f₂(3) ≤ 8 (Lemma 16). We know of no published value for four points. Yitzchak Shmalo, *Structural bounds and exact cube certificates for rainbow distances* (repository github.com/yspennstate/rainbow-distance-cube-certificates, Zenodo record 24733737), proved R₂(4) ≤ 280, in the present notation f₂(4) ≤ 280. His proof uses the same covering idea as this paper: once three points with three different mutual distances are fixed, all other points of a tame set lie on a short list of perpendicular bisectors and circles. What is added here is a set of strong bounds on how many points of a large tame set one line or one short arc can carry, and a careful choice of the three points.

**Order of the argument.** Suppose S is tame and has exactly 30 points. The implications run in one direction only; each line uses only the lines before it.

1. No line contains five points of S, since otherwise |S| ≤ 29 (Lemma 7).
2. No open semicircle contains six points of S, since otherwise |S| ≤ 23 (Lemma 8).
3. By 1, the hypothesis of Lemma 9 holds. No line contains four points of S, since otherwise |S| ≤ 24.
4. By 1 and 2, the hypotheses of Lemma 10 hold. No open semicircle centred at a point of S contains five points of S, since otherwise |S| ≤ 29 (Lemma 10, symmetric position) or |S| ≤ 25 (Lemma 11, asymmetric position).
5. By 3 and 4, the hypotheses of Section 7 hold: at most 3 points on a line, at most 4 on an open semicircle centred at a point of S. No open semicircle centred at a point of S contains four points of S, since otherwise |S| ≤ 29 (Proposition 23; this step uses (O) and (E′)).
6. By 3 and 5, a line contains at most 3 points of S, and so does an open semicircle centred at a point of S. Then |S| ≤ 29 by one application of the covering principle (Proposition 24). This is a contradiction.

The caps in 1–5 are statements about a tame set with at least 30 points. They are false for small tame sets and are never used outside this hypothesis.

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

**Lemma 3 (independence).** Let p₁, …, be points of the unit circle.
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

**Lemma 7.** If S is tame and some line contains at least five points of S, then |S| ≤ 29.

*Proof (computer-assisted).* Let ℓ be the line. By Lemma 4, |S ∩ ℓ| is 5 or 6. Each z ∈ S∖ℓ gives a pair (u, s) satisfying, for every scalene triple of P = S ∩ ℓ, a condition serving it. By Lemma 6 z satisfies two different conditions; being consistent they are independent, so (u, s) is determined by them.

> **Claim C2.** The number of pairs (u, s) that satisfy a condition for every scalene triple of P is
> (i) at most 7 with s > u², for each of the five asymmetric sets;
> (ii) at most 12 (pairs with s ≤ u², in particular the points of P themselves, included) for {−1, −r, 0, r, 1} with 0 < r < 1, r ≠ 1/2, 1/3;
> (iii) 7 with s > u² for r = 1/3;
> (iv) 22 with s > u² for r = 1/2, that is P = {0,1,2,3,4}; among the 44 points obtained, a set of pairwise compatible points has at most 6 elements;
> (v) 4 with s > u² for P = {0,1,2,3,4,5}; among the 8 points obtained, a set of pairwise compatible points has at most 2 elements.
> *Programs:* `2_five_on_line/first/` (`line5.py`, `symmetric_family.py`, `equal_spacing_clique.py`) and, independently, `2_five_on_line/second/` (`line_ref.py`, `line_clique.py`). Arithmetic is exact in ℚ, ℚ(r) and ℚ[r]/(f); the special r are roots of 167 (first) or 173 (second) irreducible polynomials of degree at most 3. In the first program the generic case of (ii) is computed at the single rational number r = 1000003/3141592, which is not a root of any of the 167 polynomials; by the finite reduction of Section 2 the result holds for every r that is not a root. The second program computes over ℚ(r); it finds at most 7 pairs off the line in (ii).

Each pair with s > u² gives two points. If |S ∩ ℓ| = 5, then |S| ≤ 5 + 2·12 = 29 in case (ii), at most 5 + 14 = 19 in cases (i) and (iii), and at most 5 + 6 = 11 in case (iv). If |S ∩ ℓ| = 6, then |S| ≤ 6 + 2 = 8. (A set of pairwise compatible points need not form a tame set with P; compatibility is used only for an upper bound.) ∎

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

> **Claim C4.** For t ≠ 1/3 in family (A), let V(t) be the set of points z ∉ ℓ, not on the axis u = 0, satisfying a condition for each of the four triples. A set of pairwise compatible points of V(t) has at most 8 elements. For t ≠ 1/4, 1/3, 1/2, 2/3 in family (B), with V(t) defined in the same way without an axis, the bound is 6.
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

**Lemma 10 (symmetric five-point arcs).** Let S be tame. Suppose that no line contains five points of S and no open semicircle centred at a point of S contains six points of S. Let O ∈ S, and let S contain five points of a circle about O at angles −a, −b, 0, b, a with 0 < b < a < 90°. Then |S| ≤ 29.

*Proof (computer-assisted).* Let the circle be the unit circle, call the five points P₋ₐ, P₋_b, P₀, P_b, Pₐ, and call the line OP₀ the *axis*. Let N be the number of points of S that lie neither on the unit circle nor on the axis.

*Step 1: |S| ≤ 13 + N.* Choose a diameter of the unit circle whose ends are not in S. It cuts the circle into two open semicircles centred at O ∈ S, each with at most 5 points of S. So at most 10 points of S are on the circle, P₀ among them. The axis contains at most 4 points of S, two of which are O and P₀, so it adds O and at most 2 more points. The total is at most 10 + 1 + 2 + N.

*Step 2: conditions.* The angular differences of the five points are b, a, a−b, a+b, 2b, 2a, all less than 180°. Two of them coincide only if a = 2b (then a − b = b and a = 2b) or a = 3b (then a − b = 2b). Let z be a point counted by N. Then z ≠ O and z is not on bis(P₋ₐ, Pₐ) = bis(P₋_b, P_b), which is the axis. All bisectors pass through O, so z lies on at most one bisector, and on at most one circle about each of the five points.

Bisectors of two pairs coincide iff the sums of the angles agree. The sums are ±(a+b), ±a, ±b, ±(a−b) and, for the two axis pairs, 0; all are in (−180°, 180°). Two different pairs, not both axis pairs, have equal sums only if a − b = b, that is a = 2b. The same equality of sums expresses that two chords are parallel. So Lemma 3(b) gives: *if a ≠ 2b, the bisector condition of Pᵢ, Pⱼ (not an axis pair) and circles about Pₖ, Pₗ are independent, unless {k, l} = {i, j}.*

*Step 3: a ≠ 2b, a ≠ 3b.* The scalene triples are the eight triples other than {P₋ₐ, P₀, Pₐ} and {P₋_b, P₀, P_b}. The set of conditions satisfied by z contains a minimal *system* serving all eight.

Every system contains three independent conditions. Indeed, a finite enumeration shows that no two conditions suffice (Claim C6(i)). If there is no bisector, there are three circles with different centres, and Lemma 3(a) applies. If there is a bisector of Pᵢ, Pⱼ, there are at least two circles; if the only ones are those about Pᵢ and Pⱼ, then the triple formed by the other three points is not served, so it is not scalene, so {i, j} is an axis pair, which is excluded. Otherwise there are circles about two points Pₖ, Pₗ with {k, l} ≠ {i, j}, and Step 2 applies.

So for each system z is a rational function of A = e^{ia}, B = e^{ib}, with a denominator that vanishes nowhere in the range off a = 2b, and the existence of z requires the vanishing of one polynomial in A, B from U = z z̄ + 1 and one from each further condition.

> **Claim C6.** (i) Each system has at least three conditions; there are 1184 systems in the enumeration of the first program. (ii) For 12 of them all these polynomials vanish identically, and the 12 points obtained lie on the unit circle or the axis. (iii) At every (a, b) with 0 < b < a < 90°, a ≠ 2b, 3b, the number of different points z off the unit circle and the axis obtained from all systems is at most 16.
> *Programs:* (first) `5_symmetric_arc/first/names.py`, `curves.py`, `cand.py`, `count_exact.py`; (second, independent) `5_symmetric_arc/second/systems.py`, `curves.py`, `weights.py`, `boxes.py`, `corner.py`.

*How (iii) is checked, first program.* The polynomials have, besides the special curves a = 2b and a = 3b, 115 irreducible factors to consider and 19 which have no zero in the range. The latter are A, B, A−1, B−1, A+1, B+1, A−B, AB−1, AB+1, A²+B, A+B², A³−B, A²−B, A³B−1, AB³−1, A²B−1, AB²−1, A²+A+1, B²+B+1. Indeed |A| = |B| = 1, and with 0 < b < a < 90° the quantities a, b, a−b, 2a−b, a+b, 2a+b, a+2b, 3a−b, 3a+b, a+3b are strictly between 0° and 360°, a+b < 180°, 0 < 2a−b < 180° and −90° < 2b−a < 90°, while a, b < 120°; these inequalities exclude the factors in turn. On each of the 115 curves there are at most 6 different points z, equality being tested by division modulo the curve. All points where two of the curves meet, or where a system with at least four conditions has an isolated solution, are enclosed by resultants and certified root balls: 996 candidates. At each of them the numbers of points over all curves and isolated systems not excluded by ball arithmetic are added. The sum is at most 10 at 983 candidates, and at most 12 at the 13 remaining ones, whose enclosures meet a = 2b or a = 3b. So the first program gives N ≤ 12.

*Second program.* With s = tan(a/2), t = tan(b/2) the polynomials, divided by the lowest power of s, are bounded on boxes of the parameter square 0 ≤ s ≤ 1, 0 ≤ t/s ≤ 1 by Bernstein coefficients. For each box the numbers of points on all curves that may meet it, and the isolated systems that may be solvable in it, are added. The sum is at most 16 except in boxes at the two limit points (a, b) → (60°, 0°) and (60°, 60°), which are treated by a separate blow-up, again with the bound 16. This confirms (iii) as stated, in double precision with tolerance 10⁻¹¹; the rigorous program is the first one. The first program gives the stronger bound 12, the second one 16. We state and use only 16, because this is what both programs support and it is enough.

Hence N ≤ 16 and |S| ≤ 29 in this case.

*Step 4: a = 2b and a = 3b.* Now one parameter b is left, 0 < b < 45° or 0 < b < 30°. The scalene triples are determined anew, with equal differences identified; the pattern is {0,1,2,3,4} for a = 2b and, in units of b, {−3,−1,0,1,3} for a = 3b. If z is on a bisector, the circles (Pᵢ, g) and (Pⱼ, g) about two points interchanged by it are the same condition for z; in this step a system contains at most one of them. With this convention some minimal systems consist of only two conditions; they are independent and have at most two solutions each (Lemma 3(c)). A point z that satisfies no two-condition system satisfies a minimal system with at least three conditions. The exact programs check that such a system contains three independent conditions and, unless its solution lies on the circle or the axis for every b, is solvable only at finitely many b.

> **Claim C7.** (i) a = 2b: for every b, among the points z off the circle and the axis given by two-condition systems, pairwise compatible ones number at most 14 (compatibility with respect to the five points); the systems with at least three conditions give further points only at 27 values of b, at most 8 at each; and at every b the sum of the two bounds is at most 16.
> (ii) a = 3b: the corresponding sum is at most 11 for every b.
> *Programs:* `5_symmetric_arc/first/extras.py` (exact) and `ap_balls.py` (certified ball arithmetic over 4000 intervals of b, in coordinates divided by b, so that b → 0 is covered by an ordinary interval); this gives 16 and 11. The program `ap.py` does the same in padded double precision, with the same maxima. Independently, `5_symmetric_arc/second/line.py` (exact) and `clique.py` (padded double precision over 1000 intervals) give 16 and 8.

So N ≤ 16 for a = 2b and N ≤ 11 for a = 3b, and |S| ≤ 13 + 16 = 29 in all cases. ∎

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

**Lemma 16 (three points).** Let M be a finite set of points of the plane such that every three points of M repeat a distance; the three points may be collinear. Then |M| ≤ 7.

*Proof.* We first note two small facts. A line contains at most three points of M: three points on a line repeat a distance only if they are equally spaced, and if a < b < c < d were on a line, then b would be the midpoint of a, c and of a, d. The same holds for an open semicircle, by the monotonicity of chords used in Lemma 5; so an open semicircle contains at most three points of M, and three of them are equally spaced.

Let |M| ≥ 2, let D be the largest distance in M and |ab| = D with a, b ∈ M. For any other p ∈ M the triple {a, b, p} repeats a distance, so p is on the line β = bis(a, b), or a D-neighbour of a, or a D-neighbour of b. On β there are at most 3 points of M. Let A′ be the set of D-neighbours of a different from b and not on β, and B′ the set of D-neighbours of b different from a and not on β. By Lemma 12(c) the D-neighbours of a are in an arc of at most 60°, so there are at most three of them, b included; hence |A′| ≤ 2, and |B′| ≤ 2 likewise. Now |M| ≤ 2 + 3 + |A′| + |B′|.

We show: *if |A′| = 2, then B′ is empty.* By symmetry the same holds with a and b exchanged, so |A′| + |B′| ≤ 2 and |M| ≤ 7.

Let |A′| = 2 and suppose w ∈ B′. The D-neighbours of a are b and the two points of A′, equally spaced on an arc of at most 60°. As b has the D-neighbour w ≠ a, b is not the middle one, by Lemma 13. Let x be the middle one; by Lemma 13 a is its only D-neighbour. Take D = 1, a = 0, b = 1 and x = e^{iθ}; then 0 < 2θ ≤ 60°. The D-edges ax and bw have no common end, since x ≠ w. By Lemma 12(b) they cross, so w is on the same side of the line ab as x, and w = 1 − e^{−iφ} with 0 < φ ≤ 60°; here φ ≠ 60°, as w is not on β.

In {a, x, w} we have |ax| = 1, |aw| = 2 sin(φ/2) < 1 and |xw| < 1, so |xw| = |aw|. In {b, x, w} we have |bw| = 1, |bx| = 2 sin(θ/2) < 1 and |xw| < 1, so |xw| = |bx|. Hence φ = θ, x = (cos θ, sin θ), w = (1 − cos θ, sin θ) and |xw| = 2cos θ − 1 ≥ √3 − 1 > 0.73. But |xw| = 2 sin(θ/2) ≤ 2 sin 15° < 0.52, a contradiction. ∎

*Remark.* The true maximum is 6, attained by a regular pentagon with its centre. This is not used.

## 7. Four points on a short arc

Throughout this section S is a finite tame set such that

(H) every line contains at most 3 points of S, and every open semicircle centred at a point of S contains at most 4 points of S;

and O ∈ S, p₁, p₂, p₃, p₄ ∈ S are points of a circle about O, in this order on an open semicircle. We take O = 0 and the radius 1, and denote by 𝓛 ∈ (0, π) the angle from p₁ to p₄. We shall show |S| ≤ 29.

**Lemma 17 (reduction).** Let Z be the set of points z ∈ S∖{O} that are not on the unit circle and not on any bisector of two of the points pᵢ. Let β be the number of different bisectors of the six pairs. Then |S| ≤ 9 + 2β + |Z|. If z ∈ Z and {pᵢ, pⱼ, p_k} is scalene, then one of |zpᵢ|, |zpⱼ|, |zp_k| is equal to one of the distances |pᵢpⱼ|, |pⱼp_k|, |pᵢp_k|.

*Proof.* Choose a diameter of the unit circle whose ends are not in S. It gives two open semicircles centred at O ∈ S with at most 4 points of S each. So at most 8 points of S are on the unit circle. Every bisector of two points pᵢ passes through O, so by (H) it contains at most 2 more points of S. Together with O this gives the first statement. For the second one, two of the six distances of {z, pᵢ, pⱼ, p_k} are equal. The three distances between the p's are different, and |zpᵢ| = |zpⱼ| is excluded because z is on no bisector. ∎

### 7.1 Very short arcs

**Lemma 18.** If 𝓛 < 2 arcsin(1/8) = 0.2506…, then |Z| ≤ 8 and |S| ≤ 29.

*Proof.* Put c = |p₁p₄| = 2 sin(𝓛/2) < 1/4, the largest of the six chords.

*Step 1: size.* Some triple is scalene. On a short arc |pᵢp_k| is strictly the largest distance of pᵢ, pⱼ, p_k, i < j < k. If {p₁,p₂,p₃} and {p₁,p₂,p₄} both repeated a distance, then |p₂p₃| = |p₁p₂| = |p₂p₄| > |p₂p₃|, which is absurd. Fix a scalene triple. For z ∈ Z Lemma 17 gives an index m with |zp_m| ≤ c. So |zpᵢ| ≤ 2c for all i, and |z| ≥ 1 − c. For z, z′ ∈ Z with indices m, n we get |zz′| ≤ |zp_m| + |p_mp_n| + |p_nz′| ≤ 3c. As c < 1/4, 1 − c > 3/4 > 3c. So each of |z|, |z′|, 1 is larger than each of |zz′|, |zpᵢ|, |z′pᵢ|.

*Step 2: mirror images.* Let z, z′ ∈ Z with |z| ≠ |z′|. For each i the set {O, z, z′, pᵢ} repeats a distance. The numbers |z|, |z′|, |Opᵢ| = 1 are different, and larger than the other three. So |zpᵢ| = |z′pᵢ|, or |zpᵢ| = |zz′|, or |z′pᵢ| = |zz′|. The four numbers |zpᵢ| are different, since z is on no bisector; so the second equation holds for at most one i, and likewise the third. The first one says pᵢ ∈ bis(z, z′), and this line meets the unit circle in at most two points. As there are four indices, exactly two of the p's lie on bis(z, z′). So z′ is the mirror image of z in one of the six lines pᵢpⱼ.

*Step 3: counting.* Divide Z into classes according to |z|. All of Z is in the disc of radius 2c < 1/2 about p₁, which is seen from O in an angle of 2 arcsin(2c) < 60°. So a class is contained in an open semicircle centred at O and has at most 4 points. By Step 2 the points outside the class of z are among six mirror images of z. So |Z| ≤ n + 6 for the size n of every class. If there are at most two classes, |Z| ≤ 8. Let there be at least three, and let n be the smallest size. Then 3n ≤ |Z| ≤ n + 6, so n ≤ 3. If n ≤ 2, |Z| ≤ 8. If n = 3, then |Z| = 9 and all classes have 3 points. Then each z ∈ Z has six points outside its class, so all six mirror images of z are in Z. Hence Z is invariant under the reflections in the six lines pᵢpⱼ, and its centroid is on all these lines. But p₁p₂ and p₁p₃ meet only in p₁, which is not on p₂p₃, a contradiction. So |Z| ≤ 8.

By Lemma 17 with β ≤ 6, |S| ≤ 9 + 12 + 8 = 29. ∎

### 7.2 The shapes

**Lemma 19.** After a rotation, and possibly a reflection, the angular positions of p₁, …, p₄ are 𝓛 times one of the following.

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

### 7.3 Shapes with a rigid ratio

**Lemma 20.** Let the four points be e^{ikt}, k ∈ T, with T = {0,1,2,3}, 0 < 3t < π, or T = {0,1,2,4}, 0 < 4t < π. Then |S| ≤ 29.

Write p_k = e^{ikt} for k ∈ T, now with k ∈ T as index, cₙ = 2 sin(nt/2) for the chord of n steps, and (a, n) for the circle with centre p_a and radius cₙ. Let B = {O} ∪ {p_k : k ∈ T}. No three points of B are collinear, because the arc is shorter than a semicircle.

*Step 1: curves.* The scalene triples of T are {0,1,3}, {0,2,3}, respectively {0,1,4}, {1,2,4}. Every z ∈ S∖B satisfies a condition for each of them (Lemma 2). A condition that serves both is one of these: the bisector of p₀, p₃ and the circles (0,n), (3,n) with n = 1, 2, 3; respectively the bisector of p₁, p₄ and the circles (1,1), (1,3), (4,1), (4,3). We call the bisector the *axis*. No p_k is on the axis: its directions are 3t/2, respectively 5t/2, modulo 180°, and no k ∈ T satisfies kt ≡ 3t/2 or 5t/2 modulo 180°, because |k − 3/2|t ≤ 3t/2 < 90°, respectively |k − 5/2|t ≤ 5t/2 < 180°, and the difference is not 0. As O is on the axis, the axis contains O and at most two points of S∖B. A point z ∈ S∖B off the axis satisfies one condition for each triple. They are not both bisectors, since two different bisectors meet only in O. So z lies on one of the circles about a point of a scalene triple with radius a chord of this triple. These are the 12 circles (a, n), 0 ≤ a ≤ 3, 1 ≤ n ≤ 3 for T = {0,1,2,3}, and the 14 circles (0;1,3,4), (1;1,2,3,4), (2;1,2,3), (4;1,2,3,4) for T = {0,1,2,4}. If the circle does not serve the other triple, z satisfies a second condition, which serves it.

Let 𝒩 be the set of points of S∖{O} off the axis at distance less than 0.05 from O, and 𝒦 the set of points of S∖B off the axis at distance at least 0.05 from O. Then

 (1) |S| ≤ 5 + 2 + |𝒩| + |𝒦|.

*Step 2: points near O.* We show |𝒩| ≤ 6 if T = {0,1,2,4}, or if T = {0,1,2,3} and t ≤ 1.0138.

If 𝒩 is not empty, a circle (a, n) comes closer than 0.05 to O, so |cₙ − 1| < 0.05 for some n ≤ 3, respectively n ≤ 4. For T = {0,1,2,4} we have t < π/4, so c₁ < 0.77, and |cₙ − 1| < 0.05 for n = 2, 3 or 4 implies t < 0.56. So every line p_ip_j has distance cos((j−i)t/2) ≥ cos 1.12 > 0.05 from O. For T = {0,1,2,3} and t ≤ 1.0138 this distance is at least cos(1.5207) > 0.05.

Let M consist of O and of all points of S at distance less than 0.05 from O, the axis included. Let X be a set of three points of M. We claim that X repeats a distance. Suppose not. For each k ∈ T the set X ∪ {p_k} repeats a distance. Its three distances inside X are less than 0.1 and different, and the other three are more than 0.95. So p_k is on the bisector of two points of X. There are three such bisectors and four points p_k, so two of these are on the same bisector, which is then the line p_ip_j. This line contains the midpoint of two points of X, which is at distance less than 0.05 from O, a contradiction. So the claim holds, and |M| ≤ 7 by Lemma 16. As O ∈ M ∖ 𝒩, |𝒩| ≤ 6.

*Step 3: points far from O.*

> **Claim C10.** |𝒦| ≤ 16 for T = {0,1,2,3}, 0 ≤ t ≤ 1.0471976 (this is more than π/3), and for T = {0,1,2,4}, 0 ≤ t ≤ 0.7853982 (more than π/4).
> *Program:* `9_rigid_ratios/first/cells.cpp`. *Second program:* `9_rigid_ratios/second/cells2.cpp`, which shares no code with the first, gives |𝒦| ≤ 16 for T = {0,1,2,4} on [0.0625, 0.7853982]; and for T = {0,1,2,3} it gives |𝒦| ≤ 16 on [0.0833, 0.523598], [0.523599, 0.88] and [0.92, 1.0138], |𝒦| ≤ 22 on [0.88, 0.92] and |𝒦| ≤ 18 on [1.0138, 1.0471976].

The method is this. The circles are cut into arcs (*cells*) and the t-range into intervals. For a cell and an interval of t all distances are enclosed by first-order expressions in t and in the position on the cell, with a bound for the second-order error; lengths are divided by c₁, so that t = 0 is an ordinary value. A cell is discarded if its points are certainly closer than 0.05 to O, or certainly do not satisfy the second condition of Step 1. Two cells are joined unless they certainly contain no two different points z, z′ of S. The test for this is as follows.

(i) For all x, y ∈ B, x ≠ y, the set {z, z′, x, y} repeats a distance. Let E = {x ∈ B : |zx| = |z′x|}. The points of E are on bis(z, z′), so |E| ≤ 2, and if |E| = 2, then z′ is the mirror image of z in the line through the two points of E. So two cells are joined only if there is a set E with these properties, all equalities being possible within the enclosures, that contains x or y for each pair x, y for which no other equality in {z, z′, x, y} is possible.

(ii) Equalities on a circle (a, n) are decided by angles where this can be done exactly. Two points of (a, n) are equidistant from x iff the mean of their directions from p_a is the direction of x modulo 180°. The points z of (a, n) with |z| = 1 are e^{i(a±n)t}. If p_j is on (a, n), the only points z of (a, n) with |zp_k| = |p_jp_k| are p_j and its mirror image in the line p_ap_k.

Each cell gets a weight, an upper bound for the number of points of S in it. The weight is 1 if by the test (i) it cannot contain two points of S. It is 2 if two such points must be mirror images in one fixed line through the centre; then there cannot be three. Otherwise it is 4, which is correct by (H), as the cell is shorter than a semicircle and its centre is in S. There is one exception, which gives weight 2:

(iii) Let T = {0,1,2,3}, t ≥ 0.3, and let a cell of length at most 0.05 on (0,2), for t in an interval of length at most 0.05, contain p₂ for some t of the interval. Then S contains at most two points of the cell different from p₂. The same holds for (3,2) and p₁, by reflection. *Proof.* Let z, z′ be two such points and let φ, φ′ be their angles from p₂, seen from p₀, positive on the side of p₃; |φ|, |φ′| ≤ 0.1. In {z, z′, p₁, p₃} we have |p₁p₃| = c₂ ≥ 1.73 c₁, and |zp₂| ≤ 0.1c₂ ≤ 0.2c₁, so that the distances of z and z′ from p₁ and p₃ are between 0.8c₁ and 1.2c₁, while |zz′| ≤ 0.05c₂ ≤ 0.1c₁. So two of the four middle distances are equal. The directions of p₁ and p₃ from p₀ make the angle t/2 ≥ 0.15 with that of p₂, on different sides. So |zp₁| is strictly increasing in φ and |zp₃| strictly decreasing, and for φ = 0 both are c₁. Therefore |zp₁| ≠ |z′p₁|, |zp₃| ≠ |z′p₃|, and |zp₁| = |zp₃| would give φ = 0. There remain |zp₁| = |z′p₃| and |z′p₁| = |zp₃|, and in both cases φ and φ′ have different signs. So no two points of S in the cell are on the same side of p₂. ∎

The second program uses the test (i) and the weights 1, 2 and 4 above, but not the exception (iii). Cells on one circle that lie together in an arc shorter than a semicircle are counted with at most 4 points in all, by (H). In addition it uses three caps, each proved by hand.
(a) If the cells lie in an arc A of a circle about p_a, of angular length at most 0.05, and some x ∈ B has distance to every point of A larger than the length of A and its direction from p_a is not that of a point of A modulo 180°, then A contains at most 3 points of S. Indeed, |zx| is strictly monotone for z moving along A, so the points of A have different distances from x, and each of these is larger than every chord of A. Hence for three points of S ∩ A the set of them and x repeats a distance only among the three chords, so the middle point is at equal arc length from the other two. If z₁, z₂, z₃, z₄ ∈ S ∩ A in this order, the triples z₁z₂z₃ and z₁z₂z₄ give z₃ = z₄, a contradiction.
(b) If the cells lie in a disc D and the points of B whose distance from D exceeds the diameter of D are not contained in any three lines meeting D, then |S ∩ D| ≤ 7. Indeed, for three points of S ∩ D the three bisectors of their pairs meet D, so one of those points x of B is on none of them; then the three distances from x are different and larger than the mutual distances, and the three points repeat a distance among themselves. Lemma 16 gives |S ∩ D| ≤ 7. (The program asks for more than this: it uses only points of B whose distance from the centre of D is at least four times the radius, and t ≥ 0.1.)
(c) For T = {0,1,2,4} a point e^{iJt} with 0 < J < 4, J ≠ 1, 2, that is J = 3, is not in S: otherwise e^{i0t}, …, e^{i4t} would give five points of S on a short arc centred at O ∈ S, which (H) forbids.

Assign to each point of 𝒦 a cell containing it. The cells obtained are pairwise joined, and |𝒦| is at most the sum of their weights. The program shows by a branch and bound search that no set of pairwise joined cells has weight more than 16; where this fails, cells and t-interval are halved, and cells that are in no set of weight more than 16 are dropped. In the finer subdivisions the search also uses that {z, z′, z″, x}, x ∈ B, and sets of four points of 𝒦 repeat a distance.

*Step 4: conclusion for all t except near 60°.* If T = {0,1,2,4}, or T = {0,1,2,3} and t ≤ 1.0138, then |S| ≤ 5 + 2 + 6 + 16 = 29 by (1). The remaining case is T = {0,1,2,3}, 1.0138 ≤ t < π/3. Lemma 21 below gives |𝒩| ≤ 4, and |𝒦| ≤ 18 by either program of Claim C10, so |S| ≤ 5 + 2 + 4 + 18 = 29. ∎

*Remark.* The second program alone proves Lemma 20 except for T = {0,1,2,3} and 0.523598 < t < 0.523599, a neighbourhood of 30°. Indeed for smaller t Lemma 18 applies, as 3 · 0.0833 and 4 · 0.0625 are less than 0.2506; for 0.88 ≤ t ≤ 0.92 no cₙ is within 0.05 of 1, so 𝒩 is empty and |𝒦| ≤ 22 suffices.

### 7.4 Four equally spaced points, step near 60°

**Lemma 21.** Let T = {0,1,2,3} and 1.0138 ≤ t < π/3. Then |𝒩| ≤ 4.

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

As in Step 2 of Lemma 20, each of p₀, …, p₃ is on the bisector of a pair of X. This bisector contains a point at distance less than 0.05 from O. The lines p_ip_j with |i − j| = 1, 2 have the distances cos(t/2), cos t > 0.05 from O. So a bisector containing two of the p's is ℓ. As there are three bisectors and four points, one of them is ℓ. It contains neither p₁ nor p₂, and p₁, p₂ are not on the same bisector.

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

### 7.5 All other shapes

In this subsection the shape is (sym), (in) or (out) with t not rigid, and 𝓛 ≥ 1/4. We bound |Z|, Z as in Lemma 17.

**Names.** By a *circle* (i, γ) we mean the circle about pᵢ whose radius is the chord of the gap γ, where pᵢ is a point and γ a gap of a common scalene triple; it *serves* the triples of this kind. There are 16 circles in (sym) and 19 in (in) and (out). For z ∈ Z let C(z) be the set of circles through z. By Lemma 17 the circles in C(z) together serve all scalene triples. Two of them have different centres, since circles with the same centre have different radii. They have different gaps, since otherwise z would be on a bisector. By Lemma 19(b), C(z) has at least two members.

Let 𝒫 be the list of all pairs {κ, κ′} of circles with different centres and different gaps that serve all scalene triples together, or do so after adding one or two circles about the other points. It has 72 members in (sym) and 108 in (in) and (out). *Every pair of members of C(z) is in 𝒫*, since the other members of C(z) complete it. Fix an order of 𝒫. The *name* of z is (κ, κ′, ±), where {κ, κ′} is the first pair of 𝒫 contained in C(z), and the sign tells which of the at most two common points of κ and κ′ is meant. Different points of Z have different names. If z has the name (κ, κ′, ±), then z is not on a circle (k, γ) if {κ, (k, γ)} or {κ′, (k, γ)} is a pair of 𝒫 earlier than {κ, κ′}, and not if γ is the gap of κ or κ′.

For 20, 24 and 24 pairs in (sym), (in), (out) one common point of κ and κ′ is on the unit circle for all (𝓛, t). It is not in Z. The other common point is its mirror image in the line of the centres, and gives only one name.

**Compatibility.** Let z, z′ ∈ Z be different. For all x ≠ y in {O, p₁, …, p₄} the set {z, z′, x, y} repeats a distance. Of the 15 possible equalities two are excluded by the definition of Z: for x, y ∈ {p₁, …, p₄} these are |zx| = |zy| and |z′x| = |z′y|, and for x = O they are |z| = |Oy| = 1 and |z′| = 1. So one of 13 equalities holds, for each of the 10 pairs x, y. We define a graph Γ(𝓛, t). Its vertices are the names whose point exists, and is on a circle for each scalene triple, not contradicting the exclusions just described. Two vertices are joined if for each of the 10 pairs one of the 13 equalities holds. Then Z is mapped injectively onto a set of pairwise joined vertices, and |Z| is at most the size of the largest clique of Γ(𝓛, t).

> **Claim C9.** For all 𝓛 ∈ [1/4, π) and all t in the open range of Lemma 19 that are not rigid, Γ(𝓛, t) has no clique with more than 10 vertices in the case (sym), and none with more than 8 vertices in the cases (in) and (out).
> The proof of this claim uses (O) and (E′), stated below; (O) is verified with error probability at most 2⁻⁸⁰ (Appendix A).
> *Programs:* `8_generic_arcs/first/` (`names.py`, `certificate.cpp`, `driver.py`, `covering.py`, `edges_check.py`, and in `orders/` the randomised verification of (O)); the list 𝒫 is computed independently by `8_generic_arcs/second/names_check.py`. There is no second program for the main part of this claim.

**Method for Claim C9.** The parameter set is covered by 85 rectangles in suitable coordinates (*charts*). A chart is a map (U, T) ↦ (𝓛, t). Most charts have 𝓛 = U and t = t₀ ± T, where t₀ is an end of the t-range or a rigid value, or t₀ = 0 for the middle of the range. Near 𝓛 = 2π/3 and 𝓛 = π, at an end or at a rigid value of t, several curves of special parameters meet; there the charts are monomial, 𝓛 = 𝓛₀ ± U^α T^β, t = t₀ ± U^γ T^δ, in two cases with a term that follows the curve 𝓛(1 − T²) = 2π/3 or 𝓛(1 − T²/2) = 2π/3. Eight charts are small neighbourhoods of (𝓛, t) = (5π/6, 1/5) in (sym) and (π/2, 1/3) in (out). The program `covering.py` proves in rational arithmetic that the images of the charts cover all (𝓛, t) of the claim; it also checks that none of the 77 charts other than the last eight can be omitted. It uses the following facts. Near a corner (𝓛₀, t₀) write x = 𝓛 − 𝓛₀ and d = |t − t₀|. The charts x = ±U², d = U²T with 0 ≤ U ≤ A, 0 ≤ T ≤ B cover all points with 0 < |x| ≤ A², d ≤ B|x|. The charts x = ±UT², d = T² cover the points with x/d = ±U. The charts that follow a curve have x/d = 𝓛₀/(1−d) ± U², respectively (𝓛₀/2)/(1−d/2) ± U², with d = T²; for d₁ ≤ d ≤ d₂ they cover all x/d between k𝓛₀/(1−kd₂) − A² and k𝓛₀/(1−kd₁) + A², k = 1 respectively 1/2. The program checks in rational arithmetic that these sets cover a neighbourhood of each corner.

In each chart rectangles are subdivided. On a rectangle all coordinates and squared distances are computed in interval arithmetic with outward rounding, as Taylor polynomials in (U, T) with interval coefficients. An equality is regarded as possible unless the interval of the difference, or its mean value form about the centre of the rectangle, or the form of second order, excludes 0. Equality of two of the chords |pᵢpⱼ| is decided exactly by Lemma 19. (Lemma 19 is used in the closed rectangles also where they touch a rigid value of t, although two different chords are equal there. This is allowed, because C9 is claimed only for t that are not rigid; for these the graph Γ(𝓛, t) is contained in the graph of the rectangle.) Two names are joined unless for one of the 10 pairs all 13 equalities are impossible. The clique number of this larger graph is bounded by colouring and branch and bound. If the bound is at most 10, respectively 8, the rectangle is done; otherwise it is halved. In all charts this process ends, with the exception of four rectangles in two charts, which are checked to lie inside the eight small neighbourhoods.

*Edges.* On an edge U = 0 or T = 0 of a chart points merge, or circles touch, and many differences vanish there identically. For rectangles near an edge a difference that vanishes to the order k on the edge is divided by U^k or T^k; this is done by using the Taylor coefficient of order k and higher. The division is legitimate for any k not larger than the true order of vanishing; a value of k that is too small can only add edges to the graph. One order k is stored for each edge, each pair of names and each equality, and for each name and each circle about a third point; and one order for each discriminant, for its companion (the numerator of the coordinate along the line of centres), and for each chord |pᵢpⱼ|. The last three do not depend on a sign. Each order is used on the whole edge.

*How the orders are found.* Interval evaluation at points of the edge gives a number k₁ such that a coefficient of order k₁ is certainly not zero, so the order at a general point of the edge is at most k₁. The same formulas are evaluated in a field with p² elements at a point of the edge, for two primes p near 2⁶¹; this gives a number k₂. In the field the two names of one pair of circles may be matched with those of the interval run in either order. So k₁ is kept only if the sums of k₁ and of k₂ over all possible matchings agree; otherwise the minimum of k₁ and of the values of k₂ over all matchings is used, and at least 0. For discriminants, numerators and chords the program demands k₁ ≤ k₂ and uses k₁. The tables are made separately with each prime and must agree; they agree in all 78 charts that have tables (the other seven use no orders). This is only how the tables are produced; their correctness is verified separately, as follows.

*What is used.* The stored orders are used at every point of the edge where the points concerned are real and the divided discriminant, that is, the discriminant divided by its power of U or T, is positive. In a rectangle that touches both edges the discriminant and the differences are divided by the powers of U and of T; this is legitimate at the corner too, since an analytic function that has order at least a on U = 0 and at least b on T = 0 is divisible by UᵃTᵇ. A name whose divided discriminant is not positive on a rectangle has no real point there; it is not used, and no difference involving it is divided. This is justified by two statements, proved in this order: (O) for discriminants, companions and chords; (E′); (O) for the differences.

(O) *Every stored order 0 < k ≤ 8 is not larger than the order of vanishing of the corresponding difference (or discriminant, numerator, chord) at a general point of the edge,* that is, at all but finitely many points of the interval of the edge on which the names concerned are used. (Stored values above 8 are not used as orders.)

(E′) *On every edge and for every pair of circles, the set of points of the edge where the divided discriminant is positive is empty or an interval.* In particular the divided discriminant has no zero inside this set, and it does not touch 0 between two parts of it.

Given (E′), the sign in a name means the same analytic branch at all points of the edge where the point is used, and the coordinates of a named point are analytic along the interval, apart from poles; so is every Taylor coefficient of a difference, and for a difference involving two names this holds on the intersection of two intervals. A coefficient that is zero at a general point is zero on the whole interval. So the order at a special point is never smaller than the general one, and with (O) every stored order is at most the order at every point where it is used. For pairs whose discriminant has odd order on the edge the points are not analytic in U or T, and no difference involving them is divided. So (O) and (E′) together imply Claim C9, by the certificate.

*How (O) is verified.* Each compared coefficient is the value of an explicit algebraic expression in the edge coordinate, one exponential and one constant, with a proved bound for the degree and the length of a nonzero polynomial whose vanishing at a point is necessary for the vanishing of the coefficient there (Appendix A, Lemma N). The program `orders/certificate_deg.cpp` evaluates the formulas of `certificate.cpp` at a random point modulo a random prime p ≡ 1 mod 144 in [2⁶¹, 2⁶²) and records these bounds; four independent such runs are made for every chart, and a stored order is accepted only by the rules (r1), (r2) of Appendix A, which are sound in every run in which none of finitely many explicit polynomials vanishes at the random point or modulo the prime. Appendix A proves that the probability of accepting a table that violates (O) is at most 2⁻⁸⁰; the count of primes needed for this is taken from an explicit form of the prime number theorem for arithmetic progressions. In the recorded run all 78 charts with tables are accepted, with no entry rejected. The verification uses the tables produced by `driver.py`; the program checks that each table has the recorded hash.

*Proof of (E′) (computer-assisted).* The discriminants, companions and chords contain no square root, so for them the verification of (O) does not use (E′): their part of Lemma N is the case ns = 0, in which no branch is chosen, and their interval orders are upper bounds at every point of the edge. The program `edges_check.py`, which uses the formulas of `certificate.cpp`, starts from these orders (it recomputes them by the same interval evaluation, compares them with the stored ones, and stops if one of them differs or exceeds 8); they are equal to the interval orders (the verification asserts this), so with (O) they are the true orders. Each edge is cut into pieces on which the divided discriminant, or its derivative along the edge, is shown by interval arithmetic to have constant sign; from the sequence of these signs the program bounds the number of intervals. At a corner U = T = 0 let a and b be the orders of the discriminant on U = 0 and on T = 0. The discriminant is 4|pᵢpⱼ|²r² − (|pᵢpⱼ|² + r² − r′²)², where r, r′ are the radii of the two circles; all squared chords are analytic functions of (U, T) in a neighbourhood of the closed rectangle, so the discriminant is analytic at the corner, and it is divisible by Uᵃ and by Tᵇ. So the divided discriminant on U = 0 has the coefficients 0 at Tʲ, j < b, and likewise on T = 0. The program takes the first coefficient whose enclosure does not contain 0 as the leading one and demands that its index is at most the order on the other edge; so all coefficients before it are exactly 0. (This happens at 740 corners, on 26 charts (a count made outside the program), always with the index equal to that order, which is at most 8.) On all 108 edges of the 78 charts the result is at most one interval for every pair of circles, with nothing undecided (`verify/output/8a_edges_check.txt`). There is no second program for this step.

As a further test, `components.py` recomputes interval orders at one point of every part of an edge on which the set of real names, seen at 1500 equally spaced points, is constant, and finds no stored order above them (`verify/output/8a_components.txt`). An interval order is only an upper bound for the true order at the point, so this is a necessary condition and not a proof.

All other steps in the proof of Claim C9 are rigorous under the usual assumptions on the arithmetic of the machine. The output of a complete run of the present programs, in three calls, is in `verify/output/8a_certificate.txt`. The tables checked in Appendix A are those listed by hash in `orders/stored_tables.sha256`.

**Lemma 22.** In the situation of this subsection |S| ≤ 29.

*Proof.* By Claim C9, |Z| ≤ 10 in the case (sym), where β ≤ 5, and |Z| ≤ 8 in the other cases, where β ≤ 6. By Lemma 17, |S| ≤ 9 + 10 + 10 = 29 or |S| ≤ 9 + 12 + 8 = 29. ∎

**Proposition 23.** Let S be a finite tame set satisfying (H). If some open semicircle centred at a point of S contains four points of S, then |S| ≤ 29.

*Proof.* If 𝓛 < 2 arcsin(1/8), use Lemma 18. Otherwise 𝓛 > 1/4, since sin(1/8) < 1/8. The positions are as in Lemma 19; a reflection of S does not matter. If t is rigid, the points are as in Lemma 20 up to a rotation or reflection, and |S| ≤ 29. If t is not rigid, use Lemma 22. ∎

## 8. The final count

**Proposition 24.** Let S be a finite tame set with at least two points such that every line contains at most 3 points of S and every open semicircle centred at a point of S contains at most 3 points of S. Then |S| ≤ 29.

*Proof.* Let D be the largest distance, choose a D-edge ab as in Lemma 14, and put

 Y = {p ∈ S∖{a, b} : |pa|, |pb| and D are different}.

*Step 1: circles about a and b.* Let p ∈ S∖{a} and r = |ap| ≤ D. From |pb| ≤ D,

 cos ∠bap = (r² + D² − |pb|²)/(2rD) ≥ r/(2D) > 0.

So the points of S on any circle about a lie in an open semicircle centred at a ∈ S, and there are at most 3 of them. The same holds for b.

*Step 2: points outside Y.* A point p ∈ S∖(Y ∪ {a, b}) satisfies |pa| = |pb|, so that it is on bis(a, b), or it is a D-neighbour of a or of b. The number of D-neighbours of a other than b and of b other than a is together at most 2: if b is the only D-neighbour of a, those of b other than a are at most 3 − 1 = 2 by Step 1; otherwise a and b have exactly two D-neighbours each, which gives 1 + 1.

*Step 3: choice of c.* If Y is contained in the line ab, then |Y| ≤ 1 and |S| ≤ 2 + 3 + 2 + 1 = 8. So let some point of Y be off the line ab. We choose c ∈ Y off the line ab such that

(i) all points of Y ∪ {a, b} other than c are in an open half plane whose boundary passes through c;

(ii) at most one point of Y is a D-neighbour of c.

Let G be the graph of Lemma 15. If G has an edge, it is a forest with an edge, so it has a vertex c with exactly one neighbour. By Lemma 15(a) c is not on the line ab, and (i) holds by Lemma 12(a). If G has no edge, let c be a vertex of the convex hull of Y ∪ {a, b} that is not on the line ab; it exists because not all points of Y ∪ {a, b} are on this line. Then c ∈ Y, (i) holds because c can be strictly separated from the convex hull of the other points, and c has no D-neighbour in Y.

*Step 4: covering.* Let u = |ca| and v = |cb|. As c ∈ Y, the triple {a, b, c} is scalene with the distances D, u, v. By Lemma 2 every other point of S is on one of three bisectors or on one of the nine circles about a, b, c with radii D, u, v. We count the points of S.

- a, b, c: 3 points.
- The three bisectors: at most 3 · 3 = 9 points.
- The circles (a, D) and (b, D): at most 2 points besides a and b, by Step 2.
- The circles (a, u) and (b, v) contain c. By Step 1 each has at most 2 further points: together 4.
- The circles (a, v) and (b, u): at most 3 points each, together 6.
- The circles about c. Here we need to count only points of Y, since all points of S outside Y ∪ {a, b} are on bis(a, b), (a, D) or (b, D) and have been counted. By (i) the points of Y ∪ {a, b} on a circle about c are in an open semicircle centred at c ∈ S, so there are at most 3 of them. The circle (c, u) contains a, so it has at most 2 points of Y besides; the circle (c, v) contains b, so the same holds. The circle (c, D) contains at most 1 point of Y by (ii). Together 5.

The sum is 3 + 9 + 2 + 4 + 6 + 5 = 29. ∎

*Remark.* If a line contains at most λ points of S and an open semicircle centred at a point of S at most α ≥ 3, the same count gives 3λ + 7α − 1.

**Proof of Theorem 1.** Suppose there is a set of 30 points without four points as described. It is a tame set S with |S| = 30.

By Lemma 7 no line contains five points of S. By Lemma 8 no open semicircle contains six points of S. So the hypothesis of Lemma 9 is satisfied, and since 30 > 24 no line contains four points of S.

Suppose an open semicircle centred at O ∈ S contains at least five points of S; it contains exactly five. By Lemmas 4 and 5 their angular positions are symmetric or similar to an asymmetric set. In the first case the angles are −a, −b, 0, b, a with 0 < b < a < 90° for a suitable direction 0, the hypotheses of Lemma 10 hold, and |S| ≤ 29. In the second case |S| ≤ 25 by Lemma 11. Both contradict |S| = 30. So every open semicircle centred at a point of S contains at most 4 points of S.

Now S satisfies (H). By Proposition 23 no open semicircle centred at a point of S contains four points of S. So the hypotheses of Proposition 24 hold, and |S| ≤ 29, a contradiction. ∎

## 9. What is computer-assisted, and what is trusted

**By hand:** Lemmas 2, 3, 5, 12–19 and 22, the arguments of Appendix A (independence, Lemma N, the acceptance rules and the probability bound), Propositions 23 and 24, Lemma 21 apart from the numerical inequalities of Claim C11, Steps 1, 2 and the treatment of the exceptional cells in Lemma 9, Steps 1 and 2 of Lemma 10, Steps 1, 2 and 4 and the cap (iii) of Step 3 of Lemma 20, the caps (a)–(c) used by the second program for Claim C10, and all reductions to finite claims.

**By computer:** Claims C1–C11, the finite check in Lemma 6, the interval computation in the proof of (E′), and the randomised verification of (O) with the lattice check of Appendix A. All programs are in the folder `verify/`. `verify/README.md` gives the order, the expected output and the running times; this paper uses the parts 1 to 6 and 8 to 10, including `8orders`.

| claim | used in | bound for \|S\| | programs | nature of the arithmetic |
|---|---|---|---|---|
| C1 | Lemma 4 | – | two | exact, ℚ (one positivity test by a linear programme in floating point, in the second program only) |
| C2 | Lemma 7 | 29 | two | exact, ℚ, ℚ(r), ℚ[r]/(f); certified balls to locate roots |
| C3 | Lemma 8 | 23 | two | second program exact, ℤ[q] and division by factors; first program 2000-bit balls with identification of points at 500 digits |
| C4 | Lemma 9 | 16 | two | second program exact over ℤ and 𝔽ₚ, certified balls for real roots and signs, double precision only to choose between two signs, with a tolerance that can only add incidences; first program exact polynomials, with compatibility decided in double precision at tolerance 10⁻⁹ |
| C5 | Lemma 9 | 24 | two | first program exact comparisons for distances to P, double precision with +, −, ×, √ and an error bound for the distance between two cells; second program padded double precision with sine and cosine |
| C6 | Lemma 10 | 29 | two | first program exact polynomials, resultants and certified balls; second program exact Bernstein coefficients, subdivision in double precision with tolerance 10⁻¹¹ |
| C7 | Lemma 10 | 29 | two | special values exact; compatibility by certified balls (`ap_balls.py`); second program in double precision with widening 10⁻¹² |
| C8 | Lemma 11 | 25 | two | first program exact, certified balls for roots, reality and signs; second program 80-digit numerics at an exact list of special values |
| C9 | Lemma 22 | 29 | **one** (two for the list 𝒫) | interval arithmetic in double precision with outward rounding and proved bounds for sine and cosine; covering in ℚ; orders of vanishing on chart edges: (O) **verified by a randomised computation with error probability at most 2⁻⁸⁰** (Appendix A); (E′): interval arithmetic, one program, starting from (O) for the discriminants |
| C10 | Lemma 20 | 29 | two, except for 0.523598 < t < 0.523599 | double precision with sine and cosine, second-order error bounds, all comparisons padded by 10⁻⁷; no directed rounding |
| C11 | Lemma 21 | 29 | two | interval arithmetic; ball arithmetic |

For C3 to C8 only one of the two programs is rigorous, and the other one is a check. The rigorous one is the second for C3 and C4 and the first for C5 to C8 (for C7 `extras.py` with `ap_balls.py`).

C9 and C10 are the claims with the weakest support. For C9 there is no independent program for the main part, nor for the verification of (O), (O) is verified by a randomised computation whose error probability is at most 2⁻⁸⁰ but not zero, and the programs for (O) and (E′) have no counterpart. For C10 rounding errors are covered by a padding, not by directed rounding.

*Rounding in C10.* The compared quantities are distances and squared distances in units of c₁ or of t, and angles. The squares are at most 256, except that |z|² divided by t² can reach several hundred. Each is computed from t and a cell end by a few hundred operations. We estimate the accumulated error to be below 10⁻⁹; this is an estimate, not a proof. Every comparison on which the claim depends is padded by 10⁻⁷; the only tests without padding are those on the size and grouping of cells and on t which decide where a cap is applied; the proofs of the caps have room for this. The first program gives the same bounds when all its paddings are raised to 10⁻⁵.

In the interval of length 10⁻⁶ around t = 30° only the first program gives the bound 16. For C11 the inequalities cos 2t < 0 and c + 1 < 4c cos²(g/2) are checked by the second program only; they are immediate by hand.

**Trusted without proof:** the Python interpreter and the GNU C++ compiler, in particular its treatment of the rounding mode in `certificate.cpp` and `edges_check.py` (GCC documents its support for changed rounding modes as incomplete; the charts 21, 77 and 78 were therefore repeated with clang++, with identical results, the other charts were not); IEEE double precision; python-flint/FLINT (factorisation, resultants, gcd, certified complex roots, ball arithmetic); SymPy, SciPy, NumPy, mpmath and NetworkX (enumeration of maximal cliques) where they are used; for Appendix A, that `/dev/urandom` supplies independent uniform bits, and the explicit bound for primes in arithmetic progressions quoted there. Some programs, among them both programs for C10, also rely on the accuracy of the library functions sin, cos, tan within the stated paddings.

**Margins.** The contradiction needs |S| ≤ 29 at each step, and the bounds in Lemmas 7, 10, 18, 20, 22 and Proposition 24 are exactly 29. There is no slack in the argument as a whole.

**Status.** No human expert has read or checked this proof, and no human has checked the programs line by line. No part of it has been formalised in a proof assistant. No claim is made that 30 is best possible; the lower bound 13 is proved here, and the upper bound 30 is proved up to an error probability of at most 2⁻⁸⁰ in the randomised verification of (O), and up to the correct running of the programs.

## Appendix A. The randomised verification of the stored orders

This appendix proves the bound for the probability that the computation described in Section 7.5 accepts a table containing a stored order larger than the true one. The programs are in `verify/8_generic_arcs/first/orders/` (part `8orders` of `run_all.sh`); the logs of the recorded run are in its folder `logs/`.

**A.1 The model.** Fix a chart and one of its edges, U = 0 or T = 0, and let x be the coordinate that is free on the edge. Every Taylor coefficient compared by the program is built by the same formulas as in `certificate.cpp`, by +, −, ×, inversion and square roots, from

- x;
- at most one exponential E = e^{i d(x)/24}, where d is the non-constant part of 𝓛 along the edge (d = 𝓛, or d = 𝓛 − 𝓛₀ with 𝓛₀ = 2π/3, π or qπ/360); E is absent where d ≡ 0 on the edge;
- the constant y = 𝓛₀, wherever it enters polynomially;
- constants in ℤ[ζ][1/N₀], where ζ = e^{2πi/144} and N₀ = 2·3·5·7·11·13·17·19. (All constants of the name lists and charts are dyadic rationals or 1/3 or 1/5.)

Sines and cosines enter only as powers of E times roots of unity: every angle that occurs is, identically on the edge, n₁·𝓛₀/24 + n₂·d/24 (or n₁·𝓛/24, or n₁·15𝓛₀/q on the charts at the points 𝓛₀ = qπ/360) with integers |n₁| ≤ 60, |n₂| ≤ 120. This is checked for all 108 edges by `lattice_claim.py` from the structure of the formulas (an angle is h·𝓛·τ with h ∈ {1, 1/2} and τ affine in the parameter t; on each edge either 𝓛 ≡ 0, or τ is constant, or the chart follows the curve 𝓛(1 − T²) = 2π/3 or 𝓛(1 − T²/2) = 2π/3, and in each case the integers are read off; largest values |n₁| = 48, |n₂| = 72). The program stops if the value of an angle does not determine (n₁, n₂) uniquely, so the identification of sine and cosine is deterministic.

Let K′ = ℚ(ζ)(x, E, y), with x, E, y independent variables. Each compared coefficient is an element

 c = P / (Δ · ∏_f F_f^{m_f}),  P ∈ ℤ[ζ][x, E, y][σ₁, …, σ_ns],

where σ_s² = r_s is a *radicand* (the shifted discriminant of a name, as an element of K′), Δ is a product of the primes dividing N₀, and the F_f are the numerators of the quantities that were inverted. In all runs ns ≤ 2.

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

For an entry e let O(e) be its *orbit*: e and the entries obtained by exchanging the two names (the two common points) of one or both pairs of circles involved; the mod-p run cannot tell which name is which. Let v(e) be the order from the interval run, the index of the first coefficient whose enclosure excludes 0 at a real point of the edge; by A.2 and (E′), v(e) ≥ s′(e) = min(s(e), 9). For discriminants, companions and chords there is no σ_s, and (E′) is not needed here; (E′) is deduced from their orders (Section 7.5). A stored order k(e) with 0 < k ≤ 8 is *accepted* only if, in each of R independent runs, one of the following holds:

- **(r1)** k(e) ≤ min over O(e) of m, and all these m are ≥ 0;
- **(r2)** v ≥ 0 and m ≥ 0 on O(e), Σ_{O(e)} v = Σ_{O(e)} min(m, 9), and k(e) ≤ v(e).

The cap 9 is the number of Taylor coefficients of the interval run; a run may carry more.

For the discriminants, their companions and the chords the program also asserts that the stored order equals v. A stored value 0 needs nothing, and a value above 8 is not used as an order (the equality is regarded as possible). Recorded result, with Taylor coefficients up to order 12 in T for the charts 61 to 69, and also in U for 62, 65 and 66, and up to order 8 otherwise (9 coefficients, as in the interval run): R = 4 runs for each of the 78 charts that have tables; 17.2 million positive entries, none rejected (`logs/summary.txt`). With coefficients only up to order 8 in U the charts 62, 65 and 66 are rejected, because coefficients beyond the truncation count as nonzero (`logs/earlier/`). The recorded runs are a complete run of the check with the present programs, started from a clean copy. Not every run that was made is a recorded one. Counting also earlier runs with earlier forms of the program (3 and then 4 for each chart), the runs just mentioned, single runs of the charts 77 to 80 that stopped with `SQRT OF ZERO` before the odd names were treated as in A.4, a second set of four runs of the charts 81 to 84, and test runs of some charts, every chart was run by the author at most 30 times (most charts 11 times). A wrongly accepted entry needs the four recorded runs of its chart to fail for it (A.6, A.7); the probability that some four of at most 30 runs fail for a given entry is at most C(30, 4) = 27405 < 2^{14.75} times the bound for four given runs. This holds although the programs changed between runs: each run draws fresh random values, so its probability of failing is bounded whatever the earlier runs gave, and only runs with the present programs are among the recorded ones. This factor is included in A.7. `check.py` exits with an error if it is given fewer run dumps than it expects, so that a chart whose runs did not finish cannot be reported as "nothing rejected" (`logs/check_no_runs.txt`). As a test of the rules, on five charts of different kinds one stored order was raised by one at 60 places, one at a time; every modified table was rejected and the unmodified ones accepted (`logs/planted.txt`, `logs/planted_77_80.txt`). On the charts 77 and 80 the test was repeated with the equality assertion for the discriminants switched off, so that the four runs alone had to reject; they did (`logs/planted_noassert_77_80.txt`).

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

*Arithmetic.* The reported maxima are D ≤ 15624, Λ ≤ 5787 and at most 639228 positive entries per chart, with 17.2 million positive entries in all; with R = 4 and N_pr ≥ 2^{49.87} the sum over the 78 charts is at most 2^{−101.3}, and 2^{−103.5} in the sharper form (`summarize.py`, `logs/summary.txt`, which prints the sum for several values of N_pr; N_pr ≥ 2^{44.5} would already give 2^{−80}). With the factor 27405 < 2^{14.75} of A.5 for the repeated runs, which `summarize.py` does not include, the sum is at most 2^{−86.5}, and N_pr ≥ 2^{48.5} would still give 2^{−80}. So the probability that the verification accepts a table with a stored order above the true one is at most 2⁻⁸⁰, with a large margin.

**A.8 What this does not cover.** The bound is a statement about the random choices of the program, assuming that `/dev/urandom` supplies independent uniform bits and that the programs and the compiler work as written; the bookkeeping of `certificate_deg.cpp` (A.4) has been tested against a computer algebra system on random expressions, but not checked line by line. (E′) is used in A.2 for the choice of the branch and in v ≥ s′ for the differences; it is proved in Section 7.5 from the orders of the discriminants.

# Any 22 points of the plane contain four with six different distances: a computer-assisted proof with one randomised step

## Abstract

Let f₂(4) be the least m such that any m distinct points of the plane contain four points whose six pairwise distances are all different. We give a computer-assisted proof that f₂(4) ≤ 22. One step is randomised: certain stored orders of vanishing are verified by evaluation at random points modulo random primes, and we prove that this verification accepts a wrong order with probability at most 2⁻¹⁰⁴ (Appendix A). So the result is a proof up to an error probability of at most 2⁻¹⁰⁴, and up to the correct running of the programs. Arguments by hand reduce the statement to finitely many claims, each checked by programs that accompany the paper. Several claims rest on a single program; Section 11 lists them, and it says which programs use exact arithmetic, which use interval arithmetic with directed rounding, and which use ordinary floating-point arithmetic with padded comparisons. The proof has not been read by a human expert. The regular 11-gon with its centre gives f₂(4) ≥ 13.

## 1. Statement, background and credit

**Theorem 1** (computer-assisted). Any 22 distinct points of the plane contain four whose six pairwise distances are all different.

The proof uses the programs listed in Section 11. One of their results, the statement (O) of Section 8.5 (finitely many stored orders of vanishing are not larger than the true ones), is verified by a randomised computation; Appendix A proves that this computation accepts tables in which (O) fails with probability at most 2⁻¹⁰⁴. All other computations on which the proof depends are deterministic. (O), and the statement (E′) deduced from it by an interval computation, are used only for Claims C17 and C18, and through them in Lemma 32, Proposition 33 and Theorem 1. So Theorem 1 is proved up to an error probability of at most 2⁻¹⁰⁴ in the random choices and up to the correct running of the programs.

Call a set S of points of the plane *tame* if among any four distinct points of S two of the six pairwise distances are equal. Every subset of a tame set is tame, and sets with at most three points are tame. The conclusion of Theorem 1 is equivalent to: *every tame set has at most 21 points.* An infinite tame set would contain a tame set of 22 points, so finite sets suffice. *From now on all tame sets are finite.*

Write f₂(4) for the least m such that any m distinct points of the plane contain four points whose six pairwise distances are all different. Theorem 1 says f₂(4) ≤ 22.

**Lower bound.** The regular 11-gon together with its centre is tame. Four vertices of the polygon determine at most 5 different distances, because the 11-gon has only 5 chord lengths; three vertices and the centre repeat the radius. So f₂(4) ≥ 13.

**Earlier work.** The question belongs to Erdős problem 1088. The analogous number for three points is f₂(3) = 7, a result that goes back to P. Erdős and L. M. Kelly (Problem E 735, Amer. Math. Monthly 54 (1947), 227–229); we prove the part that we need (Lemma 17). For four points we know of no published bound below the one that follows, apart from earlier versions of this work, which proved f₂(4) ≤ 30 and f₂(4) ≤ 26. Yitzchak Shmalo, *Structural bounds and exact cube certificates for rainbow distances* (repository github.com/yspennstate/rainbow-distance-cube-certificates, Zenodo record 24733737), proved R₂(4) ≤ 280, in the present notation f₂(4) ≤ 280. His proof uses the same covering idea as this paper: once three points with three different mutual distances are fixed, all other points of a tame set lie on a short list of perpendicular bisectors and circles. What is added here is a set of strong bounds on how many points of a large tame set one line, one short arc or one circle can carry, a count of pairs of points relative to a longest edge, and a search over the positions of two points that have equal distances from the ends of that edge.

The published proof of f₂(4) ≤ 26 had a gap in its Section 8.5: its computation made no statement for some admissible positions of four points that lie on the edges of the coordinate charts used there; the gap is closed here by Claim C18.

**Order of the argument.** Suppose S is tame and has at least 22 points. Each line uses only the lines before it.

1. No line contains five points of S, since otherwise |S| ≤ 19 (Lemma 7).
2. No circle centred at a point of S contains seven points of S, since otherwise |S| ≤ 12 (Lemma 8, which assumes no cap).
3. By 1, the hypothesis of Lemma 9 holds. No line contains four points of S, since otherwise |S| ≤ 20.
4. By 2 and 3, the hypotheses of Corollary 12 hold. No open semicircle centred at a point of S contains five points of S, since otherwise |S| ≤ 20 (Lemma 10(b), symmetric position) or |S| ≤ 19 (Lemma 11, asymmetric position).
5. By 2, 3 and 4, the condition (H₀) of Section 7 holds. No circle centred at a point of S contains five points of S, since otherwise |S| ≤ 21 (Proposition 23): the five points and the centre form a regular pentagon with its centre (|S| ≤ 11, Lemma 19), or the five points are in mirror-symmetric position (|S| ≤ 20, Lemma 10(b)), or they belong to one of 43 one-parameter families (|S| ≤ 21, Lemma 22).
6. By 3 and 5, the condition (H) of Section 8 holds: at most 3 points on a line, at most 4 on a circle centred at a point of S. No open semicircle centred at a point of S contains four points of S, since otherwise |S| ≤ 21 (Proposition 33; this step uses (O) and (E′)).
7. So the condition (H₁) of Section 9 holds: a line contains at most 3 points of S, an open semicircle centred at a point of S at most 3, and a circle centred at a point of S at most 4. Take a suitable longest edge ab of S. Section 10 shows that two points p, q of S for which |pa|, |pb|, |ab| are different and |qa|, |qb|, |ab| are different have no distance from a or b in common, unless one of them is close to a or to b, or both are close to the midpoint of ab (Claim C19). Then there are not enough coincidences of distances for all pairs of points, and |S| ≤ 21 (Proposition 46), a contradiction.

The caps in 1–6 are statements about a tame set with at least 22 points. They are false for small tame sets and are never used outside this hypothesis.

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

The lists are as follows. *Claim C2:* the 3×3 determinants of all triples of conditions and the differences of the squared chord lengths; the second program adds all 2×2 minors. *Claim C9:* the factors of Q for all triples of conditions; where Q ≡ 0, the factors of D (of D₁, D₂, D₃ if D ≡ 0) and the residuals of these solutions in all other conditions.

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

**Lemma 6 (no curve of solutions).** Let P be a tame set of five or six collinear points. No single condition serves all scalene triples of P. The same holds for five points in an open semicircle.

*Proof (finite check).* A circle centred at p ∈ P does not serve a triple without p, and for every p ∈ P there is a scalene triple of P∖{p}. The bisector of two points of P serves a triple only if it bisects a pair contained in it, and for every bisector there is a scalene triple containing no pair bisected by it. Both statements depend only on the order type of the set and on coincidences among its differences. They are verified by assertions in `line5.py`, `symmetric_family.py` and `line_ref.py` (Claim C2) and `6_rigid_arcs/first/rigid_arc.py` (Claim C9): for the five asymmetric sets, for six equally spaced points, and for the symmetric family with generic r and with every special r. By Lemma 5 the statement for arcs follows from the one for lines. ∎

Consequently, in the situations of Lemmas 7 and 11, every point z ∈ S∖P off the line (respectively different from O) satisfies two different conditions, which have at most two common points; so the number of possible z is finite for each P.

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

**Lemma 8 (seven points on a circle).** If S is tame and some circle centred at a point of S contains at least seven points of S, then |S| ≤ 12. No cap is assumed.

*Proof (computer-assisted).* Let O ∈ S be the centre, let the radius be 1, and measure angles in units of a full turn. Four points of the circle with the arcs a, b, c, d in cyclic order, a + b + c + d = 1, have the chords with the arcs a, b, c, d, a + b and b + c, where x and 1 − x give the same chord. So they repeat a chord iff two of the four arcs are equal or one of them is the sum of the next two or of the previous two. (For example a + b = b + c and a + b = 1 − (b + c) say a = c and b = d, while a = 1 − (a + b) says a = c + d, and a = 1 − b is impossible.) So the tame n-sets on a circle are the points with positive coordinates of a finite union of affine subspaces of the space of arcs, as in Lemma 4.

> **Claim C3.** (i) Up to rotation and reflection the tame 7-sets on a circle are 38 single sets; each of them consists of vertices of a regular 8-, 9-, 10-, 11- or 15-gon, or is the regular 7-gon.
> (ii) Let P be one of these sets. No single condition serves all scalene triples of P. Among the points z ∉ P ∪ {O} that satisfy a condition for every scalene triple of P, a set of points any two of which are compatible with respect to P ∪ {O} has at most 4 elements.
> *Programs:* `3_seven_on_circle/tame_on_circle.py` for (i), exact in ℚ; `3_seven_on_circle/seven.py` for (ii), in 40-digit arithmetic with the tolerance 10⁻¹⁵, one program.

In (ii) equalities are accepted if they hold up to 10⁻¹⁵, so rounding can only add points and joins, and two solutions are identified if they agree to 10⁻¹⁵; different points of the list and of P ∪ {O} are more than 0.4 apart. By Lemma 2 every point of S∖(P ∪ {O}) is one of the points in (ii), points of the circle included, and any two points of S are compatible. So |S| ≤ 1 + 7 + 4 = 12. ∎

(The bound is attained by the regular 11-gon with its centre.)

## 5. Three more rich configurations, using caps already proved

**Lemma 9.** Let S be tame, let no line contain five points of S, and let some line ℓ contain four points of S. Then |S| ≤ 20.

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

*Step 4: P = {0,1,2,4}.* A point z ∈ S∖ℓ not on the free axis lies on a free circle, or it is one of finitely many further points, given by 22 pairs (u, s). Cut the upper and the lower half of each free circle into cells (short arcs, the points of ℓ excluded). Join two cells, or a cell and a further point, if the enclosures do not exclude that they contain compatible points.

> **Claim C5.** (i) The largest clique of this graph has 12 vertices. (ii) A cell can contain two different compatible points only if it is one of the first two cells at the point 1 on the circle (4, 3), within an angle of less than 2° from ℓ.
> *Programs:* `4_four_on_line/first/circle_clique.py` with 240 and 500 cells per half circle (squared distances to points of P are exact; |zz′|² is computed in double precision from numbers of absolute value at most 10 by additions, multiplications and square roots, with an error below 2·10⁻¹², and is padded by 10⁻¹¹) and, independently, `4_four_on_line/second/circles.cpp` with 240 cells per half circle (padded double precision).

The exceptional cells contain at most one point of S each. Let z, z′ be two compatible points of such a cell, at angles φ > φ′ > 0 from ℓ, seen from the centre 4 of the circle; they are on the same side of ℓ. We use only φ < 19°. Here |z−1| = 6 sin(φ/2) < 1, |zz′| = 6 sin((φ−φ′)/2) < 1, |z|² = 1 + 24(1 − cos φ), |z−2|² = 1 + 12(1 − cos φ), and the same with φ′. In {z, z′, 0, 1} the distances |z−1|, |z′−1|, |zz′| are less than 1, while |z| > |z′| > 1 = |01|. So two of the three small ones are equal; since |z−1| exceeds the other two, |zz′| = |z′−1| and φ = 2φ′. In {z, z′, 0, 2} we have |02| = 2, |zz′| < 1, and |z|, |z′|, |z−2|, |z′−2| lie strictly between 1 and 2. As |z| ≠ |z′|, |z−2| ≠ |z′−2|, |z| ≠ |z−2| and |z′| ≠ |z′−2|, either 1 − cos φ = 2(1 − cos φ′) or 1 − cos φ′ = 2(1 − cos φ). The latter contradicts φ > φ′. In the former put c = cos φ′; then 2(1 − c²) = 2(1 − c), so c = 0 or c = 1, a contradiction.

Assign to each point of S∖ℓ off the free axis a cell containing it (or itself, if it is a further point). Different points get different vertices, and the vertices form a clique. Hence |S| ≤ 4 + 4 + 12 = 20.

*Step 5: P = {0,1,2,3}.* Each free circle (0, r), (3, r), r = 1, 2, 3, meets the segment from 0 to 3 in one point e ∈ {0, 1, 2, 3}. A point of S∖ℓ off the axis is *near* if it lies on a free circle at distance at most 1/7 from the point e of that circle, and *far* otherwise. The near points lie on 12 short arcs, two for each circle, one on each side of ℓ. The far points lie on the rest of the circles or are among the 20 further points given by 10 pairs (u, s).

> **Claim C6.** (i) No one of the 12 short arcs contains two points of S, and S contains points of at most two of them. (ii) S contains at most 8 far points.
> *Programs:* (i) `4_four_on_line/second/line_near.py`, exact rational interval arithmetic, one program. (ii) `4_four_on_line/first/circle_clique.py` (option `3far`) with 240 and 500 cells per half circle and, independently, `4_four_on_line/second/line_far.cpp` with `line_finite.py`, 240 and 500 cells per half circle; arithmetic as in Claim C5, in the second program with the padding 10⁻⁹.

For (ii) the method is that of Step 4; no cell can contain two compatible points, and the largest clique has 8 vertices. For (i) let z be on an arc at the point e of the circle with centre c ∈ {0, 3} and radius r, e = c + wr with w = ±1, and let δ = |z − e|, D = δ². Then

 z = (e − wD/(2r), ±δ√(1 − D/(4r²))), |z − x|² = (e − x)² + k_x D with k_x = 1 − w(e − x)/r,

for every x on ℓ. For a second point z′ at distance δ′ = ρδ from its point e′, 0 < ρ ≤ 1, one finds |zz′|² = (e − e′)² + DW, where W = k_{e′} + ρV with k_{e′} = 1 − w(e − e′)/r and an explicit expression V in ρ and D. So each of the 15 possible equalities in {z, z′, x, y} compares two numbers of the form m + Dκ with integers m. If the integers are different, it is excluded by interval arithmetic for 0 ≤ D ≤ 1/49; if they are equal, it is an equality between the numbers κ, in which the factor D has disappeared; in the comparison of W with k_{e′} the factor ρ is divided out too, so that V = 0 is tested, and this is also excluded by interval arithmetic. The range of ρ is cut into 400 intervals. Two arcs are joined if for some interval of ρ none of the six pairs x, y excludes the pair z, z′. The joined pairs are mirror images at the same point e or in the axis, with ρ close to 1, and pairs on (0,2), (3,2) with 0.265 ≤ ρ ≤ 0.27; no arc is joined to itself, and no three arcs are pairwise joined.

By hypothesis the axis contains at most 4 points of S. Hence |S| ≤ 4 + 4 + 8 + 2 = 18. ∎

**Lemma 10 (mirror-symmetric fives).** Let S be tame, O ∈ S, and let S contain five points of a circle about O at angles −a, −b, 0, b, a with 0 < b < a < 180°, (a, b) ≠ (144°, 72°). Take the circle as the unit circle, call the five points P₋ₐ, P₋_b, P₀, P_b, Pₐ, call the line OP₀ the *axis*, and let N be the number of points of S that lie neither on the unit circle nor on the axis.

(a) N ≤ 12, except that for (a, b) = (108°, 36°) and (135°, 45°) this bound holds after leaving out the points of S on the two circles about P₀ through P_b and through Pₐ; at most 4 points then remain.
(b) If no line contains four points of S and no circle about a point of S contains seven points of S, then |S| ≤ 20.

*Proof (computer-assisted).*

*Step 1: conditions and special lines.* The chords of the five points have the angular lengths b, a, a−b, a+b, 2b, 2a. Two chords are equal iff their angular lengths are equal or add up to 360°. All bisectors pass through O; the bisector of two points with the angles x, y has the direction (x+y)/2 modulo 180°, so two bisectors are equal iff the sums of the angles agree modulo 360°; this also says that the two chords are parallel or equal. The sums are ±(a+b), ±a, ±b, ±(a−b) and, for the two pairs {P₋ₐ, Pₐ}, {P₋_b, P_b}, 0. Going through all pairs one finds that, for 0 < b < a < 180°, two different chord lengths in the list, or two different sums, agree only on one of the following ten *special lines*:

 a = 2b, a + 2b = 360°, 2a + b = 360°;
 a = 3b, a + 3b = 360°, 3a + b = 360°, 3a − b = 360°;
 a + b = 180°;
 a = 120°, b = 120°.

(For example 2a − b = 360° and a + b = 360° do not occur in the range.) The three lines in the first row form the family AP = {0, ±t, ±2t}, the four in the second row the family T3 = {0, ±t, ±3t}, the line a + b = 180° the family PI = {0, ±t, ±(180°−t)}, and the last two the family TW = {0, ±120°, ±t}, each with 0 < t < 180°. Two special lines meet in ten points (a, b) of the range, namely (108°, 36°), (120°, 40°), (120°, 60°), (120°, 80°), (135°, 45°), (144°, 72°), (160°, 120°) and the three points with 7a, 7b ∈ 360°ℤ; (144°, 72°) is the regular pentagon. (The programs treat a = 90° and b = 90° as special lines as well, where nothing changes; this adds five points, (90°, 30°), (90°, 45°), (120°, 90°), (135°, 90°), (150°, 90°). We call all these the 15 *isolated shapes*.)

Let z be a point counted by N. Then z ≠ O and z is not on the axis, so z lies on at most one bisector, which is not the axis, and on at most one circle about each of the five points.

*Step 2: off the special lines.* The scalene triples are the eight triples other than {P₋ₐ, P₀, Pₐ} and {P₋_b, P₀, P_b}. If z is on the bisector of Pᵢ and Pⱼ, then the circles (Pᵢ, g) and (Pⱼ, g) are the same condition for z; we count them as one condition, which serves the triples served by either. With this convention the set of conditions satisfied by z contains a minimal *system* serving all eight. Every system contains three independent conditions: a finite enumeration shows that no two conditions suffice. If there is no bisector, there are three circles with different centres, and Lemma 3(a) applies. If there is a bisector of Pᵢ, Pⱼ, there are at least two circles. If all of them were about Pᵢ or Pⱼ, the triple formed by the other three points would not be served, so it would not be scalene, and {i, j} would be one of the two pairs symmetric to the axis, which is excluded. So there are circles about two points P_k, P_l with {k, l} ≠ {i, j}; as we are off the special lines the chords P_iP_j and P_kP_l are not parallel, and Lemma 3(b) applies. So for each system z is a rational function of A = e^{ia}, B = e^{ib}, and the existence of z requires the vanishing of one polynomial in A, B from U = z z̄ + 1 and of one from each further condition.

> **Claim C7.** (i) Each system has at least three conditions; there are 1184 systems. For each system the denominator of z has only irreducible factors that have no zero in the range or vanish on a special line only. (ii) For 12 systems all the polynomials vanish identically, and the 12 points obtained lie on the unit circle or the axis. (iii) At every (a, b) with 0 < b < a < 180° off the special lines, the number of different points z off the unit circle and the axis obtained from all systems is at most 12.
> *Programs:* `5_mirror_fives/plane/`: `names.py`, `curves.py`, `denominators.py`, `cand.py`, `count_exact.py`, `special_lines.py` (exact polynomials, resultants, certified balls).

*How (iii) is checked.* The polynomials have, besides the special lines, 116 irreducible factors to consider and factors which have no zero in the range, namely A, B, A−1, B−1, A+1, B+1, A−B, AB−1, A+B², A²−B; a denominator can also contain A+B. Indeed |A| = |B| = 1; the quantities a, b, a−b, a+b, 2a−b are strictly between 0° and 360°, a − b < 180°, and −180° < 2b − a < 180°. On each of the 116 curves there are at most 6 different points z, equality being tested by division modulo the curve. All points where two of the curves meet, or where a system with at least four conditions has an isolated solution, are enclosed by resultants and certified root balls: 6404 candidates. At each of them the numbers of points over all curves and isolated systems not excluded by ball arithmetic are added. For the 6277 candidates whose enclosure does not meet a special line the sum is at most 12, attained at (90°, 60°). Of the other 127 candidates, 123 are proved to lie on a special line, and at the remaining 4 the sum is at most 12 too.

*Step 3: on one special line.* Now one parameter t is left. The scalene triples are determined anew, with equal chords identified. If z is on a bisector, the circles (Pᵢ, g) and (Pⱼ, g) about two points interchanged by it are again counted as one condition. With this convention some minimal systems consist of only two conditions; they are independent and have at most two solutions each (Lemma 3(c)). A point z that satisfies no two-condition system satisfies a minimal system with at least three conditions. The programs check that such a system contains three independent conditions and, unless its solution lies on the circle or the axis for every t, or is one of two points in the family TW which are counted for every t, is solvable only at finitely many t.

> **Claim C8.** (i) For every t of the family AP, T3, PI other than the values that belong to the 15 isolated shapes, the number of pairwise compatible points z off the circle and the axis given by two-condition systems, plus the number of points given by the other systems, is at most 11, 8, 8 respectively. In the family TW there are no two-condition systems, and the number of points is at most 6.
> (ii) For the 14 isolated shapes other than (144°, 72°), a single condition serves all scalene triples only for (108°, 36°) and (135°, 45°), where it is one of the two circles about P₀ through P_b and through Pₐ. Apart from the points on these circles, the number of pairwise compatible points z off the circle and the axis is at most 10 for (120°, 60°), and at most 4 for the other 13.
> *Programs:* `5_mirror_fives/families/`: `lines.py` and `refine.py` for AP, T3, PI, `tw.py` for TW, `torsion.py` for (ii). Coefficients are exact, in ℚ(q) with q = e^{it}, in ℚ(ω)(q), or in cyclotomic fields, with square roots adjoined; ball arithmetic decides whether a point is real and whether two points can be compatible, and it can only add incidences. Two points are identified, or a point is discarded as lying on the circle or the axis, only when the equality is proved exactly.

In `lines.py` a pair of points is joined at a special t if for each of the ten pairs of the five points the norm of one of the 15 differences vanishes there; the norm of a nonzero difference is asserted to be nonzero. Taking norms can only add edges. This proves (a).

*Step 4: conclusion.* The axis contains at most 3 points of S, two of which are O and P₀; so it adds O and at most one more point. The unit circle contains at most 6 points of S. If (a, b) is not (108°, 36°) or (135°, 45°), then |S| ≤ 1 + 6 + 1 + 12 = 20. In these two cases the circle about P₀ ∈ S through P_b contains at most 6 points of S, two of which are P_b and P₋_b, so at most 4 others; the same holds for the circle about P₀ through Pₐ. By (a) at most 4 points are left, and |S| ≤ 1 + 6 + 1 + 4 + 4 + 4 = 20. ∎

**Lemma 11 (asymmetric five-point arcs).** Let S be tame, let no line contain four points of S, let O ∈ S, and let an open semicircle centred at O contain five points of S whose angular positions are similar to one of the five asymmetric sets of Lemma 4. Then |S| ≤ 19.

*Proof (computer-assisted).* A reflection being allowed, let P = {q^T : T ∈ 𝒯}, q = e^{it}, where 𝒯 is one of the five sets, L = max 𝒯 and 0 < Lt < π. Let z ∈ S∖P, z ≠ O. Two bisectors belonging to different sums T₁ + T₂ are different lines through O, because half the difference of the sums times t is less than π in absolute value. By Lemma 6 z satisfies two different conditions, not both bisectors since z ≠ O. So they are independent by Lemma 3. Either three independent conditions hold at z, and z is determined by them, or all conditions holding at z are consequences of two of them, and z is one of the at most two common points of these. So for each t there is a finite list Z(t) of possible points z.

Every bisector of two points of P passes through O ∈ S. So by hypothesis it contains at most two points of S∖(P ∪ {O}), and at most one if it also passes through a point of P, which is the case for the sum σ = T₁ + T₂ iff σ/2 ∈ 𝒯. Let N(t) be the number of points of Z(t) on no bisector, plus, for each sum σ, the smaller one of the number of points of Z(t) on the bisector with the sum σ and of 1 or 2, according to whether σ/2 ∈ 𝒯 or not. Then |S∖(P ∪ {O})| ≤ N(t).

> **Claim C9.** For every t with 0 < Lt < π we have N(t) ≤ 13, 4, 12, 4, 2 for 𝒯 = {0,1,2,3,5}, {0,1,2,3,6}, {0,1,2,4,5}, {0,1,2,4,7}, {0,2,4,5,8} respectively. (Points of the unit circle are included.)
> *Programs:* `6_rigid_arcs/first/rigid_arc.py` and, independently, `6_rigid_arcs/second/` (`special_angles.py`, `generic_count.py`, `special_count.py`). The two share no code and use different algorithms.

The two large sets show how this works: for {0,1,2,3,5} the bisector of the sum 5 serves all scalene triples except two, and for generic t it contains 12 of the 19 points of Z(t).

*How the first program works.* The generic case is computed over ℚ(q), and for each irreducible polynomial f with a root in the range all incidences are decided by divisibility by f (Section 2). This gives a list of solutions (U, w, w′) given by three independent conditions, and a list of pairs of independent conditions not forced to satisfy a third one. For two conditions the number of common points is 2, 1 or 0 according to the sign of a discriminant, which is a polynomial in q and q⁻¹: for circles about p, p′ with squared radii r, s and d = |pp′|² it is 4dr − (d + r − s)², and for a circle about q^T with radius the chord of m steps and the bisector with sum σ it is 6 − 8cos(mt) + 2cos((2T − σ)t), up to a positive factor. Its sign is taken from a certified ball, and it is taken to be zero only if f divides it. Whatever is not decided is counted. For generic t no solution is dropped, so the generic counts are upper bounds for all t that are not special. The second program lists the special t exactly and counts the real points at each of them with 80 digits; its generic count is made in double precision at two unrelated angles, which must agree.

Hence |S| ≤ 1 + 5 + 13 = 19. ∎

**Corollary 12.** Let S be tame, let no line contain four points of S and no circle about a point of S seven points of S. If some open semicircle centred at a point of S contains five points of S, then |S| ≤ 20.

*Proof.* Take five of the points. By Lemmas 4 and 5 they are symmetric or asymmetric. In the first case they have the angles −a, −b, 0, b, a with 0 < b < a < 90°, and |S| ≤ 20 by Lemma 10(b); in the second case |S| ≤ 19 by Lemma 11. ∎

## 6. The largest distance

In this section S is a finite set with at least two points and D is its largest distance. If |pq| = D for p, q ∈ S we call p, q *D-neighbours* and the segment pq a *D-edge*. A point is *active* if it has a D-neighbour.

**Lemma 13.** (a) An active point p is not in the convex hull of S∖{p}. All of S∖{p} lies in an open half plane whose boundary passes through p. No three active points are collinear.
(b) Two D-edges without a common end cross at a point interior to both, and the ends of each lie strictly on different sides of the line through the other.
(c) The D-neighbours of a point v lie in an arc of at most 60° of (v, D).

*Proof.* (a) Let |pq| = D. The disc of radius D about q contains S, and p is on its boundary circle. A disc is strictly convex, so p is not a convex combination of other points of the disc. The set S∖{p} is finite, so p can be strictly separated from its convex hull by a line; the parallel line through p is as required. If three active points were collinear, the middle one would be in the convex hull of the other two.
(b) Let ab, cd be D-edges with four different ends. By (a) the four points are the vertices of a convex quadrilateral. If ab and cd were not its diagonals, they would be opposite sides, and the diagonals, which are ac, bd or ad, bc, would cross in an interior point x. In the first case |ab| + |cd| < |ax| + |xb| + |cx| + |xd| = |ac| + |bd| ≤ 2D, a contradiction; the second case is the same. The inequality is strict because a, b, x are not collinear. So ab and cd are the diagonals.
(c) If x, y are D-neighbours of v and θ = ∠xvy ∈ [0, π], then 2D sin(θ/2) = |xy| ≤ D, so θ ≤ 60°. All neighbours are in an open half plane at v by (a), so the two outermost ones span an arc of at most 60° that contains the others. ∎

**Lemma 14.** Let v have at least three D-neighbours, let x, y be the outermost ones, and let w be another one. Then v is the only D-neighbour of w.

*Proof.* Suppose wz is a D-edge with z ≠ v. The angle between vw and vx is less than 60°, so |wx| < D and z ≠ x; likewise z ≠ y. So wz has no common end with vx or vy, and by Lemma 13(b) it crosses both, at points p, p′ interior to the segments vx, vy. These are different from v, hence different from each other. The point w lies strictly inside the angle xvy, which is less than 180°, and p, p′ lie on its two sides. The line pp′ meets the open angle exactly in the open segment pp′, so w is strictly between p and p′. But p and p′ belong to the segment wz, and w is an end of it, a contradiction. ∎

**Lemma 15 (choice of a, b).** There is a D-edge ab such that either b is the only D-neighbour of a, or a and b have exactly two D-neighbours each.

*Proof.* If some active point has only one D-neighbour, take it as a. Otherwise every active point has at least two, and by Lemma 14 none has three or more. ∎

**Lemma 16 (forest).** Let ab be a D-edge and let Y be a set of points of S none of which is a, b or a D-neighbour of a or b. Let G be the graph whose vertices are the points of Y having a D-neighbour in Y, and whose edges are the D-edges with both ends in Y.
(a) The two ends of an edge of G lie strictly on different sides of the line ab.
(b) G has no cycle. So if G has h ≥ 1 vertices, it has at most h − 1 edges.

*Proof.* (a) An edge pq of G has no end in common with ab, so this is Lemma 13(b).
(b) By (a) the graph is bipartite. Suppose v₁v₂…v_m is a cycle; m is even and m ≥ 4. The edges v₂v₃ and v_mv₁ have no common end, so they cross at a point x, which is different from v₁, v₂. By Lemma 13(a) neither v₃ nor v_m is on the line g = v₁v₂. The point x is on the segment v₂v₃ and x ≠ v₂, so it is on the same side of g as v₃; and it is on the segment v₁v_m and x ≠ v₁, so it is on the same side of g as v_m. So v₃ and v_m are on the same side of g. On the other hand, each of the edges v₃v₄, v₄v₅, …, v_{m−1}v_m has no common end with v₁v₂, so its ends are on different sides of g. Hence m − 3 is even and m is odd, a contradiction. ∎

**Lemma 17 (three points).** Let M be a finite set of points of the plane such that every three points of M repeat a distance; the three points may be collinear. Then |M| ≤ 6, and if |M| = 6, then some point of M has the same distance from the five others.

*Proof.* We first note two small facts. A line contains at most three points of M: three points on a line repeat a distance only if they are equally spaced, and if a < b < c < d were on a line, then b would be the midpoint of a, c and of a, d. The same holds for an open semicircle, by the monotonicity of chords used in Lemma 5; so an open semicircle contains at most three points of M, and three of them are equally spaced.

Let |M| ≥ 2 and let the largest distance in M be D = 1. Suppose first that some point a of M has at least three D-neighbours. By Lemma 13(c) they are on an arc of at most 60° of (a, 1), so there are exactly three, equally spaced. Take coordinates in which a = (−1/2, 0), the middle one is b = (1/2, 0), and the others are p = a + e^{iu}, q = a + e^{−iu}, 0 < u ≤ 30°. By Lemma 14 b has no D-neighbour other than a. Let y ∈ M be another point. As {a, b, y} repeats a distance and y is not a D-neighbour of a or of b, y is on bis(a, b), y = (0, h), and by reflection h ≥ 0; so |qy| ≥ |py|, and |ay| < 1. In {a, p, y} we get |py| = 1 or |py| = |ay|, and in {a, q, y} |qy| = 1 or |qy| = |ay|. If |py| = |qy|, then h = 0 and |py|² = 5/4 − cos u < 1, so |py| = |ay| = 1/2, that is cos u = 1, a contradiction. So |py| < |qy|, hence |py| = |ay| and |qy| = 1. Now |py|² = 5/4 − cos u + h² − 2h sin u and |ay|² = 1/4 + h² give 2h sin u = 1 − cos u, that is h = tan(u/2)/2 < 0.14, and |qy|² = 5/4 − cos u + h² + 2h sin u = 1 gives 2 cos u = 5/4 + h² < 1.3, against u ≤ 30°. So there is no such y, and |M| = 4.

Now let every point of M have at most two D-neighbours, and let |ab| = 1 with a, b ∈ M, a = (−1/2, 0), b = (1/2, 0). For any other p ∈ M the triple {a, b, p} repeats a distance, so p is on the line β = bis(a, b), or a D-neighbour of a, or a D-neighbour of b. Let A′ be the set of D-neighbours of a different from b and not on β, and B′ the set of D-neighbours of b different from a and not on β. Then |A′|, |B′| ≤ 1 and |M| ≤ 2 + |M ∩ β| + |A′| + |B′|.

*Three points on β.* They are equally spaced, with heights m − g, m, m + g, g > 0, and by reflection m ≥ 0. The triple of a and two points of heights y, y′ repeats a distance iff y′ = −y or y² + 1/4 = (y − y′)² or y′² + 1/4 = (y − y′)². For the heights m, m + g this leaves only m² + 1/4 = g². For the heights m − g, m + g it says m = 0, or (m−g)² + 1/4 = 4g², or (m+g)² + 1/4 = 4g²; with 1/4 = g² − m² the last two give m = −g, respectively m = g, and both are impossible, since m ≥ 0 and since g² − m² > 0. So m = 0 and g = 1/2, and the midpoint 0 of ab is in M. A point p of A′ has |ap| = 1, |a0| = 1/2 and |0p|² = 5/4 − cos θ with 0 < θ ≤ 60°, which is in (1/4, 3/4]; so {a, 0, p} would be scalene. Hence A′ is empty, B′ is empty by symmetry, and |M| = 5.

*At most two points on β.* Then |M| ≤ 6. Let |M| = 6. Then A′ = {p}, B′ = {w}, and β contains two points of M. Here p ≠ w, since p is not on β. The D-edges ap and bw have no common end, so they cross by Lemma 13(b), and p, w are on the same side of the line ab; let it be the upper one. So p = a + e^{iθ}, w = b − e^{−iφ} with 0 < θ, φ < 60° (60° would put the point on β). The distance |pw| is less than 1, since otherwise pw would be a D-edge without a common end with ab, and p, w would be on different sides of the line ab. In {a, p, w} we have |ap| = 1, |aw| = 2 sin(φ/2) < 1 and |pw| < 1, so |pw| = |aw|; in {b, p, w} likewise |pw| = |bp| = 2 sin(θ/2). So φ = θ and 2 cos θ − 1 = |pw| = 2 sin(θ/2). The left side decreases and the right side increases in θ, so θ = 36° is the only solution, and a, b, p, w are four vertices of a regular pentagon with the diagonal 1. Put τ = 2 sin 18° = 0.6180….

Let y = (0, h) ∈ M. In {a, p, y} one of |ay| = 1, |py| = 1, |ay| = |py| holds; the heights are ±0.8660…, respectively 1.5388… and −0.3632…, respectively 0.1624…. In {a, w, y} one of |ay| = τ, |wy| = τ, |ay| = |wy| holds; the heights are ±0.3632…, respectively 1.1230… and 0.0525…, respectively 0.1624…. So h = −0.3632…, the fifth vertex of the pentagon, or h = 0.1624…, its centre. Both are in M, and the centre has the same distance from the five vertices. ∎

## 7. Five points on a circle

In this section S is a tame set such that

(H₀) every line contains at most 3 points of S, every open semicircle centred at a point of S contains at most 4 points of S, and every circle centred at a point of S contains at most 6 points of S;

and O ∈ S, and a circle about O contains five points of S. We take O = 0 and the radius 1, and denote the five points by P. Angles are measured in units of a full turn, so the chord belonging to an angular difference x ∈ (0, 1) is 2 sin(πx). Two chords are equal iff their angular differences are equal or have the sum 1. The five points cut the circle into five *arcs* α₀, …, α₄ > 0 with the sum 1, given up to rotation and reflection.

**Lemma 18 (fives on a circle).** Either P is *mirror-symmetric*, that is, there is a line through O and a point of P in which P is symmetric; or (α₀, …, α₄) belongs, up to rotation and reflection, to one of 43 one-parameter families α(t) = v + ts, where v ∈ ℚ⁵, s ∈ ℤ⁵ and t runs through an open interval with rational ends.

*Proof (computer-assisted).* Each of the five four-point subsets of P repeats a chord. An equality of two chords is one of two linear equations with rational coefficients for the arcs, u = v or u + v = 1. So the possible (α₀, …, α₄) are the points with positive coordinates of a finite union of affine subspaces, obtained by choosing an equation for each four-point subset.

> **Claim C10.** Up to rotation and reflection the maximal such subspaces with a positive point are one plane, consisting of the sets with the arcs (1−2x−2y, y, x, x, y), and 43 lines.
> *Programs:* `11_other_fives/first/enumerate_fives.py` and, independently, `11_other_fives/second/enumerate_fives.py` (exact arithmetic in ℚ, positivity by the vertices); `11_other_fives/compare.py` checks that both give the same list.

The arcs (1−2x−2y, y, x, x, y) belong to the angles 0, ±x, ±(x+y), and P is mirror-symmetric. ∎

**Lemma 19 (pentagon).** If a tame set S contains the vertices of a regular pentagon and its centre, then |S| ≤ 11. No cap is assumed.

*Proof (computer-assisted).* Let k_j = e^{2πij/5}, 0 ≤ j ≤ 4, be the vertices, O = 0 the centre, and P′ = {O, k₀, …, k₄}. No three points of P′ are scalene, so a single further point is subject to no condition. We consider pairs. For z, z′ ∈ S∖P′ the 15 four-point sets consisting of z, z′ and two points of P′ repeat a distance.

*Step 1: linear form.* Put g = 2 cos 72° = (√5−1)/2 and consider the seven numbers z·k₀, z·k₁, R = |z|², z′·k₀, z′·k₁, R′ = |z′|² and W = |z−z′|². As k_{j+1} = g k_j − k_{j−1} and |z − k_j|² = R + 1 − 2 z·k_j, all squared distances in P′ ∪ {z, z′} are affine linear in these seven numbers with coefficients in ℚ(√5). So every equality of two distances is one linear equation. Besides there are three quadratic relations: R = (2/5) Σ (z·k_j)², the same for z′, and W = R + R′ − 2 z·z′.

*Step 2: types.* A point z ∉ P′ is off the five axes Ok_j and off the unit circle, or off the axes and on the circle, or on one axis and off the circle, or the antipode −k_j of a vertex. (Two axes meet only in O.) Up to the ten symmetries of the pentagon and the exchange of z and z′ this gives 15 types of pairs. For a point that is on no axis the five distances |z − k_j| are different, and for a point off the circle |z| ≠ 1; such equalities are deleted from the lists in the following step. A point on an axis, on the circle, or both, satisfies further linear equations.

*Step 3: search.* Start with the subspace given by the type. As long as there is a four-point set, among the 15, for which no equality holds identically on the present subspace, branch over its at most 15 equalities. A subspace is dropped if the equations are inconsistent, if a deleted equality or z = z′ holds identically on it, or if it has dimension at most 1 and the quadratic relations have certainly no common solution on it. Every pair of points of S∖P′ lies on one of the subspaces where the search ends.

> **Claim C11.** (i) On all but nine of the subspaces where the search ends, the quadratic relations have finitely many solutions. The real solutions are enclosed in balls; up to symmetry there are 424 of them. On each of the nine others, z′ is identically the image of z under one of the ten symmetries of the pentagon; if z is on no axis, a rotation by ±72° occurs only for |z| = (1+√5)/2, and one by ±144° only for |z| = (√5−1)/2.
> (ii) Let G be the graph whose vertices are the points of the listed solutions and all their images under the ten symmetries (1120 points), and whose edges are the images of the listed pairs together with the pairs of points in the same orbit that (i) allows. The largest clique of G has 5 vertices.
> *Programs:* `7_pentagon/exact_pairs.py` (exact arithmetic in ℚ(√5), elimination, ball arithmetic with 400 bits; a solution is discarded only if a relation is certainly violated, or if a deleted equality is proved to hold) and `clique.py`. For the main type a second program, `flats.cpp`, repeats the search modulo the prime 2⁶¹−1 with its own code, and `compare.py` finds the same solutions. `random_test.py` is a test with random pairs.

In `clique.py` two solutions are identified if they agree to 10⁻⁶⁰; the enclosures are narrower than 10⁻⁹⁸, and different vertices are more than 0.007 apart, so different points of S are different vertices.

*Step 4: conclusion.* Suppose that some pair of points of S∖P′ is one of the finitely many listed pairs. Every point of S∖P′ forms a pair with a point z of this listed pair, and this pair is either listed or consists of two points in one orbit. In both cases the point is a vertex of G. So S∖P′ is a clique of G and |S∖P′| ≤ 5. Otherwise every two points of S∖P′ are in the same orbit of the ten symmetries, so S∖P′ lies in one orbit. An orbit on the axes has 5 points. If z is on no axis, the orbit has 10 points, five in each of two classes under rotation. In one class two points of S differ by a rotation by ±72° only for one value of |z|, and by ±144° only for another value; so the points of S in one class form a clique in a 5-cycle, and there are at most 2 of them. Hence |S∖P′| ≤ 5 and |S| ≤ 11. ∎

The bound is attained: a regular pentagon, its centre and a concentric pentagon in the same position form a tame set.

**Lemma 20.** (a) If every three of five points of a circle repeat a distance, the points are the vertices of a regular pentagon.
(b) Let S be tame, |S| ≥ 12, and let M ⊂ S be a set in which every three points repeat a distance. Then |M| ≤ 5.

*Proof.* (a) Let α₀, …, α₄ be the arcs in cyclic order. Three points that cut the circle into the arcs x, y, z repeat a distance iff two of x, y, z are equal, since x + y = 1 is impossible. Suppose that two neighbouring arcs are different. By the triple with the arcs αᵢ, αᵢ₊₁, 1 − αᵢ − αᵢ₊₁ one of the two, call it x, satisfies 2x + y = 1, where y is the other one. So x < 1/2, and the three other arcs, which are consecutive, have the sum x. Two neighbouring ones u, v of these have u + v < x, so 2u + v < 1 and u + 2v < 1, and therefore u = v by the same argument. So the three arcs are u, u, u with 3u = x < 1/2. There is also a triple with the arcs u, 2u, 1 − 3u; it gives 1 − 3u = u or 1 − 3u = 2u, so u ≥ 1/5 and 3u > 1/2, a contradiction. So all arcs are equal.
(b) By Lemma 17, |M| ≤ 6, and if |M| = 6, then five points of M are on a circle about the sixth one. By (a) they form a regular pentagon with its centre, and |S| ≤ 11 by Lemma 19, a contradiction. ∎

**Lemma 21 (five clusters).** Let S be a tame set satisfying (H₀), and let O ∈ S. Suppose that all points of S∖{O}, except points of the unit circle about O, lie in at most five discs q₁, …, qₙ, and that the points of a five-point set P ⊂ S on this circle lie in these discs, each in exactly one, at least four discs containing a point of P. Suppose further:

(a) no line meets three of the sets {O}, q₁, …, qₙ;
(b) the distance of each disc from O and from every other disc is larger than its diameter;
(c) if z, z′ are two points of S in one disc and x is a point of S in another one, then the only equalities possible between two of the six distances of {z, z′, O, x} are |zO| = |z′O|, |zx| = |z′x|, |xO| = |zO|, |xO| = |z′O|.

Then |S| ≤ 16.

*Proof.* The perpendicular bisector of two points of a disc passes through the disc; so by (a) it meets at most one of {O} and the other discs.

*Three points in one disc repeat a distance.* Suppose that z₁, z₂, z₃ ∈ S lie in qᵢ and have three different distances. For y = O or y ∈ P in another disc, {z₁, z₂, z₃, y} repeats a distance. By (b) the distances from y are larger than the distances |z_jz_k|; so y is on the bisector of two of the three points. There are at least four such y, namely O and points of P in three other discs, no two of them on the same bisector; but there are only three bisectors.

So the points of S in one disc that lie on one circle about O, a short arc, are at most three: three of them are equally spaced on it, and four cannot be, as in the proof of Lemma 17.

*Case 1: in every disc all points of S have the same distance from O.* Then the points of S in the at least four discs that contain points of P are on the unit circle, which contains at most 6 points of S, and at most one further disc contains points of S, at most 3. So |S| ≤ 1 + 6 + 3.

*Case 2: some disc qᵢ contains z, z′ ∈ S with |z| = r ≠ r′ = |z′|.* The bisector of z, z′ does not pass through O, and it meets at most one other disc q_j. Let x ∈ S be in a disc other than qᵢ and q_j. In {z, z′, O, x} the first two equalities of (c) fail, so |x| ∈ {r, r′}. At least two of the discs other than qᵢ, q_j contain points of P, so one of r, r′ is 1. Hence of any two different values of |z| in one disc one is 1; so a disc has at most two values, and in qᵢ they are 1 and some r ≠ 1. In the discs other than qᵢ and q_j the points have |x| ∈ {1, r}. In q_j there is at most one value s ≠ 1, because of what was just said, applied to q_j if it has two values. All points of the unit circle are at most 6. The points with |x| = r ≠ 1 in the discs other than q_j are on one circle about O, so there are at most 6 of them, and q_j contains at most 3 points with |x| = s. Hence |S| ≤ 1 + 6 + 6 + 3 = 16. ∎

**Lemma 22 (the 43 families).** Let S satisfy (H₀) and |S| ≥ 13, and let P be a five-point subset of S on a circle about O ∈ S that is not mirror-symmetric. Then |S| ≤ 21.

*Proof (computer-assisted).* By Lemma 18 the arcs belong to one of the 43 families. By (H₀) no arc is longer than 1/2, since otherwise P would lie in an open semicircle centred at O. So only parameters t in a closed interval I with rational ends matter, on which all arcs are at most 1/2.

> **Claim C12.** Let S satisfy (H₀) and |S| ≥ 13. For each of the 43 families and each t ∈ I for which the five arcs are positive and P is not mirror-symmetric:
> (i) at most 14 points of S∖{O} are not on the circle; and at most 12, except in the family M40 for |t − 1/12| < 2·10⁻⁷, where the bound is 13, and in the four families M13, M14, M20, M22 for t within 2·10⁻⁶ of the end 1/14, 1/10, 1/10, 1/4 of I, where it is 14.
> (ii) S contains at most 15 points outside P ∪ {O}, except possibly in the family M37 for 1/18 < t ≤ 1/18 + 10⁻⁴.
> *Programs:* (i) `11_other_fives/second/families.cpp` with `make_families.py` and `check_families.py`. (ii) `11_other_fives/first/cover.py` with `bound.cpp`, and `zeros.py` with `zeros_den.py`. The two share no code.

(The number of a family is its number in the output of the enumeration.) By (H₀) the circle contains at most 6 points of S. So |S| ≤ 1 + 6 + 14 = 21 by (i). Independently, |S| ≤ 1 + 5 + 15 = 21 by (ii), except for the short interval in M37. ∎

*What each program supports.* The bound 21 is given by both programs for all families and all t, except for M37 and 1/18 < t ≤ 1/18 + 10⁻⁴, where it rests on (i) alone.

**Method for Claim C12(i).** For a given family and an interval J of t all quantities are enclosed in interval arithmetic with outward rounding. The points z counted are different from O and not on the unit circle, so |zO| ≠ 1.

*Candidates.* A parameter is *special* if two chords are equal there that are not equal for all t; as in the method for (ii) below, special parameters are treated separately, by the same program with a degenerate interval of t, and the bound for J is claimed only for the other t in J at which the five points are different. Let T₁ be a triple of P that is scalene for these t. The point z is on one of the 12 curves of T₁, and for each curve C of T₁ the program chooses a scalene triple T₂ such that no curve of T₂ can be equal to C for a t in question. Then z is one of the at most two common points of C and a curve of T₂. Two circles with different centres are taken to have no common point only if | |x| − |y| | is larger than the distance of the centres for all t ∈ J, where x, y are the radii. Two bisectors, or two circles about one centre, that coincide only at special t are different for the other t; whether this is so is decided in integers. The centres p, p′ of two circles may run together at an end of the range of t. Let p, p′ have the angles 2πα, 2πα′, let the radii be the chords of the angles 2πξ, 2πη, and suppose that ξ − η or ξ + η is, modulo 1 and identically in t, a rational multiple κ(α′ − α). Then the common points are p + un ± hin with n = i e^{πi(α+α′)}, h² = |x|² − u²,

 u = sin π(α′−α) + sin π(ξ+η) · sin π(ξ−η) / sin π(α′−α),

and the quotient of sines is ±κ(1 + θ) with an explicit bound for |θ|; so no division by an interval that contains 0 occurs. Pairs of circles for which this does not apply are avoided by the choice of T₂. A candidate is dropped if for some scalene triple all conditions certainly fail.

*Clusters.* The discs that enclose the candidates and the points of P are united as long as they meet; the result is a list of disjoint discs (*clusters*) containing P and all z. For two points z, z′ of S the set E = {x : |zx| = |z′x|} lies on one line, bis(z, z′); for x, y ∈ S the set {z, z′, x, y} repeats a distance, so if no equality other than |zx| = |z′x| and |zy| = |z′y| is possible within the enclosures, then x ∈ E or y ∈ E (*cover rule*). Let q be a cluster of radius ρ, B = P ∪ {O}, and call x ∈ B *far* if its distance from q is certainly more than 2ρ. The number of points of S in q is bounded as follows.

1. If the cover rule for pairs x, y ∈ B outside q shows that E always contains two points of B, then any two points of S ∩ q are mirror images in one of k fixed lines through two points of B that meet q. A point has at most k mirror images; so |S ∩ q| ≤ k + 1, and |S ∩ q| ≤ k if k is even and positive, because in the case of k + 1 points the reflection in each of the lines would be an involution of S ∩ q without fixed point. For k = 0, |S ∩ q| ≤ 1.
2. If two far points a, b (possibly a = b) are such that E contains a or b for any two points of S ∩ q, then "equally far from a" and "equally far from b" are two equivalence relations of which one or the other holds for each pair; so one of them holds for all pairs. (If the first one has two classes or more, points of different classes are equivalent under the second, and points of the same class are both equivalent to a point of another class.) So S ∩ q lies on a circle about a or b, on a short arc, and has at most 4 points by (H₀). If moreover for each c ∈ {a, b} there is a far point of B that is on no line through c meeting q, then three points of S ∩ q repeat a distance: otherwise this far point x would be on the bisector of two of them, which passes through c and meets q. Then |S ∩ q| ≤ 3, as in the proof of Lemma 17.
3. If z₁, z₂, z₃ ∈ S ∩ q have three different distances, then every far x is on the bisector of two of them, because its distances from them are larger than 2ρ; so the far points of B are covered by three lines that meet q. If there are no such three lines, every three points of S ∩ q repeat a distance, and |S ∩ q| ≤ 5 by Lemma 20(b). If they exist, but every such covering uses a certain line m, choose from each pair of points of S ∩ q that are mirror images in m one point, and all points without such a partner; every three of the chosen points repeat a distance, so there are at most 5, and |S ∩ q| ≤ 10. If every covering uses two certain lines m₁, m₂ whose angle is not a multiple of 45°, then |S ∩ q| ≤ 7: join two points of S ∩ q that are mirror images in m₁ or m₂. The components of this graph are paths and even cycles, and there are no cycles of length 4 or 8: along a cycle of length 2j the j-th power of the product of the two reflections, a rotation by twice the angle of m₁ and m₂, would have a fixed point other than its centre, so 2j times this angle would be a multiple of 360°. A scalene triple contains two adjacent edges. From 8 points one can remove two such that no two adjacent edges remain (every third point of a path, two points of a 6-cycle); the 6 others would contradict Lemma 20(b).

Here a triple {O, p, p′} of B is treated as one line only if p, p′ are antipodal for all t ∈ J; if they may be antipodal for some t only, the triple and its three pairs are all listed as possible lines. The bounds 1 to 3 hold for all points of S in q, those of B included; points of P that are certainly in q are subtracted. In a second version of the bounds, for points off the unit circle only, |zO| ≠ 1 is used and nothing is subtracted. The smaller number is taken.

*Search.* A branch and bound search over the clusters, each counted with one point or with its bound, finds the largest total number of points for which the following necessary conditions hold: any two points in different clusters are compatible with respect to B; three chosen points and a point of B, and four chosen points, repeat a distance; the cover rule holds for two points of one cluster, for two points in different clusters at distance less than 0.4, and for two points of P that run together, against B and all chosen points. A total of more than 9 is reduced to 9 if all clusters chosen, together with those that contain points of P, satisfy the hypotheses of Lemma 21; then |S| ≤ 16, and since O and the five points of P are in S, at most 10 points of S are off the circle, which is within every bound claimed. If the total is larger than the number to be shown, J is halved, down to a length of 10⁻⁷.

With the number 12 this closes 43 families except for 31 intervals, all in M13, M14, M20, M22 at the ends named in the claim and in M40 at 1/12, and except for the special parameters 1/5 in M35, 1/10 in M38 and 1/8 in M40, at which P is a regular pentagon or one of the two shapes {0, ±36°, ±108°}, {0, ±45°, ±135°}, hence mirror-symmetric. Two further runs, with 14 and with 13, close intervals that contain the open ones; `check_families.py` compares them. Lemma 21 is needed only near parameters at which P becomes a regular pentagon.

The arithmetic is interval arithmetic in double precision with directed rounding; sine and cosine of the library are assumed to be exact within 4·10⁻¹⁶.

**Method for Claim C12(ii).** A point z ∈ S∖(P ∪ {O}) satisfies a condition for every scalene triple of P. Bisectors are given by the sum of two angles and circles by a centre and an angular difference, so for a given family the conditions are finitely many curves depending on t, and equality of two curves for all t is decided exactly.

*Candidates.* Fix a scalene triple T₁. No single curve serves all scalene triples of P, neither for general t in any of the 43 families nor at the parameters treated separately. This is a finite exact check (the program would count the points of such a curve separately; none occurs, and `cover.py` asserts this for the main intervals, the sides and the separate parameters). So for each curve C of T₁ there is a scalene triple T₂ which C does not serve. The point z is on one of the 12 curves of T₁; for each curve C of T₁ take such a T₂; then z is on C and on a curve of T₂. For an interval J of t these at most two intersection points of two curves are enclosed in interval arithmetic with outward rounding. A candidate is dropped only if for some scalene triple all 12 curves certainly miss it. Two candidates are identified only if this is proved: the two curves that define one of them pass through the other one for all t, which follows from an identity between 3×3 minors in ℤ[ζ][q, q⁻¹] with a root of unity ζ, q = e^{2πit}. The program proves such an identity by evaluation modulo primes p that are 1 modulo the order of ζ, at more values of q than the degree, for so many primes that their product exceeds the norm of every coefficient that could occur; and an enclosure separates the candidate from the second intersection point. Two candidates z, z′ are joined unless for some pair x, y of points of P ∪ {O} the set {z, z′, x, y} certainly repeats no distance. The bound for J is the size of the largest clique. If it is more than 15, J is halved.

*Special parameters.* A parameter t₀ is *special* if two chords are equal there that are not equal for all t. There are finitely many, and they are found exactly. The bound for J ∋ t₀ is valid only for t ≠ t₀, since there may be fewer scalene triples at t₀. So P is treated separately at each special t₀ in I, with the equality of curves decided in ℤ/L, L a common denominator of the angles; the largest clique found has 7 vertices. (Special t₀ at which P is mirror-symmetric belong to Lemma 10, and at the ends of I where an arc vanishes there is nothing to prove.)

*Sides.* The halving ends everywhere except in 96 short intervals, each contained in the 10⁻⁴-neighbourhood of a rational number t₀, where several candidates run together. Each such t₀ is also treated separately as above. On each side, for t ∈ [t₀, t₀ + 10⁻⁴] or [t₀ − 10⁻⁴, t₀], the program proceeds as follows. Let f be a difference that decides an incidence or an equality of distances. The Taylor coefficients of f of order up to 4 are enclosed on the whole side, also with respect to the variable √|t − t₀|, which occurs when two intersection points run together at t₀. If f and its derivatives of order less than k vanish at t₀, and the enclosure of the k-th Taylor coefficient does not contain 0, then f has no zero on the side except t₀. With this rule the bound is at most 8 on each of the 121 sides.

*The vanishing at t₀* is a claim about finitely many explicit numbers. The program writes each of them to a file: the vanishing of the Taylor coefficients used in the rule above, and also every place where it takes the square root of a radicand that it assumes to vanish at t₀ (D(t₀) = 0, or D(t₀) = D′(t₀) = 0), and then may exclude an equality without a further claim. `zeros.py` checks all of them with formulas of its own, as follows. A Taylor coefficient of f at t₀ is a power of π times an algebraic number v, which is built from roots of unity of some order n and at most two square roots of elements of ℚ(ζₙ). For every k prime to n and every choice of the signs of the square roots, let v(k, ε) be the number obtained from the conjugation ζₙ ↦ ζₙᵏ and the signs ε. The program computes all v(k, ε) with 6800 bits and finds that each has absolute value less than 10⁻¹⁸⁰⁰ or more than 10⁻³⁰; call it *small* in the first case. It checks that the number of small values for each k is at least the number m for k = 1, and that the value v in question is small. Then v = 0 exactly. Indeed, let e_j be the elementary symmetric functions of the numbers v(1, ε); they are in ℚ(ζₙ), and the conjugates of e_j are the same functions of the v(k, ε). If there are s choices of signs and j > s − m, then every product in e_j has a small factor, for each k. Multiplied by a common denominator, e_j is an algebraic integer all of whose conjugates have absolute value less than 1, so it is 0. So the polynomial ∏(X − v(1, ε)) is divisible by Xᵐ, and exactly the m small values are 0. The argument needs that the decisions which `zeros.py` takes from the values at k = 1 (the order of vanishing of a radicand, the shift of a divisor whose leading coefficients vanish) are the same at every conjugate; the program asserts this. A common denominator is a product of powers of 2, 3 and 5, of the leading coefficients l₀ of the divisors and of the leading coefficients E₀ of the radicands. It is computed by a separate program, `zeros_den.py`, which follows every Taylor coefficient through the same operations as `zeros.py`, not as a number but as a monomial in these generators (sums take the larger exponent, products add exponents, a division by a series with leading coefficient l₀ and the square root of a series with leading coefficient E₀ add one power of l₀, respectively of 2E₀, per order), and bounds all conjugates of each generator by its largest value at the conjugates times the bound for its own denominator. It checks for every claim that 6 · Den^s · max(1, M)^{s−1} · 10⁻¹⁸⁰⁰ < 1, where s ≤ 4 is the number of choices of signs, Den the common denominator and M the largest absolute value at the conjugates; then every e_j, multiplied by Den^s, is an algebraic integer all of whose conjugates are less than 1. The largest value of the left side is about 10^{−1617.8}.

With the bound 15 the check by `zeros.py` succeeds for all claims except two, both of the kind "a radicand vanishes at t₀", on the side t > t₀ = 1/18 of the family M37; these are not zero, and the bound of the program for this side is not used. (With the bound 16 the program obtains all sides from claims that are zero.) This is the exception in Claim C12(ii).

**Proposition 23.** Let S be a tame set satisfying (H₀). If some circle centred at a point of S contains five points of S, then |S| ≤ 21.

*Proof.* Let |S| ≥ 13, and let P be five points of S on a circle about O ∈ S. If P is a regular pentagon, then |S| ≤ 11 by Lemma 19, a contradiction. If P is mirror-symmetric and not a regular pentagon, then |S| ≤ 20 by Lemma 10(b), whose hypotheses hold by (H₀). Otherwise |S| ≤ 21 by Lemma 22. ∎

## 8. Four points on an open semicircle

Throughout this section S is a finite tame set such that

(H) every line contains at most 3 points of S, and every circle centred at a point of S contains at most 4 points of S;

and O ∈ S, p₁, p₂, p₃, p₄ ∈ S are points of a circle about O, in this order on an open semicircle. We take O = 0 and the radius 1, write θ₁ < θ₂ < θ₃ < θ₄ for the angular positions, θ₄ − θ₁ < π, and denote by 𝓛 = θ₄ − θ₁ ∈ (0, π) the angle from p₁ to p₄. By (H) p₁, …, p₄ are the only points of S on this circle. We shall show |S| ≤ 21 (Proposition 33).

A triple {pᵢ, pⱼ, p_k} is *scalene* if its three distances are different. On an arc shorter than a semicircle, for i < j < k the chord |pᵢp_k| is strictly the largest of the triple, so the triple is scalene iff |pᵢpⱼ| ≠ |pⱼp_k|, that is (Lemma 5) iff θⱼ − θᵢ ≠ θ_k − θⱼ. Every bisector bis(pᵢ, pⱼ) passes through O. We call a line ℓ through O *free* if every scalene triple contains a pair {pᵢ, pⱼ} with ℓ = bis(pᵢ, pⱼ).

**Lemma 24 (bisectors and the reduction).** (a) Two different pairs {pᵢ, pⱼ} have the same bisector only for the pairs {p₁, p₄}, {p₂, p₃} and only if θ₁ + θ₄ = θ₂ + θ₃.
(b) At least two of the four triples are scalene.
(c) There is at most one free line. If θ₁ + θ₄ = θ₂ + θ₃, the common bisector of p₁p₄ and p₂p₃ is free.
(d) Let ℓ be the free line if there is one, and let K be the set of points of S other than O, p₁, …, p₄ that are not on ℓ. Then |S| ≤ 7 + |K|, and |S| ≤ 5 + |K| if there is no free line.
(e) Let z ∈ K. Then |z| ≠ 1. If z is on the bisector m of some pair, then m is not free and z is on no other bisector; let 𝒯(z) be the set of scalene triples none of whose pairs is bisected by m. If z is on no bisector, let 𝒯(z) be the set of all scalene triples. Then 𝒯(z) is not empty, and for every T ∈ 𝒯(z) the point z lies on a circle whose centre is a point of T and whose radius is a distance of T.

*Proof.* (a) The bisector of pᵢ, pⱼ has the direction (θᵢ + θⱼ)/2 modulo π. All sums θᵢ + θⱼ lie in an interval of length less than 2π, so two pairs have the same bisector iff the sums are equal. θ₁ + θ₂ = θ₃ + θ₄ and θ₁ + θ₃ = θ₂ + θ₄ are impossible, and pairs with a common point have different sums.
(b) Let a, b, c > 0 be the consecutive gaps. The triples {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4} are not scalene iff a = b, a = b + c, a + b = c, b = c, respectively. The pairs of equations {a = b, a = b + c}, {a = b + c, a + b = c}, {a + b = c, b = c} give c = 0, b = 0, a = 0, respectively, and every three of the four equations contain one of these pairs. So at most two triples are not scalene.
(c) If ℓ bisects two pairs, then by (a) they are {p₁, p₄}, {p₂, p₃}, and every triple contains one of them, so ℓ is free. If ℓ bisects exactly one pair {pᵢ, pⱼ} and is free, every scalene triple contains pᵢ and pⱼ. By (b) there are two scalene triples, and two different triples of a four-set have exactly one pair in common; so {pᵢ, pⱼ} is determined, and there is at most one such line. If both kinds occurred, then θ₁ + θ₄ = θ₂ + θ₃, so the gaps are x, y, x, and the triples {1,2,4} and {1,3,4} are scalene; they have only the pair {p₁, p₄} in common, which is bisected by the first line. So there is at most one free line.
(d) S consists of O, p₁, …, p₄, the points of S∖{O} on ℓ, at most 2 by (H) since O ∈ ℓ, and K.
(e) |z| ≠ 1 by (H), as the unit circle already contains p₁, …, p₄. Different bisectors meet only in O, and z ≠ O. If z is on a bisector m, m ≠ ℓ, so m is not free and 𝒯(z) is not empty; if z is on no bisector, 𝒯(z) is not empty by (b). Let T ∈ 𝒯(z). The set T ∪ {z} repeats a distance. The three distances of T are different, and |zpₐ| = |z p_b| with pₐ, p_b ∈ T would put z on bis(pₐ, p_b), which is not m because T ∈ 𝒯(z), and is no other bisector. So one of the distances from z to the points of T equals a distance of T. ∎

### 8.1 Very short arcs

**Lemma 25 (hand lemma).** If 𝓛 < 2 arcsin(1/8) = 0.2506…, then |S| ≤ 19. This holds for every position of p₁, …, p₄ on the arc, rigid shapes included.

*Proof.* Put c = |p₁p₄| = 2 sin(𝓛/2) < 1/4, the largest of the six chords. Let ℓ and K be as in Lemma 24, and W = K ∪ {p₁, …, p₄}. By Lemma 24(d) it suffices to show |W| ≤ 16, since S ⊆ {O} ∪ (ℓ ∩ S ∖ {O}) ∪ W, and ℓ contains at most 2 points of S∖{O}; if there is no free line, |S| ≤ 1 + |W|.

*Step 1: size.* By Lemma 24(e) every z ∈ K is at distance at most c from some p_m, since the distances of a triple are chords, at most c; this is trivially true for z = pᵢ. So for w, w′ ∈ W, |ww′| ≤ |wp_m| + |p_mp_n| + |p_nw′| ≤ 3c, and |w| ≥ |p_m| − c = 1 − c. As c < 1/4, 3c < 1 − c.

*Step 2: three moduli.* If w₁, w₂, w₃ ∈ W have three different moduli, then {O, w₁, w₂, w₃} repeats a distance. The three distances |wₖ| are different and each is larger than each of the distances |wₐw_b| by Step 1. So two of |w₁w₂|, |w₁w₃|, |w₂w₃| are equal.

*Step 3: counting.* Divide W into classes of equal modulus. Each class lies on a circle about O and has at most 4 points by (H). Let there be k classes, of sizes n₁ ≤ n₂ ≤ … ≤ n_k ≤ 4. If k ≤ 4, |W| ≤ 16. Let k ≥ 5, let X, Y be classes of sizes n₁, n₂, and fix x ∈ X, y ∈ Y, d = |xy|. For a point w of another class, by Step 2 applied to x, y, w, we have |wx| = d, or |wy| = d, or |wx| = |wy|. The circle about x of radius d contains at most 4 points of S, one of which is y; likewise the circle about y; the line bis(x, y) contains at most 3 points of S. So the k − 2 other classes have at most 3 + 3 + 3 = 9 points together, and (k − 2)n₂ ≤ 9. For k = 5 this gives n₁ ≤ n₂ ≤ 3 and |W| ≤ 3 + 3 + 9 = 15; for k ≥ 6, n₂ ≤ 2 and |W| ≤ 2 + 2 + 9 = 13. So |W| ≤ 16 and |S| ≤ 1 + 2 + 16 = 19. ∎

No ratio of the gaps enters, and points of S may come arbitrarily close to each other; the lemma covers the shapes in which two of the pᵢ nearly merge, at any angle 𝓛 below the bound. The free line is used only through Lemma 24(c): if there were two free lines, each could carry 2 further points.

### 8.2 The shapes

**Lemma 26.** After a rotation, and possibly a reflection, the angular positions of p₁, …, p₄ are 𝓛 times one of the following.

- (sym) 0, (1−t)/2, (1+t)/2, 1 with 0 < t < 1;
- (in) 0, t, 1/2, 1 with 0 < t < 1/2;
- (out) 0, t, 2t, 1 with 0 < t < 1/2.

Two of the six chords with different lengths as functions of t are equal only for t = 1/3 in (sym), t = 1/4 in (in), t = 1/4, 1/3 in (out). For these *rigid* values the positions are proportional to 0,1,2,3 or, up to reflection, to 0,1,2,4. For all other t:

(a) the scalene triples are all four in (sym), and the three triples other than {0, 1/2, 1} in (in) and other than {0, t, 2t} in (out);

(b) no point pᵢ and chord length c have the property that every scalene triple contains pᵢ and has a side of length c;

(c) in (sym) the six bisectors are five different lines, and the common bisector of p₁p₄ and p₂p₃ (the *axis*) is the free line; in (in) and (out) the six bisectors are six different lines and there is no free line.

*Proof.* {p₁, …, p₄} is tame. By Lemma 5 and the list in the proof of Lemma 4 the consecutive gaps x, y, z satisfy x = z, x = y, y = z, z = x + y or x = y + z. The first is (sym). The second is (out) with gaps t, t, 1 − 2t, and the third its reflection. The fourth is (in) with gaps t, 1/2 − t, 1/2, and the fifth its reflection.

By Lemma 5 chords are equal iff the gaps are. The gaps are (1−t)/2, t, (1+t)/2, 1 in (sym); t, 1/2−t, 1/2, 1−t, 1 in (in); t, 1−2t, 2t, 1−t, 1 in (out). In the given ranges two of these are equal only as follows: t = (1−t)/2, so t = 1/3; t = 1/2 − t, so t = 1/4; t = 1 − 2t, so t = 1/3; 2t = 1 − 2t, so t = 1/4; 2t = 1 − t, so t = 1/3. The positions are then in proportion 0,1,2,3 for (sym) and for (out) with t = 1/3; 0,1,2,4 for both cases t = 1/4.

(a) A triple is not scalene iff its two gaps are equal; (a) follows by inspection.

(b) In (sym) no point is in all four triples. In (in) only the point t is in all three; the gaps in the triples are {t, 1/2−t, 1/2}, {t, 1−t, 1}, {1/2−t, 1/2, 1−t}. The first two have only t in common, and t is not in the third. In (out) only the point 1 is in all three; the gaps are {t, 1−t, 1}, {2t, 1−2t, 1}, {t, 1−2t, 1−t}. The first and the third have t and 1−t in common, and neither is in the second for a t that is not rigid.

(c) By Lemma 24(a) only p₁p₄ and p₂p₃ can share a bisector, and they do iff θ₁ + θ₄ = θ₂ + θ₃, which holds in (sym) and in no other family for t not rigid. The axis is free by Lemma 24(c). In (in) and (out) there are three scalene triples by (a); three different triples of a four-set have no pair in common, so no line bisecting one pair is free. ∎

### 8.3 Shapes with a rigid ratio

Here the four points are e^{ikt}, k ∈ T, with T = {0,1,2,3}, 0 < 3t < π, or T = {0,1,2,4}, 0 < 4t < π. Write p_k = e^{ikt} for k ∈ T, now with k ∈ T as index, cₙ = 2 sin(nt/2) for the chord of n steps, and (a, n) for the circle with centre p_a and radius cₙ. Let B = {O} ∪ {p_k : k ∈ T}. No three points of B are collinear, because the arc is shorter than a semicircle. By (H) the unit circle contains only the four points p_k of S; so |zO| ≠ 1 for z ∈ S∖B.

**Lemma 27 (points near O).** Let 0 < ρ ≤ 0.2, and let ρ be less than the distance of O from each of the six lines p_ip_j. Then at most 4 points of S other than O have a distance less than ρ from O.

*Proof.* Let M consist of O and these points. We claim that every set X of three points of M repeats a distance. Suppose not. For each k ∈ T the set X ∪ {p_k} repeats a distance. Its three distances inside X are different and less than 2ρ, and the other three are more than 1 − ρ > 2ρ. So p_k is on the bisector of two points of X. There are three such bisectors and four points p_k, so two of these are on the same bisector, which is then the line p_ip_j. This line contains the midpoint of two points of X, which is at distance less than ρ from O, a contradiction. So the claim holds, and |M| ≤ 6 by Lemma 17. If |M| = 6, some point of M ⊂ S has the same distance from five points of S, against (H). So |M| ≤ 5. ∎

**Lemma 28 (curves).** The scalene triples of T are {0,1,3}, {0,2,3}, respectively {0,1,4}, {1,2,4}. Let the *axis* be the bisector of p₀, p₃, respectively of p₁, p₄. It contains O, no p_k, and at most two points of S∖B. Every point of S∖B off the axis lies on one of the 12 circles (a, n), 0 ≤ a ≤ 3, 1 ≤ n ≤ 3 for T = {0,1,2,3}, respectively on one of the 14 circles (0;1,3,4), (1;1,2,3,4), (2;1,2,3), (4;1,2,3,4) for T = {0,1,2,4}, and it satisfies for each scalene triple a condition other than the axis.

*Proof.* Every z ∈ S∖B satisfies a condition for each scalene triple (Lemma 2). A condition that serves both is one of these: the axis and the circles (0,n), (3,n) with n = 1, 2, 3; respectively the axis and the circles (1,1), (1,3), (4,1), (4,3). No p_k is on the axis: its directions are 3t/2, respectively 5t/2, modulo 180°, and no k ∈ T satisfies kt ≡ 3t/2 or 5t/2 modulo 180°, because |k − 3/2|t ≤ 3t/2 < 90°, respectively |k − 5/2|t ≤ 5t/2 < 180°, and the difference is not 0. As O is on the axis, the axis contains at most two points of S∖B by (H). A point z ∈ S∖B off the axis satisfies one condition for each triple. They are not both bisectors, since two different bisectors meet only in O. So z lies on one of the circles about a point of a scalene triple with radius a chord of this triple; these are the circles listed. ∎

**Lemma 29 (rigid shapes).** For T = {0,1,2,3} and for T = {0,1,2,4}, |S| ≤ 19.

*Proof (computer-assisted).* If t < 0.0833, respectively t < 0.0625, the arc from the first to the last point is shorter than 0.2506 < 2 arcsin(1/8), and Lemma 25 gives |S| ≤ 19. For the other t we use the following claim.

> **Claim C13.** S∖B has at most 14 points, if T = {0,1,2,3} and 0.0833 ≤ t < π/3, and if T = {0,1,2,4} and 0.0625 ≤ t < π/4.
> *Program:* `9_rigid_ratios/third/all_points.cpp` with `geometry.h`.

So |S| ≤ 5 + 14 = 19. ∎

**Method for Claim C13.** We may assume |S| ≥ 12, since otherwise |S∖B| ≤ 6; so Lemma 20(b) can be used. One search counts all points of S∖B, those on the axis included. The range of t is cut into intervals J, and all quantities are enclosed in interval arithmetic with outward rounding.

*Points near O.* If no |cₙ − 1| is less than 0.06, for n ≤ 3, respectively n ≤ 4, no circle (a, n) comes closer than 0.06 to O, and nothing has to be done. Otherwise the points of S∖{O} at distance less than ρ from O are counted as one object with the weight 4 by Lemma 27; ρ is the smaller one of 0.2 and 0.999 times a lower bound for the distance cos(3t/2), respectively cos 2t, of the line through the first and last point p_k from O, provided that ρ > 0.05. This fails only for T = {0,1,2,3} near t = π/3. If it fails and t ≥ 1.0138, then ρ = 0.05 and only the points off the axis are counted in this object; their number is at most 4 by Lemma 30 below, whose proof does not use this claim. (If it fails for J and J contains smaller t, J is halved.)

*Cells.* The circles and the part |x| ≤ 8 of the axis are cut into arcs (*cells*), and each cell is replaced by a disc that contains it for all t ∈ J. A cell is dropped if its points are certainly in the disc about O just described, or, for a cell of a circle, certainly fail the conditions of Lemma 28. Two cells are joined unless this is excluded by the cover rule of Section 7 with respect to B: for z, z′ in the two cells the set E = {x ∈ B : |zx| = |z′x|} lies on bis(z, z′) and contains x or y for each pair x, y ∈ B for which no other equality in {z, z′, x, y} is possible. If both cells are on the circle (a, n), then p_a ∈ E. The weight of a cell, an upper bound for the number of points of S∖B in it, is given by the bounds 1 to 3 of Section 7, which use here that S has at most 4 points on a circle about a point of S. For a cell of the circle (a, n) they are applied to the points of S on this circle, and only those p_k that are on the circle, that is |k − a| = n, are subtracted if they are certainly in the disc. By (H) a circle (a, n) contains at most 4 points of S, the p_k on it included, and the axis at most two points of S∖B.

*Far points of the axis.* Let z ∈ S be on the axis at distance more than 8 from O; take the axis as the first coordinate axis, so z = (x, 0). Let z′ ∈ S∖B be off the axis. Then |z′| ≤ 3, |z′y| ≤ 4 for y ∈ B, |zz′| ≥ 5 and |zy| ≥ 7. So for y, y′ ∈ B an equality in {z, z′, y, y′} is an equality in {z′, y, y′}, or |zy| = |zz′| or |zy′| = |zz′|, or |zy| = |zy′|. The last one holds only for two points of B that are symmetric to the axis, and for O and p_k if x = 1/(2cos θ), where θ is the angle of p_k from the axis; this needs |cos θ| < 1/16. So the set {y ∈ B : |zy| = |zz′|} lies in one class of points of B with the same distance from z, and each pair y, y′ outside this set must repeat a distance in {z′, y, y′} or have equal distances from z. If this is certainly impossible, z′ is not joined to z. There is at most one point x = 1/(2cos θ) for each value of θ; these special points and the other far points are treated as two kinds of objects. Further, if w₁, w₂, w₃ ∈ S are at distance less than 3 from O and have three different distances less than 4.9, then z has the same distance from two of them, w and w′ say, which needs 2x(w_x − w′_x) = |w|² − |w′|² with |x| > 8; if this is impossible for all three pairs, w₁, w₂, w₃ and z do not occur together.

*Reduction.* Let g = 14. For each cell one adds up the weights of the cells joined to it, with at most 4 − m points for a circle with m of the points p_k on it, at most 2 for the axis and at most 4 for the points near O. Cells inside small discs of radius 0.03 about the p_k and, near t = π/3, about some points of a triangular lattice are counted for this disc instead, with its bound from 1 to 3. A cell for which the sum is at most g is removed, as S∖B has at most g points if a point of S lies in it; in the same way joins are removed. The remaining cells are halved, and this is repeated. In the end the remaining cells are united to clusters, as in Section 7, and a branch and bound search over the clusters, with the necessary conditions listed there, shows that there are at most g points. If this fails, J is halved.

The program closes 460 intervals for T = {0,1,2,4}, and 634 and 68 intervals for T = {0,1,2,3} on [0.0833, 1] and [1, 1.0471975512]. No parameter is left out. The accuracy assumed for sine and cosine is 4·10⁻¹⁶, as in Claim C12(i). `all_points.cpp` and `families.cpp` have the interval arithmetic and the bounds 1 to 3 in common and do not support each other.

**A second derivation, for all t outside two short windows.** The bound |S| ≤ 21, which is all that is needed, follows independently from other programs. Let 𝒩 be the set of points of S∖{O} off the axis at distance less than 0.05 from O, and 𝒦 the set of points of S∖B off the axis at distance at least 0.05 from O. Then

 (1) |S| ≤ 5 + 2 + |𝒩| + |𝒦|.

If 𝒩 is not empty, a circle (a, n) comes closer than 0.05 to O, so |cₙ − 1| < 0.05 for some n ≤ 3, respectively n ≤ 4. This means that t is in one of the intervals

 (2) [0.3299, 0.3686], [0.4949, 0.5529], [0.9898, π/3) for {0,1,2,3}; [0.2474, 0.2765], [0.3299, 0.3686], [0.4949, 0.5529] for {0,1,2,4}.

In all cases |𝒩| ≤ 4: for T = {0,1,2,4}, t ≤ 0.5529 and for T = {0,1,2,3}, t ≤ 1.0138 the lines p_ip_j have distance at least cos 1.106, respectively cos 1.5207, from O, both more than 0.05, and Lemma 27 applies with ρ = 0.05; for T = {0,1,2,3} and t ≥ 1.0138 this is Lemma 30.

> **Claim C14.** Let T = {0,1,2,4} and 0.0625 ≤ t ≤ 0.7853982 (this is more than π/4), or T = {0,1,2,3} and 0.0833 ≤ t ≤ 1.047188, and let t be outside the intervals [0.523589, 0.523608] and [0.897596, 0.897599] in the case T = {0,1,2,3}. Then |𝒦| ≤ 14, and |𝒦| ≤ 10 if t is in one of the intervals (2).
> *Programs:* `9_rigid_ratios/first/cells.cpp` and `9_rigid_ratios/second/cells2.cpp`. The two share no code with each other or with `all_points.cpp`. The second one leaves out also the interval [0.523597, 0.523601] in the case T = {0,1,2,4}.

> **Claim C15.** If T = {0,1,2,3} and |t − π/6| ≤ 10⁻⁵, then |𝒩| + |𝒦| ≤ 13.
> *Programs:* `12_windows/clusters.cpp` and `search.py`, which share no code with the others; tests: `test_pairs.cpp` with `pairs.py`, and `random_sets.py`.

By (1) this gives |S| ≤ 5 + 2 + 0 + 14 = 21 outside the intervals (2), |S| ≤ 5 + 2 + 4 + 10 = 21 in them, and |S| ≤ 5 + 2 + 13 = 20 for t near π/6. What is left for {0,1,2,3} are the two windows 0.897596 < t < 0.897599 (about t = 2π/7, where the four points belong to a regular heptagon) and 1.047188 < t < π/3. *In these two windows the bound rests on `all_points.cpp` alone.*

*Method for Claim C14.* The circles are cut into arcs (*cells*) and the t-range into intervals. For a cell and an interval of t all distances are enclosed by first-order expressions in t and in the position on the cell, with a bound for the second-order error; lengths are divided by c₁, so that t = 0 is an ordinary value. A cell is discarded if its points are certainly closer than 0.05 to O, or certainly do not satisfy the second condition (Lemma 28). Two cells are joined unless they certainly contain no two different points z, z′ of S. The test for this is as follows.

(i) For all x, y ∈ B, x ≠ y, the set {z, z′, x, y} repeats a distance. Let E = {x ∈ B : |zx| = |z′x|}. The points of E are on bis(z, z′), so |E| ≤ 2, and if |E| = 2, then z′ is the mirror image of z in the line through the two points of E. So two cells are joined only if there is a set E with these properties, all equalities being possible within the enclosures, that contains x or y for each pair x, y for which no other equality in {z, z′, x, y} is possible.

(ii) Equalities on a circle (a, n) are decided by angles where this can be done exactly. Two points of (a, n) are equidistant from x iff the mean of their directions from p_a is the direction of x modulo 180°. The points z of (a, n) with |z| = 1 are e^{i(a±n)t}. If p_j is on (a, n), the only points z of (a, n) with |zp_k| = |p_jp_k| are p_j and its mirror image in the line p_ap_k.

Each cell gets a weight, an upper bound for the number of points of 𝒦 in it. The weight is 1 if by the test (i) it cannot contain two points of S. It is 2 if two such points must be mirror images in one fixed line through the centre; then there cannot be three. Otherwise it is 4, which is correct by (H), as the cell is shorter than a semicircle and its centre is in S. There is one exception, which gives weight 2:

(iii) Let T = {0,1,2,3}, t ≥ 0.3, and let a cell of length at most 0.05 on (0,2), for t in an interval of length at most 0.05, contain p₂ for some t of the interval. Then S contains at most two points of the cell different from p₂. The same holds for (3,2) and p₁, by reflection. *Proof.* Let z, z′ be two such points and let φ, φ′ be their angles from p₂, seen from p₀, positive on the side of p₃; |φ|, |φ′| ≤ 0.1. In {z, z′, p₁, p₃} we have |p₁p₃| = c₂ ≥ 1.73 c₁, and |zp₂| ≤ 0.1c₂ ≤ 0.2c₁, so that the distances of z and z′ from p₁ and p₃ are between 0.8c₁ and 1.2c₁, while |zz′| ≤ 0.05c₂ ≤ 0.1c₁. So two of the four middle distances are equal. The directions of p₁ and p₃ from p₀ make the angle t/2 ≥ 0.15 with that of p₂, on different sides. So |zp₁| is strictly increasing in φ and |zp₃| strictly decreasing, and for φ = 0 both are c₁. Therefore |zp₁| ≠ |z′p₁|, |zp₃| ≠ |z′p₃|, and |zp₁| = |zp₃| would give φ = 0. There remain |zp₁| = |z′p₃| and |z′p₁| = |zp₃|, and in both cases φ and φ′ have different signs. So no two points of S in the cell are on the same side of p₂. ∎

By (H) a circle (a, n) contains at most 4 points of S, the points p_k included. So the first program counts the cells of one circle (a, n) with at most 4 − m points in all, m being the number of the p_k on this circle.

The second program uses the test (i) and the weights 1, 2 and 4 above, but not the exception (iii). Cells on one circle that lie together in an arc shorter than a semicircle are counted with at most 4 points in all, by (H). In addition it uses three caps, each proved by hand.
(a) If the cells lie in an arc A of a circle about p_a, of angular length at most 0.05, and some x ∈ B has distance to every point of A larger than the length of A and its direction from p_a is not that of a point of A modulo 180°, then A contains at most 3 points of S. Indeed, |zx| is strictly monotone for z moving along A, so the points of A have different distances from x, and each of these is larger than every chord of A. Hence for three points of S ∩ A the set of them and x repeats a distance only among the three chords, so the middle point is at equal arc length from the other two. If z₁, z₂, z₃, z₄ ∈ S ∩ A in this order, the triples z₁z₂z₃ and z₁z₂z₄ give z₃ = z₄, a contradiction.
(b) If the cells lie in a disc D and the points of B whose distance from D exceeds the diameter of D are not contained in any three lines meeting D, then |S ∩ D| ≤ 7. Indeed, for three points of S ∩ D the three bisectors of their pairs meet D, so one of those points x of B is on none of them; then the three distances from x are different and larger than the mutual distances, and the three points repeat a distance among themselves. Lemma 17 gives |S ∩ D| ≤ 6, so 7 is correct. (The program asks for more than this: it uses only points of B whose distance from the centre of D is at least four times the radius, and t ≥ 0.1.)
(c) For T = {0,1,2,4} a point e^{iJt} with 0 < J < 4, J ≠ 1, 2, that is J = 3, is not in S: otherwise e^{i0t}, …, e^{i4t} would give five points of S on a short arc centred at O ∈ S, which (H) forbids.

Assign to each point of 𝒦 a cell containing it. The cells obtained are pairwise joined, and |𝒦| is at most the sum of their weights. Let g be the bound to be shown, 14 or 10. The program shows by a branch and bound search that no set of pairwise joined cells is counted with more than g points; where this fails, cells and t-interval are halved, and cells that are in no set with a count of more than g are dropped. In the finer subdivisions the search also uses that {z, z′, z″, x}, x ∈ B, and sets of four points of 𝒦 repeat a distance.

*Method for Claim C15.* Take the axis as the first coordinate axis, so that p_k has the angle (k − 3/2)t. The 12 circles are cut into cells, and each cell is replaced by a disc that contains it for all t of the window. A cell is dropped if it is certainly closer than 0.05 to O, or if it lies on a circle about p₁ or p₂ and certainly satisfies no condition for the other scalene triple. Two cells are joined by the test (i) of the preceding method; in addition |z| = 1 is impossible for z ∈ 𝒦, since the unit circle contains only the four points p_k of S. By (H) a circle (a, n) contains at most four points of S, of which some are among the p_k; so it contains at most 3 points of 𝒦 for a = 0, 3 and for n = 2, a = 1, 2, at most 2 for n = 1, a = 1, 2, and at most 4 for n = 3, a = 1, 2. Fix a number g. Cells and joins that cannot belong to a set of g pairwise joined points under these caps are deleted, and the remaining cells are halved, nine times. So if |𝒦| ≥ g, then 𝒦 lies in the remaining cells. For g = 10 they form 71 small clusters.

A cluster is enclosed in a disc q. If two points z, z′ of S lie in q and x, y ∈ S are such that the distances of q from x and from y, |xy| and |zz′| are certainly different, then x or y is on bis(z, z′), a line that meets q (*cover rule*). Only 3 of the 71 clusters can contain two points of 𝒦, and each of them, together with a point p_k that it may contain, contains at most 3 points of S. This is seen as follows. If the cover rule for x, y ∈ B shows that one point c ∈ B is on the bisector of any two points of S in q, then these points are on one circle about c, on a short arc. Three of them that repeat no distance would put every point of B that is far from q on a bisector through c and q, and some point of B is certainly not on such a line. So every three of them repeat a distance, and as in the proof of Lemma 17 there are at most three.

The disc of radius 0.05 about O is treated as one more cluster with at most 4 points of 𝒩 (Lemma 27). A branch and bound search over the clusters, which uses the joins, the condition that {z, z′, z″, x}, x ∈ B, and every four points of 𝒦 repeat a distance, and the cover rule for every cluster with more than one point against all points chosen, finds that |𝒩| + |𝒦| is at most 13 if all of 𝒦 lies in the clusters. Otherwise |𝒦| ≤ 9, so |𝒩| + |𝒦| ≤ 13.

### 8.4 Four equally spaced points, step near 60°

**Lemma 30.** Let T = {0,1,2,3} and 1.0138 ≤ t < π/3, and let 𝒩 be the set of points of S∖{O} off the axis at distance less than 0.05 from O. Then |𝒩| ≤ 4.

*Proof.* Put c = c₁ = 2 sin(t/2) < 1, e = 1 − c, d = π/3 − t, and let ℓ be the line p₀p₃.

> **Claim C16.** For 1.0138 ≤ t ≤ π/3: 2 sin t > 1.05, 2 sin(3t/2) > 1.05, e < 0.03, cos t > 0.05, c² + c − 1 > 0, c⁶ − 6c⁴ + 9c² − 1 > 0, e ≥ 0.86 d, √(1.72c)·cos 3d > 3√d, and the inequalities marked (∗) below hold.
> *Programs:* `10_near_60/first/inequalities.py` (interval arithmetic), `10_near_60/second/balls.py` (ball arithmetic). The two share no code.

*Step 1: where 𝒩 lies.* A point of a circle (a, n) has distance at least |cₙ − 1| from O, and c₂, c₃ > 1.05. So 𝒩 is contained in the circles (a, 1). Let z ∈ 𝒩 be on (1,1) but not on (0,1) or (3,1). This circle does not serve {0,2,3}, so z satisfies a condition for this triple. The bisector of p₀, p₃ is the axis, which is excluded. The bisector of p₀, p₂ is the line Op₁; it gives the point z₁ = e p₁, since the other intersection is far from O. The bisector of p₂, p₃ passes through O and has distance sin(3t/2) from p₁. With s = sin(t/2) < 1/2 we have sin(3t/2) = 3s − 4s³ > 2s = c, so it does not meet the circle. A circle of radius c₂ or c₃ has no point near O. The circle (2,1) meets (1,1) on the axis. So z = z₁. In the same way a point of 𝒩 on (2,1) but not on (0,1) or (3,1) is z₂ = e p₂. Hence

 𝒩 = A ∪ B ∪ (a subset of {z₁, z₂}), A ⊂ (0,1), B ⊂ (3,1).

The reflection in the axis exchanges p_k and p₃₋ₖ, the two circles, and z₁ and z₂.

Points of A are written a(f) = 1 − c e^{−if} = (1 − c cos f, c sin f), with f > 0 on the side of p₁. We put

 F(f) = |a(f)|² = e² + 4c sin²(f/2), Δ(f − f′) = |a(f) − a(f′)|² = 4c² sin²((f − f′)/2).

From |a(f)| < 0.05 and c > 0.97 we get |f| ≤ 0.0513.

*Step 2: triples.* Let X be a set of three points of 𝒩 ∪ {O} that repeats no distance. Then the three pairs of X can be numbered so that ℓ is the bisector of the first, p₁ is on the bisector of the second and p₂ on the bisector of the third.

As in the proof of Lemma 27, each of p₀, …, p₃ is on the bisector of a pair of X. This bisector contains a point at distance less than 0.05 from O. The lines p_ip_j with |i − j| = 1, 2 have the distances cos(t/2), cos t > 0.05 from O. So a bisector containing two of the p's is ℓ. As there are three bisectors and four points, one of them is ℓ. It contains neither p₁ nor p₂, and p₁, p₂ are not on the same bisector.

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

which holds by Claim C16. So v > 30°. Since a and a′ are mirror images in ℓ, their directions add up to 2(90° − 3t/2). So u + v = 3t/2 < 90°, a contradiction.

(III) *|A| ≤ 3 and |B| ≤ 3.* Three points of A repeat a distance: otherwise by Step 2 p₁ would be on the bisector of two of them; this bisector passes through p₀, so it would be the line p₀p₁, whose distance from O is more than 0.05. So three points of A are equally spaced on their short arc, and as in the proof of Lemma 17 there cannot be four.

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

*Upper bound for e.* We have R = √(c − e²/Q²) ≤ √c − e²/(2√c Q²), P²/(2c) = Q²/2 − e²/(2c) and 3c − 1 − 2√c ≥ −2e. So (5) gives e²/Q² ≤ 2e + Q²/2 + e²/(2c). With x = e/Q² this is x² ≤ 2x + 1/2 + xe/(2c) ≤ 2.016x + 0.5, so x ≤ 2.24 (∗). Hence e ≤ 2.24 · 0.05² = 0.0056, and R² = 1 − e − ex ≥ 0.99² (∗), so b/2 ≥ sin(b/2) ≥ 0.99 sin(g/2) ≥ 0.99 (g/2)(1 − g²/24) ≥ 0.98 · g/2 (∗), that is b ≥ 0.98g. As b + g ≤ 0.0513, Q ≤ g ≤ 0.0513/1.98, and e ≤ 2.24Q² < 0.0016 (∗).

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

In this subsection the shape is (sym), (in) or (out) with t not rigid, and 𝓛 ≥ 1/4. Let K be as in Lemma 24(d). By Lemma 26(c),

 (†) |S| ≤ 7 + |K| in the case (sym), and |S| ≤ 5 + |K| in the cases (in) and (out).

So it suffices to show |K| ≤ 14 in (sym) and |K| ≤ 16 in (in) and (out). The points of S on the five or six non-free bisectors are not counted separately: they are put into the same compatibility graph as the other points.

**Circles.** By a *circle* (i, γ) we mean the circle about pᵢ whose radius is the chord of the gap γ, where pᵢ is a point and γ a gap of a common scalene triple; it *serves* the triples of this kind. There are 16 circles in (sym) and 19 in (in) and (out).

**Names of points on no bisector.** For z ∈ K on no bisector let C(z) be the set of circles through z. By Lemma 24(e) the circles in C(z) together serve all scalene triples. Two of them have different centres, since circles with the same centre have different radii. They have different gaps, since otherwise z would be on a bisector. By Lemma 26(b), C(z) has at least two members. Let 𝒫 be the list of all pairs {κ, κ′} of circles with different centres and different gaps that serve all scalene triples together, or do so after adding one or two circles about the other points. It has 72 members in (sym) and 108 in (in) and (out). Every pair of members of C(z) is in 𝒫, since the other members of C(z) complete it. Fix an order of 𝒫. The *name* of z is (κ, κ′, ±), where {κ, κ′} is the first pair of 𝒫 contained in C(z), and the sign tells which of the at most two common points of κ and κ′ is meant. If z has the name (κ, κ′, ±), then z is not on a circle (k, γ) if {κ, (k, γ)} or {κ′, (k, γ)} is a pair of 𝒫 earlier than {κ, κ′}, and not if γ is the gap of κ or κ′. For 20, 24 and 24 pairs in (sym), (in), (out) one common point of κ and κ′ is on the unit circle for all (𝓛, t); it is not in K, and the other common point gives only one name.

**Names of points on a bisector.** Let z ∈ K be on the bisector m of pᵢ, pⱼ. By Lemma 26(c) m is not the axis, and by Lemma 24(e) z is on no other bisector, and the circles through z serve all triples of 𝒯(z), the scalene triples that do not contain both pᵢ and pⱼ. Since |zpᵢ| = |zpⱼ|, the circles (i, γ) and (j, γ) are the same condition for z; we count them as one circle, which serves the triples served by either. Two circles through z have different centres, since circles with the same centre have different radii, and different gaps, since two circles (k, γ), (l, γ) with {k, l} ≠ {i, j} would put z on bis(p_k, p_l) ≠ m. As 𝒯(z) has at most two members (of the two triples that contain pᵢ and pⱼ at least one is scalene, by Lemma 26(a)), z lies on a circle that serves 𝒯(z) alone or together with one other circle through z. For each non-free bisector we list the circles κ that serve 𝒯 alone or can be completed in this way, with the list of completing circles, in a fixed order. The *name* of z is (m, κ, ±), where κ is the first circle of the list through z and the sign tells which of the at most two common points of m and κ is meant. There are 48 such pairs (m, κ) in (sym) and 69 in (in) and (out); for 2 of them in (in) and in (out) the line m passes through a point p_q and κ has the radius |p_kp_q|, so one common point is p_q, and only the other one is meant. In all, the lists have 72 + 48 = 120 pairs of curves in (sym) and 108 + 69 = 177 in (in) and (out), each pair with at most two names, one for each sign. Different points of K have different names.

**Compatibility.** Let z, z′ ∈ K be different. For all x ≠ y in {O, p₁, …, p₄} the set {z, z′, x, y} repeats a distance. Of the 15 possible equalities the following are excluded: |z| = 1 and |z′| = 1 (Lemma 24(e)), and for x, y ∈ {p₁, …, p₄}, |zx| = |zy| unless z is on bis(x, y), and the same for z′. If z or z′ is on bis(x, y) the set {z, z′, x, y} repeats a distance automatically. We define a graph Γ(𝓛, t). Its vertices are the names whose point exists, is on a circle for each triple of 𝒯 (for points on no bisector: for each scalene triple), and does not contradict the exclusions just described. Two vertices are joined if for each of the 10 pairs x, y either the set repeats automatically or one of the equalities that are not excluded holds. Then K is mapped injectively onto a set of pairwise joined vertices, and |K| is at most the size of the largest clique of Γ(𝓛, t).

**Lemma 31 (points near O).** If 𝓛 < 3.04, then at most 4 points of S∖{O} lie at distance less than 0.05 from O.

*Proof.* Let M consist of O and of all points of S at distance less than 0.05 from O. Let X be a set of three points of M, and suppose that X repeats no distance. For each k the set X ∪ {p_k} repeats a distance. Its three distances inside X are less than 0.1 and different, and the other three are more than 0.95. So p_k is on the bisector of two points of X. There are three such bisectors and four points p_k, so two of them, pᵢ and pⱼ, are on the same bisector, which is then the line pᵢpⱼ. This line contains the midpoint of two points of X, at distance less than 0.05 from O. But the distance of the line pᵢpⱼ from O is cos((θⱼ − θᵢ)/2) ≥ cos(𝓛/2) > cos(1.52) > 0.0507, a contradiction. So every three points of M repeat a distance, and |M| ≤ 6 by Lemma 17. If |M| = 6, some point of M has the same distance from five points of S, against (H). So |M| ≤ 5. ∎

So for 𝓛 < 3.04, |K| is at most 4 plus the largest clique of Γ(𝓛, t) restricted to the names whose point is not at distance less than 0.05 from O.

> **Claim C17.** For all 𝓛 ∈ [1/4, π) and all t in the open range of Lemma 26 that are not rigid, |K| ≤ 14 in the case (sym) and |K| ≤ 16 in the cases (in) and (out).
> The proof uses Lemma 31 and the statements (O) and (E′) below; (O) is verified with error probability at most 2⁻¹⁰⁴ (Appendix A). All other computations are in interval arithmetic with outward rounding, except Claim C18(i) (1000-digit arithmetic with a separation bound).
> *Programs:* `8_generic_arcs/first/` (`names.py`, `certificate.cpp`, `driver.py`, `covering.py`, `edges_check.py`; in `on_edges/` the programs `exact_shapes.py` and `curves.py` of Claim C18; in `orders/` the randomised verification of (O)). The name lists are computed by `names.py` and independently by `8_generic_arcs/second/names_check.py` (exact rational arithmetic, no shared code); the two lists are identical. There is no second program for the main part of this claim.

**Method for Claim C17.** The parameter set is covered by 103 rectangles in suitable coordinates (*charts*). A chart is a map (U, T) ↦ (𝓛, t). Most charts have 𝓛 = U and t = t₀ ± T, where t₀ is an end of the t-range or a rigid value, or t₀ = 0 for the middle of the range. Near 𝓛 = 2π/3 and 𝓛 = π, at an end or at a rigid value of t, several curves of special parameters meet; there the charts are monomial, 𝓛 = 𝓛₀ ± U^α T^β, t = t₀ ± U^γ T^δ, in four cases (charts 21, 22, 68, 69) with a term that follows the curve 𝓛(1 − T²/2) = 2π/3 in (sym), respectively 𝓛(1 − T²) = 2π/3 in (out), that is 𝓛(1 + t)/2 = 2π/3, respectively 𝓛(1 − t) = 2π/3. Spot charts are small neighbourhoods (|𝓛 − 𝓛₀|, |t − t₀| ≤ 0.001) of (𝓛, t) = (5π/6, 1/5) and (π/2, 1/3) in (sym) and of (5π/6, 2/5), (π/2, 1/3) in (out), and of the merging corners (π/3, 1) in (sym) and (π/3, 0) in (out); they are blown up by x = ±U, d = UT and x = UT, d = ±U, respectively x = dU, d = T and x = ±U, d = UT at the merging corners, where x = 𝓛 − 𝓛₀ and d = t − t₀ (charts 77 to 95 and 100 to 102). On the curve 𝓛(1 − t)/2 = π/3 in (sym) the chord |p₁p₂| equals the radius 1; with a = 𝓛(1 − t)/2 − π/3 four charts follow this curve near (π, 1/3) and (5π/6, 1/5): x = π − 𝓛 = U, a = U²T (chart 96); x = UT, a = ±U²T (97, 98); x = 𝓛 − 5π/6 = U², a = U²T (99). The program `covering.py` proves in rational arithmetic that the images of the charts cover all (𝓛, t) of the claim, with every spot square that is used covered by its charts. It uses the following facts. Near a corner (𝓛₀, t₀) write x = 𝓛 − 𝓛₀ and d = |t − t₀|. The charts x = ±U², d = U²T with 0 ≤ U ≤ A, 0 ≤ T ≤ B cover all points with 0 < |x| ≤ A², d ≤ B|x|. The charts x = ±UT², d = T² cover the points with x/d = ±U. The charts that follow a curve have x/d = 𝓛₀/(1−d) ± U², respectively (𝓛₀/2)/(1−d/2) ± U², with d = T²; for d₁ ≤ d ≤ d₂ they cover all x/d between k𝓛₀/(1−kd₂) − A² and k𝓛₀/(1−kd₁) + A², k = 1 respectively 1/2. The program checks in rational arithmetic that these sets cover a neighbourhood of each corner.

In each chart rectangles are subdivided. On a rectangle all coordinates and squared distances are computed in interval arithmetic with outward rounding, as Taylor polynomials in (U, T) with interval coefficients. An equality is regarded as possible unless the interval of the difference, or its mean value form about the centre of the rectangle, or the form of second order, excludes 0. Equality of two of the chords |pᵢpⱼ| is decided exactly by Lemma 26. (Lemma 26 is used in the closed rectangles also where they touch a rigid value of t, although two different chords are equal there. This is allowed, because C17 is claimed only for t that are not rigid; for these the graph Γ(𝓛, t) is contained in the graph of the rectangle.) Two names are joined unless for one of the 10 pairs all equalities that are not excluded are impossible. If the upper end of 𝓛 on the rectangle is less than 3.04, the names whose point is certainly at distance less than 0.05 from O are removed and 4 is added (Lemma 31). The clique number of this larger graph is bounded by colouring and branch and bound. If the bound is at most 14 in (sym), respectively 16, the rectangle is done; otherwise it is halved. In all charts this process ends, with the exception of finitely many rectangles in the charts 0, 2, 14, 48, 54, 59, 71, which are checked in rational arithmetic (`driver.py`) to lie inside the spot squares, and of rectangles in the charts 6 and 77 along the curve a = 0, which are checked in rational arithmetic to lie in the regions covered by the charts 96 to 99 (with y = |a|/x: chart 96 covers |a| ≤ 4.09x², the charts 97, 98 cover y ≤ 0.001, x ≤ 0.3y, chart 99 covers 0 < x ≤ 9·10⁻⁴, |a| ≤ 0.01x).

*Edges.* On an edge U = 0 or T = 0 of a chart points merge, or circles touch, and many differences vanish there identically. For rectangles near an edge a difference that vanishes to the order k on the edge is divided by U^k or T^k; this is done by using the Taylor coefficient of order k and higher. One order k is stored for each edge, each pair of names and each equality, and for each name and each circle about a third point; and one order for each discriminant, for its companion (the numerator of the coordinate along the line of centres, or along the bisector), and for each chord |pᵢpⱼ|. The last three do not depend on a sign. Each order is used on the whole edge. The division is legitimate at the points of the rectangle with U > 0 and T > 0 for any k not larger than the true order of vanishing on the edge; a value of k that is too small can only add edges to the graph. *At a point of the edge itself the equality may hold although the divided difference is not 0*, so the certificate makes no statement at the points of an edge that carries a table. These points are not parameters of the claim (two points merge, t is rigid, or 𝓛 = π), with the following exceptions, which are admissible shapes and are treated separately (Claim C18): the point (𝓛, t) = (5π/6, 1/5) in (sym), on the edge U = 0 of the charts 77 to 80 and 99; the point (5π/6, 2/5) in (out), on the edge U = 0 of the charts 92 to 95; the curve 𝓛(1 + t)/2 = 2π/3 in (sym), the edge U = 0 of the charts 21, 22; and the curve 𝓛(1 − t) = 2π/3 in (out), the edge U = 0 of the charts 68, 69. (In the spot charts the variable T ranges over [−1, 1], so T = 0 is not an edge; the edge U = 0 is the centre of the spot. On the edges U = 0 of the charts at 𝓛 = π and the edges T = 0 of the corner and merging charts, 𝓛 = π or t is an end or a rigid value.)

> **Claim C18.** (i) At (𝓛, t) = (5π/6, 1/5) in (sym) (points at 0°, 60°, 90°, 150°) and at (5π/6, 2/5) in (out) (points at 0°, 60°, 120°, 150°) there are 52, respectively 79, candidate points for K, and the largest set of pairwise compatible ones has 6 points in both cases. So |K| ≤ 6 there.
> (ii) On the curves 𝓛(1 + t)/2 = 2π/3 in (sym) and 𝓛(1 − t) = 2π/3 in (out), for t not rigid, |K| ≤ 14, respectively |K| ≤ 16.
> *Programs:* `8_generic_arcs/first/on_edges/exact_shapes.py` for (i): all coordinates and squared distances lie in ℚ(e^{2πi/24}) with at most two square roots adjoined; they are computed with 1000 digits, and two numbers count as equal if they differ by less than 10⁻⁴⁰⁰; the program reports an ambiguity if a difference lies between 10⁻⁴⁰⁰ and 10⁻⁴⁰, and none occurs. A nonzero difference of two compared numbers is, after multiplication by a fixed integer, a nonzero algebraic integer of degree at most 32 whose conjugates are less than 10⁶ in absolute value, so its absolute value exceeds 10⁻²⁰⁰; this bound for the conjugates is estimated by hand and not by the program. `curves.py` for (ii), interval arithmetic. One program each.

For (ii) the certificate is run on the edge U = 0 itself, for 0 < T ≤ 0.32 (t = 1 − T² in (sym), t = T² in (out)), with U = 0 fixed and no division by powers of U; the other points of the two curves with t not rigid are not on an edge that carries a table, and there the certificate of Claim C17 applies. The orders on the edge T = 0 are taken from the stored tables. For the pairs of circles whose discriminant has positive stored order on U = 0 (8 pairs) the discriminant vanishes identically at U = 0, the two circles touch, and the common point is taken with height 0 exactly; its order on T = 0 is the minimum of the orders of its two names. This is legitimate because the sum over the two signs of a difference is analytic in (U, T) and divisible by T^k, and at U = 0 it is 2 or 4 times the difference. The result: closed at 14 in (sym) (largest bound found 14) and at 16 in (out) (largest bound found 16, on chart 69) (`verify/output/8a_curves.txt`). So every parameter of Claim C17 is either one of the exceptions of Claim C18 or the image of a point of a chart that is not on an edge with a table (by `covering.py` and the list of edges above), and there the certificate applies.

*How the orders are found.* Interval evaluation at points of the edge gives a number k₁ such that a coefficient of order k₁ is certainly not zero, so the order at a general point of the edge is at most k₁. The same formulas are evaluated in a field with p² elements at a point of the edge, for one prime p near 2⁶¹; this gives a number k₂. In the field the two names of one pair of circles (or of a line and a circle) may be matched with those of the interval run in either order. So k₁ is kept only if the sums of k₁ and of k₂ over all possible matchings agree; otherwise the minimum of k₁ and of the values of k₂ over all matchings is used, and at least 0. For discriminants, numerators and chords the program demands k₁ ≤ k₂ and uses k₁. Of the 103 charts 96 have tables (the other seven use no orders). This is only how the tables are produced; their correctness is verified separately, as follows.

*What is used.* The stored orders are used at every point of the rectangle with U > 0, T > 0 near an edge where the points concerned are real and the divided discriminant, that is, the discriminant divided by its power of U or T, is positive. In a rectangle that touches both edges the discriminant and the differences are divided by the powers of U and of T; this is legitimate near the corner too, since an analytic function that has order at least a on U = 0 and at least b on T = 0 is divisible by UᵃTᵇ. A name whose divided discriminant is not positive on a rectangle has no real point there; it is not used, and no difference involving it is divided. This is justified by two statements, proved in this order: (O) for discriminants, companions and chords; (E′); (O) for the differences.

(O) *Every stored order 0 < k ≤ 8 is not larger than the order of vanishing of the corresponding difference (or discriminant, numerator, chord) at a general point of the edge,* that is, at all but finitely many points of the interval of the edge on which the names concerned are used. (Stored values above 8 are not used as orders.)

(E′) *On every edge and for every name, the set of points of the edge where the divided discriminant is positive is empty or an interval.* In particular the divided discriminant has no zero inside this set, and it does not touch 0 between two parts of it.

Given (E′), the sign in a name means the same analytic branch at all points of the edge where the point is used, and the coordinates of a named point are analytic along the interval, apart from poles; so is every Taylor coefficient of a difference, and for a difference involving two names this holds on the intersection of two intervals. A coefficient that is zero at a general point is zero on the whole interval. So the order at a special point is never smaller than the general one, and with (O) every stored order is at most the order at every point where it is used. For names whose discriminant has odd order on the edge the points are not analytic in U or T, and no difference involving them is divided. So (O) and (E′) together imply that the graph of every rectangle contains Γ(𝓛, t) at its points with U > 0, T > 0; with Claim C18 and the covering this proves Claim C17.

*How (O) is verified.* Each compared coefficient is the value of an explicit algebraic expression in the edge coordinate, one exponential and one constant, with a proved bound for the degree and the length of a nonzero polynomial whose vanishing at a point is necessary for the vanishing of the coefficient there (Appendix A, Lemma N). The program `orders/certificate_deg.cpp` evaluates the formulas of `certificate.cpp` at a random point modulo a random prime p ≡ 1 mod 144 in [2⁶¹, 2⁶²) and records these bounds; five independent such runs are made for every chart with tables, and a stored order is accepted only by the rules (r1), (r2) of Appendix A, which are sound in every run in which none of finitely many explicit polynomials vanishes at the random point or modulo the prime. Appendix A proves that the probability of accepting a table that violates (O) is at most 2⁻¹⁰⁴. In the recorded run all 96 charts with tables are accepted, with no entry rejected. The verification uses the tables produced by `driver.py`; the program checks that each table has the recorded hash (`orders/stored_tables.sha256`).

*Proof of (E′) (computer-assisted).* The discriminants, companions and chords contain no square root, so for them the verification of (O) does not use (E′): their part of Lemma N is the case ns = 0, in which no branch is chosen, and their interval orders are upper bounds at every point of the edge. The program `edges_check.py`, which uses the formulas of `certificate.cpp`, starts from these orders (it recomputes them by the same interval evaluation, compares them with the stored ones, and stops if one of them differs or exceeds 8); they are equal to the interval orders, so with (O) they are the true orders. Each edge is cut into pieces on which the divided discriminant, or its derivative along the edge, is shown by interval arithmetic to have constant sign; from the sequence of these signs the program bounds the number of intervals. At a corner U = T = 0 of a chart that has both edges let a and b be the orders of the discriminant on U = 0 and on T = 0. The discriminant is analytic at the corner (it is a polynomial in squared chords and radii, which are analytic functions of (U, T) in a neighbourhood of the closed rectangle), and it is divisible by Uᵃ and by Tᵇ. So the divided discriminant on U = 0 has the coefficients 0 at Tʲ, j < b, and likewise on T = 0. The program takes the first coefficient whose enclosure does not contain 0 as the leading one and demands that its index is at most the order on the other edge; so all coefficients before it are exactly 0. In a chart that has only the edge T = 0, the point U = 0 of this edge is an ordinary point and is treated like any other. On all 132 edges of the 96 charts with tables the result is at most one interval for every name, with nothing undecided (`verify/output/8a_edges_check.txt`). There is no second program for this step.

All other steps in the proof of Claim C17 are rigorous under the usual assumptions on the arithmetic of the machine. The output of a complete run of the present programs is in `verify/output/8a_certificate.txt`.

*Weaknesses.* The main computation of Claim C17, the covering, (E′), (O) and each part of Claim C18 have one program each; only the name lists have two. The statement (O) is verified with a probabilistic bound and not proved. No further test of the stored orders, for example at finitely many points of the edges, was made for these tables.

**Lemma 32.** In the situation of this subsection |S| ≤ 21.

*Proof.* By Claim C17 and (†), |S| ≤ 7 + 14 = 21 in the case (sym), and |S| ≤ 5 + 16 = 21 in the cases (in) and (out). ∎

**Proposition 33.** Let S be a finite tame set satisfying (H). If some open semicircle centred at a point of S contains four points of S, then |S| ≤ 21.

*Proof.* Take four such points in angular order as p₁, …, p₄. If 𝓛 < 2 arcsin(1/8), use Lemma 25. Otherwise 𝓛 > 1/4, since sin(1/8) < 1/8. The positions are as in Lemma 26; a reflection of S does not matter. If t is rigid, the points are, up to a rotation or reflection, as in Section 8.3, and |S| ≤ 19 by Lemma 29. If t is not rigid, use Lemma 32. ∎

So a tame set with at least 22 points satisfies (H1): every open semicircle centred at a point of S contains at most 3 points of S.

## 9. The longest-edge count

By Sections 3 to 8 a tame set with at least 22 points satisfies the condition (H₁) below. In this section S is any finite tame set such that

(H₁) every line contains at most 3 points of S, every open semicircle centred at a point of S contains at most 3 points of S, and every circle centred at a point of S contains at most 4 points of S.

We show that |S| ≤ 21 (Proposition 46). The proof uses one computation, Claim C19 below; Section 10 describes it.

D is the largest distance of S, and we take D = 1. Let ab be a D-edge as in Lemma 15, chosen once for all, and put

 Y = {p ∈ S∖{a, b} : |pa|, |pb| and 1 are different}.

For p ∈ Y we call |pa| and |pb| the *radii* of p. They are different and less than 1. B(x, r) is the closed disc with centre x and radius r. When coordinates are used, a = (0, 0) and b = (1, 0).

*Outline.* There are few equalities available for a pair p, q ∈ Y: a common radius, |pq| = 1, or |pq| is a radius of p or q. The last two kinds are rare by Lemma 16 and (H₁). Claim C19 says that common radii do not occur at all for points that are not close to a, to b or to the midpoint of ab. The number of points close to a, to b or to the midpoint is bounded by hand. Then there are not enough equalities for all pairs if |S| ≥ 22.

### 9.1 Four points on a circle, and small radii

**Lemma 34.** (a) Each circle about a or about b contains at most 3 points of S.
(b) At most two points of S∖{a, b} are D-neighbours of a or of b.
(c) |S| ≤ 7 + |Y|.

*Proof.* (a) Let p ∈ S∖{a} and r = |ap| ≤ 1. From |pb| ≤ 1,

 cos ∠bap = (r² + 1 − |pb|²)/(2r) ≥ r/2 > 0.

So the points of S on any circle about a lie in an open semicircle centred at a ∈ S, and there are at most 3 of them. The same holds for b.

(b) If b is the only D-neighbour of a, the D-neighbours of b other than a are at most 3 − 1 = 2 by (a). Otherwise a and b have exactly two D-neighbours each (Lemma 15), which gives at most 1 + 1.

(c) A point p ∈ S∖(Y ∪ {a, b}) satisfies |pa| = |pb|, so that it is on bis(a, b), which contains at most 3 points of S, or it is a D-neighbour of a or of b. So |S| ≤ 2 + 3 + 2 + |Y|. ∎

**Pairs.** Let p, q ∈ Y be different. In {a, b, p, q} two of the six distances are equal. The distances |ab| = 1, |pa|, |pb| are different, and so are 1, |qa|, |qb|. So at least one of the following holds:

 (i) p and q have a common radius;
 (ii) |pq| = 1;
 (iii) |pq| is a radius of p or a radius of q.

We call p ∈ Y *active* if it has a D-neighbour in Y. By Lemma 16 there are at most max(h − 1, 0) D-edges with both ends in Y, if h is the number of active points. Put S₀ = Y ∪ {a, b}.

**Lemma 35 (four points on a circle).** Let p ∈ Y, and put s = |pb|, r = |pa|. If the circle (p, s), which passes through b, contains 4 points of S₀, then p is not active, S₀∖{p} is in no open half plane whose boundary passes through p, and

 s ≤ 1/√3, r² + s² ≤ 1, and 2r + √(4s² − 1) ≤ √3 if s ≥ 1/2.

The same holds with a and b exchanged.

*Proof.* The four points do not lie in an open semicircle of (p, s), by (H₁); this gives the first two statements, the first one by Lemma 13(a). Moreover p is in the convex hull of the four points, so two of them are seen from p under an angle of at least 120°, and their distance is at least s√3. So s√3 ≤ 1.

Let θ = ∠apb ∈ (0°, 180°]. For a point x of (p, s) in a direction that makes the angle ψ ∈ [0°, 180°] with the direction of a, |xa|² = r² + s² − 2rs cos ψ is increasing in ψ. As |xa| ≤ 1 = |ba| for the four points x, they all lie on the arc of (p, s) that is symmetric to the line pa and has half the angular length θ, and b is an end of this arc. If θ < 90°, this arc is contained in an open semicircle, a contradiction. So θ ≥ 90° and 1 = r² + s² − 2rs cos θ ≥ r² + s².

Let s ≥ 1/2, and let α = 2 arcsin(1/(2s)) ∈ (0°, 180°] be the angle of a chord of length 1. Measure angles φ ∈ [0°, 2θ] along the arc from b. The last of the four points has φ ≥ 180°, since otherwise all four are in an open semicircle; its distance 2s sin(φ/2) from b is at most 1, so φ ≥ 360° − α. Hence θ ≥ 180° − α/2 and cos θ ≤ −cos(α/2) = −√(1 − 1/(4s²)). So 1 ≥ r² + s² + r√(4s² − 1), that is (r + ½√(4s² − 1))² ≤ 3/4. ∎

A radius is called *small* if it is at most 1/√3. For p ∈ Y let bon(p) ∈ {0, 1, 2} be the number of the two circles (p, |pa|), (p, |pb|) that contain 4 points of S₀. By Lemma 35, bon(p) = 0 if p is active or if p is a vertex of the convex hull of S₀, and bon(p) = 2 is possible only if both radii of p are small.

**Lemma 36 (lens).** If p, q ∈ Y are different and all four radii of p and q are small, then p and q have a common radius.

*Proof.* We show |pq| < |pa|, |pb|, |qa|, |qb|. As these numbers are less than 1, (ii) and (iii) are then impossible, and (i) holds. Put σ = 1/√3, a = (0, 0), b = (1, 0), and let W be the lens of all points at distance at most σ from a and from b. The two *tips* of W are the points (1/2, ±σ/2); they are on bis(a, b) and so not in Y. For x, y ∈ W put g(x, y) = x·y − |y|²/2, so that |x − y|² = |x|² − 2g(x, y). We show that g ≥ 0 on W × W, with equality only if x and y are the two different tips. This gives |pq| < |pa|, and the other inequalities follow by exchanging a, b and p, q.

The function g is linear in x and strictly concave in y. So it is enough to consider points x and y on the two arcs that bound W, and equality for a pair (x, y) requires that y is on the boundary and that equality holds for boundary points x whose convex hull contains the given one.

*Let x be on the arc about a.* Then |x| = σ. For y in W on the arc about a, |y − (1/2, 0)|² = 1/3 + 1/4 − y₁ ≤ 1/12, since y₁ ≥ 1/2; the same holds for the other arc. So W lies in the disc with the two tips as the ends of a diameter, of length σ, and touches its boundary only in the tips. So |x − y| ≤ σ = |x|, that is g(x, y) ≥ 0, with equality only if x, y are the two tips.

*Let x be on the arc about b,* x = b − σ(cos t, sin t), |t| ≤ 30°. For y = σ(cos u, sin u), |u| ≤ 30°, we get g = σ cos u − cos(t − u)/3 − 1/6, with the second derivative −σ cos u + cos(t − u)/3 ≤ −1/2 + 1/3 < 0 in u. For y = b − σ(cos u, sin u), |u| ≤ 30°, we get g = 1/3 − σ cos t + cos(t − u)/3, with the second derivative −cos(t − u)/3 < 0. So on each arc g(x, y) is strictly concave in u, and its minimum is attained only at a tip y = (1/2, ±σ/2). There 2g(x, y) = 2/3 − (2/3) cos(t ∓ 30°) ≥ 0, with equality only for t = ±30°, when x is the other tip.

So for a tip y the only boundary point x with g(x, y) = 0 is the other tip, and for all other y there is none. ∎

(`13_longest_edge/lens_identities.py` checks the formulas of this proof symbolically, and `lens.py` checks g > 0 away from the tips by a subdivision in padded floating-point arithmetic. The proof does not depend on them.)

### 9.2 Isosceles sets and small discs

We call a set of points *isosceles* if every three of its points repeat a distance. We often use the following remark.

(∗) Let T ⊂ S be a scalene triple with largest side t, and let x ∈ S have distance more than t from each point of T. Then x is on one of the three bisectors of T, because in T ∪ {x} the only possible equality is one between two distances from x. By (H₁) S has at most 9 points x of this kind.

**Lemma 37 (isosceles sets).** (a) An isosceles subset of S has at most 5 points.
(b) An isosceles set of 5 points in the plane is similar to S5 (a square and its centre), P5 (a regular pentagon) or P4 (four vertices of a regular pentagon and its centre).
(c) Let X be one of these sets, d its diameter, and let z have distance more than d from every point of X. Then no three points of X have the same distance from z.
(d) Four points of the plane are contained in at most two isosceles sets of 5 points.

*Proof.* (a) By Lemma 17 such a set has at most 6 points, and if it has 6, then five of them are on a circle about the sixth, against (H₁).

(b) Let M be an isosceles set of 5 points with largest distance 1. We follow the proof of Lemma 17. A point with three or more D-neighbours in M forces |M| = 4. So every point has at most two, and |M| ≤ 2 + |M ∩ β| + |A′| + |B′| with |A′|, |B′| ≤ 1, where a, b now denote two points of M with |ab| = 1, β = bis(a, b), and A′, B′ are the sets of D-neighbours of a and of b outside {a, b} ∪ β. If M has three points on β, then these are the midpoint of ab and the two points at distance 1/2 from it, and M is S5. Now let M have at most two points on β. If A′ = {p} and B′ = {w}, then a, b, p, w are four vertices of a regular pentagon, and any point of M on β is its fifth vertex or its centre: P5 or P4.
There remains, up to exchanging a and b, the case A′ = {p}, B′ = ∅, and two points y, y′ of M on β. After a reflection p = a + e^{iθ}, b = a + 1 with 0 < θ < 60°. Put s = |bp| = 2 sin(θ/2) < 1. Let y be any point of M ∩ β. In {a, p, y} one of |ay| = 1, |py| = 1, |ay| = |py| holds, in {b, p, y} one of |by| = s, |py| = s, |by| = |py|; and |ay| = |by|. If |ay| = |py| or |by| = |py|, then y is the circumcentre of abp. Otherwise |ay| = 1 and |py| = s, or |py| = 1 and |ay| = s. The first is impossible, since b, p, y would be three D-neighbours of a. Two different points y of the second kind would be symmetric to each other in the line ab and at the same distance from p, so p would be on the line ab. Hence one of the two points, say y, is the circumcentre of abp, and the other one has |ay′| = |by′| = s, |py′| = 1.
The triangles bap and y′pa have two sides 1 that enclose the angle θ at a, respectively at p, and the third side s. If b and y′ are on the same side of the line ap, then |by′| = |2 cos θ − 1| = 2 cos θ − 1, so 2 cos θ − 1 = 2 sin(θ/2). The left side decreases and the right side increases, so θ = 36°, and b, a, p, y′ are four vertices of a regular pentagon with the centre y: P4. If they are on different sides, then |by′|² = 5 − 4 cos θ, which is larger than s² = 2 − 2 cos θ, a contradiction.

(c) Otherwise z would be the circumcentre of three points of X, which are not collinear, and their circumradius would be larger than d. Let R be the circumradius of the square or pentagon. The circumradii of the triples that are not collinear are R and R/√2 for S5, where d = 2R; R for P5; and R, R/(2 cos 36°) = 0.618…R, R/(2 cos 72°) = 1.618…R for P4. For P5 and P4 d = 2R sin 72° = 1.902…R. All are less than d.

(d) If four points are contained in such a set, they are, up to similarity, one of the following: a square, to which only its centre can be added; S5 without a vertex of the square, whose three collinear points show the centre and hence the missing vertex, and only this one can be added, since P5 and P4 have no three collinear points; four vertices of a regular pentagon, to which the fifth vertex or the centre can be added; the centre and three vertices of a regular pentagon. In the last case the centre is the only one of the four points with the same distance from the three others, so the pentagon is determined, and one of its two other vertices is added. ∎

(`13_longest_edge/isosceles_sets.py` confirms (c) and (d) and the numerical inequalities of this section in exact arithmetic over ℚ(√5). The proofs do not depend on it.)

**Lemma 38 (one far point).** Let N ⊂ S and x ∈ S, and let |xp| > |qr| for all p, q, r ∈ N. Then |N| ≤ 12.

*Proof.* Divide N into classes by the distance from x. Two points of one class are seen from x under an angle of less than 60°, so a class lies in an open semicircle about x and has at most 3 points. If p, q, r are in different classes, then their distances from x are different and larger than the other three distances in {x, p, q, r}, so {p, q, r} repeats a distance. So a set with one point from each class is isosceles, and there are at most 5 classes. With at most 4 classes |N| ≤ 12. If there are 5 classes, fix a point in each of four of them. Every point of the fifth completes them to an isosceles set of 5 points, so the fifth class has at most 2 points by Lemma 37(d). This holds for every class, and |N| ≤ 10. ∎

**Lemma 39 (discs).** Let |S| ≥ 22. If η > 0, M is a point of the plane and some point x of S has |xM| > 9η, then B(M, η) contains at most 5 points of S. In particular every disc of radius less than 1/18 contains at most 5 points of S.

*Proof.* Suppose B(M, η) contains 6 points of S. By Lemma 37(a) it contains a scalene triple T ⊂ S, with sides at most 2η. A point outside B(M, 3η) has distance more than 2η from the points of T, so by (∗) at most 9 points of S are outside B(M, 3η). Let N = S ∩ B(M, 3η). Then |xp| > 6η ≥ |qr| for p, q, r ∈ N, and |N| ≤ 12 by Lemma 38. So |S| ≤ 21, a contradiction. For the last statement note that |aM| ≥ 1/2 or |bM| ≥ 1/2, and 1/2 > 9η if η < 1/18. ∎

### 9.3 The claim

Put

 ρ = 1/16, U = B((1/2, 0), 0.04), F = {p ∈ Y : |pa| > ρ and |pb| > ρ}.

> **Claim C19.** Let S be a tame set satisfying (H₁) with |S| ≥ 22 and the largest distance 1, and let a, b ∈ S with |ab| = 1 be such that at most two points of S∖{a, b} are D-neighbours of a or of b. If c ≠ d are in F and a radius of c equals a radius of d, that is |ca| = |da| or |cb| = |db| or |ca| = |db| or |cb| = |da|, then c and d are both in U.
> *Programs:* `13_longest_edge/shared_radius.cpp`, double precision with first-order Taylor models, a written bound for the rounding errors and padded comparisons; `13_longest_edge/cover_check.py` checks with integers and interval arithmetic that the boxes in its output cover what is needed. This claim rests on one search program.

By Lemma 34(b) it applies to the edge ab chosen above. Lemma 39 is used in the computation; its proof does not use Claim C19. The statements that follow use Claim C19 only in the proof of Proposition 46.

### 9.4 The ends of the longest edge

**Lemma 40 (scalene cluster).** Let N = S ∩ B(b, 5/16), V = S∖N, and let T = {u, v, w} ⊂ N be a scalene triple with largest side t. If |xy| > t for all x ∈ V and y ∈ T, then |S| ≤ 20.

*Proof.* By (∗) every point of V lies on one of the three bisectors of T. Clearly a ∈ V, and |ax| ≥ 11/16 > 5/8 ≥ |xy| for x, y ∈ N.

*(i)* If a is on all three bisectors, each of them contains at most 2 more points of V, so |V| ≤ 7. By Lemma 38 with x = a, |N| ≤ 12. So |S| ≤ 19.

*(ii)* Otherwise a is on exactly one of them, since a point on two of them is on the third. Say |au| = |av| ≠ |aw|. By Lemma 34(a) at most 6 points of N, among them u, v, w, have the distance |au| or |aw| from a. Let r be another point of N. In {a, u, w, r} the distances from a are different and larger than the others, so {u, w, r} repeats a distance; and so does {v, w, r}. Let j be the number of those r that are on a bisector of T. If r is not on a bisector of T, then |ru| = |uw| or |rw| = |uw|, and |rv| = |vw| or |rw| = |vw|. As |uw| ≠ |vw|, the two equations for |rw| exclude each other. The equations |ru| = |uw| and |rv| = |vw| together hold for w and at most one other point; the two remaining combinations hold for at most 2 points each. So there are at most 5 such r. The points of V and the j points are on three lines, so |V| + j ≤ 9. Hence |S| ≤ |V| + 6 + j + 5 ≤ 20. ∎

*In the rest of Section 9 we assume |S| ≥ 22.* The lemmas are stated for b; they hold for a as well, since their proofs use only properties that are symmetric in a and b. Put X_b = S ∩ B(b, ρ) and X_a = S ∩ B(a, ρ). They contain b and a, respectively.

**Lemma 41.** For every q ∈ S ∩ B(b, 1/8) the set X_b ∪ {q} is isosceles, so it has at most 5 points.

*Proof.* Otherwise it contains a scalene triple T, whose largest side is at most 1/8 + 1/16 = 3/16. The points of S outside B(b, 5/16) have distance more than 5/16 − 1/8 = 3/16 from the points of T, and |S| ≤ 20 by Lemma 40, a contradiction. The number 5 comes from Lemma 37(a). ∎

We call b *crowded* if |X_b| = 5, and then put X = X_b, or if |X_b| = 4 and there is a point q ∈ S ∩ B(b, 1/8)∖X_b, and then put X = X_b ∪ {q} for one such q. In both cases X is an isosceles set of 5 points, all its points are in B(b, 1/8), at most one of them is outside B(b, ρ), and its diameter d is at most 3/16. If b is not crowded, then |X_b| ≤ 4, and |X_b| = 4 implies S ∩ B(b, 1/8) = X_b.

**Lemma 42.** Let X ⊂ S be an isosceles set of 5 points with diameter d, let z, w ∈ S, and let |zp|, |wp| and |zw| be larger than d for all p ∈ X. Then |zp| = |wq| for some p, q ∈ X (p = q is allowed).

*Proof.* Suppose not. Then |zw| does not occur both among the distances |zp| and among the distances |wq|; say it is not one of the |wq|. Let A = {p ∈ X : |zp| = |zw|}. For different p, q ∈ X∖A the set {z, w, p, q} repeats a distance. Here |pq| ≤ d is smaller than the other five distances, |zw| is different from the other four, and no distance from z equals one from w. So |zp| = |zq| or |wp| = |wq|. These are two equivalence relations on X∖A whose union contains all pairs, and then one of the two contains all pairs. So the points of X∖A have the same distance from z, or the same distance from w. By Lemma 37(c) |A| ≤ 2 and |X∖A| ≤ 2, a contradiction. ∎

**Lemma 43.** If b is crowded, then all points of S∖X have distance at least 3/4 from b. In particular S ∩ B(b, 1/8) = X.

*Proof.* Let z ∈ S∖X, z ≠ a.

*First let |zp| > d for all p ∈ X.* If |za| ≤ d, then |zb| ≥ 13/16. If |za| > d, Lemma 42 with w = a (|ap| ≥ 7/8 > d) gives p, q ∈ X with |zp| = |aq|, so |zb| ≥ |aq| − |pb| ≥ 1 − |qb| − |pb| ≥ 3/4.

*Now let Z be the set of all z ∈ S∖X with |zp| ≤ d for some p ∈ X,* and suppose that there is a z ∈ Z. If |pb| > ρ, then |zb| ≤ 1/8 + 3/16 = 5/16, and |zp′| ≤ 5/16 + 1/16 = 3/8 for the other p′ ∈ X. If |pb| ≤ ρ, then |zb| ≤ 1/4 and |zp′| ≤ 1/4 + 1/8 = 3/8 for all p′ ∈ X. So Z ⊂ B(b, 5/16), and the distances in X ∪ {z} are at most 3/8. As |X ∪ {z}| = 6, this set contains a scalene triple T by Lemma 37(a). The points of S outside X ∪ Z have distance at least 3/4 from b by the first part, so S ∩ B(b, 5/16) = X ∪ Z, and they have distance at least 3/4 − 5/16 = 7/16 > 3/8 from the points of T. By Lemma 40 |S| ≤ 20, a contradiction. ∎

**Lemma 44.** a and b are not both crowded.

*Proof.* Suppose they are, with the sets X (for b) and X′ (for a), and let G = S∖(X ∪ X′). By Lemma 43 the points of G have distances r_a, r_b ∈ [3/4, 1] from a and b. Such a point (x, y) has x = (r_a² − r_b² + 1)/2 ∈ [9/32, 23/32] and y² = r_a² − x², which increases with r_a and with r_b because 0 < x < 1. So √5/4 ≤ |y| ≤ √3/2. Two points of G on different sides of the line ab would have distance at least √5/2 > 1. So the diameter of G is at most ((7/16)² + (0.8661 − 0.559)²)^{1/2} < 0.54, while the points of G have distance at least 3/4 − 1/8 = 5/8 from the points of X ∪ X′. If G contained a scalene triple, the 10 points of X ∪ X′ would be on its bisectors, against (∗). So G is isosceles and |S| ≤ 5 + 5 + 5, a contradiction. ∎

### 9.5 The count

**Lemma 45.** Let |S| ≥ 22, and put Y_a = Y ∩ B(a, ρ), Y_b = Y ∩ B(b, ρ), n_a = |Y_a|, n_b = |Y_b|, m = n_a + n_b, f = |F| and u = |F ∩ U|. Let a be not crowded. Then there are numbers e_a, e_b, k with

 (1) f(f − 1)/2 + fm ≤ 5f + 4m − 1 + e_a + e_b + k + u(u − 1)/2,

where n_a ≤ 3, e_a = 0 if n_a = 3 and e_a ≤ 2n_a otherwise, and one of the following holds:
 (A) b is not crowded, n_b ≤ 3, u ≤ 5, k ≤ max(1, u), e_b = 0 if n_b = 3, and e_b ≤ 2n_b otherwise;
 (B) b is crowded, |X_b| = 4, n_b ≤ 3, u = k = 0 and e_b ≤ n_b;
 (C) b is crowded, |X_b| = 5, n_b ≤ 4 and u = k = e_b = 0.

*Proof (using Claim C19).* As a ∈ X_a and a ∉ Y, and |X_a| ≤ 4, we have n_a ≤ 3. In the same way n_b ≤ |X_b| − 1, which is at most 3 in the cases (A) and (B) and 4 in (C). The sets F, Y_a, Y_b form a partition of Y, since |ab| = 1 > 2ρ.

By Lemma 39 u ≤ 5, since 0.04 < 1/18. If b is crowded, then u = 0: the points of U have distances between 0.46 and 0.54 from b, against Lemma 43.

We count the pairs {p, q} with p ∈ F and q ∈ Y. There are f(f − 1)/2 + fm of them, and each satisfies (i), (ii) or (iii).

*Pairs with (iii): at most 4f + 2m + e_a + e_b + Σ_{p∈Y} bon(p).* Assign the pair to a point of which |pq| is a radius. The circle (p, |pa|) contains a, and not b, so at most 2 points of Y are on it, or 3 if it contains 4 points of S₀; the same holds for |pb|. So a point p ∈ F gets at most 4 + bon(p) pairs. A point c ∈ Y_b gets at most 2 pairs from the circle (c, |ca|), at most e(c) from the circle (c, |cb|), and at most bon(c) more, where e(c) ≤ 2 is the smaller one of 2 and the number of q ∈ F with |cq| = |cb|. Such a q satisfies |qb| ≤ 2|cb| ≤ 1/8, so q ∈ S ∩ B(b, 1/8)∖X_b. Let e_b be the sum of the numbers e(c), c ∈ Y_b; so e_b ≤ 2n_b. If b is not crowded and n_b = 3, then |X_b| = 4 and there is no such q, so e_b = 0. If b is crowded and |X_b| = 5, then e_b = 0 by Lemma 43. If b is crowded and |X_b| = 4, there is only one such q by Lemma 43, and e_b ≤ n_b. For a, which is not crowded, e_a is defined in the same way.

*Pairs with (ii): their number plus Σ_{p∈Y} bon(p) is at most f + m − 1 + k,* where k is the number of p ∈ Y with bon(p) = 2. Let h be the number of active points. They have bon = 0, and there are at most max(h − 1, 0) D-edges in Y. If h ≥ 1, the sum is at most (h − 1) + (f + m − h) + k. If h = 0, we use a vertex of the convex hull of S₀ that is in Y; it exists, since otherwise S₀ would lie on the segment ab, while |Y| ≥ 15 by Lemma 34(c). It has bon = 0, and the sum is at most (f + m − 1) + k.
*We have k ≤ max(1, u), and k = 0 if b is crowded.* A point with bon = 2 has two radii of at most 1/√3 (Lemma 35). A point of Y_a or Y_b has a radius of at least 15/16, so the points with bon = 2 are in F. If b is crowded, a point p of Y∖X has |pb| ≥ 3/4 > 1/√3, and a point p of X has |pa| ≥ 7/8, so k = 0. If there are two or more points with bon = 2, any two of them have a common radius by Lemma 36, so by Claim C19 all of them are in U, and k ≤ u.

*Pairs with (i): at most u(u − 1)/2 + m.* If p, q ∈ F, both are in U by Claim C19. Let c ∈ Y_b. Its radius |cb| ≤ 1/16 is no radius of a point of F. If two points of F had the radius |ca| ≥ 15/16, both would be in U by Claim C19; but the radii of the points of U are at most 0.54. So c is in at most one such pair. The same holds for c ∈ Y_a.

The sum of the three bounds is the right side of (1). ∎

**Proposition 46.** A tame set S that satisfies (H₁) has at most 21 points.

*Proof (computer-assisted).* Suppose |S| ≥ 22. By Lemma 44 and the symmetry between a and b we may assume that a is not crowded. (The choice of ab in Lemma 15 is symmetric for the uses made here: Lemma 34 holds for a and for b.) By Lemma 34(c) f + m = |Y| ≥ 15. We show that (1) is false in all cases.
For fixed n_a, n_b, u the left side minus the right side of (1) grows by f + m − 5 > 0 when f grows by one. So it is enough to consider f = 15 − m if u is replaced by its largest possible value; note k + u(u − 1)/2 ≤ 15. Let E be the largest value of e_a + e_b. In case (A) E is 0, 2, 4, 6, 8, 4, 0 for m = 0, …, 6 (attained for (n_a, n_b) = (0,0), (0,1), (0,2), (1,2), (2,2), (2,3), (3,3)), and with L and R for the two sides of (1) we get

| m | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| f | 15 | 14 | 13 | 12 | 11 | 10 | 9 |
| L | 105 | 105 | 104 | 102 | 99 | 95 | 90 |
| R at most | 89 | 90 | 91 | 92 | 93 | 88 | 83 |

In the cases (B) and (C) k + u(u − 1)/2 = 0, and the largest values of R are

| m | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| f | 15 | 14 | 13 | 12 | 11 | 10 | 9 | 8 |
| L | 105 | 105 | 104 | 102 | 99 | 95 | 90 | 84 |
| R at most | 74 | 75 | 76 | 76 | 76 | 76 | 72 | 67 |

So L > R always, a contradiction. ∎

(`13_longest_edge/longest_edge_count.py` runs through all cases in integers and prints the two tables. The smallest value of L − R is 6, for n_a = n_b = 2, f = 11 and u = 5.)

## 10. The computation for Claim C19

In this section S, a = (0, 0), b = (1, 0), Y, F, U and ρ = 1/16 are as in Claim C19. All points of S have distance at most 1 from each other.

*Outline.* Suppose Claim C19 is false for S. We choose a pair c, d ∈ F that violates it with the largest common radius. The four points a, b, c, d depend on three parameters. By Lemma 2 every further point of S is on one of twelve curves given by a, b, c, and further conditions hold for one and for two further points. For each small box in the space of the three parameters a search shows that there is no room for 18 further points, while |S| ≥ 22 requires 18.

### 10.1 The choice of c and d, and the forbidden radii

We call {p, q} ⊂ F, p ≠ q, a *bad pair* if p and q are not both in U and have a common radius. A common radius is of the *first kind* if |pa| = |qa| or |pb| = |qb|, and of the *second kind* if |pa| = |qb| or |pb| = |qa|. The reflections in the line ab and in the line x = 1/2 preserve all assumptions on S; the second one exchanges a and b. They map F and U to the corresponding sets and preserve the two kinds. We show first that there is no bad pair with a common radius of the first kind, and then that there is none with one of the second kind. All common radii of points of F are in (1/16, 1).

*Step 1.* Suppose there are bad pairs with a common radius of the first kind. If some of these radii are at most 15/16, let r be the largest of them that is at most 15/16; otherwise let r be the largest of all of them. After a reflection there are c, d ∈ F, not both in U, with |ca| = |da| = r. By the choice of r we have for all p, q ∈ F, p ≠ q, that are not both in U:

 (R1) if r ≤ 15/16, then p and q have no common radius of the first kind in the interval (r, 15/16); if r > 15/16, they have no common radius of the first kind in [0, 15/16) or in (r, ∞).

(The reason for the number 15/16 is practical. For r close to 1 the second alternative is the stronger one.)

*Step 2.* Suppose now that there is no bad pair with a common radius of the first kind, but that there are bad pairs with one of the second kind. Let r be the largest common radius of the second kind of a bad pair, and let c, d be such a pair with |ca| = |db| = r. Then for all p, q ∈ F, p ≠ q, that are not both in U:

 (R2) p and q have no common radius of the first kind, and none of the second kind in (r, ∞).

We call the radii excluded in (R1), (R2) *forbidden*. They hold for all pairs of points of F, those that contain c or d included. There is no induction over boxes here: for each S the pair c, d is chosen once, its position lies in some box, and (R1) or (R2) holds for this S with r in the interval of the box.

**Three charts.** From |cb| ≤ 1 we get cos ∠bac ≥ r/2 > 0 as in Lemma 34(a); so the direction of c from a makes an angle of less than 90° with the direction of b, and the same holds for d and for a and b exchanged.

*Chart 1 (Step 1):* c = r(cos(μ + δ), sin(μ + δ)), d = r(cos(μ − δ), sin(μ − δ)) with |μ| + |δ| < π/2. The reflection in ab replaces (μ, δ) by (−μ, −δ), and the exchange of c and d replaces δ by −δ. So we may assume μ ≥ 0 and δ ≥ 0. The parameters are r ∈ [1/16, 1] and μ, δ ∈ [0, 51/32], and 51/32 > π/2.

*Chart 2 (Step 2, |cd| ≥ 1/32):* c = r(cos α, sin α), d = (1 − r cos β, r sin β) with |α|, |β| < π/2. The reflection in ab replaces (α, β) by (−α, −β). The reflection in x = 1/2, followed by the exchange of c and d, replaces it by (β, α). So we may assume α ≥ |β|. The parameters are r ∈ [1/16, 1], α ∈ [0, 51/32] and β ∈ [−101/64, 101/64], and 101/64 > π/2.

*Chart 3 (Step 2, |cd| ≤ 1/32):* c = (1/2 + u, y), d = c + δ(cos φ, sin φ), δ = |cd| ∈ (0, 1/32]. The equation |ca|² = |db|² is linear in u and gives

  u = δ(δ − cos φ + 2y sin φ) / (2 − 2δ cos φ).

The reflection in x = 1/2, followed by the exchange of c and d, keeps δ, replaces φ by −φ and y by y + δ sin φ. So we may assume φ ∈ [0, π]. This map followed by the reflection in ab keeps φ and δ and replaces y by −(y + δ sin φ). So if y < −1/32, we may replace it by a positive number, and we may assume y ≥ −1/32. From |ca|, |cb| ≤ 1 we get |y| ≤ √3/2, and the same bound holds for the replaced number, which is −1 times the second coordinate of d. The parameters are y ∈ [−1/32, 7/8], φ ∈ [0, 101/32] and δ ∈ [0, 1/32], and 101/32 > π.

In each chart a box is *outside the region* if in the whole box one of the distances |ca|, |cb|, |da|, |db|, |cd| is larger than 1, or c or d is within 1/16 of a or of b, or c and d are both in U, or, in chart 2, |cd| < 1/32 or α < |β|. The positions in question are in none of these boxes (in chart 2, positions with |cd| < 1/32 are in chart 3), except that the program also accepts α ≤ |β| for the last reason, so that a position with α = |β| can be on the boundary of such a box. This is harmless: the position is a limit of positions with α > |β|, so it is also in one of the other boxes, since these are closed and finitely many, and that box is not outside the region for any other reason, since the position is in question.

### 10.2 One and two further points

We call a, b, c, d the *base points* and the six numbers |ab| = 1, |ac|, |ad|, |bc|, |bd|, |cd| the *base distances*. Some of them may be equal; but |ca|, |cb|, 1 are different, and so are |da|, |db|, 1. So abc and abd are scalene. Let P be the set of the points of S other than the base points, |P| ≥ 18.

**Lemma 47 (caps).** (a) For any two base points X, X′ the bisector bis(X, X′) contains at most 3 points of S.
(b) At most 2 points of S∖{a, b} are on (a, 1) ∪ (b, 1), and at most 3 points of S are on a circle about a or b.
(c) At most 4 points of S are on a circle about c or d, and at most 3 if the radius is larger than 1/√3.
(d) Every disc of radius 0.0555 contains at most 5 points of S.

*Proof.* (a), (b) and the first part of (c) are (H₁), the assumption of Claim C19 and Lemma 34(a), whose proof uses only that |ab| is the largest distance. Let four points of S be on (x, r), x ∈ S. By (H₁) they are in no open semicircle of (x, r), so x is in their convex hull, hence in the convex hull of at most three of them. Two of these are seen from x under an angle between 120° and 180°, so their distance is at least r√3, and r√3 ≤ 1. (d) is Lemma 39, since 0.0555 < 1/18. ∎

In all these caps the base points themselves count, except that a and b do not count in the first part of (b) (c and d are not on these circles). If j base points are on the curve or in the disc, the cap for the points of P is smaller by j; if it becomes negative, the situation is impossible.

**Types.** Consider the numbers |pa|, |pb|, |pc|, |pd| of a point p ∈ P together with the base distances. The *type* of p is the partition of this family of numbers into classes of equal numbers. It satisfies the following rules.

 (T1) Among any three base points X, X′, X″ and p two of the six distances are equal, since S is tame.
 (T2) By Lemma 2 p is on one of the twelve curves that belong to the scalene triple abc, and also on one of the twelve that belong to abd. The type tells on which of these curves p lies.
 (T3) If the type says that p ∈ Y, that is, |pa|, |pb|, 1 are in different classes, and if p ∈ F, then p has no forbidden common radius with c, if p and c are not both in U, and none with d, if p and d are not both in U.
 (T4) The normal rule, see below, for the five points a, b, c, d, p.

**Normal rule.** Let Z be a set of points, P₁ ≠ P₂ two of them, and consider all vectors of the following two forms:

 W − (P₁ + P₂)/2 for W ∈ Z∖{P₁, P₂} with |WP₁| = |WP₂|;
 V₁ − V₂ for V₁, V₂ ∈ Z∖{P₁, P₂} with |V₁P₁| = |V₂P₁| and |V₁P₂| = |V₂P₂|.

*All these vectors are perpendicular to P₁ − P₂, and so any two of them are parallel.* For the first form this is the definition of the bisector. For the second one, P₁ and P₂ are both on the bisector of V₁ and V₂, so this bisector is the line P₁P₂. ∎ For V₁, V₂ = c, d the program uses a fixed non-zero multiple of c − d instead of c − d.

**Two further points.** Let p, q ∈ P be different. Consider the partition of all fifteen distances between a, b, c, d, p, q into classes of equal numbers. It extends the types of p and of q, and it satisfies:

 (Q1) |pq| ≤ 1, and for each of the six pairs X, X′ of base points two of the six distances of {X, X′, p, q} are equal, since S is tame;
 (Q2) if p and q are in F and not both in U, they have no forbidden common radius;
 (Q3) the normal rule for the six points.

We say that two types can be *joined* if a partition with (Q1) to (Q3) extends them.

### 10.3 The search in one box

Fix a box of a chart that is not outside the region. All quantities (coordinates, squared distances, cross products) are enclosed as functions on the box; Section 10.4 says how. A statement "x = y is possible" always means that the enclosures do not exclude it. "Certainly" means that the enclosures prove it.

*Partitions of the base distances.* All partitions of the six base distances into classes are listed for which |ab|, |ac|, |bc| are in different classes, and |ab|, |ad|, |bd| too, for which |ad| = |ac| (chart 1) or |bd| = |ac| (charts 2 and 3), in which only distances that can be equal are in one class, which satisfy the normal rule for a, b, c, d, and in which c and d themselves have no forbidden common radius besides r. In chart 1, |bc| = |bd| together with |ac| = |ad| means that ab is the bisector of c and d, that is μ = 0; so this case is treated only for boxes that contain positions with μ = 0, and with μ = 0 as an exact value. For each partition of the list the following shows that 18 further points do not exist. If this succeeds for all of them, the box is *closed*.

*Cells and vertices.* The twelve curves of one of the triangles abc, abd are cut into arcs, called *cells*, of length about 0.1 at first. The program takes the triangle that gives fewer vertices. On a circle the position is given by the angle in [−π, π]. On a bisector it is given by the signed distance from the midpoint; this is at most 1 in absolute value, since p has distance at most 1 from both ends. For each cell all types are listed that are possible for a point p in the cell and that satisfy (T1), (T3) and (T4) and lie on the curve of the cell. Here p is assigned to the first of the twelve curves on which it lies. (T3) is applied only if the cell is certainly outside the discs of radius 1/16 about a and b, and only for those of c, d for which it is certain that they and p are not both in U; and a radius counts as forbidden only if its whole enclosure is in the forbidden interval, computed with an upper bound for r on the box. A cell that is certainly farther than 1 from a base point is dropped.

The *vertices* are the pairs (cell, type). Each vertex is taken as often as the smallest cap of Lemma 47(a) to (c) allows for a curve that contains its points, but only once if its type cannot be joined with itself for two different points of the cell. Two vertices are *joined* unless the enclosures show that no two different points of these cells have types that can be joined. (Q2) is applied with the same care as (T3). In the program all partitions of the fifteen distances that extend two types are tried: a number |qX| that is not in the class of a base distance is either different from all numbers |pX′| or in the class of one of them, and |pq| is either different from all other distances or in the class of one of them.

If P has 18 points, choose for each of them a cell that contains it. This gives 18 vertices that are pairwise joined, counted with multiplicity, and that respect all caps. Such a set of vertices is called *admissible*. So the box is closed if there is no admissible set of 18 vertices.

*Discs.* Besides the caps for the curves the program uses discs of radius 0.0555 with the cap 5 of Lemma 47(d). A vertex is said to be in a disc only if its whole cell is certainly in it for all positions in the box; a base point diminishes the cap only if it is certainly in the disc. So for each disc the number of points of P in cells of the disc is at most the diminished cap. Thirteen discs have the fixed centres (1/2, 0), (1/2, ±0.2887), (1/2, ±0.19), (1/2, ±0.1), (1/2, ±0.134), (1/2, ±0.866), a and b. Up to twelve more are placed around cells with many vertices. Discs may overlap, and any choice of them is correct.

*The bound.* **Lemma 48.** Let the vertices be divided into groups G₁, …, G_s, and let κᵢ be a number such that an admissible set has at most κᵢ vertices in Gᵢ. Divide each Gᵢ into γᵢ classes of pairwise unjoined vertices. Then an admissible set has at most Σᵢ min(κᵢ, γᵢ) vertices.

*Proof.* The vertices of an admissible set are pairwise joined, so it contains at most one vertex of each class. ∎

This holds for every division into groups. The program assigns each vertex to the curve of its cell, and then assigns the vertices in some of the discs to these discs instead. The number κᵢ is the cap of the curve or disc. Which discs own their vertices has an influence only on the strength of the bound: a disc found by the program owns its vertices only if this lowers the bound; a fixed disc either under the same condition (option `OWN` = 0) or always (option `OWN` = 1). The classes are found greedily.

*Elimination.* If a vertex v is in an admissible set of 18 vertices, the 17 others are joined to v, and they respect the caps that are left when v has been counted; here a vertex counts for the caps of all curves and discs in which it is, not only for its own group. If a cap is used up, all vertices on that curve or in that disc are left out. So v is removed if the bound of Lemma 48, applied to what is left, is less than 17. This is repeated as long as vertices are removed. If the bound for all remaining vertices is less than 18, the partition is settled. Otherwise the cells that still have a vertex are halved, and types, vertices and joints are computed again. When the length parameter of the cells has come down to half the largest side of the box, halving stops and a branch and bound search decides: it takes the group with the fewest vertices, tries each vertex v of it as a member of an admissible set, with the same elimination, and then removes v. A search that reaches its limit of nodes (300000) or of time (10 seconds for a box), or that would need more than 4095 vertices, counts as not closed.

### 10.4 Enclosures and rounding errors

Every quantity is a function of five variables e₀, …, e₄ ∈ [−1, 1]: the three parameters of the box, the position of p on its cell and that of q on its cell. It is stored as a Taylor model: numbers x₀, …, x₅ and R ≥ 0 such that the quantity differs from x₀ + x₁e₀ + … + x₅e₄ by at most R at every point of the box. Sums, products, squares, sine, cosine and one quotient, in chart 3, are computed for such models in the usual way; for sine and cosine the remainder h²/2 is added, where h bounds the deviation of the argument from its central value, and for 1/D with D = D₀ + z, |z| ≤ d < D₀, we use |1/D − 1/D₀ + z/D₀²| ≤ d²/(D₀²(D₀ − d)). Two quantities can be equal only if the difference of the central values is at most Σ|xᵢ − x′ᵢ| + R + R′. Because the linear parts are subtracted before the absolute values are taken, dependences on the box parameters cancel.

*Rounding.* The arithmetic is IEEE double precision with rounding to nearest, without directed rounding. The program checks that all coordinates of points have absolute value less than 4, including the spread over the box, and stops with an error otherwise. So coordinate differences are less than 8, their products less than 64, and all numbers that occur in the enclosures are less than 128. One rounding changes such a number by at most 2⁻⁴⁷. (The parameter on a bisector, in units of the distance of the two base points, may reach 32, and is multiplied only by numbers of absolute value at most about 1; if that distance is less than √0.001 the box is not closed.) An operation on Taylor models consists of at most 40 roundings, and the error of a factor R or Σ|xᵢ| < 8, which is at most 2⁻⁵¹ for each rounding, is multiplied by a number less than 8. So the total error of one operation is less than 2⁻⁴¹. After each operation 2⁻⁴⁰ is added to R. In each comparison 2⁻³⁸ is added to the bound for its own roundings. Sine and cosine are computed by the program and not by a library: the Taylor polynomials of degree 17 and 16 at t/32, |t| < 8, with a truncation error less than 2⁻⁷⁰, and five doublings of the angle. A doubling at most doubles the error, up to its own roundings, and the result has an error less than 2⁻⁴⁴; 2⁻³⁷ is added to the remainder. The ends of the cells are computed with rounding errors of about 2⁻⁵¹, which are covered by the same additions. If the compiler fuses a multiplication and an addition, there is one rounding instead of two, and the bounds remain valid. So the comparisons are rigorous up to this error analysis, which is done by hand, and the correct compilation of the program.

*The limit c → d.* In charts 1 and 3 the boxes with δ ∈ [0, δ₁] contain positions with c = d, which are not in question. The rules of Section 10.2 hold for all positions with δ > 0 in the box. They involve c and d through their coordinates and through the bisector of c and d. The latter is the line {p : p·n = ω} with n = (−sin μ, cos μ), ω = 0 in chart 1, since c − d = 2r sin δ · n, and with n = (cos φ, sin φ), ω = n·(c + d)/2 in chart 3. These formulas do not contain a division by δ and are enclosed on the whole box up to δ = 0. In the normal rule n is used in place of c − d. So a box that touches δ = 0 is closed in the same way as every other box, for all its positions with δ > 0, and finitely many boxes are enough. In chart 2, where |cd| ≥ 1/32 matters, n = c − d is used.

### 10.5 The cover and the result

The interval of the first parameter is cut into slabs [K/96, (K + 1)/96] (rounded to multiples of 2⁻²⁰), K = 6, …, 95 for r in the charts 1 and 2, and K = −3, …, 83 for y in chart 3. The number 15/16 of (R1) is the end 90/96 of a slab, so that each slab belongs to one of the two alternatives of (R1). In each slab the other two parameters are cut into intervals of length 1/32 at first. A box that is not closed is halved in the direction in which it is widest, and it is given up if it is narrower than 10⁻⁴; here the widths in the angles are multiplied by r, or by δ for φ in chart 3. The corners of all boxes are integer multiples of 2⁻²⁰. The program writes a list of all boxes at which it stopped, each with a letter: closed by the search, or outside the region for one of the reasons in Section 10.1, or given up.

`cover_check.py` reads these lists. It does not use the search program. For each slab it checks, in integers, that the boxes lie in the slab, that no two of them have a common interior point, that the sum of their volumes is the volume of the slab, that none was given up, and that the target 18 and the right alternative of (R1) or (R2) were used. A finite union of closed boxes that covers a slab up to a set of volume zero covers it completely. For each box that was left out as outside the region, the reason is proved again in interval arithmetic with outward rounding, by a direct evaluation and by the mean value form, if necessary after a subdivision. At last it checks that the slabs fill the whole range of the first parameter.

*Result.* No box is given up, and `cover_check.py` ends with `COVERED` for each of the three charts.

| chart | slabs | boxes | closed by the search | outside the region |
|---|---|---|---|---|
| 1 | 90 | 235157 | 78975 | 156182 |
| 2 | 90 | 463675 | 156509 | 307166 |
| 3 | 87 | 9428 | 8864 | 564 |

In chart 1 the option `OWN` = 1 is used for the slabs K = 55 and K = 95, which contain the position where c and d are the centres of the two equilateral triangles on ab, and the position where c is the apex of such a triangle, and in chart 3 for the slab K = 83, which contains the positions where c and d run together at such an apex; all other slabs use `OWN` = 0. Because the limits of the search contain a limit of time, the lists can depend slightly on the machine; the check of the cover has to be made for the lists actually produced. This proves Claim C19, up to the correctness of the program. ∎

*Test.* The program can be compiled for a test with known tame sets, which have at most 12 points. A pair a, b at the largest distance of such a set or of a subset, and points c, d as in one of the charts, are chosen at random. The set is thinned until it satisfies the caps (a) to (c) of Lemma 47 and has no forbidden radii, a random box around the position of c, d is taken, and the other points are followed through all steps. In the recorded run (about 140 boxes, about 95 different known sets) no point and no pair of points was excluded, and no box was closed with the target equal to the number of points that exist. As a control, four wrong rules can be planted (|pq| is never equal to a distance from p or q to a base point; |pc| = |qd| never holds; |pq| = |ab| never holds; a disc that owns vertices counts none of them), and the test finds each of them.

*What this claim rests on.* It rests on one search program; only the cover is checked separately. The test cannot reach the number 18: the known sets have at most 7 further points, so that the cap 5 of the discs is never attained in it, and the forbidden radii are tested only in so far as the thinned sets obey them. The rules are proved above, but that the program expresses them correctly is a matter of reading it.

### 10.6 Proof of Theorem 1

Suppose that a tame set S has at least 22 points. A tame set with infinitely many points contains tame sets with any finite number of points, so we may assume that S is finite. By the steps 1 to 5 of Section 1 the set S satisfies (H), and by Proposition 33 it satisfies (H₁). By Proposition 46 it has at most 21 points, a contradiction. ∎

## 11. What is computer-assisted, and what is trusted

**By hand:** Lemmas 2, 3, 5, 13–17, 20, 21, 24–28, 31, 32, 34–45, 47 and 48; Corollary 12; Propositions 23, 33 and 46; the arguments of Appendix A (independence, Lemma N, the acceptance rules and the probability bound); Lemma 30 apart from the numerical inequalities of Claim C16; Steps 1, 2 and the treatment of the exceptional cells in Lemma 9; Steps 1 and 4 of Lemma 10; Steps 1, 2 and 4 of Lemma 19; the bounds 1 to 3 for clusters in Section 7; the caps (iii) and (a) to (c) used by the programs for Claim C14; and all reductions to finite claims. "By hand" means: given the claims that are quoted.

**By computer:** Claims C1–C19, the finite check in Lemma 6, the interval computation in the proof of (E′), and the randomised verification of (O) with the lattice check of Appendix A. All programs are in the folder `verify/`. `verify/README.md` gives the order, the expected output and the running times.

| claim | used in | bound for \|S\| | programs | nature of the arithmetic |
|---|---|---|---|---|
| C1 | Lemma 4 | – | two | exact, ℚ (one positivity test by a linear programme in floating point, in the second program only) |
| C2 | Lemma 7 | 19 | two | exact, ℚ, ℚ(r), ℚ[r]/(f); certified balls to locate roots |
| C3(i) | Lemma 8 | 12 | **one** (for five points it repeats C10) | exact, ℚ |
| C3(ii) | Lemma 8 | 12 | **one** | 40-digit arithmetic with a tolerance of 10⁻¹⁵ that can only add points and joins |
| C4 | Lemma 9 | 16 | two | second program exact over ℤ and 𝔽ₚ, certified balls for real roots and signs, double precision only to choose between two signs, with a tolerance that can only add incidences; first program exact polynomials, with compatibility decided in double precision at tolerance 10⁻⁹ |
| C5 | Lemma 9 | 20 | two | first program exact comparisons for distances to P, double precision with +, −, ×, √ and an error bound for the distance between two cells; second program padded double precision with sine and cosine |
| C6(i) | Lemma 9 | 18 | **one** | interval arithmetic with exact rational ends |
| C6(ii) | Lemma 9 | 18 | two | padded double precision as in C5; distances to P exact in the first program |
| C7 | Lemma 10 | 20 | **one** | exact polynomials, resultants, certified balls |
| C8 | Lemma 10 | 20 | **one** (and a floating-point test) | exact in ℚ(q), ℚ(ω)(q) and cyclotomic fields with square roots; certified balls for reality and compatibility |
| C9 | Lemma 11 | 19 | two | first program exact, certified balls for roots, reality and signs; second program 80-digit numerics at an exact list of special values |
| C10 | Lemma 18 | – | two | exact, ℚ |
| C11 | Lemma 19 | 11 | **one** (for the main type of pairs a second one modulo a prime) | exact in ℚ(√5); certified balls for the real solutions |
| C12 | Lemma 22 | 21 | two, (i) and (ii); **one**, (i), for the family M37 with 1/18 < t ≤ 1/18 + 10⁻⁴ | (i) interval arithmetic in double precision with directed rounding, sine and cosine of the library assumed exact within 4·10⁻¹⁶; (ii) interval arithmetic in double precision with outward rounding, sine and cosine of the library padded by 3·10⁻¹⁵; identities modulo primes with proved bounds; the vanishing at rational parameters by ball arithmetic at all conjugates |
| C13 | Lemma 29 | 19 | **one**; the bound 21 follows also from C14 and C15, except in two windows of {0,1,2,3} of widths 3·10⁻⁶ and 10⁻⁵ | interval arithmetic as in C12(i) |
| C14 | second derivation for Lemma 29 | 21 | two (one on 4·10⁻⁶ about 30° for {0,1,2,4}) | double precision with sine and cosine, second-order error bounds, all comparisons padded by 10⁻⁷; no directed rounding |
| C15 | the same, step near 30° | 20 | **one** | double precision with +, −, ×, ÷, √ and, in the last search, arcsine; comparisons padded by 10⁻¹⁰ and 10⁻⁹; no directed rounding |
| C16 | Lemma 30 | – | two | interval arithmetic; ball arithmetic |
| C17 | Lemma 32 | 21 | **one** (two for the lists of names) | interval arithmetic in double precision with outward rounding and proved bounds for sine and cosine; covering in ℚ; orders of vanishing on chart edges: (O) **verified by a randomised computation with error probability at most 2⁻¹⁰⁴** (Appendix A); (E′): interval arithmetic, one program, starting from (O) for the discriminants |
| C18 | Claim C17, shapes on chart edges | 13, 21 | **one** for each part | (i) 1000-digit arithmetic with a separation bound; (ii) as C17 |
| C19 | Lemma 45, Proposition 46 | 21 | **one** (a separate program checks the cover) | double precision, first-order Taylor models with remainder, own sine and cosine; rounding to nearest with an error bound proved by hand, comparisons padded; the cover in integers and interval arithmetic with outward rounding |

The column "bound for |S|" gives the bound in the case where the claim is used.

For C4, C5, C6(ii) and C9 only one of the two programs is counted as rigorous, and the other one is a check. The rigorous one is the second for C4 and the first for C5, C6(ii) and C9.

**The claims with the weakest support** are those that rest on one program: C19, C17 with C18, C13 in two short windows, C12 on a short interval of one family, and C3, C6(i), C7, C8, C11.

*C19.* The last step of the proof rests on this claim, and on one search program for it; `cover_check.py` checks independently that the closed boxes cover the region of the claim, but that each box is really closed is trusted to the search program. The rules used by the program are proved in Section 10. The test with known tame sets can detect a rule or an enclosure that is too strong, but these sets have at most 7 points besides the four base points, against the target 18, so the counting with caps near their limits is not tested by them. The rounding errors are bounded by hand in Section 10.4.

*C17 and C18.* There is no independent program for the main part, nor for the covering, (E′), the verification of (O) and the two parts of C18. (O) is verified by a randomised computation whose error probability is at most 2^{−104.09} < 2⁻¹⁰⁴ (Appendix A.7) but not zero. This is the only randomised step on which the proof depends.

*C13.* The programs for C13 and C12(i) have the interval arithmetic and the bounds for clusters in common, so an error in these parts would affect both. Outside the windows 0.897596 < t < 0.897599 and 1.047188 < t < π/3 of the shape {0,1,2,3} the bound needed is confirmed by programs that share no code with it (C14 and C15). In C14 the compared quantities are distances and squared distances in units of c₁ or of t, and angles. The squares are at most 256, except that |z|² divided by t² can reach several hundred. Each is computed from t and a cell end by a few hundred operations. We estimate the accumulated error to be below 10⁻⁹, against the padding 10⁻⁷; this is an estimate, not a proof. In C15 all numbers are of size at most 10 and are obtained by a few dozen operations; the error is estimated to be about 10⁻¹⁴.

*C12.* The two parts share no code. In (ii), interval enclosures of Taylor coefficients that are larger than 10¹⁰⁰ or undefined are replaced by the interval [−10¹⁰⁰, 10¹⁰⁰]; that the true coefficients are smaller is an estimate by hand. The common denominators in the check of the zeros are bounded by a program (`zeros_den.py`, Section 7).

*C7 and C8.* The proof of |S| ≤ 21 needs N ≤ 13 in Lemma 10, and the programs give 12; for the two shapes (108°, 36°) and (135°, 45°) it needs at most 5 points off the two circles, and the program gives 4.

**Trusted without proof:** the Python interpreter and the GNU C++ compiler, in particular its treatment of the rounding mode in `certificate.cpp`, `edges_check.py`, `bound.cpp`, `families.cpp` and `all_points.cpp` (GCC documents its support for changed rounding modes as incomplete; the computations were not repeated with another compiler); IEEE double precision; python-flint/FLINT (factorisation, resultants, gcd, certified complex roots, ball arithmetic); the interval arithmetic of mpmath, in particular in the check of the cover for C19; SymPy, SciPy, NumPy and NetworkX (enumeration of maximal cliques) where they are used; for Appendix A, that `/dev/urandom` supplies independent uniform bits, and the explicit bound for primes in arithmetic progressions quoted there. Some programs, among them those for C12, C13 and C14, also rely on the accuracy of the library functions sin, cos, tan within the stated paddings.

**Margins.** The contradiction needs |S| ≤ 21 at each step. The bounds are 19, 12, 20, 20, 21, 21 and 21 for the cases 1 to 7 of Section 1. So there is no slack in case 5, where 21 comes from the 43 families (Lemma 22, Claim C12); in (i) the bound 14 is needed only next to four ends of parameter ranges, and elsewhere 13 or 12 is proved. There is none in case 6, where 21 comes from the shapes without a rigid ratio (Lemma 32, Claim C17). In case 7 the inequality of Lemma 45 fails by at least 6 for |S| ≥ 22.

**Status.** No human expert has read or checked this proof, and no human has checked the programs line by line. No part of it has been formalised in a proof assistant. No claim is made that 22 is best possible; the lower bound 13 is proved here, and the upper bound 22 is proved up to an error probability of at most 2⁻¹⁰⁴ in the randomised verification of (O), and up to the correct running of the programs.

## Appendix A. The randomised verification of the stored orders

This appendix proves the bound for the probability that the computation described in Section 8.5 accepts a table containing a stored order larger than the true one. The programs are in `verify/8_generic_arcs/first/orders/` (part `8orders` of `run_all.sh`); the logs of the recorded run are in its folder `logs/`.

**A.1 The model.** Fix a chart and one of its edges, U = 0 or T = 0, and let x be the coordinate that is free on the edge. Every Taylor coefficient compared by the program is built by the same formulas as in `certificate.cpp`, by +, −, ×, inversion and square roots, from

- x;
- at most one exponential E = e^{i d(x)/24}, where d is the non-constant part of 𝓛 along the edge (d = 𝓛, or d = 𝓛 − 𝓛₀ with 𝓛₀ = π/3, 2π/3, π or qπ/360); E is absent where d ≡ 0 on the edge;
- the constant y = 𝓛₀, wherever it enters polynomially;
- constants in ℤ[ζ][1/N₀], where ζ = e^{2πi/144} and N₀ = 2·3·5·7·11·13·17·19. (All constants of the name lists and charts are dyadic rationals or 1/3, 1/5 or 2/5.)

Sines and cosines enter only as powers of E times roots of unity: every angle that occurs is, identically on the edge, n₁·𝓛₀/24 + n₂·d/24 (or n₁·𝓛/24, or n₁·15𝓛₀/q on the charts at the points 𝓛₀ = qπ/360) with integers |n₁| ≤ 60, |n₂| ≤ 120. This is checked for all 132 edges by `lattice_claim.py` from the structure of the formulas (an angle is h·𝓛·τ with h ∈ {1, 1/2} and τ affine in the parameter t, or, for the names on a bisector, half the sum of two such angles or a difference of one of them and such a half sum; on each edge either 𝓛 ≡ 0, or τ is constant, or 𝓛 is constant, or the chart follows one of the curves 𝓛(1 − T²) = 2π/3, 𝓛(1 − T²/2) = 2π/3, 𝓛(1 − t)/2 = π/3, and in each case the integers are read off; largest values |n₁| = 48, |n₂| = 72). The program stops if the value of an angle does not determine (n₁, n₂) uniquely, so the identification of sine and cosine is deterministic.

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

**The compatible assignment.** The program does not compute in F. It evaluates the representation of A.1 at the point, with some choice τ of a square root in 𝔽_{p²} for every σ_s; write ψ_τ for this evaluation. There is always a *compatible* τ, that is, one for which ψ_τ kills the kernel of φ, so that the value computed is the specialisation of the element of F. Indeed ker φ is generated by the relations σ_a − ε·g_a, for those radicands with r_a = g_a², and σ_aσ_b − ε·g, for those pairs with r_ar_b = g², with signs ε = ±1 and with g_a, g in the localisation of ℤ[ζ][x, E, y] at Δ and the F_f, which is a normal ring (in the mixed case, r_ar_b = g² with neither a square, the kernel is generated by σ_aσ_b − εg because r_a is invertible at the point); so these relations bring no further bad primes, and each of them maps to 0 under ψ_τ for a suitable choice of the square roots, which exists because no radicand is 0 at the point (a zero radicand stops the run, A.4). Finally the compatible τ differs from the τ actually used only by signs of the σ_s, that is, by an exchange of the two names of one or of both pairs involved; so it belongs to the orbit O(e) of A.5, over which the acceptance rules quantify. No assumption is made on whether a radicand, or a product of two, is a square in K′.

**A.4 Bookkeeping.** The program `certificate_deg.cpp` is `certificate.cpp` compiled for the field 𝔽_{p²} with, for every value, the bounds dgh and Λ_c of the representation of A.1, the list of factors F_f with multiplicities, the radicands σ_s, and a flag for coefficients that depend on truncated data. The rules are the usual ones: for a sum the degree is the maximum and the length the sum, after bringing both terms to a common denominator; for a product degrees and lengths add; an inverse makes its numerator a new factor F_f; a square root makes a new σ_s with weight half the degree and length the square root of the length of the radicand; E^n has degree |n| and length 1. The multiplicities of the factors are kept without a cap (the program stops if one exceeds 60000, and a factor list that overflows marks the value, which then counts as nonzero). An angle inverse is shared between two angles only if they have the same integers (n₁, n₂) in the same coefficient computation, which by A.1 means that the angles are equal in K′. The program stops (`INVERSE OF ZERO`, `SQRT OF ZERO`, `NESTED SQRT`, `ODD`, `LATTICE NOT UNIQUE`, …) if any inverted quantity or radicand is 0 at the point, so that every value is the true specialisation of its representation. A coefficient beyond the truncation of the Taylor series is marked and is treated as nonzero, so the order found can only be lowered. Each run reports D, the largest of 2^ns·dgh, and Λ, the largest of 2^ns·Λ_c (`DEGREPORT`).

For a pair of circles whose discriminant has odd order on the edge the coordinate of the two points carries, besides the square root of the shifted discriminant, the square root of the edge coordinate itself, and that factor is 0 on the whole edge. It is not a radicand in the sense of A.1, and the two points are not analytic in the edge coordinate; such a pair enters no table entry and no compared coefficient (A.5). The program therefore gives it its true value 0 on the edge and marks it, like a coefficient beyond the truncation; a compared coefficient that used it would be treated as nonzero. The number of these names is reported (`ODDNAMES`); it is positive only on the spot charts 77 to 80 and 92 to 95 and on the charts 96 to 98, where circles touch at the point to which the edge is blown down.

**A.5 Runs and acceptance rules.** A run chooses, from `/dev/urandom`, a prime p ≡ 1 (mod 144) in [2⁶¹, 2⁶²) (a uniform number in the interval, rounded down to the class 1 mod 144 and rejected unless it is a prime; Miller–Rabin with the bases up to 37 is exact in this range), and independent uniform values of x, E and y in 𝔽_p. Every prime of the class is chosen with probability at most 1/(N_pr − 2), where N_pr is the number of these primes. The run reports for every entry e its order m(e), the index of the first coefficient that is nonzero modulo p, or a marked one.

For an entry e let O(e) be its *orbit*: e and the entries obtained by exchanging the two names (the two common points) of one or both pairs involved; the mod-p run cannot tell which name is which. Let v(e) be the order from the interval run, the index of the first coefficient whose enclosure excludes 0 at a real point of the edge; by A.2 and (E′), v(e) ≥ s′(e) = min(s(e), 9). For discriminants, companions and chords there is no σ_s, and (E′) is not needed here; (E′) is deduced from their orders (Section 8.5). A stored order k(e) with 0 < k ≤ 8 is *accepted* only if, in each of R independent runs, one of the following holds:

- **(r1)** k(e) ≤ min over O(e) of m, and all these m are ≥ 0;
- **(r2)** v ≥ 0 and m ≥ 0 on O(e), Σ_{O(e)} v = Σ_{O(e)} min(m, 9), and k(e) ≤ v(e).

The cap 9 is the number of Taylor coefficients of the interval run; a run may carry more.

For the discriminants, their companions and the chords the program also asserts that the stored order equals v. A stored value 0 needs nothing, and a value above 8 is not used as an order (the equality is regarded as possible). Recorded result, with Taylor coefficients up to order 12 in T for the charts 61 to 69, and also in U for 62, 65 and 66, and up to order 8 otherwise (9 coefficients, as in the interval run): R = 5 runs for each of the 96 charts that have tables; 64 054 892 positive entries, none rejected (`logs/summary.txt`). With coefficients only up to order 8 in U the charts 62, 65 and 66 would be rejected, because coefficients beyond the truncation count as nonzero; this is why more coefficients are used there. The recorded runs are one complete run of the check, made with the programs in `verify/` in two halves (the charts with even and with odd numbers). Not every run that was made is a recorded one: including earlier and test runs, every chart was run at most 100 times. A wrongly accepted entry needs the five recorded runs of its chart to fail for it (A.6, A.7); the probability that some five of at most 100 runs fail for a given entry is at most C(100, 5) = 75 287 520 < 2^{26.17} times the bound for five given runs. This holds although the programs changed between runs: each run draws fresh random values, so its probability of failing is bounded whatever the earlier runs gave, and all recorded runs were made with the same programs. `check.py` exits with an error if it is given fewer run dumps than it expects, so that a chart whose runs did not finish cannot be reported as "nothing rejected". As a test of the rules, stored orders were raised by one, one at a time, at several places of several charts; every modified table was rejected and the unmodified ones accepted (`verify/output/8o_planted.txt` for the charts of the recorded test run).

**A.6 Bad events.** Call a run *clean* for e if none of the following polynomials vanishes at its point modulo 𝔭, a prime ideal of ℤ[ζ] above p:

1. the polynomials G_h of Lemma N for the coefficient of order s at the at most 4 elements of O(e);
2. the same for the orders of the discriminants, companions and chords of the names of e (at most 6), which fix the shape of the expressions;
3. the numerator of any angle that is nonzero in K′ but 0 at the point (then the program would take the branch for a zero angle); there are at most 160 angles in a run (`lattice_claim.py` finds at most 35 different ones per edge), and this event concerns the run, not the entry.

*In a clean run, m(g e′) ≤ s(e′) for the compatible assignment g of A.3, which lies in O(e), and for every e′ ∈ O(e).* Indeed the coefficients of order below s are zero in F, hence their values vanish modulo 𝔭 (all denominators are nonzero at the point), and the coefficient of order s is nonzero modulo 𝔭 by Lemma N; a marked coefficient can only stop the count earlier. Then (r1) gives k(e) ≤ min_{O(e)} m ≤ m(ge) ≤ s(e). For (r2) note that min(m(ge′), 9) ≤ s′(e′) for e′ ∈ O(e), and g permutes O(e), so Σ_O min(m, 9) ≤ Σ_O s′ ≤ Σ_O v = Σ_O min(m, 9); hence v = s′ on O(e) and k(e) ≤ v(e) = s′(e) ≤ s(e). *So a wrongly accepted entry needs all R runs to be unclean for it.*

**A.7 The bound.** Let G be a nonzero polynomial over ℤ[ζ] of degree ≤ D and log₂ length ≤ Λ. In one run:

- *G reduces to 0 modulo 𝔭.* Take a nonzero coefficient a ∈ ℤ[ζ]. Then p divides the norm N(a), and |N(a)| ≤ L(G)^48 since every conjugate of a has absolute value at most L(G) and [ℚ(ζ):ℚ] = 48. A number of absolute value ≤ 2^{48Λ} has at most 48Λ/61 prime factors ≥ 2⁶¹. So the probability is at most (48Λ/61)/(N_pr − 2).
- *G reduces to a nonzero polynomial that vanishes at the point.* By the Schwartz–Zippel lemma the probability is at most D/p for a uniform point; the residues of `/dev/urandom` modulo p are uniform up to a factor ⌈2⁶⁴/p⌉/(2⁶⁴/p) < 1.25. So at most 1.25·D/2⁶¹.

Hence one polynomial spoils a run with probability at most ε₁ = 1.25·D/2⁶¹ + 48Λ/(61(N_pr − 2)), with D, Λ the largest values reported for the chart. (D and Λ do not depend on the random choices, except in a run in which an angle, or an order of a discriminant, companion or chord, is found wrongly. In the recorded runs the five values of each chart are equal, so if they were not the true ones all five runs would be spoiled in this way.) A positive entry is unclean in a run with probability at most 10ε₁ (events 1 and 2), and a run is spoiled by event 3 with probability at most 160ε₁. So a given run fails for a given entry, in one way or the other, with probability at most 170ε₁, and the runs are independent. A wrongly accepted entry needs all R runs to fail for it, in any combination of the two ways, so

 P(some accepted order of the chart exceeds the true one) ≤ (#positive entries)·(170ε₁)^R,

and the probability for the whole table is at most the sum over the charts. (Splitting the R runs into the t spoiled by an angle and the R − t unclean for the entry gives a sharper bound, which `summarize.py` prints as well; it is not needed here.)

*The number of primes.* By M. A. Bennett, G. Martin, K. O'Bryant and A. Rechnitzer, *Explicit bounds for primes in arithmetic progressions*, Illinois J. Math. 62 (2018), Corollary 1.6: *let 1 ≤ q ≤ 1200 be an integer, and let a be an integer that is coprime to q. For all x ≥ 50q²:*

 x/(φ(q) log x) < π(x; q, a) < x/(φ(q) log x)·(1 + 5/(2 log x)).

Take q = 144, a = 1, φ(q) = 48; then 50q² = 1036800, which is far below 2⁶¹. With x₁ = 2⁶¹ and x₂ = 2⁶² the lower bound at x₂ is x₂/(48 log x₂) = 2.23563…·10¹⁵ and the upper bound at x₁ is x₁/(48 log x₁)·(1 + 5/(2 log x₁)) = 1.20332…·10¹⁵, the second factor being 1.0591…. Hence the number of primes p ≡ 1 (mod 144) in [2⁶¹, 2⁶²) is

 N_pr ≥ 2.2356·10¹⁵ − 1.2034·10¹⁵ > 1.032·10¹⁵ > 2^{49.87}.

*Arithmetic.* The reported maxima are D ≤ 15624, Λ ≤ 5787 and at most 2 051 868 positive entries per chart, with 64 054 892 positive entries in all. With R = 5 and N_pr − 2 ≥ 2^{49.87}, the sum over the 96 charts for five given runs of each chart is at most 2^{−130.26} (`summarize.py`, `logs/summary.txt`). Multiplied by the factor C(100, 5) < 2^{26.17} of A.5 for the repeated runs this gives

 2^{−130.26} · 2^{26.17} = 2^{−104.09} < 2⁻¹⁰⁴.

The probability that the verification accepts a table with a stored order above the true one is therefore at most 2⁻¹⁰⁴.

**A.8 What this does not cover.** The bound is a statement about the random choices of the program, assuming that `/dev/urandom` supplies independent uniform bits and that the programs and the compiler work as written; the bookkeeping of `certificate_deg.cpp` (A.4) has been tested against a computer algebra system on random expressions, but not checked line by line. (E′) is used in A.2 for the choice of the branch and in v ≥ s′ for the differences; it is proved in Section 8.5 from the orders of the discriminants.

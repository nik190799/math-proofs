# Lines with exactly five points that contain a good four-set

This chapter proves one part of Proposition F of [five-130.md](five-130.md). It can be read on its own. The programs are in the folder [verify/good](verify/good/).

## 1. Statement

A finite set of points is *good* if all its distances are different. Throughout, S is a finite set of points of the plane with the following properties.

- **(5)** No five points of S form a good set.
- **(L6)** At most 6 points of S lie on a line.
- **(C20)** At most 20 points of S lie on a circle whose centre is a point of S.

**Proposition L5G** (computer-assisted). Let S satisfy (5), (L6) and (C20). If some line contains exactly five points of S, and four of these five points form a good set, then |S| ≤ 129.

**What is not treated here.** Lines with exactly five points of S of which no four form a good set. By Lemma 2(c) these five points are, up to similarity, one of the following sets, and no other:

- {0, ±c, ±1} with 0 < c < 1 (this contains {0,1,2,3,4}, for c = 1/2, and {0,2,3,4,6}, for c = 1/3);
- the five sets of integers {0,1,2,3,5}, {0,1,2,3,6}, {0,1,2,4,5}, {0,1,2,4,7}, {0,2,4,5,8}.

Lines with exactly six points of S are not treated here either.

**Set-up of the proof.** Suppose Proposition L5G is false. Then there are a set S with (5), (L6), (C20) and

- **(N)** |S| ≥ 130,

and a line ℓ with exactly five points of S, such that A = S ∩ ℓ contains a good four-set. We take ℓ as the x-axis and write a point of ℓ as a number. For a point y let y′ be its mirror image in ℓ; |yz| is the distance of y and z, and d(T) the set of all distances of a set T. All hypotheses are invariant under similarities and under the reflection in ℓ. So if we show that no S with (5), (L6), (C20), (N) and S ∩ ℓ = A has a point in a set V of the upper half plane, the same holds for the mirror image V′.

For each set A we bound |S| by 129, for all A of a family at the same time. Section 2 makes the list of the families, Sections 3 to 7 contain the lemmas that exclude points, pairs and triples of points and that count, Section 8 treats the families with two free ratios (Part A), Section 9 those with one or none (Part B). Section 10 explains rounding, Section 11 the tests.

## 2. The sets A

**Lemma 1.** A is similar to M(d,e) = {−1, 0, 1, d, e} with |d| ≤ e, or to I(a,b,e) = {−b, −a, a, b, e} with 0 < a < b and e ≥ 0.

*Proof.* A is not good, by (5). So |pq| = |rs| for two different pairs of points of A. If the pairs share a point, this point is the midpoint of the other two; they are −1, 0, 1 after a similarity. Let d ≤ e be the other two points. The reflection x → −x replaces (d,e) by (−e,−d), so we may assume d + e ≥ 0, that is |d| ≤ e. If the pairs do not share a point, let p < q, r < s and p < r. From q − p = s − r we get q < s and p + s = q + r. So the four points are symmetric about a point, which we take as 0, and they are −b, −a, a, b with 0 < a < b. After a reflection the fifth point is e ≥ 0. ∎

**The planes.** We use homogeneous coordinates: (d,e,c) stands for {−c, 0, c, d, e}, and (a,b,e) for {−b, −a, a, b, e}. Every point of A is a linear form in the three coordinates. By Lemma 1 we need the cones

 M: −e ≤ d ≤ e, c ≥ 0;  I: 0 ≤ a ≤ b, e ≥ 0.

Consider all planes through the origin on which a linear form of one of the following two kinds vanishes: (i) the difference of two points of A; (ii) the sum or difference (p − q) ± (r − t) of two differences of points of A. There are 35 such planes for M and 29 for I; the walls of the two cones are among them. By definition:

**(F)** On a vector that lies on none of the planes the five points are different, and two distances of A are equal only if they are equal identically.

The planes cut the two cones into 81 and 28 convex cells. The program `units.py` finds them in whole numbers: a cone, given by its extreme rays, is cut by one plane after the other, and it is checked that no plane contains the sum of the extreme rays of a cell, which is an interior vector.

**Lemma 2.**
(a) Let a cell have the extreme rays V₀, …, V_{k−1} in cyclic order, and let w = V₀ + … + V_{k−1}. Every interior vector of the cell is a positive multiple of

 V + s((m − V) + r(w − m)), 0 < s ≤ 1, 0 < r ≤ 1,

for some V = V_i and m = V_i + V_j, j = i ± 1. All these vectors are interior. These are 496 + 170 = 666 *charts*.
(b) Every set A is given by an interior vector of a cell, or by an interior vector of a wall spanned by two neighbouring rays V, V′, or by a ray V. In the second case it is, up to a positive factor, V + s(m − V) or V′ + s(m − V′) with m = V + V′ and 0 < s ≤ 1. If the wall lies in a plane of kind (i), it gives no set of five points. On the vectors V + s(m − V), 0 < s ≤ 1, of any other wall the five points are different, and two distances are equal only if they are equal for all these s.
(c) In every chart A contains a good four-set. Up to similarity, the sets of (b) with five different points form 170 families V + s(m − V), 0 < s ≤ 1, called *half edges*, and 11 single sets. 164 half edges and the four sets

 {0,1,2,4,6}, {0,2,3,4,7}, {0,1,2,4,8}, {0,2,3,4,8}

contain a good four-set. The other six half edges consist of sets {0, ±c, ±1}, and the other seven single sets are {0,1,2,3,4}, {0,2,3,4,6} and the five sets of integers in Section 1.

*Proof.* (a) w is an interior vector, and m lies on the wall between V_i and V_j. So the cell is the union of the cones spanned by V_i, V_i + V_j, w. A vector αV + βm + γw with α + β + γ = 1 and α, β, γ ≥ 0 has the form of the statement with s = β + γ and r = γ/(β + γ), if γ > 0. If γ = 0, it lies on a wall. If γ > 0, it is interior. (b) The cells with their walls and rays cover the cones. αV + βV′ with α ≥ β > 0 is α(V + (β/α)V′) = (α − β)V + βm, a positive multiple of V + s(m − V) with s = β/α. A plane that contains an interior vector of a wall of a cell contains the wall, because otherwise it would cut the cell. (c) is a finite computation in whole numbers (`units.py`). By (F) and (b) it is enough to look at one interior vector of each cell and of each wall. A half edge consists of all sets αV + βm with α ≥ 0, β > 0. So it does not change if V or m is multiplied by a positive factor, if a constant is added to all five points, or if V and m are reflected together. The program lists the half edges up to these changes, and up to the order of the points. For the six half edges without a good four-set it checks that the points p₁ < … < p₅ satisfy p₁ + p₅ = p₂ + p₄ = 2p₃, both for V and for m. ∎

So it remains to show |S| ≤ 129 for the 666 charts, the 164 half edges and the four single sets. By (F) and Lemma 2(b) it does not depend on the parameters s, r within a chart or a half edge which distances of A are equal. The good four-sets and the good triples of A and the curves of the next section are therefore found once for the whole family, by comparing polynomials with integer coefficients.

In 61 of the 164 half edges two or more points of A coincide for s = 0 (*collisions*); in the other 103 the five points stay different.

## 3. Special curves and places

Let y be a point of S off ℓ, and let F be a good four-set in A. F ∪ {y} is not good. So |yt| = |yt₁| or |yt| = |uv| for points t, t₁, u, v of F with t ≠ t₁ and u ≠ v. Hence y lies on one of the lines x = (t + t₁)/2 or on one of the circles with centre t and radius |uv|. These are *the curves of F*. The *special curves* of A are all lines x = (t + t₁)/2 with t ≠ t₁ in A, and all circles about a point of A with a radius in d(A). Two special curves that are not the same curve for the whole family are different curves for every member of the family. For circles this is (F) and Lemma 2(b) directly; for the lines, t + t₁ = u + u₁ means t − u = u₁ − t₁, an equality of two distances or a coincidence of two points.

**Lemma 3.** Let y be a point of S off ℓ. Either y lies on two different special curves; then it is called a *crossing*. Or y lies on exactly one special curve K; then K is a curve of every good four-set F ⊂ A, and y is called *generic on* K. In the second case |yt| is a distance of A, or |yt| = |yt₁| for t ≠ t₁ in A, only if this holds identically for all points y of K. ∎

A curve that belongs to all good four-sets of A is called a *common curve*. A generic point lies on a common curve. A common curve K holds few points of S: a line at most 6, by (L6), and a circle at most 20, by (C20), because its centre is in A ⊂ S. If n_K points of A lie on K, then at most cap(K) = 6 − n_K or 20 − n_K points of S off ℓ lie on K.

**Crossings are computed exactly.** Two special curves, not both lines, and their crossing (x, ±y): eliminating y² from the two equations gives x = X/W, y² = H/W², |yt|² = N_t/W with polynomials X, W, H, N_t in the parameters with integer coefficients. For circles about q and q₁ with squared radii ρ and ρ₁, for instance, W = 2(q₁ − q), X = ρ − ρ₁ + q₁² − q², H = W²ρ − (X − qW)². Since q ≠ q₁, W is not 0. Equalities between such quantities that hold identically are recognised as identities of polynomials. Common powers of the parameters are divided out; so the programs can also work with closed intervals of the parameters that contain 0. If H is identically 0, the curves touch on ℓ and have no common point off ℓ.

**Cells.** In Part B the common curves are cut into cells. The upper half of a circle with centre c and radius ρ is given by x = c + 2ρu/(1+u²), y = ρ(1−u²)/(1+u²), −1 ≤ u ≤ 1. Near its two ends E = c ± ρ we use instead τ = tan(θ/2), where θ is the angle at the centre measured from E: x = E ∓ 2ρτ²/(1+τ²), y = 2ρτ/(1+τ²). Near some abscissas x₀ we use x = x₀ + η. A line is given by its height y. Its part y ≥ 3W, where W is a number at least as large as all distances of A on the whole strip of parameters, is called its *far part*. The ends of the cells near E or near x₀ may have the form const·s^k with 0 ≤ k ≤ 1. In this way finitely many cells cover all scales between s and 1, for all s in an interval (0, s₀] at the same time. The closed cells of a curve cover the whole curve.

A *signed place* is a crossing or a cell, together with a side of ℓ. We say that a point lies in a signed place if it is this crossing, or a generic point of this cell, on this side.

## 4. When two places exclude each other

Let T ⊂ A be a good triple and y a point off ℓ. T is *usable* for y if the three distances |yt|, t ∈ T, are different and not in d(T).

**Lemma T.** Let Y, Z be signed places. For a good triple T that is usable for all points of Y and for all points of Z, the *possible defects* are those of the equalities

 |yt| = |zu|, |yz| = |yt|, |yz| = |zt|, |yz| = k (t, u ∈ T, k ∈ d(T))

that are not excluded for all y ∈ Y, z ∈ Z and all parameters considered. Suppose S contains points y ∈ Y and z ∈ Z, y ≠ z.
(a) For each such T at least one possible defect holds for (y, z).
(b) Suppose that for triples T₁, …, T_n only defects of the form |yt| = |zt| with t ∈ E_i are possible. Then some point of A lies in all sets E_i, or Y and Z lie on different sides of ℓ and z = y′.

*Proof.* (a) T ∪ {y, z} has five points and is not good. The six distances of T ∪ {y} are different and so are those of T ∪ {z}. So one of the listed equalities holds. (b) By (a), for every i the perpendicular bisector of y and z passes through a point of E_i. If it contains two points of A, it is ℓ, and z = y′. Otherwise it contains one point t of A, and t lies in all E_i. ∎

Y and Z are called *incompatible* (S does not have two different points, one in each) in each of these cases:

- some T has no possible defect;
- for some triples only defects |yt| = |zt| are possible, no point of A lies in all E_i, and z = y′ is impossible;
- it is impossible to choose one possible defect for each T such that any two of the chosen ones can hold at the same time.

The third case is correct by (a), because the defects that hold for the pair (y, z) all hold at the same time. Whether two defects can hold together is tested as follows. |yt| = |zu| and |yt| = |zu₁| need |zu| = |zu₁|; |yz| = |yt| and |yz| = |zu| need |yt| = |zu|; and so on. If t and t₁ tend to the same point of A for s → 0, and u and u₁ too, then |yt| = |zu| and |yt₁| = |zu₁| together fix the number |yt|² − |yt₁|² = |zu|² − |zu₁|². This number is known with an error O(s), because |yt|² − |yp|² = (t − p)(t + p − 2x_y). If Y and Z lie on one curve, the distances |yz| and the differences |yt|² − |zt|² are both functions of the two abscissas (on a line: heights), which gives further conditions of this kind.

Two special cases. If y and z are different points on the same side of ℓ and on one circle about c ∈ A, then |yt| ≠ |zt| for all t ≠ c in A, since by (X) below |yt|² is a strictly monotone function of the abscissa. If they lie on one line perpendicular to ℓ, on the same side, then |yt| ≠ |zt| for all t. And if |yt| ∈ d(A) holds identically on Y, but |zu| ∈ d(A) does not hold identically on Z, where Z is a cell, then |yt| = |zu| is impossible by Lemma 3; the same with Y and Z exchanged.

**Lemma 4 (extra point).** Let h, y, z be three different points of S off ℓ, and a, b ∈ A. Then the ten distances of {a, b, h, y, z} are not all different. ∎

So two places Y, Z are *incompatible in the presence of a place V* if for some pair a, b ∈ A all 45 equalities between the ten distances are excluded for all h ∈ V, y ∈ Y, z ∈ Z.

**The linear formula.** Let y be a point of the circle with centre c ∈ ℓ and radius ρ. Then

**(X)** |yt|² = ρ² + (c − t)² + 2(x_y − c)(c − t) = (E − t)² − 2σ(c − t)w, where σ = ±1, E = c + σρ and w = σ(E − x_y) ≥ 0.

**Lemma 5 (points near ℓ).** Let p ∈ A, let z be any point, and let Y_z ≥ 0 be the distance of z from ℓ. Let v be a point of the upper half plane. In ∓ the upper sign holds if z lies on the same side of ℓ as v.
(a) Let v lie on the circle with centre c and radius ρ, with height Y, w as in (X) and τ = tan(θ/2), so that w = Yτ. Then
 |vz|² − |zp|² = |vp|² − 2(x_z − p)(x_v − p) ∓ 2Y_zY = (E − p)(E − p − 2(x_z − p)) + Y(2στ(x_z − c) ∓ 2Y_z).
(b) Let v = (E, Y) lie on the line x = E. Then |vz|² − |zp|² = (E − p)(E − p − 2(x_z − p)) + Y(Y ∓ 2Y_z).

*Proof.* The first equality in (a) follows by expanding |(v − p) − (z − p)|². By (X), |vp|² = (E − p)² − 2σ(c − p)w, and x_v − p = E − p − σw. The terms with w add up to 2σw((x_z − p) − (c − p)) = 2σw(x_z − c), and w = ρ(1 − cos θ) = ρ sin θ·tan(θ/2) = Yτ. (b) is the same computation with w = 0 and |vp|² = (E − p)² + Y². ∎

*Use.* If the right side cannot be 0, then |vz| ≠ |zp|. Then |vz| = |zt| is impossible for every t with |zt| = |zp| identically on the place of z, and |vz| = k is impossible if |zp| = k identically. Without this rule a point v close to p would make |vz| and |zp| look equal.

**Lemma 6 (far part of a line).** Let g be the line x = x₀, x₀ = (t + t₁)/2, and let h ∈ S be a generic point on g with height |Y_h| ≥ Y₀ = 3W. Let z be a point with |Y_z| < Y₀ such that Y₀ − |Y_z| is larger than W and than |zt| for all t ∈ A. If T is a good triple usable for z and for the generic points of g, then |zh| = |ht| for some t ∈ T. Moreover |zh|² − |ht|² = (x_z − x₀)² − (t − x₀)² + Y_z² − 2Y_zY_h, with signed heights.

*Proof.* |zh| ≥ Y₀ − |Y_z| and |ht| ≥ Y₀ are larger than all |zt₂| and all distances of A. The distances |ht|, t ∈ T, are different. So among the possible defects of T ∪ {z, h} only |zh| = |ht| remains. ∎

We divide the last expression by Y_h and test it for all values of 1/|Y_h| in [0, 1/Y₀]. If for one T it cannot vanish for any t ∈ T, then z and the far part of g on this side exclude each other.

## 5. Several points in one cell

Let K be a common curve. We consider relations between two points y, z of K off ℓ:

- (r1) |yt| = |zu| or |yu| = |zt|, for two different points t, u of A;
- (r2) |yz| = |yt| or |yz| = |zt|, for a point t of A;
- (r3) |yz| = k, for a distance k of A.

Relations (r2) and (r3) are used for two points on the same side of ℓ only. A *label* L is a set of such relations. We give a cell the label L if the test of Section 4 shows, when the defects in L are ignored, that any two different points of S in cells of K with label L on the same side satisfy a relation of L. All these relations depend only on the abscissas of y and z (on a line: on the heights).

**Lemma 7 (colours).** The points of S in the cells of K with label L can be coloured with q colours such that two points that satisfy a relation of L have different colours, unless they have the same abscissa (on a line: height), and points with the same abscissa have the same colour. Here q = 1 + the sum over the relations of L of

- (r1) 1, if K is a line or t, u lie on the same side of the centre c of K; otherwise 2;
- (r2) 1, if K is a circle through t; otherwise 4;
- (r3) 1.

If L consists of a single relation, of kind (r1), or of kind (r2) with K a circle through t, or of kind (r3), then q = 2 is enough.

*Proof.* Let X be the finite set of the abscissas that occur, in increasing order, and join two of them if their points satisfy a relation of L. We show that every x ∈ X has at most q − 1 lower neighbours. Then we can colour the elements of X upwards with q colours.

(r1) On a circle |yt|² is a linear function of x_y with slope 2(c − t), by (X). In a label t ≠ c and u ≠ c, because |yc| is a distance of A, and by Lemma 3 a generic point satisfies no further equation of this kind. So the relation is x_z = f(x_y) or x_y = f(x_z), where f is affine with slope λ = (c − t)/(c − u). If λ > 0, f is increasing, and f(x) < x holds exactly if f⁻¹(x) > x. So at most one of the two neighbours is lower. If λ < 0, there are at most the two neighbours f(x) and f⁻¹(x). On a line the relation is Y_z² = Y_y² + const, and f is increasing.

(r2) Let K be a circle through t, and let φ ∈ (0, π) be the angle at the centre measured from t. |yz| = |yt| means φ_z = 2φ_y, and |yz| = |zt| means φ_z = φ_y/2. One of these values is higher than φ_y, the other lower. If t is not on the circle, the circle about y through t meets K in two points that lie symmetrically about y on K, so at most one of them is below y; and the perpendicular bisector of y and t meets K in at most two points. On a line the circle about y gives one higher and one lower point, and the bisector at most one.

(r3) On a circle φ_z = φ_y ± const, on a line Y_z = Y_y ± k: one is higher, one lower.

Now let L be a single relation as in the last statement. Then the edges are {x, f(x)} with an injective function f defined on a part of X. So the components of the graph are paths and cycles, and a cycle of length n ≥ 3 is an orbit of a point with f^n(x) = x and f(x) ≠ x. An increasing function has no such point. A decreasing affine function has such a point only if its slope is −1, and then f²(x) = x and n = 2. The maps φ → 2φ and φ → φ + const are increasing. So there are no cycles of length n ≥ 3, and two colours suffice. ∎

So a cell with label L is replaced by q vertices (cell, colour) on each side of ℓ. If the two points of S lie in two such vertices with the same label and the same colour on the same curve, their places are compared with the relations of L ignored: by Lemma 7 they do not satisfy a relation of L, unless they have the same abscissa; on the same side they are then the same point. For points on different sides only the relations (r1) are ignored, and the possibility z = y′ is always kept.

**Lemma 8 (ratio colours near an end of a circle).** Let K be a circle with centre c and radius ρ, and E = c + σρ one of its ends. Let c, ρ and the points of A be linear in s, c = c₀ + c₁s and so on, 0 < s ≤ s₀. Consider the points y of K with V·s^½ ≤ τ_y ≤ T₀, where T₀ ≤ 0.51, and let w_y = |x_y − E|. Let L contain only relations (r1) with |E₀ − t₀| = |E₀ − u₀|, c₀ ≠ t₀, c₀ ≠ u₀, and relations (r2) with E₀ = t₀.
(a) For (r1) put α = c − t, β = c − u. If |(E−t)² − (E−u)²| ≤ k_a s and w_y ≥ w*s in the region, then w_z = (α/β)·w_y·(1 ± δ) with δ = k_a/(2·min(|α|,|β|)·w*). If α/β < 0 and δ < 1, the relation cannot hold.
(b) For (r2) write |t − E| = |p₁|s and η₁ = (|p₁|/ρ + p₁²(1 + V²s₀)/(4ρ²V²))·s. Then |yt|² = |yE|²(1 ± η₁). Hence w_z/w_y = 4^{±1}(1 ± ε) with an explicit ε that tends to 0 with η₁ and T₀, or one of the angles θ_y, θ_z is at most η₁ times the other. The second is impossible if η₁ times the largest angle of the region is below its least angle.
(c) Let λ_i be the numbers α₀/β₀ and 4 that occur for L, and let every quotient w_z/w_y be λ_i^{±1}(1 ± ε). If no product of an odd number n ≤ 19 of factors λ_i^{±1}(1 ± ε) equals 1, two colours are enough for the points of S in the cells with label L near this end.

*Proof.* (a) Insert (X) on both sides of |yt|² = |zu|²: w_z = (α/β)w_y + κ with |κ| ≤ k_a s/(2|β|), and |κ|/(|α/β|w_y) ≤ k_a/(2|α|w*) ≤ δ. If α/β < 0, then w_z > 0 would need |κ| > |α/β|w_y. (b) By (X), |yE|² = 2ρw_y and |yt|² = (E − t)² − 2σ(c − t)w_y, where |c − t| = ρ(1 ± |p₁|s/ρ). Since w_y = 2ρτ²/(1 + τ²) ≥ 2ρV²s/(1 + V²s), the quotient (E − t)²/(2ρw_y) is at most p₁²s(1 + V²s₀)/(4ρ²V²). On K we have |yz| = 2ρ sin(|θ_y − θ_z|/2) and |yE| = 2ρ sin(θ_y/2). So |yz| = |yt| gives |θ_z − θ_y| = θ_y up to a factor 1 ± η₁, that is θ_z ≈ 2θ_y or θ_z ≤ η₁θ_y; and w = 2ρ sin²(θ/2) is multiplied by 4cos²(θ_y/2) ∈ [4(1 − T₀²), 4] if θ_z = 2θ_y. |yz| = |zt| is the same with y and z exchanged. (c) S has at most 20 points on K, by (C20). So an odd cycle of the graph of Lemma 7 has length n ≤ 19. Along the cycle the product of the n quotients w_z/w_y is 1. ∎

The program takes logarithms: with U₁, U₂, U₃ the numbers |log λ_i| (at most three different ones are admitted), it checks |aU₁ + bU₂ + dU₃| > 19μ for all integers a, b, d with |a| + |b| + |d| ≤ 19 and a + b + d odd, where μ ≥ |log(1 ± ε)| and also contains the change of α/β with s. A relation with α₀ = β₀ is never accepted.

*The value of T₀.* The program uses Lemma 8 only on strips 0 ≤ a ≤ s ≤ b with monomial bounds (options N and V, Section 9), so b ≤ 1/16, and only for cells with τ ≥ 3.99·s^½. There it puts

 T₀ = max(1/16, V₁·b^½·(1 + 10⁻¹²)), with V₁ = 4 for b ≤ 1/512, V₁ = 3 for 1/512 < b ≤ 1/256 and V₁ = 2 for 1/256 < b ≤ 1/16,

where b is the right end of the strip in the list `strips.txt`; the parts into which the program halves a strip keep this T₀. So T₀ is at most 0.177, 0.188 and (1 + 10⁻¹²)/2 in the three cases, and T₀ ≤ 0.51 in every unit. This follows from the options and from the list: all its strips with a = 0 have b ≤ 1/256, and for b > 1/16 no monomial bounds are used. The program itself does not test T₀ ≤ 0.51.

*Both ends.* Cells near the two ends E and E₂ = c − σρ of K may have the same label. If L is accepted at both ends, no points y near E and z near E₂ satisfy a relation of L, so that two colours are enough for both regions together. Indeed, a relation (r2) in L would need E₀ = t₀, and the corresponding condition at E₂ fails; so L contains only relations (r1), and |E₀ − t₀| = |E₀ − u₀| holds at both ends. If t₀ ≠ u₀, both ends would be the midpoint of t₀ and u₀. So t₀ = u₀. With α = c − t and β = c − u, (X) turns |yt| = |zu| into 2α(x_y − x_z) = (β − α)(α + β + 2(x_z − c)). So |x_y − x_z| ≤ |β − α|(|α + β| + 2ρ)/(2|α|). On the other hand |(E − t)² − (E − u)²| = |β − α|·|α + β + 2σρ|, and for one of the two ends the last factor is |α + β| + 2ρ. Lemma 8 is used only for V = 3.99, s₀ ≤ 1/16 and δ ≤ 0.3, where w* = 2ρV²/(1 + T₀²) with the least ρ of the strip. So k_a ≤ 0.6·|α|·w* ≤ 19.2·|α|ρ, and |x_y − x_z| ≤ 9.6·ρs ≤ 0.6ρ. But w ≤ 2ρT₀²/(1 + T₀²) ≤ 0.42ρ near both ends, hence |x_y − x_z| ≥ 2ρ − 0.84ρ = 1.16ρ, a contradiction.

## 6. The count

Let G be the graph whose vertices are the signed places, with colours as in Section 5. Two vertices are joined unless they are shown to be incompatible. A cell that cannot be resolved by Section 5 is called *free*. It is joined to itself and may hold many points. The far part of a line g is a separate object, called the *tail* of g. Then:

- (G1) every point of S off ℓ lies in a vertex or in a tail;
- (G2) a vertex that is not free holds at most one point of S, and two different points of S in vertices lie in joined vertices.

**Lemma 9 (caps and colours).** Let N be a set of vertices and P a set of common curves that contains every curve with a free cell in N. The number of points of S in the vertices of N is at most Σ_{K∈P} cap(K) + χ, where χ is the number of colours of any proper colouring of the part of G on those vertices of N that lie on no curve of P. (Cells of K and crossings on K lie on K.) ∎

**Lemma 10 (elimination).** Let R be a set of lines such that among the tails only those of lines in R can hold points of S.
(a) For a vertex v let R(v) be the set of the lines of R whose far part, on one of the two sides, is compatible with v. Let b bound, by Lemma 9, the number of points of S in the neighbours of v that lie on no line of R(v). If 5 + 6|R(v)| + 1 + b ≤ 129, no point of S lies in v or in the mirror image v′. So both may be deleted.
(b) Let g ∈ R, and let b bound the number of points of S in the vertices that are compatible with the far part of g above ℓ and lie on no line of R. If 5 + 6|R| + b ≤ 129, the tail of g holds no point of S, on neither side of ℓ, and g may be taken out of R.
(c) If, after some deletions, 5 + 6|R| + b ≤ 129, where b bounds the number of points of S in all vertices that are left and lie on no line of R, then |S| ≤ 129, a contradiction to (N).

*Proof.* (a) If S has a point in v, then S consists of the five points of A, this point, the points on the lines of R(v), at most 6 on each, and points in neighbours of v. So |S| ≤ 129, a contradiction to (N). For v′ use the reflection in ℓ: it maps S to a set with the same properties, and it leaves the set of the vertices that are left, the graph G and the set R unchanged, because vertices are always deleted together with their mirror images. (b) If S has a point h in the far part of g above ℓ, then S consists of the five points of A, the points on the lines of R, at most 6 on each (h is one of them), and points in vertices compatible with h. So |S| ≤ 129. If h lies below ℓ, use the reflection. (c) is proved in the same way. Each statement holds for all sets S with (5), (L6), (C20), (N) and S ∩ ℓ = A, so the statements may be used one after the other. ∎

In (a) we may also use that v holds a point of S: the graph on the neighbours of v is thinned by Lemma 4, with h in v, and the parts (a) and (c) of Lemma 10 may be used once more inside it, with the budget for the neighbours of v. Here v is a fixed point, and the reflection is not available: a vertex u is deleted alone, and not together with u′.

If the bound fails, the cells that are left are halved and the test is repeated; after some rounds the strip of s is halved.

**Lemma 11 (one place after the other).** Let P be the set of the places (crossings and cells, without colours) not yet deleted, R as in Lemma 10 and v ∈ P. Let N(v) be the set of the places of P, on both sides of ℓ, compatible with v; cells may be replaced by parts that cover them, and parts that are incompatible with v may be left out. Let G_v be the graph of this section on N(v), thinned by Lemma 4 with h in v, and R(v) as before. If

 5 + 1 + 6|R(v)| + b ≤ 129,

where b is a bound obtained inside N(v) from Lemma 9 and the two steps below, then no point of S lies in v or v′, and v may be taken out of P. A cell v may be cut into parts; it is taken out when all its parts are. If P becomes empty, then |S| ≤ 5 + 6·10 = 65.

*The elimination inside N(v).* Let S contain the point v, which lies above ℓ. We write R for the set of the lines that are left of R(v), and we use the vertices of G_v that are left.

- (i) Let u be a vertex of G_v, above or below ℓ, and R(u) ⊂ R the set of the lines whose far part, on one of the two sides, is compatible with u. Let b bound the number of points of S in the neighbours of u in G_v that lie on no line of R(u). If 5 + 1 + 6|R(u)| + 1 + b ≤ 129, then no point of S lies in u, and u is deleted; u′ stays.
- (ii) Let g ∈ R. For each of the two sides of ℓ, above and below, for which the far part of g on this side is compatible with v, let b₊ (above) and b₋ (below) bound the number of points of S in the vertices of G_v that are compatible with the far part of g *on this side* and lie on no line of R. If 5 + 1 + 6|R| + b₊ ≤ 129 and 5 + 1 + 6|R| + b₋ ≤ 129 (only the sides compatible with v count), then the tail of g holds no point of S, and g is taken out of R.

*Proof.* (i) If S has a point in u, then S consists of A, v, this point, the points on the lines of R(u) and points in neighbours of u. So |S| ≤ 129, a contradiction to (N). (ii) Let h be a point of S in the far part of g. The side on which h lies is compatible with v, since v and h are both in S. Every other point of S off ℓ, except v, lies on a line of R, or in a vertex of G_v compatible with the far part of g on the side of h. The lines of R hold at most 6 points each, h included. So |S| ≤ 5 + 1 + 6|R| + b₊ or |S| ≤ 5 + 1 + 6|R| + b₋, according to the side of h, a contradiction to (N). Both inequalities are needed: the reflection in ℓ maps v to v′, and a place compatible with v and with a far point below ℓ need not be compatible with a far point above ℓ. With (i) and (ii) the bound b is the one of Lemma 9 for the vertices that are left and lie on no line of R, and |R| replaces |R(v)|.

The first statement of the lemma is proved like Lemma 10(a). The mirror image of a point of v lies in v′, which is compatible with v, and is counted in b. If P is empty, all points of S off ℓ lie in tails; A has at most 10 lines x = (t + t₁)/2. ∎

The procedure of Lemma 11 is called FIXV below. It is used for two half edges only, where many places come close together (in the list of the units they are called I16.0- and M0.0-).

## 7. What a unit of the computation proves

In each unit the parameters run through a closed box or strip. All quantities are enclosed by intervals that are valid for all parameters of the box. A pair of places is called incompatible only if the equalities in question are excluded by these intervals, or because an identity of polynomials shows that they fail. So every conclusion holds for all parameters of the box at the same time. The unit is *closed* if the lemmas give |S| ≤ 129 for the whole box. A unit that reaches a time limit or a limit for the size of a table is not closed.

## 8. Part A: the 666 charts

In a chart (s, r) ∈ (0,1]² all quantities are polynomials in s and r with integer coefficients, divided by common powers of s and r^½. No cells are needed: we choose one good four-set F₀ ⊂ A, and for each curve K of F₀

- either K is a curve of every good four-set of A; then K is paid with 20 (circle) or 6 (line);
- or we choose a good four-set F_K of A of which K is not a curve, and the places on K are the crossings of K with the curves of F_K.

Every point of S off ℓ lies on a curve K of F₀, and in the second case on a curve of F_K too. So S is bounded by

 5 + Σ cap + 2·(number of crossings whose denominator W is not separated from 0 by the intervals) + (number of classes of pairwise incompatible signed places),

where the classes come from Lemma T, or by Lemma 10 (with Lemma 4). The choice of F₀ and F_K is made by trial and has no influence on the correctness. The program `chart.cpp` halves the square until the bound is at most 129 in all boxes, or gives up at boxes of side 2⁻¹³.

**Corners.** Boxes that stay open within δ = 2⁻¹² of a corner (s₀, r₀) = (0,0), (0,1) or (1,0) are treated by `corner.cpp`. With signs e₁, e₂ such that s₀ + e₁ and r₀ + e₂ are 0 or 1, put

 s = s₀ + e₁x, r = r₀ + e₂xy, and s = s₀ + e₁xy, r = r₀ + e₂x, 0 < x ≤ δ, 0 < y ≤ 1.

The quantities are polynomials in x and y, and powers of x and y are divided out. These two parts cover all points of the square |s − s₀| ≤ δ, |r − r₀| ≤ δ in the chart with s ≠ s₀ and r ≠ r₀. The line s = 0 and the line r = 0 do not belong to the chart. But for the corner (1,0) the segment s = 1, 0 < r ≤ δ, belongs to the chart, and for the corner (0,1) the segment r = 1, 0 < s ≤ δ. They are the limits y = 0 of the second and the first part; since powers of y have been divided out, those parts say nothing about them. They are treated as a third part, with one parameter. The three corners themselves lie on walls of the cell and do not belong to the chart. The corner (1,1) belongs to the chart and is never a centre.

**Algebraic points.** In nine charts an open box remains near a point (s₀, 0) where s₀ is a root of q = s² + s − 1, q = 4s² + 2s − 1 or q = 4s² − 2s − 1. By division with remainder every polynomial in s, r with integer coefficients can be written exactly as

 P(s, r) = Σ q(s)^i r^j (c_ij + c′_ij s), with c_ij, c′_ij rational (after multiplication by a power of the leading coefficient of q: whole).

We use three parts: r = e, q(s) = eu with |u| ≤ 1; q(s) = e, r = eu; q(s) = −e, r = eu, with 0 < u ≤ 1 in the last two; always 0 < e ≤ 1/1024. In each part P = e^k·(…), and e^k is divided out. At e = 0 the rest does not vanish identically, because c + c′s₀ = 0 is impossible for irrational s₀ unless c = c′ = 0. The three parts cover {|q(s)| ≤ 1/1024, 0 < r ≤ 1/1024} near s₀ (`golden.cpp`). The count checks with exact fractions that the open boxes lie in this neighbourhood.

**Other boxes.** All other open boxes are closed one by one by `box.cpp`, which uses the elimination (Lemma 10) with Lemma 4.

**Result of Part A.** |S| ≤ 129 in all 666 charts.

| charts | number |
|---|---|
| closed by halving alone | 585 |
| with boxes at a corner | 56 |
| with a box at an algebraic point | 9 |
| with other single boxes | 21 |
| all charts | 666 |

(A chart can be counted in more than one of the lines 2 to 4.)

## 9. Part B: the 164 half edges and the four single sets

On a half edge A = {c_i + s·d_i} with integers c_i, d_i and 0 < s ≤ 1. The interval (0,1] is covered by closed strips [a, b], a = 0 being allowed. For each strip the program `line.cpp` carries out Sections 3 to 6. For a strip with a = 0 the claim is made for 0 < s ≤ b only. By Lemma 2(b) all equalities between distances of A are then identities. A strip that does not close is halved by the program itself, up to a fixed depth.

Quantities are enclosed in up to three ways, and an equality is excluded if one of them excludes it:

- affine arithmetic with one symbol for s and one for the position in the cell (`aff.h`);
- for two crossings: exact polynomials in s with a test of the sign by Taylor expansion. |yz|² = k is equivalent to an equation P₁ = ±2√(HH₁) with polynomials, which is decided by the signs of P₁ and P₁² − 4HH₁;
- *monomial bounds*: c·s^k with a fixed real k, valid for all s in (0, b], added to an exact polynomial in s (`mono.h`). They are used for b ≤ 1/16.

There are three sets of options. G: without monomial bounds; used for most strips of the half edges without collision and for the single sets. N: with monomial bounds. V: with monomial bounds and FIXV (Lemma 11). Options influence the choice of cells and the order of the work; each of them uses only the lemmas above. The list of the strips, with the options, is the file `strips.txt`; it was chosen such that all strips close. The correctness does not depend on this choice, because the count checks with exact fractions that the closed strips of each half edge cover (0,1].

**Result of Part B.** All strips close.

| | units | strips |
|---|---|---|
| half edges whose five points stay different at s = 0 | 103 | 1125 (918 with options G, 207 with N) |
| half edges with a collision at s = 0 | 61 | 3883 (3720 with N, 163 with V) |
| single sets | 4 | 4 (G) |

**Proof of Proposition L5G.** By Lemma 2, A is given by a point of a chart, or lies on one of the 164 half edges, or is one of the four single sets, up to similarity. In each case |S| ≤ 129, by Sections 8 and 9. This contradicts (N). ∎

## 10. Arithmetic

*Exact parts.* The list of units (Section 2) uses whole numbers only. Identities between distances are identities between polynomials with integer coefficients. In Part A the coefficients are kept below 2⁵² and the program stops if a bound is exceeded. In Part B identities on a curve are tested modulo the prime 2⁶¹ − 1 at all nodes of a grid. The numerators have degree below the number of nodes in each variable and values below 2⁶¹ in absolute value at the nodes, so that an identity modulo the prime is an identity. The polynomials of the crossings are computed with 128-bit integers; factors above 2⁵⁸ and sums above 2¹²⁰ stop the program.

*Rounding.* All other numbers are double precision numbers (IEEE 754, rounding to nearest), in some places numbers with 64-bit mantissa. An affine quantity is c + g₀e₀ + g₁e₁ + re′ with |e₀|, |e₁|, |e′| ≤ 1, together with a plain interval [l, h]. After every operation r is enlarged by at least 10⁻¹⁵ times the sum of the absolute values of all terms, and l and h are moved outwards by the relative amount 10⁻¹⁵. A single rounding has a relative error of at most 1.12·10⁻¹⁶, and no operation has more than eight roundings one after the other. Values of polynomials on a box get a margin of 10⁻¹⁴ times the sum of the absolute values of the terms, for at most 50 roundings. Monomial bounds use the function pow of the C library with a margin of 10⁻¹³ (relative), and Lemma 8 uses log with a margin of 10⁻⁶; so it is assumed that these two functions have a relative error below 10⁻¹³. The programs must not be compiled with options that change the order of floating point operations; `run.sh` uses `-O3 -ffp-contract=off`.

*What the result rests on.* Lemmas 1 to 11 are proved in the text, except the finite computation in Lemma 2(c). The charts, corners, boxes and strips are closed by the programs. There is no second program for them; the tests of Section 11 are the only check. No human expert has read the text or the programs, and nothing has been verified formally.

## 11. Tests

`run.sh DIR test` runs the following tests. Each test that compares with the definition of a good set does so with 113-bit numbers and does not use the lemmas. Damaged versions of the programs are run too; a test must report them.

- *Lemmas 1 and 2.* Random sets of type M and I, all five-sets of integers in [0,14], and points on and near every plane (at distances 10⁻², 10⁻⁴, 10⁻⁹), in exact fractions: each set with a good four-set and two equal distances is found in a chart, on a half edge or among the four single sets. The sets without a good four-set are those of Section 1.
- *Lemma 7.* 20,000 random circles and lines with random labels: the numbers of lower neighbours and, for one relation, the two colours.
- *Arithmetic.* Random chains of affine and monomial operations.
- *Part A.* At random points of random charts, also very close to s = 0 and r = 0: every point y that makes no good five-set with a good four-set of A is found among the places; for random pairs of places called incompatible a good five-set is exhibited. Damaged: the distance |yz| is not compared with the others; the condition of Lemma T(b) is replaced by a wrong one; every seventh place is left out. The same for the neighbourhoods of the algebraic points, with two more damaged versions (wrong sign of q, wrong range of s).
- *Part B, pairs.* Random points y of S's possible places on a strip, all points z at which a distance of A ∪ {y, z} is repeated: if A ∪ {y, z} contains no good five-set, both points lie in vertices and the vertices are joined. The same for the far parts of lines and for triples (Lemma 4). Damaged: |yz| is not compared; |yt| = |zu| is ignored; a wrong sign in Lemma 5; one defect is dropped in the third case of Section 4.
- *The count.* In the graph G of a strip, cliques are built at random that respect the caps. The elimination (Lemma 10), run with a goal one below the size of the clique, must not delete it. Here every two vertices of the clique are joined in G, but a clique may contain three vertices that Lemma 4 excludes together. Such a clique does not stand for a possible set, and the elimination may delete it if it uses Lemma 4. So for cliques chosen in this way the test is meaningful only if the elimination runs without Lemma 4. On strips where the program uses Lemma 4 from the beginning (options N and V, b ≤ 1/16) a "lost" clique is no error. In the cliques with far points that are tested with Lemma 4, no three vertices are excluded by it. The same inside N(v) for FIXV, there also with far points: with a clique of N(v), points in the far parts of one or several lines are planted, above ℓ, below ℓ or on both sides, such that every vertex of the clique is compatible with them; the elimination must keep the clique and these lines. Damaged: each cap is 12 too small; the count inside FIXV allows 12 points too many; the far part of a line is taken out after the bound for a far point above ℓ only (v lies above ℓ).
- *FIXV.* For a random point y of a random place v, all points z that go with y by the definition lie in N(v) or in the far part of a line that is compatible with v on this side of ℓ, and all pairs of them that are possible together with A ∪ {y} are joined; for pairs of a far point and another point this is checked on both sides of ℓ. Damaged: |yz| is not compared; |yt| = |zu| is ignored; the two sides of ℓ are exchanged for the far points.
- *The final count.* A complete artificial list of results is accepted; lists with one missing strip, one missing part of a corner, one wrong tag, one open unit or one time limit are refused.

The bounds themselves cannot be tested with real sets: the largest sets with (5) that contain five points on a line and were found in these tests have 16 points. The numbers near 129 are only tested with the artificial cliques.

## 12. The programs

[verify/good/README.md](verify/good/README.md) explains how to run them. `run.sh DIR J` carries out everything with J processes, 10 to 15 CPU hours in all; the work can be divided between several machines. The last line of the count is "CLOSED: …" if all units are closed.

# Lines with the points 0, ±c, ±1

This chapter treats one kind of line: a line that holds exactly five points of the set, and these five points are similar to {0, ±c, ±1}. It proves one proposition with the help of a computer. The programs are in `verify/ratio/`. The values of c near 1 are treated in the supplement [lines5-ratio-c1.md](lines5-ratio-c1.md), with programs in `verify/ratio-c1/`. Nothing outside these two texts is used.

## 1. The statement

A set of points is *good* if all its pairwise distances are different, and *5-free* if it contains no good set of five points. |ab| is the distance of a and b.

**Proposition L5R.** Let S be a finite set of points in the plane such that

- (a) S is 5-free,
- (b) at most 6 points of S lie on a line,
- (c) at most 20 points of S lie on a circle whose centre is a point of S.

Suppose that some line contains exactly five points of S, and that these five points are similar to {0, c, −c, 1, −1} with 0 < c < 1, c ≠ 1/2, c ≠ 1/3. Then |S| ≤ 129.

The numbers c = 1/2 and c = 1/3 give the sets {0,1,2,3,4} and {0,2,3,4,6}; they are not treated here. Strips of c that end at 1/2 or 1/3 are allowed, and the proof covers every c ≠ 1/2, 1/3, however close to these two numbers.

**Two ranges of c.** This chapter proves the Proposition for 0 < c ≤ 0.968. The supplement proves it for 0.9639 ≤ c < 1 (Proposition L5R1 there). The supplement uses the notation, the Lemmas 1 to 8, 10, 11 and 13 and the method of Section 7 of this chapter; these are proved here for all c with 0 < c < 1, c ≠ 1/2, 1/3. From Section 2 on, the strips and the computations of this chapter are those for c ≤ 0.968.

**Notation.** From now on S is such a set. We choose coordinates so that the line is the x-axis ℓ and S ∩ ℓ = A = {0, c, −c, 1, −1}. For y = (x,h) let y\* = (x,−h) be its mirror image in ℓ. The points of S that are not in A have h ≠ 0. The distances between points of A are the six numbers

 d(A) = {c, 1, 2c, 2, 1−c, 1+c}.

They are different, because c ≠ 1/2, 1/3. Exactly two triples in A are not good: {0,c,−c} and {0,1,−1}. The other eight are the *good triples*:

 {0,c,1}, {0,c,−1}, {0,−c,1}, {0,−c,−1}, {c,−c,1}, {c,−c,−1}, {c,1,−1}, {−c,1,−1}.

A *special curve* is a circle C(t,k) about a point t ∈ A with radius k ∈ d(A), or a line x = (s+t)/2 with s ≠ t in A. There are 30 circles and 9 lines (x = 0 comes from two pairs). A point y off ℓ is *special* if it lies on a special curve, in other words: if |ys| = |yt| for some s ≠ t in A, or |ys| ∈ d(A) for some s ∈ A. Otherwise it is *nonspecial*. Let K be the set of the nonspecial points of S off ℓ, and let Sp be the set of the special points of S off ℓ.

## 2. Plan for c ≤ 0.968

|S| = (|Sp| + 5) + |K|. For each c we prove two bounds, |Sp| + 5 ≤ CAP and |K| ≤ G, with CAP + G ≤ 129. The pairs (CAP, G) are

| range of c | CAP | G | sum |
|---|---|---|---|
| 0 < c ≤ 0.0047 | 93 | 36 | 129 |
| 0.0047 ≤ c ≤ 0.968 | 101 | 28 | 129 |

Both bounds are proved by programs that go through all positions of one point y, in closed boxes, for closed strips of c. Section 3 says when two points of S off ℓ can occur together. Sections 4 to 6 treat the special points, Sections 7 and 8 the nonspecial points for c ≥ 0.00465, Section 9 the nonspecial points for c ≤ 0.00471. Section 10 describes the programs, the strips, the rounding, and the tests.

In the proofs of the bounds on Sp we argue by contradiction: suppose |Sp| + 5 > CAP. A statement "no point of S lies in the place V" is then a statement about all sets S with (a), (b), (c) and |Sp| + 5 > CAP. In the same way for K.

## 3. Two points of S

**Formula (1).** For y = (x,h) and s, t ∈ A: |ys|² − |yt|² = (t−s)(2x−s−t). So differences of this kind depend only on x. ∎

Let T be a good triple and y a point off ℓ. T is *usable* for y if the three numbers |yt|, t ∈ T, are different and none of them is a distance in T. For a nonspecial point all eight good triples are usable.

**Lemma 1 (defects).** Let y ≠ z be points of S off ℓ, and let T be a good triple that is usable for y and for z. Then at least one of the following equalities holds. We call them the *defects* of T.

- an *edge* (s,t) with s,t ∈ T: |ys| = |zt|;
- Y(s) with s ∈ T: |yz| = |ys|; Z(s) with s ∈ T: |yz| = |zs|;
- D(d) with d a distance in T: |yz| = d.

If two edges (s,s) and (t,t) with s ≠ t hold, then z = y\*.

*Proof.* T ∪ {y,z} is not good. Its ten distances are the three of T, |ys| and |zs| for s ∈ T, and |yz|. As T is usable for y and for z, two equal ones are as listed. If |ys| = |zs| and |yt| = |zt|, then y and z lie on the same two circles about s and t. These circles meet in two points that are mirror images in ℓ. ∎

**Lemma 2 (when a couple is impossible).** Let Y and Z be sets of points off ℓ. Suppose that for each good triple T that is usable for all points of Y and of Z some defects are shown to be impossible for all y ∈ Y, z ∈ Z and all c of a strip. Call the others possible. In each of the following cases S has no two different points y ∈ Y and z ∈ Z.

- (a) Some T has no possible defect.
- (b) z ≠ y\* for all y ∈ Y, z ∈ Z, several triples have only defects of the form (s,s), and no s ∈ A is such a defect for all of them.
- (c) z ≠ y\* for all y ∈ Y, z ∈ Z, and there is no choice of one possible defect for each T such that any two of the chosen ones can hold together.

*Proof.* By Lemma 1 each T has a defect that really holds for (y,z). All these defects hold at the same time. This gives (a) and (c). In (b) the defects that hold are (s_i,s_i); if z ≠ y\*, all s_i are equal by Lemma 1. ∎

Whether two defects can hold together is tested by simple consequences. For example, (s,t) and (s,t') together give |zt| = |zt'|; (s,t) and Y(s) together give Z(t); and if s, s' have the same limit in a strip and t, t' too, then (s,t) and (s',t') give |ys|² − |ys'|² = |zt|² − |zt'|², where both sides are known from (1) up to small terms.

**Lemma 3 (a third point).** Let v, y, z be three different points of S off ℓ, and let a ≠ b be in A. Then the ten distances of {a,b,v,y,z} are not all different. ∎ (This is (a) of the Proposition.) It is used as follows: if v lies in a set V, y in Y and z in Z, and if all 45 equalities are impossible for some pair a,b, then S has no such three points.

## 4. Special points: places and colours

**Crossings.** In this part c is an affine function of a parameter s ∈ [a,b], for example c = s, c = (1±s)/2, c = (1±s)/3 or c = 1−s. All coordinates are multiplied by a fixed integer, so that the points of A are polynomials in s with integer coefficients, of degree at most 1. If a point (x,±h) lies on two special curves, then

 x = X/W, h² = H/W², |yt|² = N_t/W (t ∈ A)

with polynomials X, W, H, N_t in s with integer coefficients. (For circles about q, q' with squared radii r, r': W = 2(q'−q), X = r − r' + q'² − q², H = W²r − (X−qW)². If one curve is the line x = m/2: W = 2, X = m.) The program finds all these *crossings*. An equality between such quantities is an equality between polynomials. It counts as impossible only if the difference has no zero on the strip; this is decided by a Taylor expansion with a remainder. Common powers of s are divided out first, so a = 0 is allowed.

**The numbers 1/4, 2/3 and (√5−1)/2.** For some c several crossings come together that are different for all other c near by. For example 1 − g = g² for g = (√5−1)/2. Strips near 1/4, 2/3 and g would not close if the equalities that hold at this number were only "possible" on the strip. In the chart let s₀ be this number. It is the only zero in the strip of a polynomial q(s) with whole coefficients: 4s − 1 (chart c = s) for c = 1/4; 3s − 1 and s² + 4s − 1 (chart c = (1+s)/2) for c = 2/3 and c = g, and q changes from − to + there. We use three kinds of strips: [a,s₀), (s₀,b] and {s₀}. If a polynomial p may vanish on the strip, the program divides it by q as often as the remainder is 0 (exact division in whole numbers). If p = q^m p₁ and p₁ has no zero on the closed strip, then for s > s₀ the sign of p is the sign of p₁, and for s < s₀ it is (−1)^m times the sign of p₁. In both cases p ≠ 0. On {s₀} a polynomial that is divisible by q is zero; there crossings that coincide are taken as one place. Each sign that is found in this way is also compared with the value of p at the end of the strip that is not s₀; the program stops if they differ.

**Cells.** A point of Sp that is not a crossing lies on exactly one special curve. We call it *generic* on this curve. The curve is cut into closed cells. A circle about t with radius ρ is described on the upper side by x = t + 2ρu/(1+u²), h = ρ(1−u²)/(1+u²), −1 ≤ u ≤ 1. Near an end E = t + σρ (σ = ±1) on ℓ it is described by τ = tan(θ/2), where θ is the angle at t measured from the end:

 (2) x = E − σw, w = 2ρτ²/(1+τ²) = hτ, h = 2ρτ/(1+τ²).

A line x = m is described by its height. Let W₀ be a number that is at least as large as all distances of A on the strip. The part with |h| ≥ 3W₀ is the *far part* of the line; it is not cut into cells.

For strips near s = 0 the cells near the ends are bounded by numbers of the form const·s^k with k = 0, 1/2, 1, and by 0. So finitely many cells cover all scales between 1 and s, for all s ∈ (0,b] at the same time. The same is done near those abscissas on a circle where several crossings come together for s → 0.

For a generic point of a special curve the equalities |yt| = |yt'| and |yt| ∈ d(A) hold only if they hold identically on the curve. So an edge (s,t) between two points is impossible if |ys| ∈ d(A) identically for the one and |zt| ∉ d(A) for the other.

A *place* is a cell or a crossing together with a side of ℓ. The places and the far parts of the lines cover Sp.

**One curve, one side.** Let y ≠ z be generic points of the same special curve on the same side of ℓ. Then |yt| = |zt| for some t ∈ A is possible only if the curve is a circle about t. (On a circle about t₀ ≠ t, |yt|² is a linear function of x with slope ≠ 0 by (1), and on a line a strictly increasing function of |h|.)

**Labels.** Often two points in one cell cannot be excluded by Lemma 2. Let N be a special curve, and let L be a set of relations between two points y, z of N of the following kinds:

- (r1) |ys| = |zt| or |yt| = |zs|, for a pair s ≠ t in A;
- (r2) |yz| = |ys| or |yz| = |zs|, for one s ∈ A;
- (r3) |yz| = d, for one d ∈ d(A).

The relations (r2), (r3) are used only for points on the same side of ℓ. We give a cell of N the *label* L if two different points of S in this cell, on the same side, always satisfy one of the relations in L. The program proves this with Lemma 2: if the relations of L are ignored, the couple is impossible.

**Lemma 4 (colours).** The points of S in all cells of N with the label L, on one side of ℓ, can be coloured with q colours such that any two points that satisfy a relation of L have different colours. Here q = 1 + the sum over the relations in L of

- (r1): 1 if N is a line or s and t lie on the same side of the centre of N, otherwise 2;
- (r2): 1 if N is a line or s lies on N, otherwise 4;
- (r3): 1.

If L consists of one relation of the kind (r1), (r3), or (r2) with s on N, then q = 2 is enough.

*Proof.* On one side of ℓ a point of a circle is determined by its abscissa, a point of a line by its height. Let X be the finite set of these numbers, ordered. We show that each element of X has at most as many related *lower* elements as the list says. Then we colour from below; each element gets a colour that its related lower elements do not have. At most 1 + sum colours are needed.

(r1) On a circle about t₀, |yu|² is an affine function of x_y with the factor 2(t₀−u) (formula (1)). So the relation means x_z = f(x_y) or x_y = f(x_z), where f is affine with slope λ = (t₀−s)/(t₀−t). (Neither s nor t is t₀: otherwise |zt| or |ys| would be the radius, and a generic point would lie on a second special curve.) If λ > 0, then f is increasing, and f(x) < x holds exactly if f⁻¹(x) > x. So at most one of the two numbers f(x), f⁻¹(x) is below x. If λ < 0 there are at most two. On a line, h_z² − h_y² = const, which is again an increasing function.

(r2) If s lies on the circle N, measure the angle φ ∈ (0,π) at the centre from s. Then |yz| = |ys| means that z = s (excluded) or that z has twice the angle of y, and |yz| = |zs| means half the angle. One of these points is lower and one is higher. If s is not on N: the circle about y through s meets N on this side in at most one point below y and one above, and the perpendicular bisector of y and s meets N in at most two points. This gives at most 3 ≤ 4. On a line x = m with s = (s,0): |yz| = |ys| means |h_z−h_y| = |ys| ≥ h_y; so z is higher (or not on this side). |yz| = |zs| is the same with y and z exchanged, so z is lower, and h_y = h_z + √(h_z²+(m−s)²) has at most one solution h_z.

(r3) On a circle the angle changes by a constant, on a line the height. One of the two points is lower.

If L is one of these single relations, the graph on X has the edges {x, f(x)} with an injective f. Its components are paths and cycles. A cycle of length n ≥ 3 would be a periodic point of f. An affine f has such points only if λ = −1, and then the period is at most 2. The functions φ → 2φ and φ → φ + const have none. So there is no odd cycle, and two colours are enough. ∎

So a cell with label L is replaced by q vertices (cell, colour), and each of them contains at most one point of S: two points in the cell satisfy a relation of L, so they have different colours. Two vertices of different cells with the same curve, side, label and colour are joined only if the couple is possible without the relations in L. All other vertices are joined if the couple is possible.

*Labels with relations (r1) only.* On a circle and on a line the relation (r1) depends on the abscissas alone, or on the squares of the heights alone. So in this case the proof of Lemma 4 works for the set X of the abscissas (on a line: of the numbers |h|) of the points of S on *both* sides of ℓ. If y and y\* are both in S, they have the same element of X and get the same colour. So for these labels one colouring is used for the two sides together: two vertices on different sides with the same label and the same colour are joined only if the couple is possible without the relations in L (z = y\* is such a couple). Each vertex (cell, side, colour) still contains at most one point of S.

**Ratio colours near an end of a circle.** In (2) let E be an end of the circle about t with radius ρ, and let t, ρ, E and the points of A be affine in s ∈ (0,s₀]; the index 0 denotes the value at s = 0. Let the region Z consist of the points of the circle on one side with V√s ≤ τ ≤ T₀ ≤ 1/2 near E. By (1), for u ∈ A,

 (4) |yu|² = (E−u)² + 2σ(u−t)w_y.

In Z we have w ≥ w\*s with w\* = 2ρ_min V²/(1+T₀²) and h² = w(2ρ−w). If two limits agree, a relation between y and z in Z fixes the quotient w_z/w_y almost exactly:

- (r1) |yu| = |zu'| with |E₀−u₀| = |E₀−u'₀|, t₀ ≠ u₀, t₀ ≠ u'₀: put a = u−t, b = u'−t. By (4), a w_y − b w_z = D with |D| ≤ k s for an explicit k. So w_z = (a/b) w_y (1 ± δ), δ ≤ k/(min(|a|,|b|) w\*), and the relation is impossible if a/b < 0 and δ < 1. Here a and b depend on s; the program uses a/b at s = 0 and adds to δ an explicit bound for the relative change of a/b on the strip.
- (r2) |yz| = |yu| with E₀ = u₀, E − u = ps: on the circle |yz| = 2ρ sin(|θ_y−θ_z|/2) and |yE| = 2ρ sin(θ_y/2), and by (4) |yu|² = |yE|²(1+η) with |η| ≤ const·s/w_y·(|p|s+w_y) small. So θ_z = 2θ_y up to an explicit factor 1 ± ε, hence w_z/w_y = 4(1±ε'), or θ_z is so small that z is not in Z. |yz| = |zu| gives the quotient 1/4.

**Lemma 5 (ratio colours).** Let L contain only relations of these two kinds, and let λ₁, …, λ_n be the limits of their quotients |a/b| and 4. If no product of an odd number m ≤ 19 of factors λ_i^{±1}(1±ε) is equal to 1, then two colours are enough for the points of S in Z.

*Proof.* A circle about a point of S holds at most 20 points of S. If the graph of the relations on the points of S in Z is not two-colourable, it has an odd cycle, and a shortest one visits no point twice, so it has an odd length m ≤ 19. The product of the m quotients w_z/w_y along the cycle is 1. ∎

If L contains only relations of the kind (r1), they depend on the numbers w alone (the two sides of ℓ give the same relation). Then the proof works for the set of the numbers w of the points of S in Z and in its mirror image together: a shortest odd cycle visits no number twice, there are at most 20 numbers, as a circle about a point of S holds at most 20 points of S, so again m ≤ 19. The program uses this for such labels, with one colouring for the two sides (paragraph *Labels with relations (r1) only*).

The program tests this for all integer exponents with |e₁|+…+|e_n| ≤ 19 and odd sum: |Σ e_i log λ_i| must be larger than 19·max|log(1±ε)|. A relation with λ_i = 1 is never accepted.

**Rings.** Let P be a limit point on ℓ: a number P = t₀ ± ρ₀ with t ∈ A, ρ ∈ d(A), ρ₀ > 0, at s = 0. Several circles C(t,ρ) can have ends E with E₀ = P. The *ring* at P consists of all points, on both sides of ℓ, that are generic on such a circle and have V√s ≤ τ ≤ T₀, for all s in (0,s₀].

**Lemma 6 (rings).** Let y ≠ z be two points of S in the ring at P. Every good triple T that is usable for both has one of the relations 1 to 3 below, each with the consequences that are stated there. All other relations are impossible, if the conditions named below hold; if for a triple one of these conditions fails, the program draws no conclusion from this triple. Each of the *entries* (a circle, a side, a relation, and for relation 3 one of two ranges) contains, for given y, at most one point z of the ring.

*Notation.* A circle of the ring has the centre t, the radius ρ, σ = ±1, and the end E = t + σρ = P + E₁s. All are affine in s, ρ₀ > 0 is the value of ρ at s = 0, ρ_min the smallest value. For a point of the circle x = E − σw and, by (2),

 w = 2ρτ²/(1+τ²), h² = 2ρw(1 − w/(2ρ)), 0 ≤ w/(2ρ) ≤ T₀², w\*s ≤ w ≤ W := 2ρT₀²/(1+T₀²), h ≥ 2ρ_min V√s/(1+T₀²).

Hence v = ρw satisfies h² ≤ 2v ≤ h²/(1−T₀²). Primes belong to z, and h_y, h_z > 0 are absolute values of heights.

*Relation 1, |ya| = |zb|.* By (4) it reads A w_y − B w_z = D with A = 2σ(a−t) = A₀ + A₁s, B = 2σ'(b−t') = B₀ + B₁s, D = (E'−b)² − (E−a)² = D₀ + D₁s + D₂s². Put k = |D₁| + |D₂|s₀.

- (i) If D₀ ≠ 0, it is impossible if |D₀| > max|A|·W + max|B|·W' + k s₀.
- (ii) If D₀ = 0 and A₀B₀ < 0, then |A|w_y + |B|w_z = |D| ≤ ks. This is impossible if k < (|A|+|B|)w\*.
- (iii) If D₀ = 0 and A₀B₀ > 0, then v_z = λ(s)v_y − ρ'D/B with λ(s) = Aρ'/(Bρ). If |λ(s)−λ(0)| ≤ Ls on the strip, then v_z = λ(0)v_y + os with |o| ≤ LρW + ρ'k/|B|. So o lies in an explicit interval. Also w_z = (A/B)w_y(1 ± k/(|A|w\*)), which gives an interval for v_z/v_y.
- (iv) If D₀ = 0, A₀ = 0 ≠ B₀, then |A| ≤ αs with α = |A₁|, and |B|w\*s ≤ |B|w_z ≤ ks + αsW. This is impossible if |B|w\* > k + αW. The same holds with y and z exchanged.
- (v) If A₀ = B₀ = D₀ = 0, the equation is divided by s: A₁w_y − B₁w_z = D₁ + D₂s, and (i) to (iv) are used with D₁, D₂ in the place of D₀, D₁. If A₁ = B₁ = 0, then a and t are the same point of A, and so are b and t', and the relation says ρ = ρ'. If this is not an identity, it is impossible for s > 0; if it is one, the triple gives no information.

If B ≠ 0, then w_z, and so z on its circle and side, is determined by y.

*Relation 2, |yz| = |yp| or |yz| = |zp|, p ∈ A.* If p₀ ≠ P, it is impossible as soon as |p₀−P| minus the terms of size s₀ and W is larger than the diameter of the ring. Let p = P + p₁s, κ = max(|E₁−p₁|, |E₁'−p₁|) and

 k₁ = κ√s₀(1+T₀²)/(2ρ_min V), ε = k₁ + T₀, c₁ = ε(2T₀+3k₁), c₂ = εT₀.

The condition is c₁ + c₂ = 3ε² ≤ 1/2, so ε < 0.41. Since κs ≤ k₁h and w = hτ ≤ T₀h for both points, we have |x_y−p| ≤ εh_y, |x_z−p| ≤ εh_z and |2x_y−x_z−p| ≤ (3k₁+2T₀)h_y + T₀h_z. Now |yz| = |yp| reads

 h_z(h_z ∓ 2h_y) = (x_z−p)(2x_y−x_z−p), with the upper sign if y and z lie on the same side.

Hence |h_z ∓ 2h_y| ≤ c₁h_y + c₂h_z. On different sides this is impossible. On the same side (2−c₁)/(1+c₂) ≤ h_z/h_y ≤ (2+c₁)/(1−c₂), and v_z/v_y lies in the square of this interval, enlarged by the factor (1−T₀²)^{±1}. For |yz| = |zp| exchange y and z.

Two relations |yz| = |yp| = |yp'| with p ≠ p' do not hold together: y would lie on the special line x = (p+p')/2, and it is generic on its circle.

*At most one z.* Let |yz| = |yp|. The point q of the circle of z at the height h_y satisfies |yq| ≤ |x_y−p| + |x_q−p| ≤ 2εh_y < h_y ≤ |yp|. So q lies inside the circle about y through p. The part of the circle of z inside is an arc that contains q. In the region of the ring the height increases strictly with the distance from the end E'. So on each side of q at most one end of the arc lies in the region, one above and one below the height h_y. As h_z > h_y by the bounds above, z is the upper one. Let |yz| = |zp|. Write the arc as x = x(h); then |x'(h)| = tan θ ≤ 2T₀/(1−T₀²) ≤ 4/3. The function |yz|² − |zp|² = h_y² − 2hh_y + (p−x_y)(2x(h)−x_y−p) has the derivative −2h_y + 2(p−x_y)x'(h) ≤ −2h_y(1 − 4ε/3) < 0. So it has at most one zero.

*Relation 3, |yz| = |ab|.* If a₀ ≠ b₀, it is impossible as soon as |a₀−b₀| minus the terms of size s₀ is larger than the diameter of the ring. Let |ab| = d₁s.

- On different sides |yz| ≥ h_y + h_z ≥ 4ρ_min V√s/(1+T₀²); impossible if this is larger than d₁√s₀·√s.
- If σ' ≠ σ, then |x_z−x_y| ≥ (2w\* − |E₁'−E₁|)s; impossible if 2w\* > d₁ + |E₁'−E₁|.
- On the same side |h_z/h_y − 1| ≤ d₁√s₀(1+T₀²)/(2ρ_min V). If σ' = σ and ρ₀' ≠ ρ₀, then w_z/w_y lies in an explicit interval about ρ₀/ρ₀'. If all numbers of this interval differ from 1 by at least q, then |w_z−w_y| ≥ qw\*s; impossible if qw\* > d₁ + |E₁'−E₁|.
- Let σ' = σ and ρ' = ρ + ρ₁s. On a circle w = ρ − √(ρ²−h²), so ∂w/∂h = tan θ and ∂w/∂ρ = 1 − 1/cos θ. With cos θ ≥ (1−T₀²)/(1+T₀²) this gives |w_z−w_y| ≤ ms, m = (2T₀d₁ + 2T₀²|ρ₁|)/(1−T₀²). So |x_z−x_y|/s ∈ [lo, hi] with lo = max(0, |E₁'−E₁|−m) and hi = |E₁'−E₁| + m. If lo > d₁, the relation is impossible. Otherwise

 |h_z−h_y|/s ∈ [k_d, k_u], k_d = √(max(0, d₁²−hi²)), k_u = √(d₁²−lo²).

*At most two z.* z lies on its circle and on the circle about y with radius d₁s, which are different circles. If hi < d₁, then the point of the circle of z with the height h_y lies inside the circle about y. As above there is at most one z with h_z > h_y and at most one with h_z < h_y. So we make two entries, (h_z−h_y)/s ∈ [k_d,k_u] and ∈ [−k_u,−k_d]. If hi ≥ d₁, both points z may lie on the same side of the height h_y. Then both entries get the whole range [−k_u,k_u], and the two points are put into different entries.

*Proof.* By Lemma 1 every usable triple has a defect, and the defects are the relations 1, 2, 3. Everything else is shown in the text above. ∎

For fixed y in the ring the points z are therefore among finitely many: a circle, a side, and one relation for every good triple, and the number of these is at most the number of relations of the triple with the fewest relations. The program makes this list for every circle through the ring as place of y. It joins two entries z, z' of the list unless they are the same entry, or the three relations y–z, y–z', z–z' contradict each other in their quotients, offsets o or height differences. Let RN(P) be 1 + the largest clique, maximised over the circle of y. A circle for which no triple gives information counts with all its points. Then *S has at most RN(P) points in the ring at P.* ∎

If no label is found, the cell is *free*. It may contain many points of S, but not more than its curve: at most 20 − n for a circle, where n is the number of points of A that lie on it identically, and 6 for a line. This number is its *weight*. All other vertices have weight 1.

## 5. Special points: two lemmas for small distances and for large heights

**Lemma 7 (foot).** Let p ∈ A, let z = (x_z, ±h_z) be any point and v a point of the circle about t near its end E as in (2), h_v > 0, h_z ≥ 0. Then

 |vz|² − |zp|² = (E−p)(E−p−2(x_z−p)) + h_v·[2στ(x_z−t) ∓ 2h_z],

with the upper sign if v and z lie on the same side of ℓ. For v = (E,h_v) on a line x = E:

 |vz|² − |zp|² = (E−p)(E−p−2(x_z−p)) + h_v·[h_v ∓ 2h_z].

*Proof.* |vz|² = |zp|² + |vp|² − 2(x_z−p)(x_v−p) ∓ 2h_zh_v. By (1), |vp|² − |vt|² = (t−p)(2x_v−t−p) is an affine function of w = σ(E−x_v) with slope −2σ(t−p), and |vp|² = (E−p)² for w = 0 (then v = E). Hence |vp|² = (E−p)² − 2σ(t−p)w. Also x_v − p = E − p − σw. The terms with w are −2σ(t−p)w + 2σ(x_z−p)w = 2σ(x_z−t)w, and w = h_vτ. For the line, |vp|² = (E−p)² + h_v² and x_v = E. ∎

It is used in this way: if the right side cannot be 0, then |vz| ≠ |zp|. If moreover |zp| = |zs| holds identically for the place of z, then |vz| = |zs| is impossible; and if |zp| = d ∈ d(A) identically, then |vz| = d is impossible. Without this lemma a point v very close to p could not be treated, because then |vz| and |zp| are almost equal.

**Lemma 8 (far parts).** Let h = (x₀,Y) be a point of S in the far part |Y| ≥ Y₀ = 3W₀ of one of the nine lines, and let z ∈ S be a point off ℓ with height ±h_z, such that Y₀ − h_z is larger than W₀ and than all |zt|, t ∈ A.

- (a) For every good triple T that is usable for z and for the generic points of the line, |zh| = |ht| for some t ∈ T. This means (x_z−x₀)² − (t−x₀)² + h_z² = 2z₂Y, where z₂ is the signed height of z.
- (b) For fixed z, the far part of the line holds at most min over T of #{t ∈ T : the equation in (a) can hold with |Y| ≥ Y₀} points of S.

*Proof.* A point of the far part lies on no special circle, because W₀ ≥ 2, and on no other special line. So it is generic. |zh| ≥ Y₀ − h_z and |ht| ≥ Y₀ are larger than all |zt| and all distances of A, and |ht| ≠ |ht'| for t ≠ t' in T. So |zh| = |ht| is the only defect that is left. Inserting coordinates gives the equation. It is linear in Y with the factor 2z₂ ≠ 0, so each t gives at most one Y. ∎

The program divides the equation by Y and lets 1/|Y| run through [0, 1/Y₀].

## 6. Special points: the two ways of counting

Let P be a set of places (with colours) that contains all points of Sp outside the far parts. Let G be the graph on the vertices of P in which two vertices are joined unless Lemma 2 shows that S has no two different points in them. So two different points of S lie in joined vertices, or in one free vertex. A point that lies in several closed cells is assigned to one of them.

Let N be a set of vertices. Divide the vertices of N into the classes N_g, for each of the nine lines g the vertices on g (cells and crossings), and the rest N₀. Colour each class properly, that is, joined vertices get different colours; the weight of a colour is the largest weight in it. If col(·) is the sum of the weights of the colours, then the points of S in the places of N, without the far parts, are at most

 (5) β(N) = Σ_g min(cap(g), col(N_g)) + col(N₀),

where cap(g) = 6, and 5 for the line x = 0, which contains the point 0 of A. The program also forms the same sum with the rings as further groups: the points in a ring at P, other than those on the nine lines, are then counted with min(RN(P), colours in the ring). It takes the smaller of the two sums. If the far part of g can contain points of S together with a given point, the summand for g is cap(g), or min(cap(g), m + col(N_g)) with the bound m of Lemma 8(b).

**Lemma 9 (elimination).** Suppose |Sp| + 5 > CAP. Let v be a vertex of weight w_v, and N(v) the set of the vertices joined to v. If 5 + w_v + β(N(v)) ≤ CAP (with the far parts that are compatible with v or v\* paid by cap(g)), then S has no point in v, and none in the mirror image v\*. Both may be taken out of P. In the same way the far part of a line g is taken out if 5 + cap(g) + the bound (5) for everything that can occur together with a far point of g above ℓ is at most CAP. (The reflection in ℓ gives the same for a far point below ℓ.) If after some steps 5 + β(P) ≤ CAP, there is a contradiction.

*Proof.* If S has a point in v, then the other points of Sp lie in v (at most w_v with this one), in N(v) or in the far parts that are compatible. So |Sp| + 5 ≤ CAP, a contradiction. S\* is a set with the same properties, which gives v\*. ∎

In N(v) edges of the graph may be removed with Lemma 3, where v is the third point: two vertices u, u' of N(v) are not joined if S has no three points in v, u and u'. Inside the thinned graph Lemma 9 may be applied again.

*First way.* The program applies Lemma 9 to all vertices, several times. Then the cells that are left are halved, and the step is repeated. The strip is closed when 5 + β(P) ≤ CAP.

*Second way.* Here the line x = 0 is paid as a whole with 5 points, and its cells are not in P. The places are treated one at a time.

**Lemma 10 (one place fixed).** Suppose |Sp| + 5 > CAP. Let v be a place in P, off the line x = 0. Let the places of P that can occur together with v be divided into parts; parts that are impossible together with v are left out. Let N be the rest, with the graph thinned by Lemma 3 with v as the third point. Let

 B = 5 + 5 + 1 + δ + β'(N),

where β' is the sum (5) without the line x = 0, with the far parts paid by Lemma 8(b), and δ = 1 if v is a crossing (for its mirror image v\*), otherwise 0. Inside N the steps of Lemma 9 may be used first, with v as a fixed point of S: a vertex u of N is left out if the same sum for the vertices joined to both u and v is at most CAP. With v fixed, N is not symmetric in ℓ. So u is left out alone, without u\*, and the far part of a line g is left out only if the sum cap(g) + (the bound for everything that can occur together with v and a far point of g) is small enough for the far points above ℓ *and* for the far points below ℓ, except that a side on which no far point of g can occur together with v need not be considered. If B ≤ CAP, then S has no point in v. The place v and its mirror images in ℓ and in the line x = 0 may be taken out of P. A cell may be cut into parts, and is taken out when this is done for all its parts. When P is empty, |Sp| + 5 ≤ 5 + 5 + 8·6 = 58.

*Proof.* If v₀ ∈ S lies in v, then Sp consists of v₀, at most 5 points on x = 0, and points in N and in the far parts of the other eight lines. (If v is a cell, v₀* lies in a place of N.) So |Sp| + 5 ≤ B ≤ CAP, a contradiction. A and P are symmetric in ℓ and in the line x = 0. The proof for v with P, reflected, is a proof for the reflected place with the reflected set, which is P again; so places can be taken out in groups of mirror images. What is shown is a statement on S, so it may be used in the later steps. ∎

The second way needs more time, but it also closes strips that end at c = 0, 1/2, 1/3, where many crossings come together. In both ways everything is valid for all c of the strip at once. At a limit s = 0 only the numbers s > 0 are claimed.

## 7. Nonspecial points for c ≥ 0.00465

Now y and z are nonspecial. All eight good triples are usable for them.

**Lemma 11 (relations of a couple).** Let y ≠ z be in K. Every good triple T has a defect, that is, one of the relations (s,t), Y(s), Z(s), D(d) of Lemma 1. Moreover:

- (a) The edges that hold form a partial matching: no two of them have the same first point or the same second point.
- (b) At most one Y(s), at most one Z(s) and at most one D(d) holds, and D(d) does not hold together with a Y(s) or Z(s). Y(s) and Z(t) together give the edge (s,t); Y(s) and the edge (s,t) together give Z(t).
- (c) If z is none of y\*, −y, −y\*, then at most one edge (s,s) holds and at most one edge (s,−s).
- (d) At least one edge holds. Hence | |y| − |z| | ≤ 2.

*Proof.* The first claim is Lemma 1. (a) (s,t) and (s,t') with t ≠ t' give |zt| = |zt'|, so z is special. (b) |yz| = |ys| = |ys'| makes y special, and so does |yz| = |ys| ∈ d(A). The rest is clear. (c) (s,s) and (t,t) with s ≠ t give z = y\* (or z = y). (s,−s) and (t,−t) say the same about y and the image −z\* of z in the line x = 0, so z ∈ {−y\*, −y}. (d) Without an edge, by (b) at most one of the relations Y(s) or Z(s) or D(d) holds, for one s or one d. But no point of A lies in all eight good triples, and no distance occurs in all eight. With an edge, |y| − 1 ≤ |ys| = |zt| ≤ |z| + 1, and the same with y and z exchanged. ∎

**Candidates.** Let y be given. Each relation in Lemma 11 puts z on an explicit curve: (s,t) on a circle about t with radius |ys|; Y(s) on the circle about y with radius |ys|; Z(s) on the perpendicular bisector of y and s; D(d) on the circle about y with radius d. Every z has an edge. A single edge does not hit all eight triples, so a second relation holds, and z is one of the two crossings of two explicit curves. The program goes through all pairs (edge, other relation), computes the crossing with intervals, and keeps it if all eight triples can have a defect. The points y\*, −y, −y\*, for which two edges may belong to the same pair of curves, are always put on the list. So for a box of points y and a strip of c one gets a finite list of boxes that contain all z ∈ K, z ≠ y.

**Three edges.** Let an edge (a,b) hold, N = |y|², N' = |z|², and let x, x' be the abscissas. Then

 (6) N − 2ax + a² = N' − 2bx' + b².

The difference of the equations of two edges contains neither N nor N'. So two edges determine x' as an affine function of x, and three edges give an equation D(c)x + M(c) = 0 with integer polynomials D, M. The program divides out their common factors c, 1−c, 1+c, 1−2c, 1−3c exactly and then tests whether the equation can hold for the box. In this way strips that contain or touch 1/2 or 1/3 need no special care.

**Counting.** Let z₁, …, z_n be the list of a box. Two candidates are put into one class only if all couples of the class are impossible, by the test with the relations of Lemma 11 for the couple (z_i, z_j). So each class holds at most one point of K, and if K has a point in the box, then |K| ≤ 1 + (number of classes). The box is *closed* if this is at most G. Otherwise it is halved.

**The regions.** By the symmetries we can take x ≥ 0, h > 0 for y. K is covered by three regions:

- *Middle*: max(|x|,|h|) ≤ 4, outside five discs about the points of A, with the radii of Lemma 13.
- *Discs*: the five discs.
- *Far*: max(|x|,|h|) ≥ 4. Three charts cover it: y = (cos θ, sin θ)/t for 0 ≤ θ ≤ 1.3734, 0 ≤ t ≤ 1/4; 0 ≤ x ≤ 4, 1/h ≤ 0.26; and 1/x ≤ 1/4, x/h ≤ 0.2. (The program uses θ ≤ 1.3734008, and tan 1.3734008 > 5. So for larger θ we have x/h < 0.2, and then either x ≤ 4 and h ≥ 4, or x ≥ 4.) The formulas for these charts are given below. The value t = 0 belongs to the charts. It is enough to let t run in a closed interval from 0.

**Formulas for the far charts.** All lengths are multiplied by t, where 1/t is |y|, h or x in the three charts. In the scaled picture a ∈ A becomes ta, y becomes a point of a bounded set, and |y| ≥ 1. A distance d becomes td. In the second and third chart the abscissa is small; it is written as x = τξ with ξ bounded (second chart τ = t, third chart τ = x/h and t = τ·t₁ with t₁ = 1/x in the old units). For one formula we write t = στ with σ bounded (σ = 1, resp. σ = t₁); in the first chart put τ = 1, σ = t. All formulas are exact identities and contain no division by t or τ, so they hold up to t = 0. Write y = (τξ,H), z = (τξ',H'), N₀ = |y|² (now scaled).

- (a) |y−ta|² = N₀ + tτ·w[a] with w[a] = a(σa − 2ξ). If (a,b) is an edge, then |z−tr|² = N₀ + tτ·w_z[r] with w_z[r] = w[a] + (r−b)(σ(r+b) − 2ξ') for all r ∈ A, because |z−tr|² = |z−tb|² + t(r−b)(t(r+b) − 2τξ').
- (b) Two edges (a,b), (s,r), a ≠ s, b ≠ r: the difference of the equations, divided by tτ, is 2ξ' = σ(r+b) − ((s−a)/(r−b))·(σ(s+a) − 2ξ).
- (c) The height in (b): H'² = H² + τ²e with e = (ξ−ξ')(ξ+ξ') + σ(w[a] − b(σb−2ξ')). So H' − H = τ²e/(H'+H) for points on the same side.
- (d) An edge (a,b) and |yz| = d: let z = y + tω, |ω| = d, v = y − tb. From |z−tb|² = |y−ta|² we get 2v·ω = τ(w[a]−w[b]) − td² =: 2p, so ω = (pv ± k v^⊥)/|v|² with k² = d²|v|² − p², where v^⊥ is v turned by 90°.
- (e) An edge (a,b) and |yz| = |ys|: let v = y − tb, u = z − tb, N = |v|². Then |u|² = N + tτ(w[a]−w[b]) and |u−v|² = N₀ + tτw[s], so u·v = p = N/2 + tA with A = τ(w[a]−w[s])/2, and u = (pv ± k v^⊥)/N with k² = N|u|² − p² = (3/4)N² + t·B, B = Nτ(w[a]−w[b]) − A(p + N/2). With k₀ = (√3/2)N we have k = k₀ + t·B/(k+k₀). Hence u = (v ± √3 v^⊥)/2 + t·(A v ± (B/(k+k₀)) v^⊥)/N: z is y turned by ±60° about tb, plus t times a bounded explicit vector.
- (f) An edge (a,b) and |yz| = |zs|: now |u−v|² = |u − t(s−b)|² gives p = N/2 + tA with A = (s−b)(2τξ' − t(s+b))/2, where an interval for the abscissa τξ' of z is enough. The rest is as in (e).

Two lengths |y−ta|, |y−ta'| or |z−tr|, |z−tr'| are compared after the exact division of the difference of their squares by tτ (by (a)). The differences between |yz|, |ys|, |zs| are treated in the same way with (d), (e), (f). The quotients are continuous functions up to t = 0, and the program uses enclosures of them on the whole box. So a relation is called impossible only if the enclosure of the quotient does not contain 0; then it is impossible for all t > 0 of the box at once.

**Order of the steps.** The program first closes all boxes of the far charts. Then it treats the middle region, in several rounds of halving. In each round a candidate z may be left out if it lies neither in an open box (or the mirror images of an open box) nor in a disc, because closed boxes contain no point of K if |K| > G.

**One direction near c = 1/2.** For c ∈ [0.49, 0.510001] the far chart does not close near the directions θ ≈ π/3, t = 0, where a regular triangle of far points is possible. There we proceed in two steps. First all far boxes are closed except 1.046 ≤ θ ≤ 1.049, t ≤ 0.0099. Suppose that y ∈ K lies in the remaining set. Then |y| ≥ 101. By Lemma 11(d) each other point z ∈ K has |z| ≥ 99, so z is far too, and since closed boxes contain no points of K, z lies in the remaining set or in one of its mirror images. In the second step (t ≤ 0.01, same directions) only such candidates are allowed, and all boxes close. So again no point of K is far.

**Lemma 12 (small places).** In a few strips that contain 1/2, 1/3 or 2/3 a few tiny sets of boxes stay open. In this case the program joins neighbouring open boxes to *places* Q₁, …, Q_m and shows

 |K| ≤ Σ_i cap(Q_i) + Σ_discs (4 or 8) ≤ G,

where the sum is taken over the places and discs that are compatible with a point y in a fixed open box, and cap(Q) is 1 + the number of classes of candidates in Q for y ∈ Q, or 2 if Q lies near (±1/4, h) with c near 1/2 and has height and width less than 0.005.

*Proof.* Only the number 2 needs a proof. Let y ≠ z be points of K in Q (so with the same signs of the coordinates), near (1/4,h), c near 1/2. The distances within Q are less than all numbers |ys| and all distances of A, so only edges (s,t) hold, and |Ps|, |Pt| must be almost equal for P = (1/4,h). This is true only for s = t, for {s,t} = {0,c} and for {s,t} = {−c,1}. The triple {c,1,−1} contains neither {0,c} nor {−c,1}, so it needs an identity at c, 1 or −1. In the same way the triple {0,−c,−1} needs an identity at 0, −c or −1. Only one identity holds (Lemma 11(c)). Hence it is (−1,−1). The triple {0,c,1} now needs (0,c) or (c,0). From (6) for (−1,−1) and (0,c): N' − N = 2(x−x') and N = N' − 2cx' + c², so

 x' = (2x + c²)/(2+2c).

This affine map has the fixed point c/2 and the ratio 1/(1+c). The fixed point belongs to the line x = c/2, which is special, so x − c/2 ≠ 0. For (c,0) one gets the inverse map. If there were three points in Q, then the quotients of x − c/2 would satisfy q₁q₂ = q₃ with q_i ∈ {(1+c), (1+c)^{−1}}, which is impossible. ∎

## 8. The five discs

**Lemma 13.** Let 0 < c < 1, c ≠ 1/2, 1/3. Let D(m) be the open disc about m ∈ A with radius

 r₀ = min(0.33c, 0.495(1−c)) for m = 0, r₁ = min(0.495c, 0.33(1−c)) for m = ±1,
 r_c = min(0.33c, 0.33(1−c), 0.49·max(|1−2c|, |1−3c|)) for m = ±c.

Then |K ∩ D(m)| ≤ 4 for m = 0, ±1, and for m = ±c if c ∉ [0.273, 0.427]; always |K ∩ D(±c)| ≤ 8. So the five discs hold at most 28 points of K.

*Proof.* Let y ≠ z be points of K in D(m), z ≠ y\*. For s ∈ A, |ys| and |zs| differ from |ms| by less than r. So an edge (s,t) needs ||ms| − |mt|| < 2r.

*The case m ≠ 0, only identities.* Suppose that the four numbers |ms|, s ≠ m, and 0 = |mm| have mutual distances at least 2r. For m = 1 they are 0, 1−c, 1, 1+c, 2, with differences 1−c, c, c, 1−c, and 2r₁ ≤ 0.99c, 0.66(1−c). For m = c they are 0, c, 1−c, 2c, 1+c; the differences are c, |1−2c|, |1−3c|, 1−c, 1, …, and 2r_c ≤ 0.66c, 0.66(1−c); so the supposition is true if |1−2c| and |1−3c| are ≥ 2r_c. Then only edges (s,s) hold, so exactly one (Lemma 11(c),(d)). |yz| < 2r is smaller than |ms| − r < |ys| for s ≠ m, because 3r < min(c,1−c) for m = ±c and 3r < 1−c for m = ±1. It is also smaller than c and 1−c, and so smaller than all distances of A. So the other relations are only Y(m) and Z(m). The good triples without m have only the point −m in common: for m = ±1 they are {c,−c,−m}, {0,−m,c}, {0,−m,−c}; for m = ±c they are {0,−m,1}, {0,−m,−1}, {1,−1,−m}. So the identity is (−m,−m). Then a good triple {m,0,s} without −m exists, and it needs Y(m) or Z(m). Hence: *all points of K in D(m) lie on one circle about −m, with a radius w, |w − 2|m|| < r, and any two of them, y and z ≠ y\*, satisfy |yz| = |ym| or |yz| = |zm|.*

Let φ be the angle at −m measured from ℓ, and let y₁ be a point with the largest |φ|; by symmetry φ₁ > 0. Let z ≠ y₁* have the angle φ, |φ| ≤ φ₁. If |y₁z| = |y₁m|, then z lies on two circles; the other crossing of these two circles has an angle larger than φ₁: the two are φ₁ ± β. So there is at most one such z. If |y₁z| = |zm|, then

 f(φ) = 4w² sin²((φ₁−φ)/2) − (w−2|m|)² − 8w|m| sin²(φ/2) = 0.

We have f' = −2w² sin(φ₁−φ) − 4w|m| sin φ. This is negative for 0 ≤ φ ≤ φ₁ (φ = φ₁ gives −4w|m| sin φ₁ < 0). For φ = −ψ, 0 < ψ ≤ φ₁, sin(φ₁+ψ) ≥ sin 2ψ = 2 sin ψ cos ψ, as φ₁+ψ stays below π/2 (the angles are at most arcsin(1/4), since r ≤ |m|/2). So f' ≤ −4w sin ψ (w cos ψ − |m|) < 0, because w ≥ 1.5|m| and cos ψ > 0.96. Hence f has at most one zero. Together with y₁, y₁* there are at most 1+1+1+1 = 4 points.

*The case m = 0.* The numbers |0s| are 0, c, c, 1, 1. By the choice of r₀ the possible edges are (s,±s), and |yz| < 2r₀ < c, 1−c allows only Y(0), Z(0) besides. If z is not in {±y, ±y\*}, then at most one identity (s₀,s₀) and at most one edge (s₁,−s₁) hold; (0,0) counts for both. The triples {c,1,−1}, {−c,1,−1}, {1,c,−c}, {−1,c,−c} do not contain 0, so they need edges. If (0,0) is an edge, no other edge holds and {c,1,−1} has no defect. So s₀ and s₁ are different from 0. {c,1,−1} and {−c,1,−1}, and {1,c,−c} and {−1,c,−c}, have to be hit. An edge in {1,−1} hits both of the first two, and the identities (c,c), (−c,−c) hit only one of them; an edge in {c,−c} hits both of the last two, and (1,1), (−1,−1) hit only one of them. As only one identity and one edge (s₁,−s₁) are available, {|s₀|,|s₁|} = {c,1}. Then (6) gives N' − N = 2s₀(x'−x) and N' − N = −2s₁(x'+x). So (x'−x)/(x'+x) = −s₁/s₀ is ±c or ±1/c, and |x'/x| is k or 1/k with k = (1−c)/(1+c) (x ≠ 0, because the line x = 0 is special). Take the *orbit* of y to be {±y, ±y\*}. Two points of K in D(0) in different orbits have |x'/x| = k^{±1}; three orbits would give a product of two factors k^{±1} equal to k^{±1}, which is impossible. So there are at most two orbits. If there is one, we have at most 4 points. Let there be two, with u = |y|², u' = |z|². Consider the good triples {0,−s₀,t}, |t| ≠ |s₀|. They contain neither s₀ nor both of s₁, −s₁, so they need Y(0) or Z(0). So |yz|² ∈ {u,u'} for *all* y ∈ K of the first orbit and z ∈ K of the second. For fixed y, the four points z of the second orbit have |yz|² = u + u' − 2(±xx' ± hh'), four numbers e₁ = u+u'−2(α+β), u+u'−2(α−β), u+u'+2(α−β), u+u'+2(α+β) with α = |xx'| > 0, β = |hh'| > 0. They are different, except that the two middle ones are both u+u' if α = β; but u + u' ∉ {u,u'}. So each of the values u, u' occurs at most once: y has at most 2 partners in the second orbit, and in the same way each z at most 2 in the first. All couples of K between the two orbits have to be partners; so each orbit has at most 2 points if the other is not empty. Altogether at most 4. ∎ (m = 0)

*The case m = c with one small gap* (m = −c is its mirror image). As 2r_c ≤ 0.98·max(|1−2c|,|1−3c|), at most one of the two numbers is less than 2r_c.

First, |1−3c| < 2r_c. Since 2r_c ≤ 0.66c, this gives c > 0.2732. The other number is the maximum, so |1−3c| < 0.98|1−2c|, which gives c < 0.4. New possible edges are (−c,1) and (1,−c), because |m−(−c)| = 2c and |m−1| = 1−c are close. Triples without m: {0,−c,1}, {0,−c,−1}, {1,−1,−c}. They are hit by (−c,−c) [type A], or by one of (−c,1), (1,−c) together with an identity that hits {0,−c,−1}, that is (0,0) or (−1,−1) [type B₀, B₋₁]. In each type a triple that contains m has no edge: {0,c,1} for A and B₋₁, {c,−c,−1} for B₀. So again |yz| ∈ {|ym|,|zm|} for all couples, z ≠ y\*. Type A means "on the same circle about −c". So K ∩ D(c) is divided into classes by type A. Each class is a set as in the first case, and has at most 4 points. From (6), for two points of different classes, with the edge (−c,1) for y, z:

 B₀: x' = (1−c²)/2 − cx, B₋₁: x' = ((1−c)/2)x + (1−c²)/4.

Both maps have the fixed point (1−c)/2, and the line x = (1−c)/2 is special. So the quotient q of x − (1−c)/2 is −c, (1−c)/2 or the inverse of one of these. For 0.2732 ≤ c ≤ 0.4: |q| or 1/|q| lies in [0.27, 0.4]. Three classes would give q₁q₂ = q₃. But |q₁q₂| lies in [0.27², 0.16], in [0.67, 1.49] or in [6.2, 13.8], and |q₃| in [0.27,0.4] or [2.5,3.71]. So there are at most two classes, and at most 8 points.

Second, |1−2c| < 2r_c; this can only happen for 0.37 < c < 0.63. The new possible edges are (0,1), (1,0). Triples without m are hit by (−c,−c) [type A] or by one of (0,1), (1,0) together with (−1,−1) [type B]; the triple {0,−c,−1} needs the identity, and (0,0) cannot hold together with (0,1). The triples {0,c,−1} for A and {c,−c,1} for B have no edge, so again |yz| ∈ {|ym|,|zm|}. For (−1,−1) and (0,1) we get from (6) x' = (x + 1/2)/2, with fixed point 1/2, and the inverse map for (1,0). So the quotient of x − 1/2 (x = 1/2 is special) is 2 or 1/2, and as before there are at most two classes. If there are two, let y₁, y₂ be in one class and z in the other. By (−1,−1) for y₁, z and for y₂, z, the three points lie on one circle about −1. So y₁, y₂ lie on this circle and, by type A, on one circle about −c. Hence y₂ = y₁ or y₁*. Each class is contained in {y,y\*}, and there are at most 4 points.

So |K ∩ D(±c)| ≤ 8 only for c ∈ [0.2732, 0.4], and ≤ 4 otherwise. ∎

So for c ∈ [0.00465, 0.968]: if all boxes of the middle and of the far region are closed for G = 28, then |K| ≤ 28.

## 9. Nonspecial points for c ≤ 0.00471

In this section 0 < c ≤ 0.00471, and we show |K| ≤ 36. The points 0, c, −c are called *cluster points*. N(y) = |y|² as in (6). Lemma 11 is used all the time. y and z are always different points of K.

**Lemma 14 (couples with edges in the cluster).** Let y, z have abscissas x, x' > 0. Suppose that all edges that hold are of the kinds (cluster point, cluster point), (1,1), (−1,−1), and that |yz| is none of the numbers |ys|, |zs| (s ∈ A) and no distance of A except possibly c or 2c. Let z ≠ y\*. Then one of the following is true.

- (L) |yz| = c, one of (1,1), (−1,−1) and one of (c,−c), (−c,c) hold, x'/x = ((1−c)/(1+c))^{±1}, and x + x' ≤ 1.
- (L') |yz| = 2c, {x,x'} = {1−c/2, 1+c/2}, and y, z lie on different sides with h² = h'² = 3c²/4.

No three points of K are pairwise of type (L).

*Proof.* The triples {c,1,−1} and {−c,1,−1} can only be hit by identities. Only one identity holds. So it is (1,1) or (−1,−1), and no cluster point has an identity. Let it be (1,1); the case (−1,−1) follows with x → −x below. Then N' − N = 2(x'−x). The triples {0,c,−1}, {0,−c,−1}, {c,−c,−1} are left.

*No D.* The matching must contain an edge on each of the pairs {0,c}, {0,−c}, {c,−c}. So it contains a 3-cycle, for example (0,c), (c,−c), (−c,0). By (6) the three equations are N = N' − 2cx' + c², N − 2cx + c² = N' + 2cx' + c², N + 2cx + c² = N'. The sum of the left sides minus the right sides gives N = N', so x' = c/2 and x = −c/2: opposite signs, a contradiction. The inverse cycle is the same with y and z exchanged.

*D(c).* {c,−c,−1} is left. So (c,−c) or (−c,c) holds, and N' − N = ∓2c(x+x'). With N' − N = ±2(x'−x) this gives |x'−x| = c(x+x'), hence the quotient; and c(x+x') = |x'−x| ≤ |yz| = c.

*D(2c).* {0,c,−1} and {0,−c,−1} are left. So (0,c), (−c,0), or the inverse. They give x' = x + c and N' − N = 2cx + c². With N' − N = ±2(x'−x) = ±2c we get x = 1 − c/2, x' = 1 + c/2 (the sign − gives x < 0). Then x'² − x² = 2c = N' − N, so h'² = h². If h' = h, then |yz| = c ≠ 2c. So h' = −h and c² + 4h² = 4c².

*Three points.* Three couples of type (L) would give a product of two factors q^{±1} equal to q^{±1} with q = (1−c)/(1+c) ≠ 1. ∎

**Lemma 15 (small sets).** Let Q be a set of points of K of diameter at most 0.1, all with the same sign of h, and |ya| > 0.1 for y ∈ Q, a ∈ A.

- (i) If |x| ≥ 0.56 on Q, then |Q| ≤ 1.
- (ii) If |h| ≥ 0.19 on Q, then |Q| ≤ 4. If moreover some y ∈ Q has ||x|−m| > 12c for m = 0 and for m = 1/2, then |Q| ≤ 2.
- (iii) Let |h| ≥ 0.19 on Q, let δ be the diameter of Q, N₁ the maximum of |y| on Q, and let 2|x|−1 have a constant sign on Q and |2|x|−1| ≥ e. If N₁ ≤ 5.5, |x| > 2δ + 0.0048 and e > δ(2N₁+2δ+2) + 0.02 on Q, then |Q| ≤ 2.

*Proof.* As |yz| ≤ 0.1, no relation Y, Z holds, and D only for c and 2c. One edge together with D(c) or D(2c) does not hit all eight triples. So each couple has at least two edges.

*Large x.* Let |x| > 100. For two edges (a,b), (s,r) take the difference of the equations (6), written as N' − N = 2(b−a)x + 2b(x'−x) + a² − b². It gives |2((b−a)−(r−s))x| ≤ 0.4 + 2, so the numbers b − a of the edges differ by less than 0.013. Hence the limits of b − a for c → 0 are the same number 0, ±1 or ±2 for all edges. If it is 0, then the edges are as in Lemma 14 (after x → −x if x < 0), and Lemma 14 excludes the couple, because x + x' > 1 and y, z are on the same side. If it is ±2, the only edge is (−1,1) or (1,−1), but there must be two. Let it be 1; for −1 exchange y and z. The edges are (−1,b) and (a,1) with cluster points a, b, at most one of each kind. The triples {c,1,−1} and {−c,1,−1} need the two edges (−1,b), (a,1) with {a,b} = {c,−c}. By (6): a = c, b = −c gives (1+c)(x'−x) = 1−c², so x'−x = 1−c; and a = −c, b = c gives x'−x = 1+c. Both contradict |x'−x| ≤ 0.1.

*|x| ≤ 100.* The program `vmp` lists, for all x ∈ [0,100] and c ≤ 0.00471, all sets of two or more edges, with or without D(c), D(2c), that hit all eight triples, have |x−x'| ≤ 0.1, and for which all equations (6) can hold together. Near x = 0 and near x = 1/2 it uses x = m ± δ, c = κδ with κ ≤ 0.1, and divides by δ exactly. Result: outside ||x|−m| ≤ 10c (m = 0, 1/2) there are only the sets of type (L), and for x ∈ [0.997, 1.004] those of type (L'), which need points on different sides. Couples that are mirror images in the line x = 0 are treated apart (Lemma 11(c)).

(i) Type (L) has x + x' ≤ 1. So no couple is left.

(ii) Let y ∈ Q have ||x|−m| > 12c for both m. Each other z ∈ Q is of type (L) with y or is the mirror image of y in the line x = 0. Type (L) gives |x'−x| = c(x+x') ≤ 1.02c near m = 1/2 and less near m = 0. So z is also outside the places ||x|−m| ≤ 10c. Hence each couple in Q is of type (L) or a mirror couple. Three points pairwise of type (L) do not exist. If y' is the mirror image of y and z is of type (L) with y, then x(z) > 0 > x(y') up to the sign, and y', z are of neither kind. So |Q| ≤ 2.

Now let all points of Q have ||x|−m| ≤ 12c for one m. Write x = m + cξ, and N = N₀ + cν (m = 1/2) or N = N₀ + c²ν (m = 0). The program `loc` lists all couples of states (ξ,ν), |ξ| ≤ 12, with the edges between points of A whose distances from (m,h) agree for c → 0, and shows that at most 4 states are pairwise possible; it does this for 0.19 ≤ |h| ≤ 5.5 and for |h| ≥ 4. Two such edges give two linear equations for (ξ′,ν′) (after division by c). If all four points lie in {0,c,−c}, they are solved directly. Otherwise their determinant is a multiple of c, which vanishes at c = 0, only for m = 1/2, when both edges go into {0,c,−c} and one of them starts at 1 (`loc` stops if another such couple occurs). Then ξ′ is not fixed by them. If the two edges hit all eight triples together with D(c) or D(2c), then |ξ′−ξ| ≤ 1 or 2, because |yz| = c or 2c, and `loc` takes this range for ξ′. Otherwise the couple needs a third edge g. Only one edge starts at 1, so g and the edge of the two that does not start at 1 give independent equations, and the couple is listed for this pair of edges. The other edges are possible only for large |h|. They join points whose numbers N differ by a constant:

- m = 1/2: (−1,b) or its inverse, with b ∈ {0,c,−c,1} and N' − N close to ±2. Only one such edge can hold, and no edge of the first kind together with it. It hits neither {0,c,1} nor {c,−c,1}. D(c) does not hit {c,−c,1}, and D(2c) does not hit {0,c,1}. So such couples do not exist.
- m = 0: (1,b), (−1,b'), cluster points b ≠ b', or the inverses, N' − N close to 1. For the edges of the first kind N' − N is close to 0. So a couple has edges of one kind only. The triples {c,1,−1}, {−c,1,−1} give {b,b'} = {c,−c}. Then {0,b',1} is hit only by D(c). By (6) the two edges give x = ±cx' and N' = N + 1 − c². So for given y there are at most two abscissas x', and for given z at most two x, and the heights are determined as well. Numbers N that differ by about 2 do not occur. So, if Q contains points with two different values of N₀, it has at most 2 + 2 = 4 points.

(iii) All x have the same sign, say x > 0; let X be their maximum. For y, z ∈ Q we have |N'−N| ≤ (|y|+|z|)δ ≤ 2N₁δ. An edge (±1,b) with a cluster point b says N'−N = 1 ∓ 2x + 2bx' − b², so |1 ∓ 2x| ≤ 2N₁δ + 2cX + c². If X ≤ 2, then 2cX + c² < 0.0189, in contradiction to |1 ∓ 2x| ≥ e > 2N₁δ + 0.02. If X > 2, then 2x−1 ≥ 2X−1−2δ > 2.8, but 2N₁δ + 2cX + c² < 1.2. The edges (b,±1) are the same with y and z exchanged. So these edges are impossible. An edge (1,−1) or (−1,1) gives |N'−N| = 2(x+x'). Every edge of two cluster points gives |N'−N| ≤ 2c(x+x') + c², and an identity gives |N'−N| ≤ 2δ. Both are smaller than 2(x+x'), because x+x' > 4δ + 0.0096. So (1,−1) or (−1,1) would be the only edge (not both, the signs of N'−N are different). It hits neither {0,c,1} nor {c,−c,1}; D(c) does not hit the second and D(2c) does not hit the first. So all edges are as in Lemma 14, and Y and Z do not hold. (L') needs points on different sides. So all couples of Q are of type (L), and no three points are pairwise of type (L). ∎

**Lemma 16 (near ±1).** At most 4 points of K satisfy |y−1| ≤ 0.2, and the same is true for |y+1| ≤ 0.2.

*Proof.* Let y ≠ z be two such points, z ≠ y\*. Their distances to 1 are at most 0.2, to cluster points between 0.79 and 1.21, to −1 between 1.8 and 2.2, and |yz| ≤ 0.4. So the only possible relations are (1,1), (−1,−1), edges between cluster points, Y(1), Z(1), D(c), D(2c). We show that (−1,−1) holds and that |yz| = |y1| or |yz| = |z1|.

(A) Let (−1,−1) hold. Then (1,1) does not hold, and N' − N = −2(x'−x). The triples {0,±c,1}, {c,−c,1} are left. Without Y(1), Z(1), we use the proof of Lemma 14: a 3-cycle is impossible. D(c) with (c,−c) or (−c,c) gives |x'−x| = c(x+x') > c = |yz|. D(2c) with (0,c), (−c,0) gives x' − x = c and N' − N = 2cx + c² > 0. But (−1,−1) says N' − N = −2(x'−x) = −2c < 0. The inverse is the same. So Y(1) or Z(1) holds.

(B) Let (1,1) hold, and not (−1,−1). Then |y1| = |z1|. If |yz| = |y1| = |z1| held, then {0,c,−1}, {0,−c,−1}, {c,−c,−1} would need the 3-cycle. So we are in the case of Lemma 14. Type (L) has x + x' ≤ 1, which is false here. Type (L') has h² = 3c²/4, x = 1 ± c/2, so |y1| = c and y is special. So (B) is impossible.

(C) Let neither hold. Then {c,1,−1} and {−c,1,−1} need Y(1) or Z(1), because (c,c) and (−c,−c) do not hold together. So D does not hold, and {0,c,−1}, {0,−c,−1}, {c,−c,−1} need edges between cluster points: a 3-cycle, which is impossible; or an identity and one more edge. (0,0) with (c,−c) or (−c,c): x' = −x. (c,c) with (0,−c) or (−c,0): x = 2x' + c/2 or x' = 2x + c/2. (−c,−c) with (0,c) or (c,0): x = 2x' − c/2 or x' = 2x − c/2. All this is impossible for x, x' ∈ [0.8, 1.2].

So all these points of K lie on one circle about −1. Let ρ = 2 + e be its radius, |e| ≤ 0.2. For e = 0 the circle contains 1; this is C(−1,2), a special curve, so e ≠ 0. Let φ and ψ be the angles of y and z at −1, measured from ℓ; |φ|, |ψ| ≤ arcsin 0.1 < 0.11. |yz| = |z1| says that z lies on the perpendicular bisector of y and 1:

 (4ρ − 2ρ² cos φ) cos ψ − 2ρ² sin φ sin ψ = 4 − ρ².

With f = 2ρ sin(φ/2), T = tan(ψ/2), A₁ = 4ρ − 2ρ² cos φ, B₁ = 2ρ² sin φ, C₁ = 4 − ρ² this is (C₁+A₁)T² + 2B₁T + (C₁−A₁) = 0, with C₁ − A₁ = e² − f² and C₁ + A₁ = −e(8+3e) + f². Suppose that it has two solutions with |T| ≤ tan 0.055 < 0.0551. Then C₁ + A₁ ≠ 0, and product and sum of the solutions give

 |e² − f²| ≤ 0.00304·(8.6|e| + f²), |B₁| = 2ρ|f| cos(φ/2) ≤ 0.0551·(8.6|e| + f²).

From the second, 3.59|f| ≤ 0.474|e| + 0.0551f², and with |f| ≤ 0.25 we get |f| ≤ 0.14|e|. Since ρ ≥ 1.8, |φ| ≤ 0.08|e|. Call such points y *central*. Two central points y, z satisfy |yz| ≤ |f| + |f'| ≤ 0.28|e| < |e| ≤ |y1|, |z1|. So they are mirror images of each other, and there are at most two central points. (If all coefficients vanished, B₁ = 0 would give f = 0 and then e = 0.)

Suppose there were five points. Of the 10 couples at most 2 are mirror couples. In each of the other 8 couples one point lies on the bisector of the other point and 1. We charge the couple to the other point. A point that is not central is charged at most once, a central one at most twice. So at most 3 + 4 = 7 couples are charged, a contradiction. ∎

**Lemma 17 (near the cluster).** At most 12 points of K lie in |y| ≤ 0.2.

*Proof.* If all of them lie in the three discs of radius 0.33c about 0, c, −c, then there are at most 3·4 = 12 by Lemma 13 (for c ≤ 0.00471 its radii for these points are 0.33c). Otherwise some y ∈ K with |y| ≤ 0.2 lies outside these discs. The program `k0sw` treats all such y, in the coordinates y/c for |x|, |h| ≤ 40c, and in polar coordinates with c/|y| ≤ 0.0252 elsewhere (with separate charts near the vertical direction). It lists all candidates z with |z| ≤ 0.2 and shows by classes that |K ∩ {|y| ≤ 0.2}| ≤ 12.

In the chart x ≥ 10c, x ≤ 0.042h the program leaves out the relations |yz| = c and |yz| = 2c. They are impossible there: let |yz| ≤ 2c. Then x' ≥ 8c, h ≥ 230c, and z is on the same side as y. |ys| and |zs| are larger than 2c for all s, so Y and Z do not hold. (1,−1) and (−1,1) would give |N−N'| = 2(x+x') ≥ 36c, but |N−N'| ≤ 2c(|y|+|z|) < c. Edges between ±1 and a cluster point are impossible by size. So Lemma 14 applies, and (L') is impossible as x < 0.2. In (L) we have |yz| = c, |x'−x| = c(x+x') and |N'−N| = 2c(x+x'), so |h'−h| ≤ (2c(x+x') + c(x+x')²)/(h+h') < 0.2c and |yz| < c, a contradiction. ∎

**Lemma 18 (far out near ℓ).** At most 12 points of K lie in {x ≥ 1999, |h| ≤ 0.0005x}.

*Proof.* Here |ya| = |y| − a + η with |η| ≤ 10⁻⁶. So an edge (a,b) means |z| − |y| = b − a up to 2·10⁻⁶. Put σ = |z| − |y|. By Lemma 11(d), |σ| ≤ 2, and the heights differ by at most 0.001·max(|y|,|z|). So |yz| < |y| − 1, |z| − 1, and Y and Z are impossible. If |σ| > 1.5, then the only edge is (−1,1) or (1,−1), and D(d) holds at most for d = 2, since |yz| ≥ |σ|; the triple {0,c,1} is not hit. So |σ| < 0.1, or ||σ|−1| < 0.02, and the numbers |y| form at most two groups with |σ| < 0.1 inside. Inside a group the edges are as in Lemma 14, and its proof leaves only D(d) with d ∈ {1, 2, 1+c, 1−c} for z ≠ y\*. Then |h−h'| ≤ |yz| ≤ 2. As |y| − x = h²/(|y|+x) and |h| ≤ 0.0005x, the numbers |y|−x and |z|−x' differ by less than 0.002, so |x−x'| < 0.1 + 0.002 < 0.11, and |h−h'| is within 0.1 of 1 or 2. Points with the same sign of h have pairwise such differences, so there are at most 3, and a group has at most 6 points. ∎

**The near part** (program `sw`, all with G = 36). Let W be the union of the four balls of radius 0.0499 about (±1/2, ±√3/2), and M the union of the two balls of radius 0.0499 about (±1/2, 0). The program covers |x|, |h| ≤ 4 except |y| ≤ 0.2, |y∓1| ≤ 0.2, W and M by boxes in (x,h,c). Near the curves x = 0, x = ±1/2 and |y| = 1, where several distances have the same limit, it uses two further charts each: distance from the curve = cu with |u| ≤ 20, and distance = ±ε, c = εκ, κ ≤ 0.05. Lengths with equal limits are compared in the first order, with remainders. For y in a box all candidates are listed as in Section 7; the number of points of K is bounded by classes, where the candidates in |y| ≤ 0.2, in |y∓1| ≤ 0.2 and in small sets are counted with Lemmas 15 to 17, or by an exact search for the largest set of pairwise possible candidates. All boxes give |K| ≤ 36, except boxes in the two sets E = {|x| ≤ 0.0007, ||h|−1| ≤ 0.0007}.

**The far part** (program `ktsw2`, G = 36, 1/|y| resp. 1/|h| as a coordinate, the value 0 included). All y with |y| ≥ 4 are closed, except

- F = {||x|−1/2| ≤ 0.01, |h| ≥ 3.87}, and
- V = {|h| ≥ 254, 1.1 ≤ |x| ≤ 0.0032|h|}.

Here Lemmas 15 and 18 are used for the candidates.

**F.** *If K ⊂ F, then |K| ≤ 16.* For y, z ∈ F with the same signs of x and of h every edge gives |N − N'| ≤ 0.04 or N − N' within 0.045 of ±2. The second case is impossible by the argument for m = 1/2 in the proof of Lemma 15, as |yz| < 0.3. In the first case |yz| < 0.05. So the points with fixed signs form a set of diameter less than 0.1, and there are at most 4 of them by Lemma 15. There are four choices of signs. ∎

**V.** *If K ⊂ V ∪ F and K has a point with |x| ≥ 1.1, then |K| ≤ 36.* Let y ∈ K have the largest |x|. Then |h| ≥ 254, and all z ∈ K have |h'| ≥ 251 by Lemma 11(d). Y and Z are impossible for points on the same side: |yz| would be at least 250, while for two points with | |y|−|z| | ≤ 2, |x|,|x'| ≤ 0.0032|h| + 2 it is less than 0.01|h| + 6. Points on different sides have a distance larger than |ys| + 200, so D, Y and Z are impossible for them. An edge depends only on x, N, x', N' and not on the sides. So the couples are determined by the *states* (x,N): a couple of states that is impossible for points on the same side is impossible for points on different sides, and D(d) says that ||x−x'|−d| ≤ 0.0005 for d ∈ {1,2,1±c}, as |h−h'| ≤ (8|x|+9)/(2|h|) ≤ 0.031; and |x−x'| ≤ 2c for d = c, 2c. Every couple has two edges, or (0,0) and D(1±c). With λ = 1/|x| ∈ [0, 0.91] the program `vm` lists all states with |x'| ≤ |x|. Two states with |x−x'| ≤ 0.045 exclude each other by Lemma 15(i), and the exact search finds at most 18 states that are pairwise possible. The corner λ, c ≤ 0.002, which contains all boxes that `vm` leaves open, is treated by `vm2` in the charts λ = ul, c = ug (at most 10 states). A state consists of at most two points ±h. ∎

**M.** *If K has a point in M, then |K| ≤ 36.* Let y ∈ K ∩ M. For x > 0, |ya| ∈ [0.44, 0.56] for a = 0, ±c, 1, and |y+1| ∈ [1.44, 1.56]. By Lemma 11(d) each z ∈ K has an edge with y, so |zb| is in one of these two intervals for some b ∈ A. No point z with |z| ≤ 0.2, with |z∓1| ≤ 0.2, in W, in E or with |z| ≥ 4 has this property: for W the distances |zb| are within 0.055 of 1 or √3, for E within 0.01 of 1 or √2, and in the first two cases within 0.21 of 0, 1 or 2 — here the numbers 0.79…1.21 and 0…0.21 and 1.79…2.21 avoid the two intervals. A point z in a closed box gives |K| ≤ 36 at once. So we may suppose K ⊂ M. In one of the two balls we count states (x,N), x = ±1/2 + cξ. If some |ξ| > 12, there are at most 2 states by the proof of Lemma 15, which does not use the heights there. Otherwise `loc`, without using the heights, shows that at most 9 states are pairwise possible as soon as one state has ξ outside three intervals of length less than 0.002 about 0 and ±1/2. That makes at most 18 points in the ball. If all ξ lie in the three intervals, `locp` lists for each couple of intervals the values near which the difference of the numbers ν must lie. The list for two states of the same interval is empty apart from 0 (`small.sh` checks this in the three lists), so they have numbers ν that differ by less than 0.05; and `locp` shows that they need D(c) or D(2c). So the signed heights of any two points of one interval differ by c or 2c up to 0.002c, or h' = −h. There are at most 3 points for each sign, at most 6 for each interval, at most 18 in the ball. Two balls give 36. ∎

**Proposition K.** For 0 < c ≤ 0.00471 we have |K| ≤ 36.

*Proof.* Suppose not. Then K has no point in a closed box and no point in M. So K lies in the union of {|y| ≤ 0.2}, {|y∓1| ≤ 0.2}, W, E, F and V. The boxes of E are treated a second time, and now only candidates in these places are allowed: this gives |K| ≤ 36. So K has no point in E. Let y ∈ K lie in F ∪ V, and z ∈ K in {|z| ≤ 0.2}, {|z∓1| ≤ 0.2} or W. Then |ya| ≥ |h| ≥ 3.87 and |zb| ≤ 2.21 for all a, b ∈ A. So there is no edge, in contradiction to Lemma 11(d). Hence either K lies in {|y| ≤ 0.2} ∪ {|y∓1| ≤ 0.2} ∪ W, and then |K| ≤ 12 + 2·4 + 4·4 = 36 by Lemmas 17, 16, 15 (a ball of W has diameter less than 0.1). Or K ⊂ F ∪ V. If all |x| < 1.1, then K ⊂ F and |K| ≤ 16; otherwise |K| ≤ 36 by the paragraph on V. This is a contradiction. ∎

## 10. The computation

All programs are in `verify/ratio/`. One command, `bash run.sh OUTDIR J`, builds them, runs all units from an empty folder and makes the final count. A *unit* is one closed strip with one method.

| units | statement proved by a closed unit | program | number |
|---|---|---|---|
| E | \|Sp\| + 5 ≤ CAP for all c of the strip, by Lemma 9 | `special` | 128 |
| G | the same as E, for strips [a,s₀), {s₀}, (s₀,b] | `special` | 7 |
| V | the same by Lemma 10 | `special` | 28 |
| W | the same as V, for strips [a,s₀), (s₀,b] | `special` | 2 |
| M | no point of K is in the middle region outside the discs, or \|K\| ≤ G by Lemma 12 | `kb` | 132 |
| F | no point of K is in the far region, if \|K\| > G | `kf` | 50 |
| L | the same for 0.49 ≤ c ≤ 0.510001 with the two steps of Section 7 | `kf` | 1 |
| S1 | the lists used in Lemma 15 and in the paragraph M | `vmp`, `loc`, `locp` | 1 |
| S2 | Lemma 17, the near part, and the second treatment of E | `k0sw`, `sw` | 1 |
| S3 | the far part and the paragraph V | `ktsw2`, `vm`, `vm2` | 1 |

These are 351 units. A unit that reaches its limit of time or of steps is open.

**The strips for the special points.** The ends are rounded in this table; the exact ends are in `units.py`. Write Z0: c = s, Z1: c = 1−s, H±: c = (1±s)/2, T±: c = (1±s)/3.

| part of c | chart | units | CAP |
|---|---|---|---|
| (0, 0.0047] | Z0 | 7 V | 93 |
| [0.0047, 0.050001] | Z0 | 4 V | 101 |
| [0.05, 0.245] and [0.2523, 0.2555] | Z0 | 42 E | 101 |
| [0.245, 0.2523], around 1/4 | Z0 | 3 G | 101 |
| [0.255, 1/3) | T− | 4 V near 1/3, 22 E | 101 |
| (1/3, 0.4166] | T+ | 4 V near 1/3, 14 E | 101 |
| [0.405, 1/2) | H− | 4 V near 1/2, 12 E | 101 |
| (1/2, 0.61] and [0.6255, 0.9] | H+ | 4 V near 1/2, 34 E | 101 |
| [0.61, 0.6255], around (√5−1)/2 | H+ | 3 G | 101 |
| [0.66645, 0.6669], around 2/3 | H+ | 1 G, 2 W | 101 |
| [0.8999, 0.954] | Z1 | 4 E | 101 |
| [0.9539, 0.9681] | Z1 | 1 V | 101 |

The strips near 1/2 and 1/3 begin at s = 0, and what is proved there is the statement for all s > 0 of the strip. The strips {s₀} are computed with closed intervals of length at most 2·10⁻¹⁰ that contain s₀.

**The count.** `cover.py` reads the units that are closed. Every end of a strip is read as an exact decimal fraction. The programs read it as the nearest binary number, so each strip is made shorter by 10⁻⁹ at both ends, except at the limits s = 0. The ends of all strips and the numbers 0, 1/3, 1/2, 0.968 cut (0, 0.968] into finitely many open intervals and points. For each of them, except for the points 1/3 and 1/2, the program looks for a unit E, G, V or W that contains it and gives CAP, for a unit M and a unit F or L that contain it and give |K| ≤ 28, or for the units S1, S2, S3 and |K| ≤ 36. It checks CAP + G ≤ 129. The numbers 1/4, 2/3 and (√5−1)/2 are additional ends; the position of the last one among the other ends is decided by the sign of c² + c − 1. The last line of the run is `CLOSED: …` only if all units are closed and no interval and no point is left.

**Rounding.** All interval arithmetic is done in double precision. An interval is stored with a centre, with linear terms for the variables of the box, and with a remainder. After each operation the remainder is increased by at least 10⁻¹⁵ times the size of the numbers that occur. One rounding error is at most 1.2·10⁻¹⁶ times the result. So the intervals contain the true values. The compiler options do not allow fused or reordered operations. An equality that is not excluded by an interval counts as possible. So an interval that is too wide can only leave a unit open.

**Identities.** Several steps use that two quantities are *identically* equal. If a pair that is not identical were taken for an identity, a possible couple could be excluded; so this is the critical direction. If an identity is not recognised, the two quantities are compared by their enclosures, which is always correct.

- In `special`, `kb`, `kf`, `vm` and `vm2` identities are decided exactly: between polynomials in whole numbers (128 bits, with a test for overflow) or modulo the prime 2⁶¹ − 1 on a full grid of points that determines a polynomial of this degree and size; in `vm` between quotients (p+qc)/(r+tc) with whole numbers, by multiplication; in `vm2` between explicit constants.
- In `sw`, `k0sw` and `ktsw2` the quantities are algebraic functions of the variables of a box at c = 0, obtained with square roots, and the program compares their values at four points of the box. The values are computed with 106 bits, and two functions are called identical if they agree at all four points up to 10⁻²⁵. This is a numerical criterion and not a symbolic proof: it assumes that two different functions of the finite list which occurs do not agree at four fixed points, in general position in the box, to 25 digits. A test records all comparisons of the units S2 and S3: in about 2.3·10⁹ comparisons the accepted pairs agree up to 5·10⁻²⁸, and all others differ by more than 10⁻¹⁷ at one of the points.

**What was tested.** The tests are in `verify/ratio/tests/`. They take random points y (also on special curves, at crossings, and in positions where many relations hold), find all partners z directly from the definition in higher precision, by crossing all pairs of curves, and compare. No partner may be missing in the list of the program, no possible couple may be called impossible, no three points may be separated wrongly, and for a real set the bound must not be smaller than the set. Damaged versions of the programs, in which a relation, a colour, a sign, a candidate or a part of the count was changed, have to be noticed. One of the damaged versions leaves out far parts with a fixed place v after a look at one side of ℓ only. The final count is tested by removing units. The result of each test is listed in `verify/ratio/README.md`.

**Proof of Proposition L5R.** If 0.968 < c < 1, the statement is Proposition L5R1 of the supplement. Let c ≤ 0.968, c ≠ 1/2, 1/3. By the count, c lies in a strip with |Sp| + 5 ≤ CAP and in strips with |K| ≤ G, and CAP + G ≤ 129. S consists of A, Sp and K. So |S| ≤ 129. ∎

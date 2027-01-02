# Lines with the points 0, ±c, ±1: the range 0.9639 ≤ c < 1

This is a supplement to the chapter [lines5-ratio.md](lines5-ratio.md), called L5R here. L5R proves Proposition L5R for 0 < c ≤ 0.968; this text treats 0.9639 ≤ c < 1, so that the two together cover all c in (0,1), c ≠ 1/2, 1/3. It uses the notation of L5R, the Lemmas 1 to 8 and 10 of L5R (special points), the Lemmas 11 and 13 and the regions of Section 7 of L5R (nonspecial points), and the paragraphs on rounding and identities in Section 10 of L5R. These lemmas are proved there for all c in (0,1), c ≠ 1/2, 1/3. Everything that is special to c → 1 is proved here. Lemma numbers without "of L5R" belong to this text.

## 1. The statement

**Proposition L5R1.** Let S be a finite set of points in the plane such that every five points of S have two equal distances, at most 6 points of S lie on a line, and at most 20 points of S lie on a circle whose centre is a point of S. Suppose that some line contains exactly five points of S, and that these are similar to A = {0, c, −c, 1, −1} with 0.9639 ≤ c < 1. Then |S| ≤ 129.

Put s = 1 − c, so 0 < s ≤ 0.0361. The line is the x-axis ℓ and S ∩ ℓ = A. Sp is the set of the special points of S off ℓ, K the set of the nonspecial points of S off ℓ. y\* is the mirror image of y in ℓ. We prove |Sp| + 5 ≤ CAP and |K| ≤ G:

| range of s | CAP | G | sum |
|---|---|---|---|
| 0 < s ≤ 0.01 | 96 | 33 | 129 |
| 0.01 ≤ s ≤ 0.0361 | 101 | 28 | 129 |

The first line treats all s > 0 at once, however small. In the programs s lies in a closed interval that may begin at 0; what is proved is the statement for s > 0.

## 2. Special points

**Lemma 1.** For 0 < s ≤ 0.01 we have |Sp| + 5 ≤ 96, and for 0.01 ≤ s ≤ 0.0361 we have |Sp| + 5 ≤ 101.

This is Lemma 10 of L5R (one place fixed), in the chart c = 1 − s, for the ten strips of Section 7. The program is `special`. For every place v that S may still use (a cell of a special curve or a crossing of two special curves) it lists the places that can occur together with v, halves them, and bounds the number of points of S in them by paying lines with 6, circles with 20 minus the number of their points in A, rings with the number RN(P) of Lemma 6 of L5R, and the rest by colours. If 5 points of A, v, the mirror image of v (if v is a crossing) and this bound together are at most CAP, then no point of S lies in v, and v is taken out. Cells that fail are halved. With v fixed on the upper side the two sides of ℓ are not mirror images of each other; so the far part of a line is left out only if the bound holds for a far point above ℓ and for a far point below ℓ. When only the far parts of the lines are left, |Sp| + 5 ≤ 5 + 5 + 8·6 = 58.

Two remarks on the places.

*Crossings.* In the limit s → 0 the points c and 1 of A come together, and so do −c and −1. For such a couple a, b of A a place carries an enclosure of (|ya|² − |yb|²)/s. For a crossing this enclosure is computed from its exact coordinates, before the crossing is compared with any other place.

For small s different points can lie very close to each other. Example: let y be the point with |y−1| = |y−c| = 2 and h > 0. The point z near (1,s) with |z−y| = |z+c| = 2−s is possible together with y for every s, but the crossing z′ of |z+c| = 2−s and |z−1| = s is not: {0,c,−1,y,z′} and {0,−c,−1,y,z′} have ten different distances. Here |z−1| = s + s⁵/128 + O(s⁶). So a crossing and the cells around it are always treated as different places, and equalities between two crossings are decided with exact polynomials in s.

*Finer cells.* Near every abscissa of a special circle at which at least two crossings meet at s = 0, the cells are given by x = x₀ + η, with η in intervals graded by s, s^(1/2) and constants. This changes the partition of the curve, not the curve, so Lemma 10 of L5R applies.

## 3. Couples of nonspecial points

Let 0 < s ≤ 0.01 and let y ≠ z be in K. The eight good triples are usable for y and z. By Lemma 11 of L5R every good triple T has one of the relations: an *edge* (a,b), a, b ∈ T, that is |ya| = |zb|; or |yz| = |ya| or |yz| = |za| with a ∈ T; or |yz| = d, d a distance of T. We say that the relation *hits* T.

- (F1) The edges of a couple form a partial matching, because the five numbers |ya| are different, and so are the |zb|.
- (F2) If two different edges (a,a), (b,b) hold, then z = y\*. If two different edges (a,−a), (b,−b) hold, then z = −y or z = −y\*. Here (0,0) counts for both kinds.

The points y, y\*, −y, −y\* are the *orbit* of y. The sets {0}, {c,1}, {−c,−1} are the *clusters* of A. For a ∈ A and y = (x,h): |ya|² = |y|² − 2ax + a².

**The count.** For a box of values (s,y) the programs list all possible z ≠ y. Each z is a meeting point of two curves, given by its relation and its edge of least number, or by its two (if necessary three) edges of least number. Two candidates z, z′ are tested by the same rules. Then the largest set of candidates that are possible in pairs is bounded by classes of pairwise impossible candidates, or by an exact search; a search that reaches its limit of steps counts as failed. If a lemma says that K has at most m points in a region, the candidates that certainly lie in the region are counted with at most m. So a closed box proves: *if y ∈ K lies in the box, then |K| ≤ G\*.

Suppose now that |K| ≥ 34. Then no point of K lies in a closed box. The regions are closed one after the other, and later steps use only those z that are not in a region closed before.

## 4. Small regions, by hand

Here 0 < s ≤ 0.01.

**Lemma 2.** K does not have points both in |y| ≤ 0.1 and in |y−1| ≤ 0.1. The same holds with −1 for 1.

*Proof.* Let z be near 0 and y near 1. Consider the triples {c,−c,1}, {c,−c,−1}, {1,−1,c}, {1,−1,−c}. The distances of y to them are ≤ 0.11 or ≥ 1.89, those of z lie in [0.89, 1.11], |yz| lies in [0.8, 1.2], and their distances are s, 2c, 2, 1+c. So only |yz| = |zt|, t ∈ T, is possible. No t lies in all four triples, and |zt| = |zt′| for two different t would make z special. ∎

**Lemma 3.** K has at most 12 points with |x| ≤ s/100, |y| ≤ 0.1.

*Proof.* Let y, z be two of them, z not in the orbit of y. Edges between 0 and a ≠ 0 are impossible by size. For a, b ∈ {±1, ±c} an edge (a,b) gives |y|² − |z|² = b² − a² + O(0.04s), and b² − a² is 0 or ±s(2−s). So either all edges stay inside {1,−1} and inside {c,−c}, or all go from {1,−1} to {c,−c}, or all go back.

(i) Edges inside. There is at most one in each of the two sets, and (0,0) counts for both, by (F2). Suppose that none of |yz| = s, |y|, |z| holds. Then (0,0) alone does not hit the triples without 0, and edges (a,±a), (b,±b) with a ∈ {1,−1}, b ∈ {c,−c} miss one of the triples with 0. If |yz| = s, then {0,c,−1} and {0,−c,1}, which do not contain the distance s, need (0,0).

(ii) Edges across. The triples {0,c,1}, {0,−c,−1}, {0,c,−1}, {0,−c,1} are not all hit by two edges of a partial matching. So |yz| is |y|, |z| or s, and ||z|²−|y|²| ≥ 1.9s. But ||z|−|y|| ≤ s and |y|+|z| ≤ 0.2 if |yz| = s, which is impossible. If |yz| = |y| or |z|, we are in the first case below.

So |yz| = |y| or |yz| = |z|; or |yz| = s and |y| = |z|. In the disc of radius 0.495s about 0 there are at most 4 points of K (L5R, Lemma 13, m = 0). For points outside it, with heights h, h′: in the first case one of |h|, |h′| is twice the other, up to 1 %. In the second case h′ = −h and |h| = s/2, up to 1 %, since |x−x′| ≤ s/50. Hence outside the disc there are at most two values of |h|, up to 2 %, and for each value the points with the same sign of h lie in one orbit, which gives at most 2 of them. Together 4 + 4 + 4 = 12. ∎

**Lemma 4.** K has at most 16 points with |z| ≤ 0.1, |x| ≥ 2s, and at most 4 of them in each open quadrant.

*Proof.* For a point y write X = |x|, Q = |y|², and let p(y) = (|x|,|h|) be the folded point. Let y, z be two of the points with p(y) ≠ p(z). We show that one of the following holds:

- (A) α = ((Q−Q′)/2 − (X−X′))/s and β = ((Q−Q′)/2 + (X−X′))/s both lie within 0.21 of 0, 1 or −1, and not both are near 0;
- (C) |y| = |z|, and |yz| = s for suitable members of the two orbits.

The relations |yz| = |ya|, |za| with a ≠ 0, and edges between 0 and a ≠ 0, are impossible by size. So the four triples without 0 are hit by |yz| = s or by edges. Say that an edge (a,b), a, b ≠ 0, has the type (sign a, sign b).

*First case: |yz| ≠ s.* If all edges have the type (+,+), then {c,−c,−1} needs (c,c) and {1,−1,−c} needs (1,1), and z is in the orbit of y by (F2); in the same way for (−,−). If all have the type (+,−), then {c,−c,−1} needs (c,−c) or (c,−1), and {1,−1,−c} needs (1,−1) or (1,−c). By (F1) we have (c,−c) and (1,−1), which gives the orbit, or (c,−1) and (1,−c); the difference of these two equations is x − x′ = 1 + c, which is impossible. In the same way for (−,+). So there are edges of two types. An edge of the type (σ,τ) gives

 Q − Q′ = 2(σx − τx′) + E, E = (b²−a²) − 2σ(1−|a|)x + 2τ(1−|b|)x′,

where b²−a² is 0 or ±(2s−s²) and the two other terms are together at most 0.4s. So E/(2s) lies within 0.21 of 0, 1 or −1. If two types have the same first or the same second sign, the difference of the equations gives |x′| ≤ 1.22s or |x| ≤ 1.22s, against |x| ≥ 2s. So the types are (+,+) and (−,−), or (+,−) and (−,+). The equations of the two types give (A) for the folded points: if x and x′ have the same sign for the first couple of types, or different signs for the second one, this is clear; otherwise the difference of the two equations would give X + X′ ≤ 1.21s, against X + X′ ≥ 4s. If α and β are both near 0, then |a| = |b| in both edges, and z is in the orbit of y.

*Second case: |yz| = s.* The triples {0,c,−1} and {0,−c,1} do not contain the distance s, and s < |y|, |z|. So both are hit by edges. If (0,0) holds, we have (C). If not, {0,c,−1} is hit by (c,c), (−1,−1), (c,−1) or (−1,c), and {0,−c,1} by (−c,−c), (1,1), (−c,1) or (1,−c). Two edges (a,a) give the orbit. The couples (c,−1),(1,−c) and (−1,c),(−c,1) are impossible as above. All others have two types, and we are in the first case.

*The count.* Let M be the set of the folded points. Any two of them satisfy (A) or (C). In (C) the two members of the orbits with |yz| = s lie on the same side of x = 0, as |x|, |x′| ≥ 2s. Relation (C) has no triangle: let t₁ ≤ t₂ ≤ t₃ be angles in (0,π/2) on one circle about 0 and δ the angle of the chord s; each couple satisfies |t_i−t_j| = δ or t_i+t_j = δ. If all are differences, then δ+δ = δ. If t₁+t₂ = δ, then t₃−t₁ = δ (since t₃+t₁ = δ gives t₃ = t₂), and t₃−t₂ = δ or t₃+t₂ = δ, both of which give two equal angles. If t₁+t₂ ≠ δ, a sum t₂+t₃ = δ or t₁+t₃ = δ leads to an angle 0 or to two equal angles in the same way.

(1) *One circle about 0 holds at most 4 points of M.* There Q = Q′, and (A) means that |X−X′|/s lies within 0.21 of 1. All X lie in an interval of length 1.21s. Divide it into two halves. Two points in the same half do not satisfy (A), so they satisfy (C), and each half holds at most 2.

(2) *Points on several circles.* Fix q ∈ M. For p ∈ M on another circle let r(p) ∈ {0,1,−1}² be the rounded vector (α,β) of the couple (p,q); it is not 0. For two such points p, p′ the first components of r(p), r(p′) are not 1 and −1, because |α(p,p′)| ≤ 1.21, and the same for β. So r takes at most three values, (e,0), (0,f), (e,f) with fixed signs e, f. Two points with the same value lie on the same circle, otherwise both |α|, |β| ≤ 0.42 for the couple, against (A). If they lie on the same circle, a component ±1 belongs for both to the same edge, and its equation determines X from Q; so they are equal. Hence at most three points of M lie off the circle of q. Two points of a circle that does not contain q have α-difference equal to minus the β-difference, so their values are (e,0) and (0,f); the circle has at most 2 points. So if there are several circles and one of them has one point, |M| ≤ 1 + 3. If all have two points, |M| ≤ 2 + 3 and |M| is even, so |M| ≤ 4.

Each folded point belongs to at most one point in every open quadrant. ∎

**Lemma 5.** Let A0 = {||x|−s/2| ≤ 0.0005s, |y|² ≤ 0.0003s}. K has at most 10 points in A0.

*Proof.* It is enough to show that at most 5 of them have x > 0. Write x = s/2 + ξ, q = h² + ξ², m = 1−s/2, n = 1−3s/2, p = 1+s/2. Then |y−1|² = m²−2mξ+q, |y+c|² = m²+2mξ+q, |y−c|² = n²−2nξ+q, |y+1|² = p²+2pξ+q. Since m, n, p differ by s or 2s, and the other terms are ≤ 0.0031s, the only edges between two such points, not with 0, are (a,a), (1,−c), (−c,1). Let z ≠ y, y\*.

(i) |yz| ≠ s. The triples without 0 are hit only if (c,c) or (−1,−1) holds, together with (1,−c) or (−c,1). The equations are, for (c,c): q−q′ = 2n(ξ−ξ′); for (−1,−1): q−q′ = −2p(ξ−ξ′); for (1,−c): q−q′ = 2m(ξ+ξ′); for (−c,1): q−q′ = −2m(ξ+ξ′). So |ξ′/ξ| is one of s/(2c), s/2 or an inverse of these numbers, or ξ = ξ′ = 0, q = q′ and z = y\*. Call this relation (R).

(ii) |yz| = s. The triples {0,c,−1} and {0,−c,1} do not contain the distance s. |y| = s and |z| = s are impossible, since s is a distance of A and y, z are not special. So the two triples are hit by |y| = |z|, call this (E1); or by an edge (a,a) and one of (1,−c), (−c,1), which hits only the second triple, so the edge (a,a) is (c,c) or (−1,−1), and (R) holds. In (E1) h′ = −h and |h| = s/2, up to 0.1 %.

(R) has no triangle, because a product of two of the four numbers is ≤ s², ≥ 1/s² or in [c,1/c], and is none of the four. The relations z = y\* and (E1) have no triangle together: they join only heights h and −h. Every couple of points satisfies one of the two triangle-free relations. Since every graph on 6 points or its complement contains a triangle, there are at most 5 points. ∎

**Lemma 6 (far patches).** Let P be a set of diameter d < 0.3, all its points with |x| ≥ X > 1/2, on one side of ℓ, and 1+d < |z| ≤ R; let g = 0.96(2X−1)/(2R+1), d < g, and let P\* be the mirror image of P.

- (a) P holds at most 2 points of K, so P ∪ P\* holds at most 4.
- (b) P ∪ P\* holds at most 2 points of K if no |yz| with y ∈ P, z ∈ P\* is a distance of A other than s or one of the numbers |ya|, |za|, a ∈ A.
- (c) P ∪ P\* holds at most 2 points of K if d ≤ 0.15, d + s < g, and |x| ≥ 100, |h| > 2, |h| ≥ 0.42|y| on P.

*Proof.* If a, b lie in different clusters, then ||za|−|zb|| = |a−b||2x−a−b|/(|za|+|zb|) ≥ c(2X−1)/(2R+1) > g > d: for a = 0, b = c the numerator is c|2x−c| ≥ c(2X−1), for the other couples it is larger, and |za|+|zb| ≤ 2R+|a|+|b|, where |a|+|b| = 2 only for couples with a numerator at least (1+c)(2X−1). So a couple in P ∪ P\* has no edge between different clusters; this does not depend on the sides of y and z.

(a), (b) Let y, z ∈ P, or let y ∈ P, z ∈ P\* in case (b), z ≠ y\*. For y, z ∈ P the relations |yz| = |ya|, |za| and |yz| = k for a distance k ≠ s are impossible by size, as |yz| ≤ d < |y| − 1 and d < c; in (b) they are excluded. The triples {0,c,−1} and {0,−c,1} are then hit by edges (a,a), and two different ones give z = y\*. So (0,0) holds: |y| = |z|. The triple {c,−c,1} needs (c,1), (1,c) or |yz| = s, and {c,−c,−1} needs (−c,−1), (−1,−c) or |yz| = s. With |y| = |z| one edge from each couple gives |x| = (1−c)/2, or 1−c² = 0, or x′ = −x; all are excluded. So |yz| = s. Three different points of P on a circle about 0, for which all distances are s after the reflection of some of them, do not exist, as in the proof of Lemma 4. This gives (a). In (b) let y₁, y₂ be two points of P such that y₁ or y₁*, and y₂ or y₂*, lie in K. If y₁, y₁* and z ∈ {y₂, y₂*} were in K, then |zy₁| = |zy₁*| = s and z would lie on ℓ. So K has at most 2 points in P ∪ P\*.

(c) Suppose that there are three points. By (a), and after a reflection, there are y ∈ P and w₁*, w₂* ∈ P\* in K, w₁ ≠ w₂ in P, with |w₁| = |w₂| and |w₁w₂| = s. As |h| ≥ 0.42|y| on P, we have 0.4s ≤ |x(w₁)−x(w₂)| ≤ s. Distances of A do not occur between P and P\*, since |h| > 2. For w = w₁ or w₂ put δ = x(w)−x(y), ν = |w|²−|y|², e = (1−c²)/2, x = x(y); let x > 0. ν is the same for both. Each edge between y and w (or w\*) gives δ:

 (1,1): ν/2; (c,c): ν/2c; (c,1): ν/2−(sx−e); (1,c): (ν+2(sx−e))/2c;
 (−1,−1): −ν/2; (−c,−c): −ν/2c; (−c,−1): −ν/2−(sx+e); (−1,−c): (−ν+2(sx+e))/2c.

*If w₁, w₂ ≠ y.* Each couple y, w_i\* needs a relation |yw_i\*| = |ya| or |w_ia|, because edges alone lead to w_i = y as in (b). The numbers |yw₁*|, |yw₂*| differ by at most s, and g − d > s, so for both couples the points a of these relations lie in one cluster Γ.

Let ν = 0. Then (0,0) holds, and no edge (a,a), a ≠ 0. If Γ = {0}, then {c,−c,1} needs (c,1) or (1,c). If Γ = {c,1} and the relations contain both c and 1, they give (c,1) or (1,c); if only one of them, then {1,−1,−c} or {c,−c,−1} is hit only by (−c,−1) or (−1,−c). The same holds for Γ = {−c,−1}. So for both couples δ is one of the four numbers −(sx∓e), (sx∓e)/c. Two of them differ by 2e > 1.9s, by 2e/c or by more than 2(sx−e) > s. So δ is the same for w₁ and w₂, a contradiction.

Let ν ≠ 0. Then there is no edge at 0. If Γ = {c,1}, the triple {0,−c,−1} needs an edge in {−c,−1}; if Γ = {−c,−1}, the triple {0,c,1} needs an edge in {c,1}; if Γ = {0}, the four triples without 0 need edges in both clusters, because (c,c) and (1,1) do not hold together. So for both couples δ is one of the four numbers of one line of the table. The edges (1,c), (c,1), (−1,−c), (−c,−1) give |ν| < 2.1(sx+e+d), so two different numbers of one line differ by more than 0.9(sx−e) > s, except the two that belong to (a,a). Hence these two hold, |ν| ≤ 2d, and δ(w₁), δ(w₂) differ by s|ν|/2c ≤ 0.16s < 0.4s, a contradiction.

*If w₁ = y.* Then w = w₂ has ν = 0, and as above |δ| ≥ sx − e > s, against |yw| = s. ∎

Without the conditions in (b) or (c) four points are possible: let y₁, y₂ lie on a circle about 0 with |y₁y₂| = s and |y₁y₂*| = 1+c. Then y₁, y₂, y₁*, y₂* satisfy all conditions for couples. Here the heights are close to 1.

**Lemma 7.** If all points of a set of diameter ≤ 0.1 have |x| ≥ 2, it holds at most 3 points of K.

*Proof.* For an edge (a,b): |z|²−|y|² = 2(b−a)x + 2b(x′−x) + a²−b². The numbers b−a lie near 0 (0, ±s), near ±1 (±c, ±1) or near ±2 (±2c, ±(1+c), ±2), and numbers near different values differ by at least 2c−1 > 0.92. For two edges whose numbers b−a are near different values the difference of the two equations would give 2·0.92·2 ≤ 0.4 + 2, which is false. So all edges have b−a near the same one of 0, ±1, ±2. Suppose |yz| ≠ s. For ±1 every edge contains 0, and {c,−c,1} is not hit. For ±2 the triple {0,c,1} is not hit. For 0 we have, as in Lemma 6, |y| = |z| and one of (c,1), (1,c) and one of (−c,−1), (−1,−c), which gives 1−c² = 0 or x′ = −x, or z = y\*. So two points z ≠ y, y\* of the set have |yz| = s. If y and y\* both lie in the set, a third point z would have |yz| = |y\*z| = s and would lie on ℓ, so there are only two points. Otherwise all distances are s, and there are at most 3 points. ∎

**Lemma 8** (program `spot`). Let h ≥ 0.12, h = ∞ included. K has at most 7 points in the disc of radius 0.02 about (0,h), and at most 4 in the disc of radius 0.01 about (1/2,h). So the two discs about (0,±h) hold at most 14, and the two about (1/2,±h) at most 8. If no |yz| with y, z in the two discs on different sides of ℓ is a distance of A or one of the numbers |ya|, |za|, then these numbers are 10 and 6.

Near some heights the last condition fails: for example 2h is near the distance 1 or 2, or 2h is near |ya|, as at the corner (1/2,√3/2), where the image of y in ℓ, the point y and −1 form a regular triangle. There the caps 14 and 8 are used. The program computes an enclosure of |yz| and of all |ya| for the discs to decide this. If y itself lies in the discs, the points in them are also counted among the candidates for y, and the smaller number is used.

*The program.* For y = (x₀+Uτ, h_y) in the disc, h_y ≥ 0.1, s = Uσ, `spot` lists the candidates z = (x₀+UX, h_z), UP = |z|²−|y|², with |UX| at most the radius. Then h_z = h_y·r_z, r_z² = 1 + U(P − (X−τ)(2x₀+U(X+τ)))/h_y², and for two candidates a, b on one side

 |ab|²/U² = (X_a−X_b)² + (P_a−P_b−(X_a−X_b)(2x₀+U(X_a+X_b)))²/(h_a+h_b)², h_a+h_b = h_y(r_a+r_b).

The program uses this with the real heights h_a, h_b; for y and a candidate z with |yz| = s it uses |h_z−h_y| ≤ s. Edges (a,b) are listed only inside the groups {0}, {±c, ±1} (x₀ = 0) and {0, c, 1}, {−c, −1} (x₀ = 1/2). The following paragraph shows that this is enough for every h, h = ∞ included.

*Edges between the groups.* Let y = (x₀+u, h_y), z = (x₀+u′, h_z) be points of K in the disc of radius r about (x₀,h), or in the two discs about (x₀,±h); so |u|, |u′| ≤ r and δ = |h_z|−|h_y| has |δ| ≤ 2r. An edge (a,b) gives

 −δ(|h_y|+|h_z|) = B(a,b) + 2u′(x₀−b) − 2u(x₀−a) + u′² − u², B(a,b) = (x₀−b)² − (x₀−a)².

For x₀ = 0, B is 0 or ±(1−c²) inside the groups, and ±1 or ±c² between them. For x₀ = 1/2, |B| ≤ 3s inside the groups, and 2−3s ≤ |B| ≤ 2+s between them, with B > 0 if a lies in {0,c,1}. Two edges of one couple have the same left side, so B(a,b) − B(a′,b′) + 2u′(b′−b) − 2u(a′−a) = 0, where the terms with u, u′ are at most 0.16 (x₀ = 0, r = 0.02) or 0.08 (x₀ = 1/2, r = 0.01). Hence all edges of a couple lie inside the groups, or all go from the first group to the second (class +), or all back (class −). For y, z on one side |yz| ≤ 2r is no distance of A other than s and none of |ya|, |za| ≥ 0.1; for y, z on different sides the second statement of the lemma assumes that |yz| is none of these numbers, s included. The triples {0,c,−1} and {0,−c,1} do not contain the distance s, so both need an edge.

x₀ = 0. An edge of class + has a = 0, so a couple has at most one (F1), and (0,b) lies in both triples only if b ∈ {c,−1} ∩ {−c,1}, which is empty. The same holds for class −. So edges between the groups do not occur.

x₀ = 1/2. A couple of class + needs (0,−1) or (c,−1) for {0,c,−1}, and (0,−c) or (1,−c) for {0,−c,1}; no edge of class + lies in {0,c,1}, so |yz| = s, and y, z lie on one side. The difference of the two equations gives for (c,−1), (1,−c): 2s(1+c) = 2s(u−u′), impossible; for (0,−1), (1,−c): u = s(3−s)/2 + su′; for (c,−1), (0,−c): cu = −s(1+c+u′). So the type of the couple fixes u, near 1.5s or near −2s. We call such a couple a *step*. Class − is the same with y and z exchanged. For a step |δ||h_y| lies in [0.96, 1.03], so |δ| ≤ s gives |h_y| ≥ 96; inside the groups |δ||h_y| ≤ 0.05 (for |h_y| ≥ 95). Let some couple be a step. Fix a point p of K in the disc. Every other point lies within 0.05/|h_p| of the height of p, or between 0.96/|h_p| and 1.03/|h_p| above or below it, and not both above and below. So the points lie on two levels, and two points form a step if and only if they lie on different levels. A point y of the upper level has at most one partner z in the lower one: two partners of the same type satisfy |z+1| = |y|, |z+c| = |y−1| (or |z+1| = |y−c|, |z+c| = |y|), so they coincide on one side, and y has only one type. A point z of the lower level has at most one partner of each type in the upper level, by the same equations. So the lower level holds at most 1 point and the upper at most 2, together 3 ≤ 4. In the two discs, under the assumption of the second statement, couples on different sides are no steps, so the heights of their points differ by at most 0.05/|h_p|; if one disc contains a step, the other disc is empty, and there are at most 3 ≤ 6 points. If no couple is a step, all edges lie inside the groups, as in the program. The numbers above are checked in scaled coordinates (t = 1/h from 0) by `tests/f5.py`.

## 5. Points of K off the three discs of radius 0.1 about 0, 1, −1

Here G = 33. By symmetry x ≥ 0 and h > 0 for y.

**The middle part, |x| ≤ 4 and |h| ≤ 4** (program `sweep`). A point is y = Y₀ + εY₁ and s = εκ, 0 ≤ κ ≤ 1. All quantities are carried to first order in ε with an enclosure of the remainder. If two lengths agree identically at ε = 0, they can be equal for ε > 0 only if their first-order parts can be equal. The charts are: the plane without strips of width 0.02 about x = 0 and x = 1/2; these strips, with the distance from the middle line given as s·q, |q| ≤ 10, or s = (distance)·q, q ≤ 0.1, for all heights up to 4 (the strip about x = 1/2 from height 0, the strip about x = 0 from height 0.097; below it lies in the disc about 0); and in the same way squares about the seven points (0,1/2), (0,1/√3), (0,√3/2), (1/4,√3/4), (1/2,1/√12), (1/2,√(5/12)), (1/2,√3/2). First the plane and the strips without the discs of radius 0.01 about the seven points are closed. Then, near the seven points, only those z count that are in one of these discs, or near 0, ±1, or have |z| ≥ 4. Near six of the points all boxes close. At (1/2,√3/2) some boxes within 0.0005 of this point are left; they are closed in a second pass, in which z near (±1/2,±√3/2) counts only in these boxes. The caps of Lemmas 4 and 8 and Lemma 2 are used. In the second pass the cap for the points near (1/2,±√3/2), and in the same way near (−1/2,±√3/2), is 6, for the following reason. Let y = (1/2+ξ, ±(√3/2+η)) be the points of K near (1/2,±√3/2). Each of them lies in a box that was left. Some of these boxes have |η| and |ξ| ≤ 2s. For a point y in them the list of candidates shows that the discs hold at most 6 points. If no point of K lies in such a box, all of them lie in the other boxes, and there |η| ≤ 0.0001, |ξ| ≤ 0.0005|η|, s ≤ 0.0005|η|. We show that then |yz| is no distance of A and none of |ya|, |za| for y, z on different sides, so that Lemma 8 gives 6. |yz| is within 0.001 of √3, so only |yz| = |ya| or |za| with a ∈ {−c,−1} is possible. Let M be the larger one of |η|, |η′|. Then |yz|² = 3 + 2√3(η+η′), |ya|² = 3 + √3η up to 0.006M, so |yz| = |ya| gives |η+2η′| ≤ 0.004M. The triple {0,c,1} contains neither −c nor −1, and |yz| is none of its distances; so it needs an edge, and because of |yb|² = 1 + √3η up to 0.003M for b ∈ {0,c,1} this gives |η−η′| ≤ 0.004M. Both together are impossible for M > 0. The case |yz| = |za| is the same with y and z exchanged.

**The far part, |x| ≥ 4 or |h| ≥ 4** (program `far`). Lengths are divided by |y| or h, and t = 1/|y| or 1/h runs from 0, so infinity is included. If a box contains s = 0, every quantity is carried with an enclosure of its derivative in s. If two quantities agree identically at s = 0, they are equal for some s > 0 only if the enclosures of the derivatives meet (mean value theorem). In a first pass all boxes with an angle ≥ 0.2 to ℓ close, except boxes with s ≤ 0.002, t ≤ 0.002 in V: |x| ≤ 0.001; in V′: |x| ≥ 2000, |x|/h ≤ 0.002; and in U: direction in [0.5217,0.5255] (30° is 0.5236). In the second pass z counts only near 0, ±1, at a direction ≤ 0.21, or in V, V′, U. Then y ∈ V is impossible, y ∈ V′ is impossible (take y ∈ K ∩ V′ with the greatest |x|), and y ∈ U is impossible. Last, all directions ≤ 0.2 and all heights ≤ 3.4 close. The caps of Lemmas 6, 7, 8 are used; for a set P ∪ P\* of Lemma 6 the cap is 2 if the program verifies the condition in (b) or those in (c), and 4 otherwise. The program takes P in a box with sides at most 0.1 and, for every point of P with abscissa X and norm R ≥ 2, at most 0.65·0.98(2X−1)/(2R+1). Take the point with the least abscissa. The norms on P are at most R + d, so d/g ≤ 0.9384(1 + 2d/(2R+1)) < 0.993, as d ≤ 0.1415. For (c) the directions are ≤ 1.1, so |x| ≥ 0.45|y| and, as |x| ≥ 100, g > 0.4 > d + s.

So all points of K lie in the three discs, and by Lemma 2 in the disc about 0 or in the two others.

## 6. The three discs

**Discs about ±1** (program `disc 1`, G = 16). Let v = |y−1|. The charts use s/v and s/v² of every size, 0 included. In the chart |y−1| ≤ s the points within 0.01s of 1 and of c are not examined (the program reports the number of boxes left out there; it is 0). These two small discs lie in the discs of radius 0.33s about 1 and c of Lemma 13 of L5R, so they hold at most 4 points of K each. All other boxes for |y−1| ≤ 0.1 close with G = 16, except boxes that lie in W = {the line through 1 and y makes an angle ≤ 0.01 with ℓ, and s ≤ 0.001|y−1|}. Suppose that K had 17 points in the disc. At most 8 of them lie in the two small discs, so at least 9 lie in W, and all lie in W or in the small discs. In a second pass y ∈ W, and only z in W or in the small discs count; all boxes close with G = 16. So K has at most 16 points in each of the two discs, and if K lies in them, |K| ≤ 32.

**The disc about 0** (program `disc 0`, G = 33). Write Q = |y|². In the chart |y| ≤ s the points with |y| < 0.01s are not examined; they lie in D. The boxes close except those inside the places

- D: |x| ≤ s/100; A0 of Lemma 5; A1: ||x|−s/2| ≤ 0.0005s, |Q−s| ≤ 0.0005s;
- W1: |x| ≥ 90s, Q ≤ |x|/2; R: s ≤ 0.006Q, |x| ≤ 0.004Q; A2: ||x|−Q/2| ≤ 0.001Q, s ≤ 0.0006Q.

So K lies in the union of these places. In a second pass y ∈ A1, and only z in the places count, with at most 12 in D (Lemma 3) and at most 10 in A0 (Lemma 5); this closes. So K has no point in A1.

**(1)** *If K has a point in A0, it has none in W1 and none in R.* Let y ∈ W1 ∪ R, z ∈ A0. Then |yz| > s. As in Lemma 4, all edges of one type is impossible; that part of the proof does not use |x| ≥ 2s. So there are two types, and |Q−Q′−2(±x±x′)| ≤ 2.5s for some signs. For y ∈ R: |x| ≤ 0.004Q, |x′| ≤ 0.6s, Q ≥ 166s, and Q ≤ 0.008Q + 4s + Q′ is false. For y ∈ W1: Q′ = Q ± 2|x| + O(3.7s). The lower sign gives Q′ ≤ −1.5|x| + 3.7s < 0, the upper one Q′ ≥ 2|x| − 3.7s ≥ 176s > 0.0003s. ∎

**(2)** *Let K have a point y in W1, in A2, or in R with |x| ≥ 10s, and a point z in D outside R. Then y ∈ A2 and |z| ≤ 0.02s.* Such a z has |x′| ≤ s/100 and Q′ < 167s. |yz| > s, because |x−x′| > s. There are edges of two types. If both signs differ, then |x| ≤ |x′| + 1.22s, false. If the signs of b agree, then |x| ≤ 1.22s, false. So the signs of a agree, say a ∈ {c,1}, and b takes both signs: the edges are (c,b₁) and (1,b₂). The triple {0,−c,−1} contains neither c nor 1, so it is hit by (0,0), |yz| = |y| or |yz| = |z|. We have Q′ = Q − 2x + O(2.5s). (0,0) gives |x| ≤ 1.3s, false. |yz| = |z| gives Q = 2(xx′+hh′), hence Q′ ≥ 0.24Q. |yz| = |y| gives Q′ = 2(xx′+hh′), a quadratic equation for h′; one root has h′ = 2h and Q′ = 4h² up to 1%, the other one |h′| ≤ 1.1|xx′/h| + x′²/|h|.
For A2 with x > 0: Q′ ≤ 0.002Q + 0.0015Q, against Q′ ≥ 0.24Q and against Q′ = 4h²; for the other root |x| ≤ 0.51Q, |h| ≥ 0.99√Q, Q ≤ 0.01 give |h′| ≤ 0.001s, so |z| ≤ 0.02s. For A2 with x < 0: Q′ = 2Q up to 1 %, and Q ≥ 1600s, so Q′ > 167s, false. For W1 with x > 0: Q′ < 0. For W1 with x < 0: Q′ ≥ 2|x| − 2.5s ≥ 177s, false. For R with |x| ≥ 10s: Q ≥ 2500s and Q′ ≥ 0.99Q − 2.5s > 167s, false. ∎

Such couples exist: let y = (x,h) with x > 0, and let z be the point near 0 with |yz| = |y| and x′ = sx/(1+c). Then one condition on h gives the edges (1,1) and (c,−c), and all eight triples are hit.

**(2′)** *If K has a point z with |z| ≤ 0.02s, it has none in W1 and none in R, and at most 4 such points z.* The first part is the proof of (1), which uses only |x′| ≤ 0.6s and Q′ ≤ 0.0003s (here Q′ ≤ 0.0004s²). The second part is Lemma 13 of L5R for m = 0. ∎

**(3)** (program `pl`, G = 16) *K has at most 16 points with s ≤ 0.006Q and |x| ≤ 10s.* Two such points have Q′ = Q up to 40 %, by the edges or by |yz| = s, so |yz| is not |y|, |z|. With X = x/s and W = (Q′−Q)/s an edge (a,b) reads W = F_a(X) − F_b(X′), where F_{±1}(X) = ∓2X, F_{±c}(X) = s − 2 ∓ 2cX, and (0,0) reads W = 0; |yz| = s reads (X′−X)² + (W/2h)² = 1 up to an error of at most s(2|X|+2). For two candidates a, b on one side with heights h_a = h r_a, r_a² = 1 + (s/h²)(W_a − s(X_a²−X²)), the program uses (X_b−X_a)² + ν² = 1 with (h_a+h_b)ν = W_b − W_a − s(X_b²−X_a²), and s/h² ≤ 0.0061. Since {0,−c,−1} and {0,c,1} must be hit too, two edges into one cluster come with a third edge into another one or with |yz| = s. So z is always determined, and the candidates are finitely many.

**End.** (a) If K has a point in A0, then by (1) K ⊂ A0 ∪ D ∪ A2, and the points of K in D are not in R. If K has a point in A2, then by (2) and (2′) it has at most 4 in D. In A2 |x| ≥ 2s. By Lemmas 3, 4, 5 |K| ≤ 10 + max(12, 4+16) = 30. (b) If not, and K has a point in W1, in A2, or in R with |x| ≥ 10s: if K has a point in D outside R, then by (2) and (2′) it has none in W1 and R, so K ⊂ D ∪ A2 and |K| ≤ 4 + 16. Otherwise every point of K has |x| ≥ 2s or lies in R with |x| ≤ 10s, and |K| ≤ 16 + 16 = 32 by Lemma 4 and (3). (c) Otherwise K ⊂ D ∪ {R, |x| ≤ 10s}, and |K| ≤ 12 + 16 = 28.

This contradicts |K| ≥ 34. So:

**Lemma 9.** For 0 < s ≤ 0.01 we have |K| ≤ 33. ∎

**Lemma 10.** For 0.01 ≤ s ≤ 0.0361 we have |K| ≤ 28.

This is Section 7 and Lemma 13 of L5R, in the chart c = 1−s, for 14 strips, with the programs `kb` (middle region) and `kf` (far region).

## 7. The computation

All programs are in `verify/ratio-c1/`. `bash run.sh OUTDIR J` builds them, runs the 43 units with J processes from an empty folder, and can be continued after a stop. The last line is `CLOSED: …` and the exit code is 0 only if all units are closed and the strips cover 0 < s ≤ 0.0361.

| units | statement | number |
|---|---|---|
| S00–S06 | Lemma 1 for the strips of s with the ends 0, 2⁻¹², 2⁻¹⁰, 2⁻⁹, 2⁻⁸, 0.0055, 2⁻⁷, 0.01; CAP 96 | 7 |
| S07–S09 | Lemma 1 for the strips with the ends 0.01, 2⁻⁶, 0.025, 0.0361; CAP 101 | 3 |
| Kspot | Lemma 8 | 1 |
| Kmid, Kfar | Section 5 | 2 |
| Kdisc1, Kdisc0 | Section 6 | 2 |
| M00–M13, F00–F13 | Lemma 10, middle and far region | 28 |

A unit that reaches a limit of time or of steps counts as open. **Rounding** is treated as in L5R, Section 10. The programs `special`, `kb` and `kf` decide identities exactly, as described there. The programs `disc`, `pl` and `spot` use only identities that are written in the formulas (equal coefficients, which are whole numbers). Only `sweep` and `far` (Section 5) recognise identities at s = 0 by values: two quantities are called identical if their values at four points of the box (`sweep`), or at eight points, four in the box and four near it (`far`), agree up to 10⁻²⁵; the values are computed with 106 bits. As in L5R this is a numerical criterion and not a symbolic proof: it assumes that two different functions of the finite list which occurs do not agree at these points to 25 digits. A test records all comparisons of the two units, about 1.9·10⁹: the accepted pairs agree up to 5·10⁻³⁰, and all others differ by more than 8·10⁻¹² at one of the points.

A part counts as open if a program crashes, reaches a limit, reports no box or does not report at all. `tests/cover.py` checks from the calls in `mid.sh` and `far.sh` that the charts of Section 5 and the three discs cover all (x,h) with x ≥ 0, h > 0, for all s in (0,0.01].

**What was tested** is listed in `verify/ratio-c1/README.md`.

**Proof of Proposition L5R1.** By Lemmas 1, 9 and 10, |S| = (|Sp| + 5) + |K| ≤ 96 + 33 or ≤ 101 + 28. ∎

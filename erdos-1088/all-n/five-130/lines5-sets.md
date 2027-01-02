# Lines with exactly five points: seven sets of integers

This chapter proves one part of Proposition F of [five-130.md](five-130.md). It can be read on its own. The programs are in the folder [verify/sets](verify/sets/).

## 1. Statement

A finite set of points is *good* if all its distances are different. S is a finite set of points of the plane with the following properties.

- **(5)** No five points of S form a good set.
- **(L6)** At most 6 points of S lie on a line.
- **(C20)** At most 20 points of S lie on a circle whose centre is a point of S.
- **(N)** |S| ≥ 130.

**Proposition L5S** (computer-assisted). Let S satisfy (5), (L6), (C20) and (N). Then no line ℓ exists such that S ∩ ℓ has exactly five points and is similar to one of the sets

 {0,2,4,5,8}, {0,1,2,4,7}, {0,1,2,3,6}, {0,1,2,4,5}, {0,1,2,3,5}, {0,2,3,4,6}, {0,1,2,3,4}.

**Set-up of the proof.** Suppose that S and ℓ exist. We take ℓ as the x-axis and A = S ∩ ℓ as one of the seven sets. For each A we show |S| ≤ 129. This contradicts (N). The bounds are in Section 9.

**Notation.**

- w is the largest number of A. So w is 8, 7, 6, 5, 5, 6, 4. We write a point of ℓ as a number.
- |yz| is the distance of y and z. y′ is the mirror image of y in ℓ. y, z, u are points of S outside A. They do not lie on ℓ. *Above* and *below* refer to ℓ.
- T is always a good set of three points of A. T is *good with y* if T ∪ {y} is good. d(T) is the set of the three distances of T, and d(A) the set of all distances of A. All of them are integers.
- The *special lines* are the lines x = (t+t₁)/2 with t ≠ t₁ in A. The *special circles* are the circles about a point of A whose radius is in d(A). A point off ℓ is *nonspecial* if it lies on no special line and on no special circle. A *crossing* is a point off ℓ on two different special curves.
- m and n are half integers, that is, elements of ½ℤ, as points of ℓ. D(m) is the closed disc of radius 1/8 about m.

Two facts are used everywhere.

- **(F1)** |yt| = |yt₁| for t ≠ t₁ in A if and only if y lies on the line x = (t+t₁)/2. |yt| = |t₁t₂| for t, t₁, t₂ in A if and only if y lies on the special circle about t with this radius.
- **(F2)** If y ≠ z and |yt| = |zt| for two different t of ℓ, then ℓ is the bisector of y and z, and z = y′. So if z ≠ y, y′, then |yt| = |zt| for at most one t ∈ A.

An equality of two distances of T ∪ {y,z} exists by (5) for all y, z in S and all T. All lemmas below come from this. In most of them y and z are close to given points. Then the distances have known limits, and only few equalities are possible.

**Fact 0.** No t lies in all good T. If A ≠ {0,1,2,3,4}, then no d is in d(T) for all good T, and no pair {t,s} is contained in all good T. (Finite check: `fact0` in `near.py`.)

## 2. The method

**Places.** Let B be a subset of S and Q a good four-set in B. Let z be a point of S outside B. By (5), Q ∪ {z} has two equal distances, and one of them is a distance of z. So z lies on one of 30 curves: the 6 bisectors of two points of Q, and the 24 circles about a point of Q whose radius is one of the 6 distances of Q. If B has a second good four-set, z also lies on one of its 30 curves. Hence z is in a finite list of *places*, the common points of a curve of the first list and a curve of the second list. A curve that is in both lists cannot be treated in this way. It is *paid*: we count 6 points on a line and 20 on a circle, less the points of B on it. (Only points of B may be taken off. If y ∈ B lies on the curve, then y′ lies on it too, but it is not in B, and nothing else counts it.) This is allowed by (L6) and (C20), because all circles have their centres in S. A place is dropped if, for some further good four-set of B, it is on none of its 30 curves. The places that are left are *alive*.

**Classes.** Two places *exclude* one another if a good triple of B forms a good five-set with any point of the first and any point of the second. Then S does not have points in both. A set of places is a *class* if any two different places of it exclude one another, and if no place of it can hold two different points of S. So S has at most one point in a class, and

 |S| ≤ |B| + (paid curves) + (number of classes).  (1)

*Two points on one special curve.* A cell of a special curve (an arc or a segment) is a place that can contain many points. Two different points y, z of one special circle about a ∈ A, on the same side of ℓ, have |ya| = |za| and, by (F2), |yt| ≠ |zt| for all other t. Two points of a special line on the same side have |yt| ≠ |zt| for all t. So if a good triple T without a (without condition for a line) can only have an equality of the form |yt| = |zt|, then the cell holds at most one point of S. The same test is used for two places on the same curve, and for triples with a further point p of B. In this case all equalities |yp| = |zp| and |yt| = |zt| for the pair y, z mean that p and t are on the bisector of y and z. So they can be used for two triples only if the points of B concerned are on one line.

**What the programs do with (1).** Take B = A ∪ {y}. The position of y is not known, so a program takes a box of positions of y. All quantities are computed in interval arithmetic (Section 10). The equalities of distances that hold for all points of the box are decided by exact calculation with rational numbers. Two distances whose intervals meet, and that are not known to be different, are treated as if they could be equal: they are not used in good sets. If the bound (1) is at most 129 for the whole box, then S has no point in it, by (N). We say that the box is *closed*.

The plane without ℓ is divided as follows.

| step | points y | program |
|---|---|---|
| N | nonspecial y, abscissa between w/2 − 16w and w/2 + 16w, height ≤ 16w, outside the discs of radius 1/4 about the points of A | `plane.cpp` |
| L | nonspecial y near a point of A (distance ≤ 1/4), in D(m) for some m, or at distance ≥ 16w from w/2 | `charts.cpp`, mode `sweep` |
| E | points of one special curve near ℓ or far out | `charts.cpp`, mode `cur` |
| S | points of one special curve elsewhere, crossings | `special.cpp` |

By the symmetry in ℓ it is enough to take y above ℓ. For {0,1,2,3,4} and {0,2,3,4,6}, which are symmetric about w/2, it is enough to take one half of the plane.

*Step N.* The region is divided into squares: side w/8 in the square |x − w/2| ≤ w, side w/4 in the next ring up to 2w, and so on, doubling up to 16w. A square that is not closed is divided into four, down to 1/200 of its side (1/1600 for squares of side ≥ 2). The small squares that stay open are listed. An open square that lies in some D(m) belongs to step L or to the lemmas of Section 3. All others are kept as places.

*Step L.* Near a point a of ℓ we write y = a + s(cos φ, sin φ), 0 ≤ s ≤ s₀. The value s = 0 is included: all distances are polynomials in s, cos φ and sin φ with integer coefficients, and the common powers of s are divided out before intervals are used. Far out, we divide by the distance of y from w/2, so that y = (cos φ, sin φ), and A is scaled by s/2, where 1/(2s) is the distance. Now s = 0 is the point at infinity. The boxes are products of an interval of s and an interval of φ. There are 32 sectors of angle π/32 in each chart. In the far chart, next to the direction 90°, two bisectors of points of A and y may have a common point far up that cannot be localised. It lies on a line x = c, and is counted with the cap of Lemma 13 for this line. The charts leave out

- the *tongues*: points at a distance ≤ 1/16 from m whose direction from m differs by at most π/64 from the perpendicular to ℓ (Lemma 5),
- whole sectors of D(m), if Lemma 6 or 7 holds for m (they are marked `disc` in the log),
- the *far cones* of Lemmas 11 and 12.

*Step E.* The two ends of a special circle on ℓ, the ends of the special lines on ℓ and their far ends are treated by the same method in one variable. Where the bound is not reached, Lemmas 3, 4 and 13 count the points. At the ends of circles this remains only for distances ≤ .016 from the end, or ≤ 1/16 if the circle is paid as a whole, and at the far ends of lines only for heights ≥ 500.

*Step S.* Each special curve is cut into cells. At a crossing, y is known, and its distances are square roots of known rational numbers. So all comparisons between the distances of y are exact.

**The result of the first round.** S \ A is contained in the union of

- the *live places*: crossings, cells of special curves and small squares for which (1) gives more than 129 (and cells of special curves that were not tried because their curve is paid);
- the paid curves;
- the points near ℓ and far out, which are counted by the lemmas of Sections 3 and 4.

Let J be a bound for the number of points of the last kind. Then

 |S| ≤ 5 + J + (paid curves) + (classes of live places).  (2)

This is the start of the elimination in Section 7.

## 3. Points near ℓ

**Types.** Let y ∈ D(m). The *type* of y is c ∈ A if y lies on the circle about c through m and |m−c| ∈ d(A); it is L if x = m is a special line and y lies on it; otherwise it is N. So the type is N if and only if y is nonspecial. The type is unique. Indeed centres and radii of special circles and the abscissas of the special lines are in ½ℤ. So a special curve that does not pass through m has distance ≥ 1/2 from m. Two circles about points of ℓ through m touch in m and have no other common point, and such a circle has only the point m in common with the line x = m. So if the line x = m is not special, the points of S on it in D(m) are of type N. For m ∈ A this concerns m = 0 and m = w in all seven sets and m = 4 in {0,1,2,4,5}.

T is *usable* for a type at m if m ∉ T, the three numbers |m−t|, t ∈ T, are different, and not (the type is c ∈ T and |m−c| ∈ d(T)).

**Lemma 1.** Let y, z ∈ S ∩ D(m) have types a, b, and let z ≠ y, y′. Then the set e = {t ∈ A: |yt| = |zt|} has at most one element, and it meets every T that is usable for a and b. If a = b = c ∈ A, then e = {c}. If a ≠ b, then a, b ∉ e. If a = b = L, then no T is usable.

*Proof.* The first statement is (F2). Let T be usable for a and b. In T ∪ {y,z} the distances |yt|, |zt| differ from |m−t| by at most 1/8. Two different elements of ½ℤ differ by at least 1/2. So |yt| and |zt₁| for t ≠ t₁ differ by at least 1/4, and the same holds for |yt|, |yt₁|. Further |yz| ≤ 1/4 < 3/8 ≤ |yt|, |zt|, and |yz| < 1. If |yt| = |t₁t₂| with t, t₁, t₂ ∈ T, then |m−t| = |t₁t₂|, since otherwise they differ by at least 1/2. Then y is on the circle about t through m, so t = a and |m−a| ∈ d(T), and T is not usable. So the equal distances are |yt| = |zt| with t ∈ T. If a = b = c, then c ∈ e. If a ≠ b and a ∈ e, then |za| = |ya| = |m−a|, and z has type a, a contradiction. The same holds for b. If a = b = L, then |yt| = |zt| with t ≠ m gives equal heights. ∎

*Consequences.* Two points of S with types a, b in D(m) are mirror images if the statement about e is impossible, that is: a = b = c and some usable T does not contain c; or a = b = L and some T is usable; or otherwise some T is usable and the sets T \ {a,b} have no common point. Then S has at most 2 points of type a in D(m) if a = b, and for a ≠ b it does not have points of both types. We call m ∉ A *strong* if this holds for a = b, for the type N and for all types c ∈ A. At a strong m no chart is needed: at most 2 points of each type. Here, for m ∉ A, the types N and L count as one type: the same T are usable for both, and a, b ∉ A, so the condition on e is the same for two points of types N and L as for two points of type N.

**Lemma 2.** Let m ≠ n. There are no y ∈ S ∩ D(m) of type a and z ∈ S ∩ D(n) of type b, if some T is usable for both, no number |m−t| is equal to a number |n−t₁| (t, t₁ ∈ T), and |m−n| is not one of these numbers and not in d(T).

*Proof.* The limits of the ten distances of T ∪ {y,z} are in ½ℤ. The errors are at most 1/8 for |yt| and |zt| and at most 1/4 for |yz|. Different limits differ by 1/2 > 1/4 + 1/8. Equal limits occur only for |yt| and a distance of T; then y is on a special circle, which usability excludes. So the five points form a good set. ∎

**Lemma 3 (end of a circle).** Let K be the circle about c ∈ A with radius r ∈ d(A), and m = c ± r. Let X be the set of points of S on K that lie on no other special curve and have distance ≤ 1/5 from m.
(i) |X| ≤ 4. (ii) If m ∈ A and {m,t₁,t₂} is good for some t₁, t₂ ∈ A \ {m,c}, then |X| ≤ 2.

*Proof.* Let y, z, u ∈ X, no two of them mirror images. Choose t₁, t₂ ∈ A \ {c,m} with |m−t₁| ≠ |m−t₂|. This is possible, since A \ {c,m} has at least three points and at most two points of ℓ have a given distance from m. In {y,z,u,t₁,t₂} the limits are integers, with errors ≤ 1/5 for the distances from t₁, t₂. So distances with different limits are different. |yz| ≤ 2/5 < 4/5. The bisector of y and z contains c; if |yt₁| = |zt₁|, it is ℓ, a contradiction. |yt₁| = |t₁t₂| would give a second special curve through y. So two of |yz|, |zu|, |yu| are equal. Let h(y) be the signed length of the arc of K from m to y. All these arcs are shorter than a half circle. So equal chords have equal arcs, and h(y), h(z), h(u) form an arithmetic progression in some order. Mirror images have opposite h, and h ≠ 0.

So every three numbers of H = {h(y): y ∈ X} contain two opposite numbers or form a progression. Four different numbers p < q < r < s cannot have all triples in progression, since q = (p+r)/2 = (p+s)/2 is impossible. Suppose |H| ≥ 5, and take five elements. If among them there is at most one pair ±k, there are three other numbers, and k with these three has all triples in progression, a contradiction (if there is no pair, take any four). So there are two pairs ±h, ±k and one number x. Then x ∈ {(h+k)/2, 2h−k, 2k−h}, and, with −h, −k, also −x is in this set. As x ≠ 0 and h ≠ ±k, we have k = 5h, x = ±3h, or h = 5k, x = ±3k. In the first case, for x = 3h, the triple −h, 5h, x needs x ∈ {2h, −7h, 11h}, a contradiction. The other cases differ only by signs and names.

(ii) Apply the same argument to {y,z,m,t₁,t₂}. Here |yt₁| = |mt₁| is impossible, because the bisector of y and m contains c and is not ℓ. So for two elements h, k of H with k ≠ −h the numbers 0, h, k form a progression: k = 2h, h = 2k (or k = −h). Three elements of H: a pair ±h and x give x ∈ {2h, h/2} ∩ {−2h, −h/2} = ∅; and three numbers cannot pairwise have the quotient 2 or 1/2. ∎

**Lemma 4 (several circles at one integer m).** Let m be an integer, and let ρ = 1/16 if m ∈ A, and ρ = 1/8 otherwise. Consider points of S at a distance ≤ ρ from m whose types are in A. For y of type a put q = |ym| and λ(a,t) = (t−a)/(m−a). Then |yt|² = (m−t)² + q²λ(a,t) for all t. Let y, z have different types a, b and distances q, q₁ from m.
(i) Either e = {t} with t ∉ {a,b}, t is in all T usable for a and b, and (q₁/q)² = λ(a,t)/λ(b,t) > 0; or e = ∅ and no T is usable for a and b.
(ii) If m ∈ A and T contains m, but neither a nor b and no element of e, then y, z, m form an isosceles triangle. Then q₁/q is 1, or y and z are on the same side of ℓ and (q₁/q)² or (q/q₁)² lies between 3.7 and 4.3.
(iii) Let y, z, u be three points, no two of them mirror images, and t₁, t₂ ∈ A \ {m} with |m−t₁| ≠ |m−t₂|, neither of them in a set e of two of the three points. Assume that no one of the three has type t₁ or t₂ and |m − (its type)| = |t₁t₂|. Then y, z, u form an isosceles triangle.
(iv) Let m ∈ A and let t ∈ A, t ≠ m, not be a type of y, z, u and not in a set e of two of them. Then two of the six distances of m, y, z, u are equal.

*Proof.* Write y = m + (p,h). From |ya| = |m−a| we get q² = −2p(m−a), and |yt|² = (m−t)² + 2p(m−t) + q² = (m−t)² + q²(1 − (m−t)/(m−a)) = (m−t)² + q²λ(a,t). (i) is Lemma 1 with this formula; λ(b,t) ≠ 0 since t ≠ b. (ii) In T ∪ {y,z} the distances from the two points t ≠ m of T have limits that are positive integers, and they are different from each other since T is good. As in Lemma 1 the only possible equalities are |yt| = |zt|, which is excluded since T ∩ e = ∅, |yt| = |mt|, which would make t a type of y, and those among |ym|, |zm|, |yz|. If |yz| = |ym|, then |p| ≤ q²/2 ≤ q/32 and the same for z give that y and z are almost above m, on the same side of ℓ, and the quotient of the heights is 2 up to 1%. (iii), (iv): the same argument. ∎

*Use.* `circles.py` runs through all sets of types at m. For each type it takes one point, a mirrored pair, or (only for m ∈ A) two points whose heights have the quotient 2. For m ∈ A there are no other cases by Lemma 3(ii), whose hypothesis holds for all types (checked). For m ∉ A there are no other cases if Lemma 1 gives mirror images for the type. This is so except for one type: c = 0 at m = 3 for A = {0,1,2,4,5}. There Lemma 3 allows 4 points, and 2 is added to the numbers of the search for the sets that contain this type. (If such a set has a mirrored pair of this type, keep this pair and omit at most 2 points. If not, there are at most 3 points of this type by the proof of Lemma 3; keep one of them.) It runs through all choices of e, and through the possible quotients of the distances, as intervals, and drops a choice that violates (i) to (iv). The abscissas differ from m by at most ρ/2 times the distance from m. So the distance of two points with signed heights h, h₁ lies between |h−h₁| and ((h−h₁)² + ((|h|+|h₁|)/31)²)^½, with 15 instead of 31 for m ∉ A, up to 0.1%. The result is the largest number of points for each set of types.

**Lemma 5 (tongue).** Let X be the set of nonspecial points of S with 0 < |ym| ≤ 1/16 whose direction from m differs by at most π/64 from the perpendicular. Put τ(t) = t − m. Consider maps f: (v,p) → (v + κp, ρp) with the following property: for every good T there are t, s ∈ T with |τ(t)| = |τ(s)| ≠ 0 such that v − 2pτ(t) = (v + κp) − 2ρpτ(s) for all v, p; if κ = 0 and m ∈ T, this condition on T is dropped. Assume that no pair (t,s) alone is sufficient for all good T. Let P be the largest number of points that are pairwise joined by such maps other than the identity. Then |X| ≤ 2P, if P ≤ 8.

*Proof.* Write y = m + (p,h), v = p² + h² ≤ 1/256, |p| ≤ .0031. Then |yt|² = τ(t)² + v − 2pτ(t). If |yt| = |zs| and |τ(t)| ≠ |τ(s)|, then (|τ(t)|+|τ(s)|)/2 ≤ |τ(t)² − τ(s)²| ≤ 1/256 + .0062(|τ(t)|+|τ(s)|). This is false for |τ(t)|+|τ(s)| ≥ 1/2. So in T ∪ {y,z} only the following equalities are possible: |yt| = |zs| with |τ(t)| = |τ(s)| ≠ 0, and, for m ∈ T, equalities among |ym|, |zm|, |yz|. If x = m is not a special line, then only t = s can occur, also for t = m, and for at most one t by (F2). By Fact 0 some good T does not contain this t. So there are no two points that are not mirror images and not in relation I (defined below). The list of maps is empty and P = 1. If x = m is a special line, then p ≠ 0 for the points of X. For a given pair y, z each t occurs in at most one pair (t,s), and each s too, as the points are nonspecial. An equality |yt| = |zs| says v₁ − 2p₁τ(s) = v − 2pτ(t). Two of them determine v₁ = v + κp, p₁ = ρp, and since p ≠ 0, the numbers ρ and κ depend on (y,z) only. So all equalities of the pair belong to one map. Say that y, z are in *relation I* if |yz| = |ym| or |yz| = |zm|. If they are not, then the map satisfies the condition of the lemma.

Let X₁ be the set of the points of X above ℓ, and X₂ the set of the mirror images of those below. Points y ∈ X₁, z ∈ X₂, y ≠ z, are joined by a map: y and z′ are on different sides, where relation I is impossible, and (v,p) does not change under the reflection in ℓ. Put R = X₁ ∩ X₂. In X₁, relation I holds only if |ym|/|zm| is 2 or 1/2 up to 1%. Along a closed chain of pairs in relation I, log₂|ym| changes by ±1 up to .015 in each step. So a chain of odd length has at least 67 members. Hence any at most 66 points of X₁ \ R can be coloured with two colours so that points of one colour are joined by maps. The points of R are joined to all others, and the points of X₁ \ R to those of X₂ \ R. So one colour class of X₁ \ R, one of X₂ \ R and R together are pairwise joined by maps, and |R| + |X₁ \ R|/2 + |X₂ \ R|/2 ≤ P. (If X₁ \ R had more than 66 points, 2P + 2 ≤ 18 of them would already give a contradiction.) The left side is (|X₁| + |X₂|)/2 = |X|/2. ∎

**Lemma 6 (whole disc).** Let U be the set of all T usable for the type N at m, U ≠ ∅, and let I be the intersection of all T ∈ U. Let X be the set of the points of type N in S ∩ D(m), that is, of all nonspecial points there, those on the line x = m included if this line is not special; for m ∉ A let X contain the points of type L, too. If |I| = 0, then |X| ≤ 2. If |I| is 1 or 2, then |X| ≤ 4. If |I| = 3, then |X| ≤ 8.

*Proof.* Let X* be the set of pairs {y,y′} that meet X. The T ∈ U are usable for all points of X, and no point of X lies on a special circle. Let y, z ∈ X belong to different elements of X*. By Lemma 1 the set e = {t ∈ A: |yt| = |zt|} has at most one element and meets every T ∈ U. So they agree in the distance from exactly one t ∈ A, and t ∈ I. This argument does not ask whether y or z lies on the line x = m: if both do, then |yt| = |zt| for some t ≠ m gives z = y or z = y′, which is excluded. For t ∈ I, "the same distance from t" is an equivalence relation ~ₜ on X*. If |I| = 0, then |X*| ≤ 1. Suppose that X* is one class of ~_c. Then X lies on a circle about c, and |X| ≤ 4 by the proof of Lemma 3(i), with t₁, t₂ ∈ A \ {c,m}, |m−t₁| ≠ |m−t₂|: here |yz| ≤ 1/4 and the distances from t₁, t₂ are at least 3/8 and have different limits, and |yt₁| = |t₁t₂| is impossible, because the points lie on no special circle. (c ≠ m, since m is in no usable T.) If |I| = 1, this is the case. Let |I| = 2, I = {c,c₁}. If a class C of ~_c has two elements x, x₁ and there is z ∉ C, then z ~ x and z ~ x₁ for c₁, so x and x₁ agree in two distances, a contradiction. So X* is one class of ~_c, or all classes of ~_c have one element and X* is one class of ~_{c₁}. Let |I| = 3 and let no ~_t have only one class. Let C be a class of ~_c and z ∉ C. Then z agrees with each element of C in one of the two other distances, and not with two elements in the same one. So |C| ≤ 2. An element of X* is in one class for each of the three c. Hence |X*| ≤ 1 + 3. ∎

For the lines x = m, m ∈ A, that are not special, a finite check gives |I| = 1 or 2 and the cap 4, except for m = 0 in {0,1,2,4,5}, where |I| = 0 and the cap is 2. In {0,1,2,3,4} we have I = {1,4} for m = 0 and I = {0,3} for m = 4.

**Lemma 7.** Let m ∈ A, let x = m be a special line, and assume that no pair (t,s) alone is sufficient for all good T ∌ m in the sense of Lemma 5. Then S has at most 2P points of type N in D(m), where P is defined as in Lemma 5, with the condition only for the T ∌ m. For A = {0,1,2,3,4}, m = 2 we have P = 4.

*Proof.* A and m are integral here, so for T ∌ m the limits |m−t| are positive integers and the errors are ≤ 1/8. |yz| ≤ 1/4 is smaller than all other distances. So for T ∌ m the equality is |yt| = |zs| with |τ(t)| = |τ(s)|. As x = m is special and y is nonspecial, p ≠ 0. As in Lemma 5 all pairs of elements of X, up to the reflection in ℓ, are joined by maps. ∎

**Lemma 8.** Let A = {0,1,2,3,4} and m ∈ {1,2,3}. Then S has at most 5 points of type N in D(m).

*Proof.* Let X* be as in the proof of Lemma 6. |X*| ≤ 4 by that proof (m = 1, 3) and by Lemma 7 (m = 2). We take m as the origin, and |y| = |ym|.

(1) Let y, z ∈ X, z ≠ y, y′. Then |y| = |z|, |yz| = |y| or |yz| = |z|. For let {m,t₁,t₂} be good. In {m,t₁,t₂,y,z} only |yt_i| = |zt_i| and equalities among |y|, |z|, |yz| are possible. The pairs {t₁,t₂} are 03, 04, 24, 34 for m = 1, 03, 14 for m = 2, and 01, 02, 04, 14 for m = 3. No t is in all pairs of a list, and |yt| = |zt| holds for at most one t.

(2) Let also y′ ∈ S. Then (1) holds for y, z and for y′, z. So either |y| = |z| (*relation R₁*), or |yz| and |y′z| are both in {|y|,|z|}. They are different since z ∉ ℓ. This is *relation R₂*. Let y = (p,h), z = (p₁,h₁). Adding and subtracting |yz|² and |y′z|² = |y|² + |z|² − 2pp₁ ∓ 2hh₁ gives |y|² + |z|² = 4pp₁ and ||y|² − |z|²| = 4|hh₁|. Let α, β be the angles of y and z with ℓ, and q = ln(|y|/|z|). Then cosh q = 2 cos α cos β and sinh|q| = 2|sin α sin β|. So 1 = 4(cos²α cos²β − sin²α sin²β), that is cos²α + cos²β = 5/4.

(3) No three elements of X* are pairwise in relation R₂. Otherwise cos² = 5/8 for all three, cosh q = 5/4 and |q| = ln 2 for all pairs. But the three numbers q of the pairs add up with q₁₂ + q₂₃ = q₁₃.

(4) Let m = 1 or 3. By Lemma 1, y and z agree in the distance from some t ≠ m. So |y| = |z| is impossible for z ≠ y, y′.

(5) Let m = 2. If R₁ holds for y₁, y₂ and a third element z is in relation R₂ to y₁, it is so to y₂, because |z| ≠ |y₁| = |y₂| (otherwise all are in R₁). Then cos²α₁ = cos²α₂, and cos α cos β > 0 excludes that the two are mirror images in x = m. So y₂ = y₁ or y₁′, a contradiction. If y₁, y₂, z are on one circle about m, then no two of them have the same distance from another t. So {y₁,y₂,z,t₁,t₂} with |m−t₁| ≠ |m−t₂| gives that y₁, y₂, z is isosceles, and the same for all triples that arise by replacing points of S by mirror images in S. If y₁′ and y₂′ are in S, this gives four triangles. On a circle about m, with angles α, β, γ, "isosceles" means that twice one angle is the sum of the other two modulo 2π. So for each of the four choices of signs in (±α, ±β, γ) one of three linear congruences with coefficients ±1, ±2 holds. For each of the 81 systems some three of the four equations have a determinant d ≠ 0. So by Cramer's rule all angles are multiples of 2π/d, and there are finitely many cases. In all of them two of the three points are equal up to the reflection in ℓ, or a point is on ℓ (function `lemma8` in `near.py`).

(6) Suppose that two elements y₁, y₂ of X* have both their points in S. A third element z would be in R₁ or R₂ to both of them, and y₁, y₂ are in R₁ or R₂; by (3), (4) and (5) this is impossible. So |X*| = 2 and |X| ≤ 4. If exactly one element has both points in S, |X| ≤ 2 + 3 = 5. Otherwise |X| ≤ 4. ∎

**Lemma 9.** Let m₁, …, m_k (k ≥ 1) be different half integers such that S \ A has a point in each D(m_i). Then there are no 5 − k points of A that form together with m₁, …, m_k five different points with ten different distances. More generally, let y₁, …, y_j be points of S. Then the same holds for five points, some of the m_i, some of the y_i and some points of A, if the ten distances are different by more than the errors, where the error is 1/8 for a distance that contains one m_i and 1/4 for a distance |m_i m_j|.

*Proof.* Replace m_i by a point z_i ∈ S ∩ D(m_i). The distance of z_i to another point changes by at most 1/8, and |z_i z_j| differs from |m_i m_j| by less than 1/4, because the points are not on ℓ. Two different numbers of ½ℤ differ by at least 1/2. ∎

## 4. Points far out

Let c₀ = w/2 and let R = R(y) be the distance of y from c₀. Let y have the direction (cos θ, sin θ) from c₀. For t ∈ A we write t* = t − c₀, so |t*| ≤ w/2. For large R

 |yt| = R − t* cos θ + ε, 0 ≤ ε ≤ t*² sin²θ / (2(R − w/2)).  (3)

**Lemma 10 (equalities between far points).** Let y, z be nonspecial points of S with R ≥ 16w. Then for every T one of the following holds: (α) |yt| = |zs| with t, s ∈ T; (β) |yz| ∈ d(T); (γ) |yz| = |yt| or |yz| = |zt| with t ∈ T. If (γ) holds for some T, then the directions of y and z differ by 60° up to .13. For each (t,s) the equality (α) says

 N(z) − 2x(z)s = N(y) − 2x(y)t + t² − s², N = x² + (height)².  (4)

*Proof.* |yt| > w is not in d(T), and |yt| ≠ |ys| for a nonspecial point. This gives the three cases. (4) is the square of |yt| = |zs|. If |yt| = |zs| for some t, s ∈ A, then |R(y) − R(z)| ≤ w + .1w by (3). Let (γ) hold for some T. Then |yz| > w, so (β) never holds. There is at most one t ∈ A with |yz| = |yt|, and at most one s ∈ A with |yz| = |zs|. If both exist, then |yt| = |zs|. If only one of them exists, say t, then by Fact 0 there is a good T without t, and (α) holds for this T. In both cases R(y) and R(z) differ by at most 1.1w, and |yz| differs from one of them by at most .6w. As R ≥ 16w, the triangle of c₀, y and z is equilateral up to this error, and the angle at c₀ differs from 60° by less than .13. ∎

Two equalities (4) for the same y, z determine x(z) = ρx(y) + b and N(z) from x(y) and N(y). We call this a *map*. `cones.py` computes the finite list of all maps whose own pairs (t,s) are sufficient for all good T. For some values of x(y) the pairs of two different maps can hold at the same time and only together be sufficient. This is a finite list of numbers, all with |x| < 100.

**Lemma 11 (far cones, A ≠ {0,1,2,3,4}).** Consider the nonspecial points of S in the cones with half angle .06 about the directions 90° (R ≥ 16w) and 0°, 30°, 60°, 120°, 150°, 180° (R ≥ 512), and in their mirror images. They are at most as many as given in the table of Section 9 (computed by `cones.py` as below).

*Proof.* (a) *Cone about 30°, 60°, 120°, 150°, 0° or 180°, one side of ℓ.* Here |x| > 200 for 30° to 60°, because cos(60° + .06) > .446. So the finite list of exceptional x plays no role. If no T needs (β), then all T are satisfied by (α). By Fact 0 one pair (t,s) is not sufficient, and two pairs (t,t), (s,s) give z = y′. So z is the image of y under a map of the list. For two points in one cone and |R(y) − R(z)| ≤ w, the number ρ lies between .7 and 1.4. The list contains no such map (checked). So (β) holds for some T, and |yz| = d ∈ d(A). Not all T contain d, by Fact 0, so some (α) holds, and by (3) R(y) − R(z) = (t−s) cos θ up to small errors. Since cos θ > .44, all pairs (t,s) of y, z have the same difference k = t − s. If k = 0, there is only one such t. So every good T has d in d(T), or |k| in d(T), or, if k = 0, contains t. This leaves a short list of couples (d,|k|).
 Fix one point y₀ of S in the cone and take coordinates along and across its direction. All other points have distance ≤ 8 from it. The coordinates of any two points along this direction differ by k cos θ(y₀) up to an error which is the sum of two terms from (3) and one from the change of the direction. The program computes it from w, d and R ≥ 512, and it is small enough that the numbers k of two points and a third one add up. So each other point is described by an integer and an interval for its coordinate across. These are finitely many boxes of points, and the program finds the largest set of boxes that are pairwise possible, for all θ in steps of .001, each step covered by an interval of cos θ. Thus we get a cap for the number of points in the cone. For 0° and 180° both sides of ℓ together get twice this number.
 (b) *Cone about 90°, both sides of ℓ.* Suppose first that all points are on one side. (3) gives |R(y) − R(z)| ≤ .06w + .008w < .6 for an equality (α). By Fact 0 there is such an equality for all y, z. If some T needs (β), then |yz| = d ∈ d(A), and the abscissas differ by a number between d − .25 and d. So for points with only such pairs, the abscissas differ from integers by a common shift and less than 1/2, and all differences of these integers are in d(A). Let q be the largest number of integers with this property. All other pairs are joined by a map, or belong to the exceptional x. Let n be the largest number of points joined to one point in this way, and n₂ the largest number of those with an abscissa that is not larger. Colour the points in the order of their abscissas. n₂ + 1 colours are sufficient so that points joined by maps have different colours. So there are at most (n₂+1)q points. If there are points on both sides, y above and z below, then |yz| > w, and the directions do not differ by about 60°. So (β) and (γ) are impossible, and z = y′ or z is joined to y by a map. So there are at most n + 1 points on each side. The cap is the larger one of (n₂+1)q and 2(n+1).
 (c) *Points in different cones.* (β) is impossible. By Lemma 10, (γ) is only possible if the directions differ by 60° up to .13. Otherwise z = y′ or z is joined to y by a map. Then cos θ(z) = ρ cos θ(y) up to .04. This excludes most pairs of cones. The bound is the largest sum of caps over sets of cones that are pairwise possible. ∎

**Lemma 12 (far cones, A = {0,1,2,3,4}).** Consider the nonspecial points of S with R ≥ 128 whose direction differs by at most .1 from 0° or 180°, or by at most .006 from ±30°, ±60°, ±90°, ±120°, ±150°. There are at most 26 points in the cones of the family F₀ = {0°,180°}, at most 26 in F₃₀ = {±30°,±150°}, at most 26 in F₆₀ = {±60°,±120°} and at most 40 in F₉₀ = {±90°}. If two families contain points of S, they are F₃₀, F₉₀ or F₀, F₆₀.

*Proof.* (a) *Distances 1, 2, 3, 4.* Five points whose ten distances are all in {1,2,3,4} lie on a line (exact enumeration, `five` in `cones.py`). Then they are, up to a motion, 0, 1, 2, 3, 4.
 (b) *One cone of F₀, F₃₀ or F₆₀.* We take the points up to the reflection in ℓ in F₀, and those on one side of ℓ in F₃₀ and F₆₀. As in Lemma 11, |yt| = |zs| gives R(y) − R(z) = k cos θ + error with k = t − s. In F₀ the error is at most .06: the cosines are in [.995, 1], so t* cos θ differs from t* by ≤ .01, and ε ≤ .016 in (3). In the others the directions of y and z differ by ≤ .012 and the error is ≤ .04. So all equalities (α) of the pair y, z have the same k. Every good T contains a pair with difference |k|, or the t with |yt| = |zt| (if k = 0), or has |yz| ∈ d(T). The finite check `lowcheck` shows that one of the following holds: k is odd, |k| ∈ {1,3}; or |yz| ∈ {1,3} with k even or without k; or |yz| = 2 and k = 0; or |yz| = 4 and |k| = 2; or |yz| = 2 and |k| = 4 (only possible for cos θ near 1/2). Colour the pair red if k is odd, otherwise blue. Then there is no red triangle, because the differences k add up and the sum of two odd numbers is even. There are no five points with only blue pairs: by (a) they would be 0, 1, 2, 3, 4 on a line g. Let α be the angle between g and the direction of the cone. The pairs with distance 2 and those with distance 4 determine |cos α| up to .07 in different ways (k cos θ/2 for the distance 2 and 2 cos θ/4 for the distance 4), and the program checks, for the cosines of all three families, that the values are never equal. By the Ramsey number R(3,5) = 14 there are at most 13 points.
 (c) *Opposite cones.* Let y and z have opposite cosines and not an angle of 60° between them. |yz| is not in d(A), and not equal to |yt|. |yt| = |zs| gives R(y) − R(z) = (t* + s*) cos θ(y) up to the error. The only value of t* + s* (t = s allowed) that occurs in all good T is 0 (`lowcheck`). So R(y) = R(z) up to .06. If both cones contain points, then in each of the two cones all R agree up to .12. So k = 0 for all pairs, which are then blue with |yz| ≤ 3, and by (a) there are at most 4 points in each of the two cones, where in F₀ we again count up to the reflection in ℓ.
 (d) *The families.* F₀: at most 2·13 points if one cone is occupied, and at most 2·(4 + 4) = 16 otherwise. F₃₀: the cones 30° and ±150° are opposite, and so are −30° and ±150°; the only directions in F₃₀ that differ by 60° are 30°, −30° and 150°, −150°, and these are not opposite. If two opposite cones are occupied, each occupied cone has an opposite one that is occupied, and there are at most 16 points. Otherwise only ±30° or only ±150° are occupied, and there are at most 26 points. F₆₀: 60° and 120° differ by 60°, and so do −60°, −120°. Opposite are 60°, −120° and −60°, 120°. If no two opposite cones are occupied, at most two cones are occupied: 26 points. If one opposite pair is occupied and not the other one, there are at most 4 + 4 + 13 points. If all are occupied, at most 16.
 (e) *F₉₀.* Call a pair y, z *red* if the equalities (α) alone are sufficient for all good T, except for the translations z = y ± 1, y ± 3, which have |yz| ∈ {1,3}. By the list of maps and exceptional x, every point has at most 7 red partners that are not later in the order by |x − 2| (and by x for equal |x − 2|). So the points can be coloured with 8 colours such that points of one colour have no red pair. We show that a colour class has at most 5 points. If all its points are on one side of ℓ, all its distances are in {1,2,3,4}, and (a) applies. If y is above and z is below ℓ, then |yz| is almost 2R. So z = y′ or z′ = y ± 1, y ± 3. So all points are, up to the reflection in ℓ, points of one line parallel to ℓ with integer differences. The largest number of points is found by enumeration and is 5.
 (f) *Two families.* By the same argument as in Lemma 11(c) two cones can both be occupied only if their directions differ by 60°, or if some number u satisfies t* cos θ(y) − s* cos θ(z) = u up to .1 for a pair t, s in every good T. The program checks all pairs of cones. ∎

**Lemma 13 (far ends of special lines).** Let x = c be a special line, and consider the points of S on it at heights ≥ 60w. (Step E leaves only heights ≥ 500, and 500 > 60w.) For T without two points that are symmetric about c, two such points z = (c,H), z₁ = (c,H₁) on the same side satisfy one of: (α) H₁² − H² = (t−c)² − (s−c)² = δ ≠ 0 with t, s ∈ T; (β) |H₁ − H| ∈ d(T); (γ) |H₁ − H| is |zt| or |z₁t| with t ∈ T. A couple z, z₁ on different sides is a mirrored pair or satisfies (α).
For the pair z, z₁ only one of the three kinds is possible, with one δ, one d = |H₁ − H| or one value |t − c|.

*Proof.* If z and z₁ are on the same side, |zt| = |z₁t| is impossible. (α) gives |H₁ − H| ≤ w²/(120w) < 1, (β) gives a number between 1 and w, and in (γ) one height is almost twice the other. So the kinds exclude one another, and δ, d and |t−c| are determined by the pair. On different sides |zz₁| = H + H₁ is larger than all other distances. ∎

*Use.* `lines.py` lists for each c the δ, d and |t−c| that are sufficient for all these T. If there is none, S has at most one point on each side: cap 2. If only |t−c| occur, at most 2 on each side, since three heights cannot have pairwise the quotient 2: cap 4. If only d occur, one side has at most q points, where q is the largest number of integers whose differences are all possible values of d; and if both sides are occupied, every point above is the mirror image of every point below, so there are at most 2 points. If both d ∈ {1,3} and one value of |t−c| occur, three points on one side are impossible: differences 1, 3 cannot all be odd, and two lower points cannot have the same H₁ = H + (H² + (t−c)²)^½, nor a lower point two upper points. So the cap is 2. In all other cases the line counts 6.

**Lemma 14 (far against near).** Let y be a nonspecial far point, or a far point on the line x = c, and let z ∈ D(m). Let U be the set of T that are good with z and have no two points symmetric about c (in the second case). Then there is a number r such that every T ∈ U contains a t with t = r (in the second case t = r or t = 2c − r). If A = {0,1,2,3,4} and y is in a cone of Lemma 12, then moreover: if r ≠ m, y is in F₉₀; if r = m and the type of z is not N, then y is in F₀.

*Proof.* In T ∪ {y,z} the distances |yt| and |yz| are larger than the others, |yt| ≠ |yt₁|, and the other distances are different. So |yz| = |yt| for some t ∈ T, and |yt| determines t (up to the reflection in x = c in the second case). Let |yz| = |yr|, y in direction θ. Then the bisector of z and r passes through y, so z − r is perpendicular to the direction of y up to .01. If r ≠ m, then z − r has direction at most arcsin((1/8)/(1/2)) from ℓ, so the angle of y with the perpendicular is less than 15.5°. If r = m, z on a circle about c through m, |m−c| ≥ 1, or on x = m, then z − m differs by at most 1/16 from the perpendicular, and y by at most .08 from the direction of ℓ. ∎

## 5. One more point of S is known

**Lemma 15.** Let y ∈ S be given in a box, and let T be good with y. Let z be another point of S.
(i) Let z ∈ D(m) have type a and distance ≤ ρ from m, and let T be usable for a. Then the intervals for |yz| (that is |ym| ± ρ), for the three |zt| (|m−t| ± ρ), for the |yt| and the numbers of d(T) cannot all be disjoint, apart from those |zt|, d(T) with equal limits.
(i′) Let m ∈ A, m ∈ T, a ∉ T. If all distances of T ∪ {y,z} except |zm| and the couple |zy|, |ym| are separated by more than the errors, and |zm| ≤ ρ is smaller than all others, then |zy| = |ym|. This is impossible if (a ∈ A) 2|m−a|h/|ya| > ρ, where h is the height of y; or (type L) 2h > ρ; or (type N) |(y−m)·v| > ρ/2 for all unit vectors v in the directions where points of type N were left out at m (the program always includes the perpendicular direction).
(ii) Let z ∈ D(m) and z₁ ∈ D(n) have types a and b, m ≠ n, and let t₁, t₂ ∈ A. The set {t₁,t₂,y,z,z₁} does not have ten distances whose intervals are disjoint.
(iii) Let z = (c,H) be on a special line, |H| ≥ 500 (this holds for all points that step E leaves at the far ends), y = (x,h), and 1000h > h² + (x−c)² + w². Then T has two points symmetric about c.
(iv) Let z be a nonspecial point far out. Then all T that are good with y have a common point.

*Proof.* (i), (ii): otherwise the five points would be good; |zt| = |t₁t₂| with equal limits is impossible since T is usable. (i′) |zt| = |mt| would put z on a second special circle through m. So the only possible equality is |zy| = |my|. If a ∈ A, then z ≠ m is the second common point of the circles about y and a through m, that is, the mirror image of m in the line ya; its distance from m is 2|m−a|h/|ya|. If a = L, then z = (m,2h). In general |zy| = |my| says (z−m)·(y−m) = |z−m|²/2 ≤ ρ|z−m|/2. (iii) |zy|² − |zt|² = ∓2|H|h + h² + (x−c)² − (t−c)² ≠ 0 for all t ∈ A. All |zt| and |zy| are larger than the distances of T ∪ {y}. So the equality is |zt| = |zt₁|. (iv) |zt| ≠ |zt₁| as z is nonspecial. So |zy| = |zt| with t ∈ T, and there is only one such t ∈ A. ∎

**The number J.** An *option* at m is a set of types at m that can occur together by Lemmas 1, 4 and 8; its weight is the sum of the caps of these types, or the smaller number given by Lemmas 4 and 8. The caps of the types are: 2 if Lemma 1 gives mirror images; for N the number of Lemma 5, 6 or 7; for a type in A, 4 or 2 by Lemma 3; for L, 6. Options for far points are the cones (with the bound of Lemma 11; for {0,1,2,3,4} each family with its cap) and the far ends of each special line (Lemma 13). J is the largest sum of weights of at most one option for each m and each far part such that Lemmas 2, 9, 12 and 14 are not violated. For a given set Y of further points of S let J(Y) be the same maximum, when also the conclusions of Lemmas 9 and 15 for the points of Y are not violated. Then S has at most J(Y) points near ℓ (in the discs D(m), as far as they were left out above) and far out. The maximum is found by a complete search. If the search is stopped by a limit on the number of steps, an upper bound is used: the optimum of the remaining groups is replaced by the sum of the largest weights. `given.py` computes the impossible types and pairs of types for each y. In Lemma 15 it uses the following numbers ρ: 1/8 for m ∉ A, and for the type N at an m ∈ A where whole sectors of D(m) were left out; 1/16 for the type N at the other m ∈ A (in both cases the type N contains the nonspecial points on the line x = m); 1/16 also for a type c ∈ A if the end of the circle was left out up to this distance; .016 for all other types at m ∈ A. All points that are counted near m have a distance ≤ ρ from m.

## 6. Points near a crossing

Let P be a point of the plane, r(t) = |Pt| for t ∈ A, and δ > 0 such that 5δ < |r(t) − r(s)| whenever r(t) ≠ r(s), and r(t) > 5δ + .1 for all t. We consider points of S with distance ≤ δ from P that lie on one fixed side of ℓ. (If P is close to ℓ or on ℓ, there may be such points on both sides; then each side is counted on its own.) In Lemma 16 all points y, z are on this side.

**Lemma 16.** (i) Let y ≠ z be nonspecial. Then e = {(t,s): |yt| = |zs|} is a partial matching with r(t) = r(s) for all (t,s) ∈ e. It has at most one element (t,t), and for every good T there is (t,s) ∈ e with t, s ∈ T. If every such e has at least two elements, then the number of nonspecial points of S within δ of P on this side of ℓ is at most 1 + M, where M is the number of minimal sets e.
(ii) Let y ≠ z be on one special circle about a through P and on no other special curve. Then (a,a) ∈ e, no other (t,t) is in e, and every good T with a ∉ T contains t ≠ s with (t,s) ∈ e. The number of such points on this side is at most 1 + M, where M is the number of minimal sets of pairs (t,s), t ≠ s, with this property.
(iii) If in (i) the minimal sets are only {(c,c),(p,q)} and {(c,c),(q,p)}, or in (ii) only {(p,q)} and {(q,p)}, then there are at most 2 points.

*Proof.* (i) The distances |yt| and |zt| differ from r(t) by ≤ δ, and |yz| ≤ 2δ is smaller than all of them and than all distances of T. |yt| = |ys| and |yt| ∈ d(T) are impossible, since y is nonspecial. So only |yt| = |zs| with r(t) = r(s) remains. (t,t) and (s,s) together would give z = y′. Two elements of e determine z by y, because two circles about different points of ℓ have at most one common point on each side of ℓ. So each other point belongs to one of the minimal sets. (ii) is proved in the same way: |yt| = |zt| for t = a only. For a ∉ T the equality |yt| = |t₁t₂| would give a second special curve. K and one circle about s ≠ a determine z. (iii) All points lie on one circle about c (or a). Let g(y) be the point of its arc on this side of ℓ with |g(y)q| = |yp|. For each pair y, z we have z = g(y) or y = g(z). On the arc the distances from p and from q are strictly monotone. So g is monotone. If there were three points, draw an arrow from y to g(y). Every two points are joined by an arrow, and each point has at most one outgoing arrow. So there are three arrows that form a cycle of length 3. But a monotone map of an interval has no cycle of length 3. ∎

**Lemma 17.** Let P, P₁ be two points of the plane. Let y and z be points of S within δ of P and P₁. Each of them is nonspecial, or is on exactly one special curve, which passes through P or P₁. Let T be good with all points of these two types. Suppose that each number |Pt| differs by more than 6δ from each number |P₁s| (t, s ∈ T), and that |PP₁| differs by more than 6δ from all numbers |Pt|, |P₁t| (t ∈ T) and from all numbers of d(T). Then not both y and z are in S.

*Proof.* |yt| and |zt| have errors ≤ δ, and |yz| has an error ≤ 2δ. T ∪ {y} and T ∪ {z} are good. So T ∪ {y,z} is good. ∎

P may be any point, also close to ℓ, and not only a crossing. In this way live cells within δ = .006 (at some crossings .02) of a point P form *groups*. A group is a set of cells with the same P, the same side of ℓ and the same type (nonspecial, or one special circle). It counts with the cap of Lemma 16. The groups exclude one another by Lemma 17. A set of groups counts with the largest sum of caps over groups that do not exclude one another.

## 7. Elimination

**The principle.** Suppose that 𝓛 is a list of live places such that S \ A is contained in the union of 𝓛, the paid curves and the points counted by J, for every S that satisfies our assumptions. Let y be a place of 𝓛. If S has a point in y, then A ∪ {y} ⊂ S, and all other points of S in 𝓛 lie in those places that are alive for the base A ∪ {y}. So

 |S| ≤ 6 + J(y) + (paid curves) + (groups) + (classes).  (5)

If (5) gives ≤ 129 for all points of the place y, then S has no point there, and y can be removed from 𝓛. The new list has the same property.

The same is done with more points. Fix y. If S has a point in y, then S \ A ⊂ 𝓛(y), the places of 𝓛 alive for A ∪ {y}. For z ∈ 𝓛(y) we use the base A ∪ {y,z} and J(y,z). If the bound is ≤ 129, z is removed from 𝓛(y). After this, (5) is computed again with the smaller list. If it is now ≤ 129, y is removed from 𝓛.

Each step is a proof by contradiction with (N), and does not depend on how the list was found. So the following is allowed.

- *Order and limits.* The order is arbitrary. If a test is stopped because it takes too long, the place stays.
- *Splitting.* A place can be replaced by places that cover it.
- *Hulls.* Several cells of one group can be replaced by one box that contains them and lies within δ of P. Only those impossibilities of Lemma 15 are used that hold for all of them.
- *Symmetry.* If A is symmetric about w/2 and no S has a point in y, then no S has a point in the image of y under x → w − x, because the image of S satisfies the same assumptions. The cells are enlarged by 10⁻¹², so that the images of cells overlap.
- *Classes by A.* If a cell holds at most one point of S by triples of A alone, this is true for each larger base.

*Equal distances in a base with two further points.* For two crossings y, z the number |yz|² is u ± 2(H₁H₂)^½ with rational u and squares of heights H₁, H₂, so it can be compared exactly with rational numbers. In all other cases distances whose intervals meet are treated as possibly equal: no good set uses both, and both are allowed for an equality.

**Paid curves.** A place is called *live* if it is in the current list 𝓛. The *pieces* of a paid circle are its live cells, and its *parts* are subintervals of pieces. The points of S on a paid line and on a paid circle are divided differently.

- On a paid *line* all points of S are counted with the line, also its crossings with other special curves, the points near ℓ and those far out. So crossings on a paid line are not in 𝓛.
- On a paid *circle* only the points that lie on no other special curve are counted with the circle. Its crossings with other special curves are live places of their own, except those on a paid line, and the points near ℓ are counted by J.

Let K be a paid curve and B the base, y ∈ B. Let Q be a good four-set of B such that K is surely none of its 30 curves. Then the points of S on K outside B are common points of K and these 30 curves. So they are in finitely many places, which are counted in classes, like the others. For a line every place counts that may hold a point, also if this point is a crossing. For a circle only those places are used that meet a piece of K and can hold a point that lies on no other special curve. If there is no such Q, or if this gives more, then K counts 6 (line) or 20 (circle), less the points of A on it. If all live pieces of a circle have distance ≤ 1/5 from its ends on ℓ, then the circle counts at most 4 (or 2) for each end by Lemma 3.

**Lemma 18 (points on one paid circle).** Let K be a paid circle and let S have n points in the pieces of K. Cover the pieces by arcs K₁, …, K_r, and let n_i be a number such that n ≤ n_i if S has a point in K_i. Let G₁, …, G_g be sets of these arcs, where G_j consists of arcs within δ of a crossing P_j ∈ K and its mirror image, and let c_j be twice the cap of Lemma 16(ii) for P_j and K, once for each side of ℓ. (A point within δ of P_j on the other side of ℓ is within δ of the mirror image of P_j, too.) Then either n ≤ n_i for an arc K_i that is in no G_j and contains a point of S, or n ≤ Σ c_j, where the sum is over those j for which G_j contains an arc with n_i ≥ n.

*Proof.* Every point of S in the pieces lies in an arc K_i with n_i ≥ n. If one of these arcs is in no G_j, the first case holds. Otherwise all n points lie in the sets G_j with such an arc, and each G_j contains at most c_j points by Lemma 16(ii). ∎

*Use.* To get n_i, take a point z ∈ K_i, in interval arithmetic for the whole arc, the base A ∪ {z}, and a good four-set of A ∪ {z} that does not have K among its curves. All other points of S in the pieces of K are in the places K × (30 curves) that are alive and meet a piece. So n ≤ n_i = 1 + number of classes of these places. An arc with n_i > 4 is halved, up to 9 times. Then Lemma 18 gives a cap for K: the largest n that is not excluded. Here the points of the pieces are the points of S on K that are on no other special curve and are not near ℓ: crossings are separate live places, and points near ℓ are counted by J.

**Lemma 19 (cut pieces).** Let y ∈ S and let Q be a good four-set of A ∪ {y} that does not have K among its curves, such that all common points of K and the 30 curves of Q are localised. Then in the count for the base A ∪ {y} ∪ … the pieces of K can be replaced by their parts that meet one of the places K × (curves of Q). This can be repeated with other Q.

*Proof.* All points of S on K outside A ∪ {y} are in these places. ∎

**Lemma 20 (groups on a paid circle).** Let some parts of pieces of a paid circle K be made into groups of Lemma 16(ii), and the other parts stay pieces. Let κ be a cap for the number of points of S in all original pieces of K for the given base (Lemma 18, or 20 less the points of A on K). Then S has at most min(κ, g) points in all groups of K together, where g is the largest sum of caps of the groups of K that do not exclude one another.

*Proof.* The groups are parts of the original pieces. Each point of S in such a group is a point of S in a piece of K. The groups do not contain the crossing itself as a separate place: the crossing is on a second special curve, and Lemma 16(ii) and Lemma 18 count only points on no other special curve. ∎

For several circles, the numbers of Lemma 20 and the bound for all other groups are added. The program uses the smaller one of this sum and the largest sum of caps of all groups that do not exclude one another.

**The computation.** `elim.cpp` does the elimination for all seven sets. In the first round each place y is tested with one further point. Then there are rounds with a second further point, with a limit for the work on each place, which is doubled from round to round. Places that stay are split in two (arcs, segments) or four (squares). For the first six sets nothing is left at the end. Then S \ A is contained in the paid lines and the points counted by J, and |S| ≤ 5 + (paid lines) + J.

## 8. The last step for {0,1,2,3,4}

For A = {0,1,2,3,4} the elimination stops when all live places lie within .02 of the following points of the triangular lattice:

 (−½ + i, √3/2), i = 0, …, 5; (i, √3), i = 0, …, 4; (½ + i, 3√3/2), i = 0, …, 3.  (6)

These 15 points and their mirror images belong to a set with many equal distances. The places near them need another argument. The three special lines x = 3/2, 2, 5/2 are paid: 6 + 5 + 6 = 17 points outside A. So S \ A lies in these lines, in the 30 discs of radius .02 about the points P of (6) and P′, and in the sets counted by J.

A point of a disc that is not on a paid line has one of these types: X if it is P and P is a crossing; C_c if it is only on the special circle about c through P; L if it is only on the special line through P; N if it is nonspecial. For each P all types are allowed that are possible for P, whatever places were left there. So only the statement "all live places are within .02 of the points (6)" is used.

**Lemma 21.** Let Y be the set of the points of S in one disc that are not on a paid line. Let y ≠ z be in Y, and let T be good with y and with z. Then |yt| = |zs| for some t, s ∈ T with |Pt| = |Ps|. The program `lattice.py` computes a list of multisets of types that contains the types of Y.

*Proof.* If two of the numbers |Pt| and 1, 2, 3, 4 are different, they differ by more than .08, which is checked. |yz| ≤ .04 is smaller than all other distances. So the only equality in T ∪ {y,z} is |yt| = |zs| with |Pt| = |Ps|. The program adds one point after the other. For each pair y, z it runs through all minimal sets of equalities |yt| = |zs| which are sufficient for all T that are good with both types. A choice is rejected if (1) the equalities, together with those given by the types, put a point on a second special curve, or give two points two common distances from A, contrary to (F2); or (2) the linear equations have no solution. Here (2) means the following. Let y₁ = y − P and let v_t be the unit vector in the direction P − t. Then |yt| = |Pt| + y₁·v_t + f with 0 ≤ f ≤ |y₁|²/(2(|Pt| − .02)). Let s > 0 be the largest |y₁| for y ∈ Y. An equality |yt| = |zs|, or an equality given by a type, is a linear equation for the vector V of all y₁, with an error ≤ ηs, where η = 1.05·.02/(min|Pt| − .02) < .026. The vector V has length ≥ s. So the smallest singular value of the matrix of k equations is at most ηk^½. If it is larger, the choice is impossible. This is checked in whole numbers: the entries of the matrix M are replaced by multiples of 2⁻⁴⁴, and MᵀM − c²I with c = ηk^½ + 2·10⁻¹⁰ is shown to be positive definite by elimination. The smallest singular value of a rejected choice is larger than ηk^½ + 6·10⁻⁴. Every part of an admissible multiset is admissible. So no multiset is lost when points are added one by one. ∎

**Lemma 22.** Let F be a set of k ≤ 5 points of S \ A with known types, at most one in each disc of (6) and in each D(m), and A₁ ⊂ A with 5 − k points. Then not all ten distances of F ∪ A₁ are *surely different*. Two distances are surely different if (a) both are known exactly (distances between points of type X and A, and the distance of a point of type C_c or c from c) and are different; or (b) they are |zt|, |zt₁| for one z, and z is not on the line x = (t+t₁)/2 by its type; or (c) one is |zt|, the other one is 1, 2, 3 or 4, and z is not on a special circle about t by its type; or (d) their intervals are disjoint (errors 1/8 near ℓ, .02 in the discs).

*Proof.* Otherwise F ∪ A₁ would be good: (b) and (c) are (F1). ∎

**The count.** Consider the following options: for each m and for each far part those of J; for each of the 30 discs each set of types in the list of Lemma 21, with the largest number of points of a multiset with these types as its weight. A choice of at most one option for each m, far part and disc is *admissible* if it contains none of the sets of Lemma 22, none of the couples excluded by Lemmas 2, 12 and 14, and no couple of a point of a disc and a far part that is excluded by Lemma 15(iii), (iv). `forbidden.cpp` lists the sets of Lemma 22. The types of the points of S give an admissible choice. So |S| ≤ 5 + 17 + W, where W is the largest weight of an admissible choice. `solve.cpp` proves that the weight 106 is not reached. It is a branch and bound search in whole numbers; the bound is the sum of the maxima over bundles of m, far parts and discs, each found by enumeration with the forbidden couples. So W ≤ 105 and |S| ≤ 127.

## 9. Result

The table gives the numbers of the program run. "Squares" are the squares of step N, "sectors" the units of step L, "ends" the ends of special curves in step E (in brackets those that are counted by Lemma 3). "Live places" is the number of places at the start of the elimination; crossings on paid lines are not among them (Section 7). The column "far" has the cap of Lemma 11 for the far cones. "Paid lines" is the number of points on paid lines outside A, and J the bound for the points near ℓ and far out.

| A | squares | sectors | ends | far | live places | paid lines | J | bound for \|S\| |
|---|---|---|---|---|---|---|---|---|
| {0,2,4,5,8} | 512 | 192 | 90 (12) | 36 | 97 | 0 | 80 | 85 |
| {0,1,2,4,7} | 512 | 192 | 90 (10) | 44 | 104 | 0 | 88 | 93 |
| {0,1,2,3,6} | 512 | 192 | 78 (19) | 36 | 716 | 6 | 82 | 93 |
| {0,1,2,4,5} | 512 | 192 | 66 (25) | 30 | 1599 | 12 | 70 | 87 |
| {0,1,2,3,5} | 512 | 192 | 66 (20) | 38 | 5705 | 12 | 84 | 101 |
| {0,2,3,4,6} | 256 | 160 | 68 (20) | 45 | 3702 | 5 | 101 | 111 |
| {0,1,2,3,4} | 256 | 160 | 54 (20) | – | 30407 | 17 | 105 | 127 |

For {0,1,2,3,4} the caps of the four families of far cones are 26, 26, 26, 40 (Lemma 12), and 105 is the number W of Section 8, which contains the points near ℓ and far out and the points in the 30 discs. In this maximum the type N has the cap 4 of Lemma 6 at m = 0 and at m = 4. It is a cap for all nonspecial points of D(0) and D(4) together, so the points on the lines x = 0 and x = 4 are counted.

All bounds are at most 127. This contradicts (N), and Proposition L5S is proved. ∎

Lemma 11 is used for the first six sets only. Lemmas 7, 8, 12, 21 and 22 are used for {0,1,2,3,4} only. All other lemmas are general, and the programs apply them wherever their hypotheses hold.

## 10. Rounding

All intervals are computed in double precision. Each interval operation widens its result by a relative amount of 2·10⁻¹⁵, which is at least nine times the unit roundoff 2⁻⁵³ ≈ 1.1·10⁻¹⁶, and no operation uses more than eight roundings. The compiler is told not to contract products and sums. We assume that addition, multiplication, division and square root are correctly rounded (IEEE 754), and that the library functions sin and cos, which are used for the sectors and for `cones.py`, have a relative error below 10⁻¹⁵. An interval carries also up to three linear error terms for the parameters of the box. This makes the intervals smaller, because the distances of y depend on the same parameters. The parameters of two different cells are independent, so these terms are removed before two cells are compared.

Equalities are never decided by rounding. Coordinates and squared heights of crossings are rational numbers, and are computed in integers. Equalities that hold on a special curve are derived from (F1). In the charts, the distances are polynomials in s, cos φ and sin φ with integer coefficients, modulo cos² + sin² = 1.

Lemmas 4, 11, 12 and 22 are computed in double precision with the margins given there. These margins are larger than 10⁻⁹. The entries of the matrices in Lemma 21 (size ≤ 1, at most 24 columns) are computed in double precision. Together with their replacement by multiples of 2⁻⁴⁴ this changes the singular values by less than 10⁻¹¹, which the number c contains. Lemmas 1, 2, 3, 5, 6, 7, 13 and 14 are applied in whole or rational numbers.

## 11. Tests

The tests are in `verify/sets/tests`. They are not part of the proof. Most of them are also run with damaged programs or damaged statements (one place in 20 lost, a distance forgotten, a cap lowered by 1, statements that are not claimed), and then they must fail.

- *Places and classes* (`places.cpp`, `base.cpp`, and mode `chk` of `charts.cpp`). A random box and an exact random point y in it are taken. All points z such that A ∪ {y,z} has no good five-set are computed in long double, without intervals. Each z must lie in a place that the program finds, or on a paid curve. Two points z, z₁ that are possible together must not be in one class. The points on paid lines include the crossings with other special curves. `base.cpp` does the same for two and three further points, and compares each good set of the program with the real distances.
- *Elimination* (`real.cpp`). Sets A ∪ Q without a good five-set are built from crossings. If the goal is |A ∪ Q| − 1 instead of 129, no point of Q may be removed at any step. The paid lines are paid as in the program, and the crossings on them belong to Q, but not to the list of live places. When a place is split, random points of it must lie in one of its parts.
- *Price of paid curves* (`places.cpp`, `cost.cpp`). For random boxes the price of all curves that are paid in full must be at least 20 or 6 for each curve, less the number of points of A ∪ {y} on it, which are counted in long double.
- *Lemmas near ℓ* (`near_test.py`, `lattice_test.py`). A Newton iteration looks for real sets of several points in one disc, with random types and random equalities. All sets found must be allowed by the caps of Lemmas 1, 3, 4, 6, 7, 8 and by the list of Lemma 21.
- *Lemmas 2, 15 and 22* (`order_test.py`). They say that some five points of given types always have ten different distances. For many random points of these types the order of the ten distances must be constant, apart from changes at the special curves.
- *Far points* (`far.cpp`). For random far points y all possible other far points are computed with 33 digits. Their number never exceeds the caps of Lemmas 11 and 12.
- *Paid circles* (`paid.cpp`, `groups.cpp`). The largest sets of points on one paid circle, and in the groups on it, are found by brute force and compared with Lemmas 18, 19 and 20. The same program tests Lemma 9 and compares J(Y) with random admissible choices.
- *Search in whole numbers* (`solve_test.py`). `solve.cpp` is compared with a complete search for small random problems.
- *Completeness* (`bookkeeping.sh`). `report.py` must reject the logs if a square, a sector or an end is missing or open, if an open cell is not listed, if the list of types is changed, or if the count is missing or too large.

**What has not been checked.** There is no second program for this chapter; the tests are the only check. No human expert has read the text or the programs, and nothing has been verified formally. What is still to be trusted: the correctness of the C++ and Python programs of Sections 2, 7 and 8 and of their compilation; the assumptions on rounding in Section 10. The bound for {0,1,2,3,4} is 127, close to 129. All others have a distance of at least 18.

# Every 130 points of the plane contain five with ten different distances

## 1. The theorem

All point sets are finite sets of different points of the Euclidean plane. |xy| is the distance of x and y. A set is *good* if all its distances are different. It is *5-free* if it has no good subset of five points. Every subset of a 5-free set is 5-free. f₂(5) is the least number m such that any m points of the plane contain five points whose ten distances are all different.

**Theorem** (computer-assisted). f₂(5) ≤ 130. In other words: every set of 130 points of the plane contains five points with ten different distances, and a 5-free set has at most 129 points.

The proof depends on many computations; Section 9 says what has been checked and what has not. It consists of this text and of three chapters, which treat lines that contain exactly five points of the set:

- [lines5-good.md](lines5-good.md), Proposition L5G: four of the five points form a good set;
- [lines5-sets.md](lines5-sets.md), Proposition L5S: seven sets of integers;
- [lines5-ratio.md](lines5-ratio.md) with the supplement [lines5-ratio-c1.md](lines5-ratio-c1.md), Proposition L5R: the sets {0, ±c, ±1}.

Each chapter can be read on its own. Of this text they use nothing but three properties of the set, which are hypotheses there: it is 5-free, at most 6 of its points lie on a line, and at most 20 on a circle about one of its points.

A statement marked (computer) is proved with the help of a program; the text says what the program computes and why this proves the statement. The programs are in the folder [verify](verify/), see Section 9. Lemmas 9 to 20 and S1 to S9 have the numbers of the corresponding lemmas in [all-n.md](../all-n.md), where the weaker bound f₂(5) ≤ 140 is proved. All proofs are given here in full.

## 2. Plan

Suppose that the theorem is false. Then there is a 5-free set with 130 or more points, and every subset of it is 5-free. So there is a 5-free set S with exactly 130 points. Everything that follows is applied to this set. The steps are as follows.

| step | statement about S, \|S\| = 130 | where |
|---|---|---|
| 1 | at most 7 points on a line, at most 20 on a circle | Lemmas 9 to 12, Section 3 |
| 2 | (a) no line contains 7 points, so at most 6 points lie on a line | Lemmas 13 to 15, Section 4 |
| 3 | (b) a line with exactly 6 points of S is the perpendicular bisector of at most 8 pairs | Proposition S, Section 5 |
| 4 | no line contains exactly 5 points | Proposition F, Section 6, from L5G, L5S, L5R |
| 5 | contradiction | counting, Section 7 |

The steps are proved in this order: step 1 makes no assumption on |S|, step 2 uses step 1, and steps 3 and 4 use steps 1 and 2, but not each other. There is no circle. In the steps 2 to 4 a configuration on a line is assumed, and the conclusion is |S| ≤ 129.

Here is the precise form in which steps 2 and 3 are proved. Let S be any 5-free set in the plane, and ℓ a line.

- (a₁) If ℓ contains 8 or more points of S, then |S| ≤ 111 (Lemma 11).
- (a₂) If ℓ contains exactly 7 points of S and no line contains more, then |S| ≤ 129 (Lemmas 13, 14, 15).
- (b) If no line contains more than 6 points of S, and ℓ contains exactly 6 points of S and is the perpendicular bisector of at least 9 pairs of points of S, then |S| ≤ 129 (Proposition S).
- (c) A circle contains at most 20 points of S (Lemma 12). Its centre need not be in S.

In the last step six different points of S are chosen at random. The pattern of their equal distances is one of about 1.9 million *models*. Counting gives inequalities for the probabilities of certain events, and apart from constants all right sides are sums over the lines of the plane. Together with some squares, whose means are not negative, they contradict each other.

## 3. Points on a line and on a circle

**Lemma 10** (computer). A 5-free set on a line has at most 11 points.

*Proof.* A set of 7 points on a line contains a good four-point set R (Lemma 9 below). Let x be another point of the set. R + x is not good, so |xr| = |xr′| or |xr| = |r′r′′| for some points r, r′, r′′ of R with r′ ≠ r′′. So x is a midpoint of two points of R, or x = r ± (r′ − r′′): at most 30 positions, given by fixed linear forms in the points of R.

Write R = {0, 2A, 2B, 2C} with unknown real numbers A, B, C and consider the points as linear forms in A, B, C. The program `five/line.cpp` starts with R and adds the forms one at a time. Whenever five of the points are different and have ten different distances as linear forms, some two of these distances must be equal in the actual set. The program then branches over all possibilities ±d = ±d′ and passes to the quotient by this relation. Branches in which two points coincide, or in which R is no longer good, are dropped. When a set has only one free parameter left, up to scaling it is a set of integers. Every 5-free set on a line that contains a good four-point set is an image of one of the listed types with the same number of points, under a linear map that is injective on the points. The program finds 198 sets of integers and 29 types with one free ratio for 8 points, 55, 9 and 1 sets of integers for 9, 10 and 11 points, and nothing for 12. ∎

**Lemma 9** (computer, known; used in the proof of Lemma 10). Any 7 points on a line contain four with six different distances.

*Proof.* `five/line2.py 4` does the same classification one step lower: four points w < x < y < z on a line contain a good triple, since x is not the midpoint both of wy and of wz. The largest one has 6 points. ∎

**Lemma 11** (computer). If a 5-free set S in the plane has 8 or more points on a line ℓ, then |S| ≤ 111.

*Proof.* Let y ∈ S lie outside ℓ, and let R be a good four-point subset of S ∩ ℓ. R + y is not good. So y lies on one of the 6 bisectors of two points of R, or on one of the 24 circles with centre in R and with one of the six distances of R as radius. This holds for every good R in S ∩ ℓ. S ∩ ℓ is one of the types of Lemma 10 with at least 8 points. For each type, `off_line.py` computes all points y off ℓ that lie on such a curve for every R, in exact arithmetic. For the types with a free ratio t, a common point of three curves is a root condition for a polynomial in t with integer coefficients; the program factors these polynomials and counts, for each irreducible factor, the points that exist at its roots, together with those that exist for every t. Special values of t at which two distances of the type coincide give sets of integers and are treated as such.

The result: at most 111 points in all. The largest count occurs for S ∩ ℓ = {0, 1, …, 7}. There the line x = 7/2 is a bisector of two points of R for every good four-point subset R, so every point on it passes the test. It contains at most 11 points of S by Lemma 10. The program's count of the other points off ℓ, which is not sharp, is 92. So |S| ≤ 8 + 11 + 92 = 111. For all other types there are at most 94 points in all, those on ℓ included. ∎

This uses no lower bound for |S|. So no line contains more than 7 points of a 5-free set with 130 points.

**Lemma 12** (computer). A circle contains at most 20 points of a 5-free set.

*Proof.* On a half-open half circle the chord length increases strictly with the arc between the end points. So the points of the set on it, unrolled to a line, form a 5-free set, and there are at most 11 of them. Hence a circle contains at most 22 points. Suppose it contains n points, n = 21 or 22. The complement of a half-open half circle is another one, so each contains at least n − 11 points. So any n − 11 consecutive points on the circle lie on a half-open half circle and form, unrolled, one of the 9 sets of integers with 10 points (n = 21), respectively the only one with 11 points (n = 22), up to similarity and reflection. This leaves finitely many cyclic sequences of arcs. `circle.py` finds 4 for n = 21 and 1 for n = 22, and each contains a good five-point set. ∎

## 4. Seven points on a line

Suppose now that a line ℓ contains exactly 7 points of a 5-free set S, that no line contains more, and let P = S ∩ ℓ. A *place* is a point y off ℓ such that P + y is 5-free. All points of S∖P are places. As in Lemma 11, y is a place if and only if for every good four-point set R ⊂ P it lies on one of the 6 bisectors or 24 circles of R. The list of `line.cpp` contains for 7 points 479 sets of integers, 201 types with one free ratio, and the type {0, ±a, ±b, ±c} with two free ratios, which occurs twice in the list.

**Lemma 13** (computer). If P is similar to {0, 1, …, 6}, then |S| ≤ 129.

*Proof.* Let P = {0,…,6} on the x-axis. By exact computation (`isolated.py`) the places are the points off the axis on the 12 circles with centre 0 or 6 and radius 1, …, 6, the points off the axis on the 3 lines x = 5/2, 3, 7/2, and 152 *isolated* places on none of these. The three lines contain at most 21 points of S.

Suppose that S has a point x on one of the 12 circles. By the symmetries of P we may assume x = j(cos t, sin t) with 1 ≤ j ≤ 6 and 0 < t < π. Let y be another point of S on one of the circles. For every good triple T ⊂ P for which T + x is good, T + x + y is not good. So y lies on one of finitely many curves determined by T and x. For each circle on which y may lie, the program uses only triples T for which none of these curves is that circle, so each curve meets it in at most two points; if there is no such T, the interval of t is not accepted. Such a y is counted only if no other good triple T′ ⊂ P makes T′ + x + y good. An isolated place is counted under the same condition. The program `seven_circ.cpp` cuts the range of t into intervals and bounds the count on each with interval arithmetic. The intervals shorter than 6·10⁻⁵ on which it does not reach the bound 100 stay *open*; there are nine of them. If a symmetry of P moves some point of S on the circles to a point x of the above form for which t lies in no open interval, then |S| ≤ 7 + 1 + 100 + 21 = 129.

Otherwise all points of S on the circles lie on the nine short arcs that belong to the open intervals, or on their images under the symmetries of P. For x on one of these arcs the program counts again, now only those y that lie on one of the arcs or images, and never more than 20 on one circle. It finds at most 72 such y. At most 16 isolated places can occur together. So |S| ≤ 7 + 21 + 16 + 1 + 72 = 117. The same bound holds if S has no point on the circles.

*Rounding errors in this program.* All squared distances are at most 324 and are widened by 10⁻¹⁰, as are the arguments of the arc cosine; the rounding errors of the few operations before that are below 10⁻¹². The program divides only by numbers of absolute value above 10⁻⁶ and treats smaller denominators separately. Angles are widened by 10⁻¹³; this assumes that the C library computes cos, arccos and atan2 to that accuracy. The test whether a point lies on one of the short arcs has a margin of 10⁻⁹. For x close to the axis, 2j(1 − |cos t|) < 1/7, an exact rule replaces the comparison: with s = 2j(1 − |cos t|) and p = 1, …, 6 one has |x − p|² = (j−p)² + ps or (j+p)² − ps with 0 < ps < 1, so |x − 0| = j is the only one of the seven distances from x to P that is an integer, and no two of them are equal. ∎

**Lemma 14** (computer). If P is not similar to {0,…,6} and not of the form {0, ±a, ±b, ±c} up to similarity, then |S| ≤ 129. The same holds for {0,1,2,4,6,7,8}, {0,2,3,4,5,6,8}, {0,2,4,5,6,8,10} and {0,3,4,5,6,7,10}.

*Proof.* The places are computed as in Lemma 11, exactly. Consider first a type with one free ratio t. The parameter is chosen so that two points of the type coincide for t = ∞, so all its sets belong to real values of t. The ratios at which two distances of the type coincide give sets of integers, which are treated below. At the other ratios `seven_types.py` counts the places that exist for every t and adds, for each irreducible polynomial that occurs as a root condition, the number of pairs of curves that need a root of it; at rational roots the places are counted exactly. For 181 of the 201 types this gives at most 122 places at every ratio, so |S| ≤ 129. For the other 20 types the bound exceeds 122 only at 84 ratios, which are roots of irreducible polynomials of degree 2, such as t² + 3t − 1. There the program `irrational.py` computes the places in the field ℚ(t): the abscissa of a place and the square of its height are elements of this field, two of them are compared exactly, and signs are determined with a rational approximation of t with error below 2⁻³⁰⁰, where the program checks that the value has absolute value above 2⁻¹⁵⁰. At each of these ratios there are at most 76 places, because many of the pairs of curves meet in the same point.

For each set of integers other than {0,…,6}, the places on common lines (at most 7 on each) and circles (at most 20 on each) and the isolated ones are added. Where this gives more than 129, the program `seven_join.py` uses that two isolated places x, y can occur together only if P + x + y is 5-free. This defines a graph on the isolated places, and the isolated places in S form a clique. The program removes vertices one at a time, always one of smallest degree in the graph that is left. When the first vertex of a clique is removed, all others of the clique are still its neighbours, so the clique has at most one vertex more than the largest degree met at a removal. In the test for a pair two squared distances count as equal if they differ by less than 10⁻⁷, which can only enlarge the graph, as the rounding errors are below 10⁻¹⁰. This is needed for 16 sets. The largest total is 113. ∎

**Lemma 15** (computer). If P = {0, ±a, ±b, ±c} with 0 < a < b < c is not similar to {0,…,6}, then |S| ≤ 129.

*Proof.* The ratios a : b : c are treated in two groups.

(a) *Ratios on 254 lines.* These are the 49 lines on which two distances of P coincide or vanish, and the 205 lines in `lines205.txt`. P does not change under permutations and sign changes of a, b, c, so 22 lines are left up to symmetry, after leaving out a = 0 and a = b. On each of them P is a type with one free ratio. The program `lines.py` treats them as in Lemma 14. For 20 of the lines it finds at most 79 points of S at all ratios at which no distances coincide. For the lines c = a + b and 2c = a + b, in some order of a, b, c, the bound is larger than 129 only at 14 values of the free ratio, all of degree 2, among them those with a : b : c = 1 : φ : φ², φ = (1+√5)/2; there `irrational.py` finds at most 76 places. The sets of integers that remain allow at most 91 points of S, except for {0,…,6} and the four sets named in Lemma 14, which applies to them.

(b) *All other ratios.* A place lies on two curves, one from the list of a fixed good four R₀ and one from another good four that the first curve does not belong to. `symmetric.py` goes through all such pairs of curves. For 16 intersection points, up to reflection in ℓ, the program finds that they satisfy the equations of every good four at every ratio. We call them *generic* and count all of them at every ratio. At a given ratio some of them may be not real or lie on ℓ, and then they are no places; this only makes the count larger. So at every ratio at most 16 places, up to reflection, come from generic points. For 715 pairs the intersection is a place only if several conditions hold, each of which says that one of some given polynomials in a, b, c vanishes. The polynomials are the irreducible factors, 15,720 in all; the linear ones on the 254 lines are left out. For c = 1 the program `box.cpp` cuts the triangle 0 < a < b < 1 into boxes and shows with Taylor's formula at the centre of the box that for no ratio more than 45 pairs satisfy their conditions. Near the 9 points (0,0), (0,1/2), (0,1), (1/3,1/3), (1/2,1/2), (1/2,1), (1,1), (1/3,2/3), (1/3,1) many of the polynomials vanish together. (The point (1/3,2/3) is the ratio 1 : 2 : 3, where P is similar to {0,…,6}.) There `blow.py` first changes the coordinates, (a,b) = (a₀,b₀) + r(±1, m) or r(m, ±1) with |m| ≤ 1 and 0 < r ≤ 1/256, and divides each polynomial by the largest possible power of r. Three of the charts need this a second time, at the points (r,m) = (0,0) and (0,1) of the first, (0,−1) and (0,0) of the second and (0,0) of the third. This gives 31 charts, listed in `charts.txt`, which `box.cpp` treats in the same way. The centres of the boxes are exact binary fractions, all variables are at most 1 in absolute value, and the sum of the absolute values of the coefficients of a polynomial is below 1400; in the three charts at (1/3,1) it can be larger, up to 2016, and there every polynomial for which it exceeds 1400 is first divided by it. So the rounding errors are below 10⁻¹⁰, the margin the program adds. Hence at every ratio there are at most 2·(16 + 45) = 122 places, and |S| ≤ 129. ∎

By Lemmas 11 and 13 to 15, no line contains more than 6 points of a 5-free set with 130 points.

## 5. Six points on a line that mirrors many pairs

A line ℓ *mirrors* a pair {p,p′} of points of S if ℓ is the perpendicular bisector of pp′. Pairs with the same mirror line are disjoint. In this section we prove:

**Proposition S** (computer-assisted). Let S be a 5-free set in the plane with at most 6 points on every line. If some line ℓ contains exactly 6 points of S and mirrors at least 9 pairs of S, then |S| ≤ 129.

Let ℓ be the x-axis and P = S ∩ ℓ, a 5-free set of six points. A dash always means reflection in ℓ. As before, a *place* is a point y off ℓ for which P + y is 5-free, and y is a place if and only if for every good four-point set R ⊂ P it lies on one of the 6 bisectors and 24 circles of R. The reflection maps places to places. A curve that belongs to every good R ⊂ P is called *common*. By Lemma 12 a circle contains at most 20 points of S. If its centre lies on ℓ, it contains at most 10 mirrored pairs. A line perpendicular to ℓ contains at most 6 points of S, so at most 3 mirrored pairs. A three-point set T ⊂ P is called a *triple without equal gaps* if its three distances are different.

**Lemma S1** (computer; the types). Up to similarity, the 5-free sets of six points on a line are

- 130 sets of integers, one of which is {0,1,2,3,4,5};
- the members of 46 types with one free ratio and of 4 types with two free ratios.

At a ratio at which two distances of a type with two free ratios coincide, the set is a member of a type with one free ratio or one of the 130 sets, and at a ratio at which two distances of a type with one free ratio coincide it is one of the 130 sets. Every set of the list except {0,1,2,3,4,5} contains a good four-point set.

*Proof.* A set of six points on a line is given by its five gaps g = (g₁, …, g₅) > 0. Its 15 distances are the sums of consecutive gaps, so they are linear forms in g. The program `types_six.py` starts with the cone of all g ≥ 0. A cone is a linear subspace intersected with g ≥ 0, and is stored as the finite set of its extreme rays, with integer coordinates. Suppose that some five of the six points have ten distances that are different as linear forms on the cone. Then every 5-free member of the cone satisfies one of the 45 equalities between two of these ten, and the program branches over them. A cone without a member that has five positive gaps is dropped. After 755 cones it arrives at 573 cones all of whose members are 5-free. These are intersected again and again with all further equalities between two distances. A cone with one ray is a set of integers. The other cones have dimension 2 or 3, and they give the types with one and two free ratios. Up to reflection there are 130, 244 and 14 cones of dimension 1, 2 and 3. Cones of dimension 2 or 3 that differ only by the choice of the parameters and by the order of the points belong to the same type; 46 and 4 types remain. The last claim is checked on the same list. ∎

The program `types_second.py` works with linear subspaces instead of cones, finds the nonnegative vectors in another way, and gets the same lists. `test_types.py` tests all 42,504 sets of six integers with least element 0 and largest element at most 24: the 8436 of them that are 5-free are exactly the ones predicted.

**Lemma S2** (the bound by classes). Let P be a set as in Lemma S1 with a good four-point subset. Let c be the largest number of points of S that the common curves can hold together, where a circle counts 20 and a line 6. Suppose that the places on no common curve are divided into k classes, such that for any two different places y, z of one class there is a triple T ⊂ P for which T + y + z is good. Then |S| ≤ 6 + c + k.

*Proof.* All points of S off ℓ are places. A class contains at most one point of S, since T + y + z ⊂ S is impossible. ∎

To see that T + y + z is good one compares ten distances. If y = (X/W, √H/W), where X, W, H are numbers and W > 0, then |y − t|² = D_t/W with a number D_t for each t ∈ P. So the distances inside P + y and those of P + y with P + z are compared without roots. The distance |yz| satisfies an equation |yz|² = A ∓ √B, with the minus sign if y and z are on the same side of ℓ and the plus sign if not. So |yz|² = E holds for one of the two signs only if (A − E)² = B, and the sign of A − E tells which one it is.

**Lemma S3** (computer; sets of integers). If P is one of the 129 sets of integers other than {0,…,5}, then |S| ≤ 118, except possibly for the 23 sets

{0,1,2,3,4,6}, {0,1,2,3,4,7}, {0,1,2,3,5,6}, {0,1,2,3,5,8}, {0,1,2,4,5,6}, {0,1,2,4,5,7}, {0,1,2,4,5,8}, {0,1,2,4,6,7}, {0,1,2,4,7,8}, {0,1,3,4,5,7}, {0,1,3,4,5,8}, {0,1,3,5,6,9}, {0,2,3,4,5,7}, {0,2,3,4,5,8}, {0,2,3,4,6,8}, {0,2,3,4,6,9}, {0,2,3,4,6,10}, {0,2,3,4,6,12}, {0,2,4,5,6,10}, {0,2,4,5,8,10}, {0,3,4,5,6,9}, {0,3,4,5,6,10}, {0,3,4,5,7,10}.

*Proof.* `sets.cpp` computes all places in exact 128-bit integer arithmetic; an overflow would be noticed and would count as a possible equality, and none occurs. If there are too many places, it divides them into classes one after the other: a place goes into the first class in which it is incompatible with every member. Then it applies Lemma S2. ∎

`sets_second.py` treats the other 106 sets with rational numbers and an exact search for the largest set of pairwise compatible places. It finds the same places and common curves, and the bound 100.

**Lemma S4** (computer; one free ratio). If P is a member of one of the 46 types with one free ratio, and is not {0,…,5} or one of the 23 sets of Lemma S3, then |S| ≤ 129.

*Proof.* Write P = {a_i + b_i t} with integers a_i, b_i. All real t, and t = ∞, are covered by |t| ≤ 1 and, after exchanging a_i and b_i, by |1/t| ≤ 1. The program `one_ratio.cpp` proves Lemma S2 not for a single ratio but for all t = u + s, or t = u − s, with 0 < s ≤ ε at once, where u is a rational number. All quantities X, W, H, D_t, A, B and all differences whose vanishing matters are then polynomials in s with integer coefficients. Let c_v s^v be the lowest term of such a polynomial. If |c_v| is larger than the sum of |c_j| ε^(j−v) over all j > v, then the polynomial has the sign of c_v for all 0 < s ≤ ε. Common powers of s are divided out before. If the condition fails, the program assumes that the polynomial may vanish, which only makes the bound weaker: there are then more places, and fewer pairs count as incompatible. If it cannot decide whether two curves meet or whether two distances of P are equal, the attempt fails.

The program begins with the intervals [−1,0] and [0,1]. For an interval [u,v] it tries t = u + s and t = v − s with ε = v − u. If both attempts fail, it cuts the interval at the simplest rational number of its middle half. That ratio itself is treated exactly, as in Lemma S3, unless two points or two distances coincide there. If two distances coincide, P is one of the 130 sets of integers; the program looks it up in the list. All 46 types close after finitely many steps, with |S| ≤ 129 in every case. So all ratios, rational or not, are covered. The coefficients are exact 128-bit integers; no overflow occurs. The comparison of c_v with the sum is done in double precision with a relative margin of 10⁻⁹, and ε is enlarged by 10⁻¹⁵. ∎

**Lemma S5** (computer; two free ratios). If P is a member of one of the 4 types with two free ratios and no two distances of the type coincide, then |S| ≤ 129.

*Proof.* P consists of six linear forms in a, b, d, at a ratio a : b : d. A ratio is called *degenerate* if two distances of the type coincide there, although they are different as linear forms, or if one of them is 0; these ratios lie on finitely many lines.

*Places and items.* Choose a good R₁ ⊂ P. A place above ℓ that is on no common curve lies on a curve of R₁ and on a curve of another good four to which the first one does not belong. `two_ratios.py` goes through all such pairs of curves. The three curves of a triple of curves have a common point off ℓ only if a certain polynomial in a, b, d vanishes. So for each pair of curves one of the following holds. The intersection satisfies the equations of all good fours at every ratio; then we call it a *generic* place. (At a given ratio it need not be real or off ℓ. We count it all the same, which only makes the bound larger.) Or it can be a place only if several conditions hold, each of which says that one of some given irreducible polynomials vanishes. In the second case we call the pair a *conditional item*. The generic places above ℓ are divided into classes with at most four members. For two places y, z of one class there are up to four triples T for which T + y + z is good unless one of some given irreducible polynomials vanishes. So y and z can occur together only if up to four conditions of the same form as before hold. The pair {y,z} is then an item, too, unless one of its conditions never holds. If a class contains j ≥ 1 points of S, then at least j − 1 of its pairs satisfy their conditions. So, if at a non-degenerate ratio at most m items satisfy their conditions, S has at most k + m points above ℓ that are on no common curve, where k is the number of classes. The same is true below ℓ, and |S| ≤ 6 + c + 2(k + m).

| type | good fours | c | generic places above ℓ | classes k | conditional items | pairs as items | polynomials | m allowed |
|---|---|---|---|---|---|---|---|---|
| 0 | 8 | 0 | 38 | 22 | 594 | 31 | 9441 | 39 |
| 1 | 9 | 0 | 8 | 8 | 646 | 0 | 15468 | 53 |
| 2 | 12 | 0 | 66 | 23 | 559 | 82 | 7869 | 38 |
| 3 | 12 | 6 | 30 | 18 | 561 | 21 | 5013 | 40 |

The last column is the largest m with 6 + c + 2(k + m) ≤ 129; the bound is then 128 for each of the four types.

*Boxes.* It remains to show that at most m items hold at every non-degenerate ratio, except at finitely many ratios, the centres of the blow-ups below, which are treated at the end of the proof. (Such exceptions exist: 56 items of type 0 hold at a : b : d = 5 : 6 : −2.) The projective plane of the ratios is covered by three squares: one coordinate is 1, the other two are x, y ∈ [−1,1]. `blow_up.cpp` cuts each square into boxes. For a polynomial f with Taylor coefficients f_ij at the centre of a box with half widths h and k, f cannot vanish in the box if |f₀₀| is larger than the sum of |f_ij| hⁱkʲ over (i,j) ≠ (0,0). A box is accepted if at most m items remain whose conditions all contain a polynomial that may vanish.

*Blow-ups.* The boxes that are not accepted collect around points (x₀,y₀) at which many polynomials vanish. The program chooses such a point as the *centre*, either a rational point or a point of a given list, and a square around it that contains the boxes in question. In this neighbourhood it uses the coordinates (x,y) = (x₀,y₀) + r(±1, t) and (x₀,y₀) + r(t, ±1), with |t| ≤ 1 and 0 < r ≤ r₀. Together they cover the neighbourhood without the centre, whichever centre was chosen. As r > 0, each polynomial may be divided by the largest possible power of r (and, in a later step, if t = 0 is excluded because it belongs to r = 0 of the step before, also by the largest possible power of t), and then boxes in the (r,t)-plane, including r = 0, are treated as before. Which centre is chosen, and which boxes are put together for it, has no influence on the correctness: the size of the square is computed from the boxes that it has to cover. If boxes remain, this is repeated. A polynomial that vanishes at a point to some order becomes, after the division, at r = 0 its lowest homogeneous part, and different polynomials then vanish at different t. All twelve squares close.

*Exact zeros.* For the division one must know which coefficients at (x₀,y₀) are exactly 0. The points (x₀,y₀) are rational, or their coordinates lie in number fields of degree 2, 3 or 4. For the latter, `centres.txt` gives 1440 algebraic points by the irreducible polynomials of their coordinates, and `centres.py` checks this list, 725 points of degree 2, 615 of degree 3 and 100 of degree 4. For each of them it computes the residues of the coordinates at a root of the field polynomial modulo 12 primes near 2⁶¹. Let β be a coefficient at (x₀,y₀), multiplied by a common denominator, so that it is an algebraic integer. The program follows β modulo the 12 primes and follows a bound for the absolute value of all its conjugates. If β is 0 modulo one prime ideal of degree one above each of the 12 primes, then its norm is divisible by the product of the 12 primes, which is larger than 2⁷³⁰. If the bound for the norm is smaller than this product, then β = 0. The largest bound that occurs for a norm is 2⁵¹². So every coefficient that the program treats as 0 is 0. The coefficients are computed with 113-bit floating point numbers. A coefficient is a candidate for 0 if it is below 10⁻²⁴ times the sum of the absolute values of its terms; every candidate passes the exact test. For all other coefficients this quotient is above 10⁻⁹, which the program demands; the smallest one that occurs is 1.1·10⁻⁷. The rounding errors are far below both numbers.

*Rounding errors.* Each polynomial is divided by its largest coefficient. All boxes lie in the square |x|, |y| ≤ 1, and the degree in each variable is less than 40. So a Taylor coefficient at the centre of a box, times hⁱkʲ, is computed with less than 170 roundings, and the sum of the absolute values of all terms is at most the sum of the absolute values of the coefficients, which is at most 1600. Hence the absolute errors are below 10⁻¹⁰, the margin that the program adds; it adds the same margin relatively for the summation.

*The points themselves.* The points (x₀,y₀) are not covered by the blown-up charts. If such a point is a degenerate ratio, which is tested exactly in the same way, it does not concern us. There are 77, 0, 930, 866 others for the types 0, 1, 2, 3, where a point is counted once for every chart in which it occurs. `special_ratios.cpp` computes for each of them all places with interval arithmetic, in a box of half width 10⁻¹⁴ around the ratio, and applies Lemma S2. It finds |S| ≤ 62. ∎

For the types with free ratios and for 106 of the sets of integers, no mirrored pair was needed. For the 23 sets of Lemma S3 and for {0,…,5} we use the 9 pairs.

**Lemma S6** (the bound from one mirrored pair). Let {p,p′} be a pair of S mirrored by ℓ. A set of five points that contains p, p′ and a point of P is not good. Every other point y of S off ℓ is a place such that neither T + p + y nor T + p′ + y is good, for every triple T ⊂ P.

*Proof.* The points of ℓ have the same distance from p and p′. The rest follows from the fact that S is 5-free. ∎

So the number of points y with this property, plus 8, is a bound for |S|. The programs compute it for all p in a small box at once, with interval arithmetic in which all roundings go outwards (`interval.h`). If T + p is good, then y lies on one of the curves of T + p, that is on a bisector of two of its points or on a circle with centre in one of them and one of its six distances as radius. The same holds for T + p′ and for the good fours R ⊂ P. The program chooses one such four and, for each of its curves, up to two others that do not contain this curve. It computes boxes around all intersections and drops a box if for some T one of the sets T + p + y, T + p′ + y, or R + y with a good four R ⊂ P is surely good. A curve for which there is no suitable second four counts as full, with 20 points on a circle and 7 on a line. Boxes that overlap are joined. The joined box counts as one point if one can show that S has at most one point in it, and otherwise as many points as there were boxes. For this the following remark is used: let y₁, y₂ be two points of S in a small box and T a triple of points of S such that T + y is good for every y in the box, |y₁y₂| is smaller than all distances in T + y, and no distance in T + y₁ from y₁ can equal one from y₂ to another point of T. Then T + y₁ + y₂ is good unless the bisector of y₁y₂ passes through a point of T.

**Lemma S7** (computer; the 23 sets). If P is one of the 23 sets of Lemma S3 and ℓ mirrors at least 9 pairs of S, then |S| ≤ 129.

*Proof.* `curves_input.py` computes exactly the common curves and the places on none of them. If p ∈ S is a point above ℓ whose mirror image is also in S, then p is one of these places or lies on a common curve. `curves.cpp` cuts the common curves into pieces and computes the bound of Lemma S6 for each piece and for each isolated place. The pieces and places with a bound above 129 are called *heavy*. If p is not in a heavy piece, we are done. So suppose that all mirrored pairs belong to heavy pieces. A heavy piece is given a *weight*, an upper bound for the number of mirrored pairs in it. For two pieces the program tries to show that they cannot both contain a point p of the kind considered. For a set of pieces that can occur together, a bound for the number of mirrored pairs is the sum of the weights, where a circle never counts more than 10 and a line never more than 3. A complete search with a bound by colouring shows that no set of pieces that can occur together has a weight of 9 or more. For sets of up to 12 pieces it also uses the bound of Lemma S6 for all these pairs together. In detail:

(a) *Limits that are not attained.* Suppose that p moves on a circle with centre c ∈ P, next to a point x₀ of the circle on ℓ. Then |p − t| for t ∈ P, t ≠ c, is a strictly monotone function of the abscissa of p, so the limit value |x₀ − t| is never attained. On a line perpendicular to ℓ in x₀ the same is true for all t ∈ P. In the same way, if the program finds exactly one special point inside a piece, at which two distances are equal, it is split off (otherwise the piece stays whole); it is treated as a point, and in the two remaining pieces the limit values are not attained.

(b) *Weight 1.* Let p₁, p₂ be two points of S above ℓ in one piece of a circle with centre c ∈ P. Their bisector meets ℓ only in c. Let T be a triple without equal gaps, c ∉ T, such that in the whole piece T + p is good, no two of the distances concerned can be equal for different points of the piece, and |p₁p₂| is smaller than all of them. Then T + p₁ + p₂ is good, a contradiction. So if there is such a T, the weight is 1. On a line perpendicular to ℓ the bisector does not meet ℓ at all, and every such T will do.

(b′) *One point in a box.* If (b) shows that a piece contains at most one point of S, this stays true after the piece has been split as in (a). So two parts of the piece do not contain different pairs. The remark after Lemma S6, with triples T ⊂ P, shows for some small boxes that they contain at most one point of S. If two pieces lie in such a box of width and height at most 1/4, they do not contain different pairs. A pair whose upper point lies in both pieces is counted for one of them only.

(c) *Weight 2.* Consider the arc of a circle with centre c ∈ P next to its point x₀ on ℓ. Let T be a triple without equal gaps that contains neither c nor x₀. Suppose that the arc is so short that, with doubled coordinates, its width and height and the variation of each |p − t|², t ∈ T, are below 0.4; the squares of the limit values and of the distances in P are integers. For p₁, p₂ on the arc T + p₁ + p₂ can only fail to be good because |p₁ − t| = |p₂ − t′| with |x₀ − t| = |x₀ − t′|, t ≠ t′. There is at most one such pair {t,t′} in T. As the squared distances are linear in h = |x − x₀|, where x is the abscissa of p, this fixes the quotient of the two values of h: the smaller one is q times the larger one, for a fixed q < 1. With three points on the arc we would have q·q = q. So the weight is at most 2.

(d) *Two arcs next to ℓ.* Let p and q be on two arcs that begin at points x₀, x₁ of ℓ, on circles with centre in P or on lines perpendicular to ℓ. Use the parameter h = |x − x₀| on a circle and h = y² on a line. Then |p − t|² = (x₀ − t)² + β_t h exactly, where β_t depends only on the arc and on t. The numbers (x₀ − t)² and (x₁ − t)² and the squares of the distances in P are integers when all coordinates are doubled, and the corrections are smaller than 1, since y < 0.1. So two squared distances in question can be equal only if their integer parts are equal. Then the equality says something about the quotient ρ = h_p/h_q only, up to terms that go to 0 with h. The program lets ρ run through [0,1], and then h_q/h_p, in short intervals. It excludes an interval if for some T the set T + p + q, or the set T + p + q′, is good for all h in question; one such set is enough, since p, q and q′ all lie in S. If no ρ remains, the two arcs do not occur together. The same is done for two points on the same arc; there ρ < 1. If no ρ remains, the weight is 1. If three points on the arc have the quotients ρ₁, ρ₂ for consecutive points, then ρ₁ρ₂ must be possible as well; if this never happens, the weight is at most 2.

(e) *Far away on one line.* Let p₁ = (a,v₁) and p₂ = (a,v₂) with v₁ > v₂ ≥ V. All coordinates are doubled, W is the length of P, V > W and 2V > W² + 1. Put δ = v₁ − v₂. If T + p₁ + p₂ is not good for a triple T without equal gaps in which no two points have the same distance from the line x = a, then one of the following holds: |p₁ − t| = |p₂ − t′|, that is v₁² − v₂² = (t′ − a)² − (t − a)², and then δ < 1; or δ is a distance of two points of T; or δ = |p₂ − t| for a t ∈ T. These three possibilities exclude each other, and in each of them the same value must occur for every T. The program goes through all values and finds for each of them a T for which the possibility does not hold. Then the weight is 1.

(f) *Far away on two lines, or far and near.* Let W be the length of P, with doubled coordinates. Call a piece of a line far away if y ≥ V on it with V > 4W and 3.4·V > W², and call a piece near P if y ≤ W on it and y < V − 2W. Let p = (a,v) and q = (b,w) be far away. Then |pq′| is almost v + w and different from all other distances in question. So T + p + q′ fails to be good only if |p − t| = |q − t′| for some t, t′ ∈ T, and v² − w² = (b − t′)² − (a − t)² is the same number for all T. If p = (a,v) is far away and q is a point near P, then |pq| and |pq′| must be equal to |p − t| and |p − t′| with t, t′ ∈ T. With s = |q − (a,0)|² this says (a − t)² = s − 2v·y_q and (a − t′)² = s + 2v·y_q. So s ≥ 2v·y_q, and s + 2v·y_q is at most the largest of the numbers (a − t)² with t ∈ P. For pieces that do not begin at ℓ the program checks that both conditions fail for all v ≥ V and all q in the piece, and keeps the pair of pieces if the check fails. On arcs that begin at a point x₁ of ℓ, adding the two equations gives (a − t)² + (a − t′)² = 2|q − (a,0)|², and as the left side is an integer, it is equal to 2(a − x₁)². If no such number v² − w², or no such pair {t,t′}, serves every triple T for which T + p and T + q are good, then the two pieces do not occur together.

The number of heavy pieces is at most 222. The search excludes weight 9 for all 23 sets. It leaves a branch as soon as the bound by colouring shows that the branch cannot reach weight 9, so it does not determine the largest weight. It does meet sets of pieces of weight 8 for {0,1,2,4,5,6} and {0,2,3,4,5,7}. The rounding errors are covered by the outward rounding; besides the four operations only the square root is used, which is correctly rounded by the IEEE standard, and is widened by one more unit. The last piece of a line contains all points with y ≥ V. In the program its upper end is 10^300 and stands for ∞. The bound of Lemma S6 never settles such a piece. What is used for it are (e), (f) and comparisons of distances, and these hold for all y ≥ V. ∎

`test_arcs.py` tests (d) and the first half of (f): for the pairs of arcs of all 23 sets it searches numerically for points p, q for which no T + p + q and no T + p + q′ is good, and compares their quotients with those that `curves.cpp` allows. It prints how many it finds and fails if there is none, or one that is not allowed.

A second program, `curves_second.cpp`, proves Lemma S7 once more in another way. It finds the places and the common curves with fractions. For a set of mirrored pairs it does not compute the intersections of curves of Lemma S6, but looks only at the places. Each common curve is cut at ℓ, at all its points at which two distances in P + y are equal, and into cells. Two cells exclude each other if for some triple T one of the sets T + p + q, T + p + q′ is good for all p and q in them; next to ℓ and far away on a line this is decided with the lowest terms and the integer conditions of (d) to (f). If some points of S above ℓ with mirror images in S lie in given cells, let n_K be a bound for the number of points of S above ℓ on the common curve K, obtained by counting the cells of K that none of the given cells excludes, and let n₀ be the number of isolated places above ℓ that none of them excludes. Then |S| ≤ 6 + Σ_K min(c_K, 2n_K) + 2n₀, where c_K is 20 for a circle and 6 for a line; the same cells serve below ℓ, by reflection. The search for cells with at least 9 pairs is as before, with this bound in place of Lemma S6. It excludes 9 pairs for all 23 sets. With the argument `test` the program constructs pairs of points p, q for which, for a given T, neither T + p + q nor T + p + q′ is good, and checks that their cells do not exclude each other.

**Lemma S8.** If P is not similar to {0,…,5}, then Proposition S holds.

*Proof.* Lemmas S1, S3, S4, S5 and S7. ∎

**Lemma S9** (computer; {0,…,5}). If P = {0,1,2,3,4,5} and ℓ mirrors at least 9 pairs of S, then |S| ≤ 129.

*Proof.* Here P has no good four-point subset, so every point off ℓ is a place, and only the mirrored pairs give conditions. There are 14 triples T ⊂ P without equal gaps. For a point p = (x,y) with y > 0 put u = x² + y². Then for i ∈ P

(E) |p − i|² = u − 2ix + i²

is linear in (x,u). Let p, q be two points of S above ℓ whose mirror images are also in S. For each of the 14 triples T neither T + p + q nor T + p + q′ is good. So in each of these five-point sets there are two pairs with equal distance, and this is an equality of one of the following kinds.

- (A) Conditions on p alone: |p − i| = k, where i ∈ T and k is a distance in T, or |p − i| = |p − j| with i, j ∈ T. These are 39 *special curves*, 30 circles |p − i| = k with 1 ≤ k ≤ 5, and 9 lines x = m/2 with 1 ≤ m ≤ 9.
- (B) The same for q.
- (C) |p − i| = |q − j| with i, j ∈ T.
- (D) |pq| is a distance in T, or |pq| = |p − i| or |pq| = |q − i| with i ∈ T; for q′ the same with |pq′|.

By (E), the conditions (A), (B), (C) are linear equations in (x_p, u_p, x_q, u_q) with integer coefficients. The conditions (D) say that the number |pq| has a certain value; it has only one value, and so has |pq′|, and |pq| < |pq′|. So a system of equations decides the question: which conditions (A), (B), (C) hold, and which value |pq| and |pq′| have. The implications between these equations are decided by exact linear algebra, also in the neighbourhood of the points of ℓ and of points in which special curves meet. This is why no blow-up is needed here.

*Ranks.* The programs compute the ranks modulo the prime 2⁶¹ − 1. The rows have integer entries. For two or three points with their constants the matrices have at most 7 columns, and each row has norm at most 26.97, except for one row of norm at most 400.1 in the test whether a point lies on ℓ. By Hadamard's inequality all minors are below 2³⁸ in absolute value. So a minor is 0 if and only if it is 0 modulo the prime, and all ranks and implications are those over ℚ. For six points we use the coordinates x − 5/2 and u − 5x + 25/4. In them |p − i|² is the second coordinate minus (2i − 5)(x − 5/2) plus (i − 5/2)², so the equations (C), and the equations 2x = m, have integer coefficients. The change of coordinates is invertible modulo the prime, the rows have norm at most 8, and the minors with at most 13 rows are at most 8¹³ = 2³⁹.

Write c₀ = (5/2,0), and let r_p be the distance of p from c₀ and the *angle* of p the angle between p − c₀ and the direction of the positive x-axis.

*Step 1. The open places.* By the symmetry x → 5 − x suppose first that x ≥ 5/2. `plane.cpp` cuts the region 5/2 ≤ x ≤ 20, 0 ≤ y ≤ 20 into squares and applies Lemma S6. Every p in it gives |S| ≤ 129, except if p lies in one of 97 small open places. These are discs around points where special curves meet, neighbourhoods of points of ℓ, and two strips next to the line x = 5/2, of width below 0.0035 for y ≤ 8 and below 0.0005 for 8 ≤ y ≤ 20. If one mirrored pair is not in an open place and not *far*, we are done. Here p is called far if x > 20 or x < −15 or y > 20. Then r_p ≥ 17.5, |p − i| ≥ 15 for all i ∈ P, and p lies on none of the 30 special circles. So suppose that every mirrored pair is far or in an open place. The open places other than the strips lie below y = 9, and all their points c have |c − j| < 12.3 for j ∈ P. (In fact they lie below y = 4.98 and in x < 10.001, and |c − j| < 10.001.) These 95 places give, with their mirror images and joined where they are close to each other, 142 boxes. The strips are cut into 1001 pieces of height 0.02.

We divide the mirrored pairs into three classes, named by their upper points. *High*: the points with an angle between 50° and 130° that are far, or lie in a strip and have y ≥ 12. *Side*: the far points with another angle. *Low*: all others, that is, the points in open places, with y < 12 if they lie in a strip. The symmetry x → 5 − x maps each class to itself.

*Step 2. No far pair: at most 8 pairs.* Each box is combined with a type that says on which special curves the point lies: on none, on exactly one, or in a given intersection point of several. This gives 2668 nodes. Two nodes are joined if a system of equations (A) to (D) is possible in which all 14 triples are treated for q and for q′, all intervals of distances fit, and the solution is not p = q, a point of ℓ, or a point on a special curve that does not belong to the type. For three nodes the same is done with the additional condition that no set of the three points or their images with two points of P is good. No node can contain two points of S with their images. Three further tests are used, each of which removes only what cannot occur.

(a) Let |pq| = s and |pq′| = t, where s and t are numbers from the list in (D). Then t > s, and

(x_p − x_q)² + y_p² + y_q² = (s² + t²)/2, 4·y_p·y_q = t² − s².

If s or t is a distance |p − i|, then its square contains y_p², which is cancelled against the left side before the two sides are compared as intervals over the boxes. All entries of the list in (D) that are equal to |pq| satisfy these equations together with this t, and all that are equal to |pq′| satisfy them together with this s. So the values of |pq| and |pq′| treat only triples of entries that pass this comparison.

(b) If the equations (A), (B), (C) of a system determine the coordinate x or u of one of the points, this value must lie in the box of the point. The value is found as the fraction a/b with |a|, b < 2³⁰ that has the residue in question modulo 2⁶¹ − 1. There is at most one such fraction, and the true value is of this form: put X = x − 5/2, W = u − 5x + 13/2 and e = i − 5/2; then |p − i|² = W − 2eX + e² − 1/4 with e² − 1/4 ∈ {0, 2, 6}. So all equations, where 2x = m is written as 2X = m − 5, have integer coefficients, their rows have norm at most 10, and the constants are at most 25 in absolute value. For at most three points there are at most 6 independent equations. By Hadamard's inequality the common denominator is at most 10⁶, the numerators of X and W are at most 6·25·10⁵ = 1.5·10⁷, and since x = X + 5/2 and u = W + 5X + 6, the numerators of 2x and u are below 10⁸ < 2³⁰.

(c) For sets of three to five nodes, five points chosen among the points and their images, or four such points of four different pairs and one point of P, are never good. If the ten intervals for the distances of such a five are disjoint, the nodes do not occur together.

`near.cpp` makes a complete search. At most 8 nodes occur together. A second program, `near_second.cpp`, was written separately: it has its own boxes (152, and 1000 pieces of the strips) and 2694 nodes, finds for every pair of nodes all systems of equations (C) and all values of |pq| and |pq′| that are possible together, solves the joint systems for triples, and searches in another order. It finds no 9 nodes that occur together.

*Step 3. A far pair, but no side pair: at most 7 pairs.* Then some high point is far. Let H be the set of the high points in question, and say that a point with x = m/2, 1 ≤ m ≤ 9, has class m, and any other point class 0.

(a) If H has at least two members, then by Step 4 below the equations (A), (B), (C) alone treat all 14 triples for every two of them, and `vertical.cpp` lists all systems of this kind, with the class and the abscissa of each point. If H has one member, it is far.

(b) A member of H of class m ≠ 0, 5 is far, since it has |x − 5/2| ≥ 1/2 and so is in no strip. For a member of class 0 in a system with two or more points the abscissa is determined, and the program checks that it differs from 5/2 by at least 0.01; so this member is far, too. If all members have class 5, at least one of them is far, because there is a far pair.

(c) Let p be far of class m, and let c be low. Then |p − i| ≥ 15 > 12.3 > |c − j|, so (C) is empty. The distance of c from c₀ is below 12.1, so |pc| > 5. We ask which values |pc| and |pc′| can have.

If c is outside the strips, the program checks that 17.5 minus the distance of c from c₀ is larger than all |c − j|, so that neither |pc| nor |pc′| is one of the numbers |c − j|. This fails only if c is within 0.2 of (10,0) or of (−5,0). Consider (10,0); the other case is its mirror image under x → 5 − x. There only |c − 0| can be as large as |pc| or |pc′|. If one of these is equal to |c − 0| < 12.3, then p is near (20,0), it lies on no special curve, and both |pc| and |pc′| are smaller than 15, so neither is one of the numbers |p − i|. The only special curve that c can lie on is |c − 5| = 5, which treats only triples that contain 0 and 5. So the triple {1,2,4} is not treated, and the case is impossible.

If c is in a strip, then |pc′| ≥ √(r_p² + y_c²) − 0.0035 > √(6.3 + y_c²) ≥ |c − j|, so |pc′| is no |c − j|. If p has class m ≥ 1 and |pc| = |c − j|, then |pc′| is either |p − i′| for some i′, or it treats nothing. In the first case put a = m/2; from |pc′|² = |p − i′|² we get (x_c − a)² + y_c² + 2·y_p·y_c = (i′ − a)² ≤ 20.25, so y_c < 0.6 and |pc| > 16 > |c − j|, a contradiction. In the second case the special curves alone treat all triples for c′, and so they do for c; the program lists such c in any case.

So the equations (D) that remain are |pc| = |p − i| and |pc′| = |p − i′| with |p − i| < |p − i′|, and, for c in a strip and m = 0, |pc| = |c − j|. If m ≥ 1, then a = m/2, |a − 5/2| ≤ 2 and y_p > 17.3, and the equations in Step 2 (a) become

(x_c − a)² + y_c² = ((i − a)² + (i′ − a)²)/2 and 4·y_p·y_c = (i′ − a)² − (i − a)² ≤ 20.25,

so y_c < 0.3. For each m = 0, …, 9 `near_high.cpp` lists the nodes c for which these conditions can be met and all 14 triples are treated for c and for c′. There are 12, 5, 4, 8, 5, 20, 5, 8, 4, 5 of them. The list depends on m only, and not on p.

(d) So every low point is in a node that is allowed for the class of every far member of H. The line x = 5/2 contains at most 6 points of S, so at most 3 pairs of S mirrored by ℓ lie on it. For each of the 628 systems, among them the 10 with one member, the program adds the number of members of H and the largest number of nodes that are allowed for all classes of far members, are possible together by the tests of Step 2, and of which at most 3 − n lie on x = 5/2, where n is the number of members of class 5. The largest sum is 7.

*Step 4. High points.* For two high points p, q |pq′| > 5. We claim that |pq′| = |p − i| is impossible. Let γ ≤ −0.173 be the cosine of the angle between the directions to p and q′, and g = |p − i| − r_p ≤ 1.75 (which follows from the angle), h = g/r_q ≤ 0.146. From |pq′| = r_p + g one gets r_q/r_p = 2(γ + h)/(1 − h²) < 0, a contradiction. So (D) gives nothing for q′, and the equations (A), (B), (C) alone must serve all 14 triples. `vertical.cpp` finds all systems of equations with this property for 2, 3, 4, 5, 6 points, at most three of which have the same abscissa: there are 118, 179, 210, 111 and 0. So there are at most 5 high points, and H is one of the listed systems or has one member. The list is purely algebraic: it holds for any points off the special circles for which (A), (B) and (C) treat all triples. For two points the abscissas are determined by the system and lie in [−5/2, 15/2].

*Step 5. A side pair excludes high pairs.* Let p be a side point; by symmetry let its angle be below 50°. Then x_p − 5/2 > 17.5·cos 50° > 11, and p lies on no special curve. Let q be high.

(a) *q is not on the line x = 5/2.* `side_high.cpp` covers p by 250 boxes of 1°, with r in the intervals between 17.5, 20, 24, 30, 40, ∞, and q by boxes of the same form with angles between 50° and 130°, combined with the class of q, and, for the strips, by boxes with 12 ≤ r ≤ 17.5 and angles between 89° and 91° with class 0. For all 119,500 pairs of boxes the equations are impossible.

(b) *q = (5/2,Y) with Y ≥ 12.* Write r = r_p. Then |pq′|² = r² + Y² + 2Y·y_p. We consider the sets T + p + q′. As |pq′| > r ≥ 17.5, the number |pq′| is none of 1, …, 5. As |q − j|² ≤ Y² + 6.25 < Y² + r² < |pq′|², it is no |q − j|. Suppose that |pq′| = |p − i|. Since |p − i| ≤ r + 5/2, we get r² + Y² ≤ r² + 5r + 6.25, so r ≥ (Y² − 6.25)/5. If moreover some equation |p − i₁| = |q − j₁| held, then r − 5/2 ≤ √(Y² + 6.25) ≤ Y + 0.27, so r < Y + 2.8. Both together give Y² − 5Y − 20.25 < 0 and Y < 7.7, a contradiction. So (C) is empty. The point q lies on the special curve x = 5/2 only, and this treats T only if T contains two points with sum 5. As p is on no line x = m/2, only one i has |p − i| = |pq′|, and this treats only triples that contain i. So each of the 14 triples contains i or one of the pairs {0,5}, {1,4}, {2,3}. But {0,1,3} and {2,4,5} are triples without equal gaps that contain none of these pairs, and they are disjoint. This is a contradiction. So |pq′| treats nothing, and (B) and (C) alone treat all 14 triples. By the list of Step 4, x_p lies in [−5/2, 15/2], which contradicts x_p − 5/2 > 11.

*Step 6. The side points: at most 3.* For side points (A) and (B) give nothing. Suppose that there are at least two such points. By Step 4 the equations (C) alone do not serve all triples, as x is not in [−5/2, 15/2]. So |pq′| must have one of the values in (D) for two side points p, q. If p and q were on different sides, the argument of Step 4, now with γ ≤ −0.64, would give a contradiction. So all are on the same side, say x > 5/2. One value alone does not serve all 14 triples, so there is an equation (C). There are two cases. Either (h) |pq′| = k′ ≤ 5; then |pq| = k is an integer with 1 ≤ k < k′, since |pq| < |pq′| ≤ 5 < |p − i|, and 4·y_p·y_q = k′² − k². Or (d) |pq′| is one of the numbers |p − i|, |q − i|.

`far.cpp` cuts the region r ≥ 17.5, 0 ≤ angle ≤ 50° into boxes of 1°, with r in the intervals between 17.5, 20, 24, 30, 40, ∞, and finds which pairs of boxes are possible. They are pairs of boxes below 14° and pairs of boxes above 19°; no possible pair has one member below 16° and one above. Below 16° case (d) is impossible: by (C), r_q/r_p ≤ 1 + 5/17.5 < 1.29, but the formula of Step 4 with γ ≥ 0.848 and |h| ≤ 0.145 gives more than 1.40. So all side points are below 14° or all are above 19°.

Below 14° we have case (h) for every two of the points. For three points p, q, r the three products of heights are known, so the squares of the heights are rational, and so are the squares (x_p − x_q)² = k² − (y_p − y_q)². `horizontal.py` goes through all 1000 choices of the numbers k, k′ for the three pairs and tests the conditions for all 14 triples. In all 18 solutions the three points have the same abscissa. So all points lie on one line perpendicular to ℓ, and there are at most 3 of them. (Pairs of this kind do exist, at every distance: for example |p| = |q| = r with |pq| = 1 and |pq′| = 3.)

Above 19° there are at most 2 points: `far.cpp` shows that no three boxes are possible. For the boxes of 1° this fails, because of a limit for the length of the search, for 20 triples of boxes with r ≥ 40 for all three points; they are excluded with boxes of half a degree and the intervals between 40, 60, 100, 200, 500, 2000, ∞ for r.

*Step 7. The end.* If there is no far pair, there are at most 8 pairs by Step 2. If there is a far pair and no side pair, there are at most 7 by Step 3. Suppose finally that there is a side pair. Then there is no high pair by Step 5, and there are at most 3 side pairs by Step 6. A side point is far and has class 0. So every low point is in one of the 12 nodes allowed for class 0, and `near_high.cpp` finds that at most 4 of these occur together. So there are at most 7 pairs. In each case this contradicts the 9 pairs.

*Rounding errors.* `plane.cpp` rounds outwards. In the other programs the intervals are computed in double precision and widened by 10⁻⁹, relatively for points far away; this also covers the function hypot of the C library, for which an error below 10⁻¹⁰ is enough; `far.cpp` and `side_high.cpp` compute cos and sin with the C library and widen the results by at least 10⁻¹², which assumes an error below 10⁻¹³; the coordinates of points that are not far are below 100. Whether two intervals meet decides only which equations are admitted, and in Step 2 (b) whether a value lies in a box; everything else is exact. If a search reaches its limit, the box counts as possible. ∎

This proves Proposition S. Two programs confirm parts of Lemma S9 in another way. `vertical_second.py` finds with rational numbers that there are at most 5 points in Step 4. `near_high_second.py` computes in ordinary floating point numbers, directly from the equations, all low points that can stand beside a far point of a given class, and finds again at most 7 pairs in Step 3 and at most 4 low points beside a far point of class 0. The tests `test_solver.cpp`, `test_far.cpp` and `test_planted.cpp` compare the programs with pairs and triples of points that are found numerically; they print the numbers of such cases, among them 165,139 pairs for Step 2, and fail if there are too few. `test_near.cpp` searches numerically for sets of mirrored pairs that contradict Steps 2 to 7. The largest sets that it finds have 7 pairs. There is no second program for Step 1, Step 5 (a) and Step 6. With the argument `test`, `near_second.cpp` constructs pairs and triples of points that satisfy the equations, and checks that none of them is treated as impossible.

## 6. Lines with exactly five points

**Proposition F** (computer-assisted). Let S be a 5-free set in the plane such that at most 6 points of S lie on a line and at most 20 on a circle whose centre is a point of S. If some line contains exactly 5 points of S, then |S| ≤ 129.

First we list the possible sets of five points.

**Lemma F1.** Let A be a set of five points on a line that contains no good four-point set. Then A is similar to {0, ±c, ±1} for some c with 0 < c < 1, or to one of the five sets

{0,1,2,3,5}, {0,1,2,3,6}, {0,1,2,4,5}, {0,1,2,4,7}, {0,2,4,5,8}.

*Proof.* Let a, b, c, d > 0 be the distances of neighbouring points, in their order. Four points on a line with the gaps x, y, z have the distances x, y, z, x+y, y+z, x+y+z. Two of these are equal if and only if one of the following holds: x = y, y = z, x = z (this is also x+y = y+z), x = y+z, z = x+y. The five subsets of four points of A have the gaps (a,b,c), (b,c,d), (a+b,c,d), (a,b+c,d), (a,b,c+d). None of them is good, so each of the following lines contains a true equation.

- (1) a = b, b = c, a = c, a = b+c, c = a+b.
- (2) b = c, c = d, b = d, b = c+d, d = b+c.
- (3) a+b = c, c = d, a+b = d, a+b = c+d, d = a+b+c.
- (4) a = b+c, b+c = d, a = d, a = b+c+d, d = a+b+c.
- (5) a = b, b = c+d, a = c+d, a = b+c+d, c+d = a+b.

The reflection of A exchanges a with d and b with c. It exchanges (1) with (2) and (3) with (5), and maps (4) to itself. We go through the cases of (4).

*Case a = d.* If b = c, then A is symmetric: it is {0, ±b, ±(a+b)}, which is similar to {0, ±c′, ±1} with c′ = b/(a+b). Let b ≠ c. In (3) the equations a+b = d and d = a+b+c are impossible, and a+b = c+d means b = c. So c = a+b or c = a. In the same way (5) gives b = a+c or b = a. The equations c = a+b and b = a+c exclude each other, and c = a = b is excluded. If c = a+b and b = a, the gaps are proportional to 1, 1, 2, 1, and A is similar to {0,1,2,4,5}. If c = a and b = a+c, A is the reflection of this set.

*Case a = b+c, a ≠ d.* In (5), a = b is impossible. a = b+c+d is impossible as well. So b = c+d, or a = c+d, that is b = d, or c+d = a+b, that is d = 2b. In (3), a+b = c is impossible. So c = d, or d = a+b = 2b+c, or a+b = c+d, that is d = 2b, or d = a+b+c = 2b+2c. We combine them.

- b = c+d. Then d < b, so (3) leaves c = d. The gaps are 3, 2, 1, 1 up to a factor, and A is the reflection of {0,1,2,4,7}, up to similarity.
- b = d. Again only c = d is left. The gaps are 2, 1, 1, 1, and A is the reflection of {0,1,2,3,5}.
- d = 2b. Look at (2): b = c gives a = 2b = d, which is excluded here. c = d gives the gaps 3, 1, 2, 2, and A is the reflection of {0,2,4,5,8}. b = d and b = c+d are impossible because b < d. d = b+c gives b = c, which is excluded.

*Case d = b+c, a ≠ d.* This is the reflection of the last case.

*Case d = a+b+c.* Then d is larger than each of b, c, a+b and b+c. So (2) gives b = c. In (5) the equations b = c+d, a = c+d, a = b+c+d are impossible, and c+d = a+b would give 2c = 0. So a = b, the gaps are 1, 1, 1, 3, and A is similar to {0,1,2,3,6}.

*Case a = b+c+d.* This is the reflection of the last case. ∎

The program `units.py` of the chapter lines5-good.md finds the same list in another way (Lemma 2 (c) there).

*Proof of Proposition F.* Let ℓ be a line with exactly five points of S, A = S ∩ ℓ, and suppose |S| ≥ 130. The set S satisfies the hypotheses (5), (L6), (C20) of Propositions L5G and L5S, also (N) of Proposition L5S, and the hypotheses (a), (b), (c) of Proposition L5R.

- If A contains a good four-point set, then |S| ≤ 129 by Proposition L5G.
- Otherwise A is one of the sets of Lemma F1, up to similarity. If it is one of the five sets of integers, Proposition L5S says that ℓ does not exist, because |S| ≥ 130.
- If A is similar to {0, ±c, ±1} with c = 1/2 or c = 1/3, then it is similar to {0,1,2,3,4} or to {0,2,3,4,6}. Proposition L5S treats these two sets, too.
- If A is similar to {0, ±c, ±1} with 0 < c < 1 and c ≠ 1/2, 1/3, then |S| ≤ 129 by Proposition L5R.

Every case contradicts |S| ≥ 130. ∎

## 7. Counting

### 7.1 Sums over lines

From now on S is a 5-free set with N = 130 points. At most 6 of them lie on a line (Section 4) and at most 20 on a circle (Lemma 12). A line with exactly 6 points of S mirrors at most 8 pairs (Proposition S), and no line contains exactly 5 points of S (Proposition F). Let C = C(N,2) = 8385. For a line ℓ let m = m_ℓ be the number of points of S on ℓ and k = k_ℓ the number of pairs that ℓ mirrors. These pairs are disjoint and avoid the points on ℓ, so

(1a) 0 ≤ m ≤ 6, m ≠ 5, 0 ≤ k ≤ ⌊(N − m)/2⌋, and k ≤ 8 if m = 6.

For a function f with f(0,0) = f(1,0) = 0 put L[f] = (1/C)·Σ_ℓ f(m_ℓ,k_ℓ). Only finitely many lines contribute. We need four sums.

(2) L[k] = 1, since every pair has one bisector.

(3) L[m(m−1)/2] = 1, since every pair lies on one line.

(4) L[mk] = α, where αC is the number of pairs (a,{b,c}) of points of S with b ≠ c and |ab| = |ac|. This is the definition of α. Indeed, |ab| = |ac| says that a lies on the bisector of bc.

(5) Σ (m_ℓ − 3) ≤ −3, where the sum is over all lines with m_ℓ ≥ 2. This is Melchior's inequality (E. Melchior, *Über Vielseite der projektiven Ebene*, Deutsche Mathematik 5, 1941): if t_m is the number of lines that contain exactly m points of S, then t₂ ≥ 3 + Σ_{m≥4} (m−3)t_m, because S does not lie on one line.

**Lemma 16.** Let f be a function of (m,k) with f(0,0) = f(1,0) = 0, and let p, u, v be numbers with v ≥ 0 and

f(m,k) ≤ p·k + u·m(m−1)/2 + v·(m−3)·[m ≥ 2] for all whole numbers (m,k) with (1a),

where [m ≥ 2] is 1 if m ≥ 2 and 0 otherwise. Then L[f] ≤ p + u − 3v/C.

*Proof.* Add the inequality over all lines with m ≥ 2 or k ≥ 1 and use (2), (3) and (5). ∎

### 7.2 Colour models

Let x₀, …, x₅ be six different points of S. We divide the 15 pairs ij of the indices into classes, the *colours*: two pairs get the same colour if and only if their distances are equal. We write ij ~ kl for this. Since S is 5-free, every five of the six points contain two different pairs of the same colour. Not every partition of the 15 pairs comes from points of the plane.

**Lemma 17.** For six different points of the plane the following is impossible. All indices named are different, unless something else is said.

- (I1) xi ~ xj ~ xk and yi ~ yj ~ yk.
- (I2) ij ~ ik ~ jk ~ xi ~ xj ~ xk.
- (I3) ix ~ iy, jx ~ jy, kx ~ ky, and in addition ij ~ ik ~ jk, or zi ~ zj ~ zk for some z different from i, j, k; here z may be x or y.
- (I4) ap ~ aq, bp ~ bq, ar ~ as, br ~ bs, but not both pr ~ qs and ps ~ qr.

*Proof.* (I1) At most one point has equal distances from three given points: the centre of the circle through them, or none if they lie on a line. (I2) The centre of an equilateral triangle with side s has distance s/√3 from the corners. (I3) The points i, j, k lie on the bisector of xy, so on one line. Three different points of a line are neither the corners of an equilateral triangle nor on a common circle. (I4) The bisectors of pq and of rs both contain a and b, so they are the same line. The reflection in it exchanges p with q and r with s. So |pr| = |qs| and |ps| = |qr|. ∎

A *model* is a partition of the 15 pairs of six points in which every five of the points contain two pairs of the same colour and none of (I1) to (I4) occurs. So every choice of six different points of S gives a model. In the same way we speak of the pattern of three, four or five points; it is the partition of their pairs by equality of the distances.

**Lemma 18** (computer). Up to renaming the points there are 1,858,984 models. The program `certificate/colourings.cpp` meets each of them at least once.

*Proof.* Among the six five-point subsets of a model choose one whose pattern has the largest number in a list of the possible patterns; this list contains, up to renaming, all patterns of five points with two pairs of the same colour and without (I1) to (I4). Then rename the points such that this subset is {0,…,4} in the form of the list. The program goes through all these patterns and all colourings of the five pairs with the sixth point. It leaves out a colouring only if it is no model, or if a five-point subset has a larger number than {0,…,4}. So every model is met. It may be met several times; the program evaluates 2,942,208 partitions.

The number is found by the second program `second.cpp`, which makes no use of five-point patterns. It produces the partitions of a set of 15 pairs up to renaming the six points: a partition, written as a word of 15 letters in which the colours are numbered in the order of their first appearance, is kept if no renaming gives a smaller word. It finds 1,974,452 classes of partitions. The numbers of partitions in these classes are added up, and the sum is 1,382,958,545, the number of all partitions of a set with 15 elements (the Bell number B₁₅). So no partition is missing. Then it leaves out those that are not models. A third program, `classes.cpp`, extends the 1230 patterns of five points, up to renaming, by a sixth point, brings each result to its least form and finds the same number of models; the numbers of labelled models counted in two ways, by the renamings of the five-point patterns and by the sizes of the classes, agree (1,312,306,980). ∎

### 7.3 Nine inequalities

From now on x₀, …, x₅ are six different points of S, chosen at random in random order, all choices being equally likely. H is their model, and E is the mean. So H is a random model, and for every property of j different points, the mean number of ordered choices of j of the six indices with the property, divided by the number of all such choices, is the probability that j random different points of S have the property.

For a model H let cnt₀(H), …, cnt₁₀(H) be the numbers of choices of different indices with the properties in the table. For fixed different b, c we say A(v) if vb ~ vc, that is, v is on the bisector of bc, and B(v) if vb ~ bc. The column n_i gives the number of all choices. The choices of (b,c,…) are ordered.

| i | choice | n_i | property |
|---|---|---|---|
| 0 | a, {b,c} | 60 | ab ~ ac |
| 1 | {{a,b},{c,d}} | 45 | ab ~ cd |
| 2 | (b,c,v,x) | 360 | vb ~ bc ~ cx |
| 3 | {a,b,c} | 20 | ab ~ ac ~ bc |
| 4 | (b,c,v) | 120 | A(v) and B(v) |
| 5 | (b,c,v,x) | 360 | A(v) and A(x) |
| 6 | (b,c,v,x) | 360 | A(v) and B(x) |
| 7 | (b,c,v,x) | 360 | A(v), A(x) and bv ~ bx |
| 8 | (b,c,v,x) | 360 | B(v), B(x) and cv ~ cx |
| 9 | (b,c,v,x) | 360 | bv ~ cx and bx ~ cv, but not bv ~ bx |
| 10 | (b,c,v,x) | 360 | vb ~ bc ~ cx and bx ~ vx ~ cv |

Put q_i = E[cnt_i(H)]/n_i, n₄* = (N−2)(N−3) and D = C·(N−2)(N−3)/4, the number of unordered pairs of disjoint pairs of S. If a property concerns (b,c,v,x), then n₄*·q_i is the mean, over all ordered pairs (b,c) of different points of S, of the number of ordered pairs (v,x) of further points with the property. Here a line ℓ is the bisector of bc for 2k_ℓ of the 2C ordered pairs (b,c).

Let a₀ = 5.3, Y₀ = (N−1)(a₀+1) = 812.7 and w = 16·Y₀/(N(N−1)) = 0.7753…. In the following lemma a₀ need not be close to α; every value gives a true inequality.

**Lemma 19.** The following holds.

- (F1) (N−2)·q₀ ≤ L[mk].
- (F2) D·q₁ ≤ C(N/4 − 1/2) + C(N/4 − 1)·L[mk].
- (F3) w·D·q₁ − 8D·q₂ − 6·C(N,3)·q₃ ≤ N·Y₀²/(N−1) + 2C − wC/2 + (4−w)·C·L[mk].
- (F4) (N−2)(N−3)·q₅ ≤ L[m(m−1)k].
- (F5) (N−2)(N−3)·q₆ + (N−2)·q₄ ≤ 6·L[mk].
- (F6) (N−2)(N−3)·q₇ ≤ L[mk].
- (F7) (N−2)(N−3)·q₈ ≤ L[mk].
- (F8) −(N−2)(N−3)·q₉ ≤ L[−2k(k−1)].
- (F9) (N−2)(N−3)·q₁₀ ≤ 4.

*Proof.* We use (4) throughout. For a ∈ S and a distance s let n_a(s) be the number of points of S at distance s from a, and let e_s be the number of pairs of S with distance s. For different b, c let u(b,c) be the number of points v ≠ b, c of S with |bv| = |bc|, so u(b,c) = n_b(|bc|) − 1. The sum of u(b,c) over all ordered pairs is Σ_a Σ_s n_a(s)(n_a(s) − 1) = 2αC, so the mean of u(b,c) is α.

(F1) The probability is αC divided by N·C(N−1,2) = C(N−2). So equality holds.

(F2) D·q₁ is the number X of unordered pairs of disjoint pairs with the same distance. Two different pairs with the same distance are disjoint or have a point in common, so X = Σ_s C(e_s,2) − αC. Put δ_s = 2e_s/N and Y = Σ_s δ_s². As Σ_s e_s = C, we have

X = N²Y/8 − C/2 − αC.

The number δ_s is the average of n_a(s) over a ∈ S. So N·δ_s² ≤ Σ_a n_a(s)², and N·Y ≤ W₂ := Σ_a Σ_s n_a(s)² = 2αC + 2C. Hence Y ≤ (N−1)(α+1), and (F2) follows.

(F3) Let W₃ = Σ n_b(|bc|)·n_c(|bc|), the sum over all ordered pairs (b,c) of different points of S. For fixed s with e_s > 0 consider the 2e_s ordered pairs with |bc| = s. The average of log(n_b(s)n_c(s)) over them is (2/(2e_s))·Σ_b n_b(s) log n_b(s), and this is at least 2 log δ_s, because the function z log z (with value 0 at z = 0) is convex. By the convexity of the exponential function the average of n_b(s)n_c(s) is at least δ_s². So W₃ ≥ Σ_s 2e_sδ_s² = N·Σ_s δ_s³. Now Σ_s δ_s = N − 1, and by Cauchy's inequality Y² ≤ (N−1)·Σ_s δ_s³. So

W₃ ≥ N·Y²/(N−1) ≥ N·(2Y₀Y − Y₀²)/(N−1).

On the other hand W₃ counts the (b,c;v,x) with |bv| = |bc| = |cx|, v ≠ b, x ≠ c. There are 8D·q₂ of them for which b, c, v, x are different, since N(N−1)(N−2)(N−3) = 8D is the number of ordered choices of four points. If v = x, the three points form an equilateral triangle; there are 6·C(N,3)·q₃ such choices. The choices with v = c are Σ n_c(|bc|) = W₂ in number, and so are those with x = b; the 2C choices with both are counted twice. So W₃ = 8D·q₂ + 6·C(N,3)·q₃ + 2W₂ − 2C. Insert W₂ = 2C(α+1) and Y = (8/N²)(X + C/2 + αC), and note that (2N·Y₀/(N−1))·(8/N²) = w.

(F4) For given (b,c) there are m(m−1) ordered pairs of points on the bisector. Equality holds.

(F5) The left side is the mean over (b,c) of the number of (v,x) with v on the bisector of bc and |bx| = |bc|, x ≠ c; the second term belongs to v = x. This number is m·u(b,c) with m ≤ 6, and the mean of u is α.

(F6) Given v on the bisector of bc, a further point x of the bisector with |bx| = |bv| is the image of v under the reflection in the line bc. So there is at most one x, and the number of pairs (v,x) is at most m.

(F7) Given v with |bv| = |bc|, the point x lies on the circle about b through v and on the circle about c through v. These circles have at most one common point other than v. So there are at most u(b,c) pairs (v,x).

(F8) Let ℓ be the bisector of bc, and let {v,x} be another pair that ℓ mirrors. Take ℓ as the y-axis and b = (p,s), c = (−p,s), v = (q,t), x = (−q,t) with p, q ≠ 0. Then |bv| = |cx|, |bx| = |cv| and |bx|² − |bv|² = 4pq ≠ 0. So (v,x) and (x,v) have the property. For given (b,c) there are at least 2(k_ℓ − 1) such pairs.

(F9) We show that for given (b,c) there are at most four (v,x). Let |bc| = 1, b = (1/2,0), c = (−1/2,0), |bv| = |cx| = 1 and |bx| = |cv| = |vx| = t. The triangles bcv and cbx have the same sides, so x is the image of v = (q,h) under the reflection in the y-axis or in the point 0. We have t² = |cv|² = |bv|² + 2q = 1 + 2q and q² + h² = |bv|² − 1/4 + q = 3/4 + q. If x = −v, then t² = |vx|² = 4(3/4 + q), so q = −1 and h² = −5/4, which is impossible. If x = (−q,h), then 4q² = 1 + 2q. This has two solutions q, and to each belong at most two values of h. ∎

### 7.4 Inequalities with roots

A *rooted inequality* is given by a number s ∈ {3,4,5}, a pattern σ of s points, one or two conditions on a further point v, and a number c. The conditions are of the following kinds:

- *line (i,j)*, i ≠ j: v has the same distance from p_i and p_j;
- *circle (i,q)*: |v p_i| is the distance that belongs to the colour q of σ.

**Lemma 20.** Let p₁, …, p_s be different points of S with the pattern σ. Let n′ be the number of those among p₁, …, p_s that satisfy the conditions themselves. (The point p_i satisfies no condition line (i,j) or line (j,i), and no condition circle (i,q).) This number depends only on σ. Let n be the following number:

- 6 for one line condition, 20 for one circle condition;
- 1 for two line conditions (i,j) and (k,l), {i,j} ≠ {k,l}. This case is not used if i, j, k, l are different and p_ip_k ~ p_jp_l and p_ip_l ~ p_jp_k;
- 2 for a line condition and a circle condition, and for two circle conditions with different centres. Two circle conditions with the same centre are not used.

Then at most c = max(0, n − n′) points v of S other than p₁, …, p_s satisfy the conditions.

*Proof.* The points of S that satisfy line (i,j) lie on the bisector of p_ip_j, at most 6 of them. Those that satisfy circle (i,q) lie on a circle about p_i, at most 20 of them. Suppose that two line conditions belong to the same line. Then i, j, k, l are different, because the reflection in the line maps p_i to p_j, and it exchanges p_i with p_j and p_k with p_l. So |p_ip_k| = |p_jp_l| and |p_ip_l| = |p_jp_k|, and this case is excluded. Two different lines have at most one common point, a line and a circle at most two, and two circles with different centres at most two. In each case the n′ points among p₁, …, p_s that satisfy the conditions are among the points counted. ∎

For a model H let a(H) be the number of ordered choices (i₁, …, i_s, z) of different indices such that the points i₁, …, i_s have, in this order, the pattern σ and z satisfies the conditions. Let b(H) be the number of ordered choices (i₁, …, i_s) with the pattern σ. Let T_s = 6·5·…·(7−s) be the number of all choices of s indices. Adding Lemma 20 over all (p₁, …, p_s) with the pattern σ and dividing by the number of all ordered choices of s points of S, we get

(6) (N−s)·E[a(H)]/(T_s·(6−s)) − c·E[b(H)]/T_s ≤ 0.

The certificate uses 469 inequalities (6): 74 with a circle, 113 with a line, 79 with a line and a circle, 177 with two circles and 26 with two lines. The file `facts.txt` gives them in words. The program checks all conditions of Lemma 20 and computes n and n′ for each of them.

### 7.5 Squares, and the end of the proof

Let g be a function that gives a vector with integer coordinates to each pattern in question. The certificate contains five such functions. Each gives a function Q(H) of the model with E[Q(H)] ≥ 0.

(a) *Triples.* Let g(A) depend only on whether the three-point set A ⊂ S has three different distances, exactly two equal ones, or three equal ones. If A and B are chosen independently and uniformly, then E⟨g(A),g(B)⟩ = |E g(A)|² ≥ 0. The probability that A and B have exactly q common points is C(3,q)·C(N−3,3−q)/C(N,3). Given q, the pair (A,B) is distributed like a random pair of three-point subsets of {x₀,…,x₅} with exactly q common points; there are 20, 180, 180, 20 such ordered pairs for q = 0, 1, 2, 3. So E⟨g(A),g(B)⟩ is the mean of the function

Q₁(H) = Σ over all ordered pairs (A,B) of three-point subsets of {x₀,…,x₅} of ω_q·⟨g(A),g(B)⟩, q = |A∩B|,

where ω_q is the probability of q divided by 20, 180, 180, 20.

(b) *Two roots.* Let a, b be two different points of S, and let g(a,b;{c,d}) depend only on the pattern of a, b, c, d, in such a way that it does not change if c and d are exchanged; the program checks this. There are 203 patterns. For fixed a, b choose two pairs {c,d}, {c′,d′} ⊂ S∖{a,b} independently and uniformly. The mean of ⟨g(a,b;{c,d}),g(a,b;{c′,d′})⟩ is a square, so it is not negative. The two pairs are equal with probability 1/P and have exactly one common point with probability 2(N−4)/P, where P = C(N−2,2); otherwise they are disjoint. Now average over all (a,b). As in (a), the result is the mean of a function Q₂(H): a sum over the ordered pairs of indices (a,b) and the ordered pairs of two-point subsets of the other four, of which 6 are equal, 24 have one common point and 6 are disjoint, with the weights 1/(180P), 2(N−4)/(720P) and (1 − (2N−7)/P)/180.

(c) *Four roots.* Let σ be one of the three patterns of four points p₁, p₂, p₃, p₄ in which the distances p₁p₂, p₁p₃, p₁p₄, p₂p₃, p₂p₄, p₃p₄ have the colours 001234, 012234 or 012345. Let g(p₁,…,p₄;v) depend only on σ and on the pattern of p₁, …, p₄, v. For fixed p₁, …, p₄ with the pattern σ and independent random v, v′ ∈ S∖{p₁,…,p₄} the mean of ⟨g(…;v),g(…;v′)⟩ is not negative, and v = v′ has the probability 1/(N−4). Add over all ordered (p₁,…,p₄) with the pattern σ and divide by the number of all ordered choices of four points of S. Again this is the mean of a function Q₃(H), Q₄(H) or Q₅(H) of the model: 1/360 times the sum, over all ordered choices of four indices whose points have the pattern σ, of (|g(…;v)|² + |g(…;v′)|²)/(2(N−4)) + (1 − 1/(N−4))·⟨g(…;v),g(…;v′)⟩, where v, v′ are the other two points.

In (b) and (c) all orders of the roots with the given pattern are used, and in (a) all pairs of triples. So the functions Q_j(H) do not depend on the numbering of the six points.

**The certificate.** The file `cert.json` contains numbers y₁, …, y₉ ≥ 0 for (F1) to (F9), a number y ≥ 0 for each of the 469 inequalities (6), the five functions g as integer matrices, and the numbers

p = 49961549/100000000, u = 36879479/125000000, v = 36879479/125000000

for Lemma 16. For a model H let V(H) be the sum of the left sides of (F1) to (F9), with cnt_i(H)/n_i in place of q_i, and of the inequalities (6), without the sign E, each multiplied by its number y, minus Q₁(H) + … + Q₅(H). (In the file each of the nine inequalities is first divided by a fixed positive number, and the functions g by a power of 2; the README describes the format.) The right sides of (F1) to (F9) are of the form c_j + L[f_j]. So

(7) E[V(H)] ≤ Σ_j y_jc_j + L[Σ_j y_jf_j].

The program `certificate.py` checks the inequality of Lemma 16 for f = Σ_j y_jf_j and all (m,k) with (1a). So the right side of (7) is at most

θ = Σ_j y_jc_j + p + u − 3v/C = 0.98507678….

Then it computes V(H) for all models of Lemma 18. The least value is larger than 1.00233561. So E[V(H)] > θ, a contradiction. This proves the theorem. ∎

*Rounding errors.* There are none that matter. θ and the inequality of Lemma 16 are computed with fractions. The counts cnt_i(H), a(H) and b(H) are not negative. The numbers by which cnt_i(H) and a(H) are multiplied are rounded down to multiples of 2⁻⁵⁰, and those that belong to −b(H) are rounded such that the result becomes smaller, too. The squares are computed exactly in 128-bit integers, and their sum is rounded up to a multiple of 2⁻⁵⁰. So the program computes a lower bound for V(H). In `second.cpp` the unit is 2⁻⁶⁰. In `evaluate.cpp` the squares are computed without any rounding, and the other coefficients are rounded down to multiples of a unit below 2⁻⁹⁰.

The number α does not appear in the certificate: it is only one of the sums over lines. The hypothesis that a line with 6 points mirrors at most 8 pairs is needed for this certificate. With 9 pairs the inequality of Lemma 16 fails for m = 6, k = 9, and with the best other p, u, v one gets θ = 1.0177…, which is larger than the least value of V. From Proposition F the certificate uses less than it says: the inequality of Lemma 16 holds also for m = 5 and k ≤ 10 (for k = 10 the right side is larger by less than 10⁻⁸ only), and fails for m = 5 and k = 11. So it would be enough to know that a line with exactly 5 points of S mirrors at most 10 pairs. Conversely, the absence of lines with 5 points does not lower θ noticeably: with the best p, u, v for (1a) one gets θ = 0.98499….

## 8. The constants

The proofs contain the number 130 only through the following constants. Each of them is computed here once more; the programs compare them with their input.

| where | constant | derivation |
|---|---|---|
| Lemma 11 | 111 | no assumption on \|S\| |
| Lemma 13 | at most 100 further points | 7 points on ℓ, the point x, 21 points on the three lines: 7 + 1 + 100 + 21 = 129 |
| Lemma 13, all points on the open arcs | at most 72 further points | 7 + 21 + 16 + 1 + 72 = 117 |
| Lemmas 14, 15 | at most 122 places | 7 + 122 = 129 |
| Lemma 15 (b) | at most 45 pairs of curves | at most 16 generic places on each side of ℓ; 7 + 2·(16 + 45) = 129 |
| Lemmas S3, S4, S7 | 129 | the bound itself |
| Lemma S5, type 0 | 39 items | 6 + 0 + 2·(22 + 39) = 128 |
| Lemma S5, type 1 | 53 items | 6 + 0 + 2·(8 + 53) = 128 |
| Lemma S5, type 2 | 38 items | 6 + 0 + 2·(23 + 38) = 128 |
| Lemma S5, type 3 | 40 items | 6 + 6 + 2·(18 + 40) = 128 |
| Lemma S6 | 8 points beside the places | the six points of P, p and p′ |
| Lemmas S7, S9 | 9 pairs are excluded | Lemma 16 for m = 6, k ≤ 8 |
| Lemma S9, Step 1 | 97 open places | the squares on which the bound of Lemma S6 is above 129 |
| Section 7 | N = 130, C = 8385, N − 2 = 128, (N−2)(N−3) = 16256, D = C·16256/4 = 34,076,640 | the numbers of pairs, and of unordered pairs of disjoint pairs |
| Section 7, squares | P = C(128,2) = 8128, 1/P, 2(N−4)/P = 252/8128, 1/(N−4) = 1/126 | the probabilities in (a), (b), (c) |

Lemmas 9 to 12, S1, S2, S6, the remark after Lemma S6, Steps 4 to 7 of Lemma S9, and Lemmas 16 to 20 hold for sets of any size; in Lemma 19 and in Section 7.5 the number N is a variable, and the programs insert 130.

The strips next to x = 5/2 in Lemma S9 have the width 0.0035. This number is used in Step 2, where the boxes are made with it, and in Step 3 (c). There c lies in a strip, and the point (5/2, −y_c) has distance at most 0.0035 from c′. As p and c′ lie on different sides of ℓ, we have |pc′| ≥ √(r_p² + y_c²) − 0.0035 with r_p ≥ 17.5, and |c − j|² ≤ 2.5035² + y_c² < 6.3 + y_c². For 0 ≤ y_c ≤ 20 the difference √(306.25 + y²) − √(6.3 + y²) is larger than 6.

## 9. The programs, what has been checked and what has not

    bash verify/run_all.sh OUTDIR J

runs everything with J processes: the folders `lines` (Sections 3 to 5), `certificate` (Section 7), `good`, `sets`, `ratio` and `ratio-c1` (the three chapters and the supplement). It needs Python 3 with sympy, mpmath, numpy and networkx, g++ 13 or newer and an x86-64 processor with AVX2, and ends with one line that begins with CLOSED and exit code 0 only if every part is closed. Each folder has a `run.sh` of its own. The README describes the files and the format of the certificate. How long the parts take is said there, too.

| statement | program | second check |
|---|---|---|
| Lemmas 9, 10 | `five/line.cpp` | `five/line2.py`; `five/line_bruteforce.py` for all sets of integers with 7 or 8 points up to span 18 |
| Lemma 11 | `five/off_line.py` | `five/off_line2.py`, which gives the bound 98 |
| Lemma 12 | `five/circle.py` | none |
| Lemma 13 | `seven/isolated.py`, `seven/seven_circ.cpp` | none |
| Lemma 14 | `seven/seven_types.py`, `seven/seven_join.py`, `seven/irrational.py` | the list of sets by brute force up to span 18; none for the clique bound and the irrational ratios |
| Lemma 15 | `seven/symmetric.py`, `seven/blow.py`, `seven/box.cpp`, `seven/lines.py`, `seven/irrational.py` | `seven/test_places.py`: the exact places at 273 integer ratios; `seven/test_charts.py`: exact test of all 31 charts |
| Lemma S1 | `six/types_six.py` | `six/types_second.py`; `six/test_types.py` for all sets of integers up to span 24 |
| Lemma S3 | `six/sets.cpp` | `six/sets_second.py` |
| Lemma S4 | `six/one_ratio.cpp` | none |
| Lemma S5 | `six/two_ratios.py`, `six/centres.py`, `six/blow_up.cpp`, `six/special_ratios.cpp` | none |
| Lemma S7 | `six/curves_input.py`, `six/curves.cpp` | `six/curves_second.cpp`, another method, with a test on planted pairs; `test_arcs.py` |
| Lemma S9, Step 1 | `equal-gaps/plane.cpp` | none |
| Lemma S9, Step 2 | `equal-gaps/near.cpp` | `equal-gaps/near_second.cpp`, with a test on points that satisfy the equations; `test_solver.cpp`, `test_near.cpp` |
| Lemma S9, Step 3 | `equal-gaps/near_high.cpp` | `equal-gaps/near_high_second.py`, in ordinary floating point; `test_near.cpp` |
| Lemma S9, Step 4 | `equal-gaps/vertical.cpp` | `equal-gaps/vertical_second.py` |
| Lemma S9, Steps 5 (a) and 6 | `equal-gaps/side_high.cpp`, `equal-gaps/far.cpp`, `equal-gaps/horizontal.py` | none; `test_far.cpp`, `test_planted.cpp` test the solver |
| Lemma F1 | proved in the text | `good/src/units.py` finds the same list |
| Proposition L5G | `good/src`: `units.py`, `chart.cpp`, `corner.cpp`, `box.cpp`, `golden.cpp`, `line.cpp` | none; tests, see Section 11 of the chapter |
| Proposition L5S | the programs in `sets/src` | none; tests, see Section 11 of the chapter |
| Proposition L5R | the programs in `ratio` and `ratio-c1` | none; tests, see Section 10 of the chapter and Section 7 of the supplement |
| sums (2) to (5), Lemmas 16, 19, 20 | proved in the text | `test_sets.py`: both sides counted on eight sets with 11 to 25 points |
| Lemma 18 | `colourings.cpp` | `second.cpp`, `classes.cpp` |
| the certificate | `certificate.py`, `colourings.cpp` | `second.py`, `second.cpp`; `third.py`, `classes.cpp`, `evaluate.cpp`, written from the statements of Section 7 alone; `test_damage.py`: changed constants, 9 pairs in place of 8, and N = 129 are refused |

**What has not been checked.** This is a computer-assisted proof. It is not enough to read the text: the theorem is proved only if the programs are right, too. No human expert has read the text or the programs, and nothing here has been verified formally.

Most parts rest on one program each. A second program that proves the same statement exists for Lemmas 9, 10 and 11, for Lemmas S1, S3 and S7, for Step 2 of Lemma S9, for Lemma 18 and for the certificate of Section 7. In Step 4 of Lemma S9 the second program confirms the bound of 5 points, and not the list of the systems. For Step 3 there is a second program in ordinary floating point, without bounds for the rounding errors. There is no second program for

- Lemma 12 (`circle.py`);
- Lemmas 13, 14 and 15 (`isolated.py`, `seven_circ.cpp`, `seven_types.py`, `seven_join.py`, `irrational.py`, `symmetric.py`, `blow.py`, `box.cpp`, `lines.py`);
- Lemmas S4 and S5 (`one_ratio.cpp`, `two_ratios.py`, `centres.py`, `blow_up.cpp`, `special_ratios.cpp`);
- Steps 1, 5 (a) and 6 of Lemma S9 (`plane.cpp`, `side_high.cpp`, `far.cpp`, `horizontal.py`);
- Propositions L5G, L5S and L5R, that is, all programs in `good`, `sets`, `ratio` and `ratio-c1`.

For some of these there are tests; they compare the programs with configurations that are found directly from the definitions, and run damaged versions that have to fail. An error that the tests do not reach could remain unnoticed.

**Weak points.** The bound 129 in Lemmas 13, 14, 15, S4, S7 and S9 and in Proposition F is exactly what is needed and leaves no reserve, and so is the number 8 of mirrored pairs in Proposition S: the searches in Step 2 of Lemma S9 and for {0,1,2,4,5,6} and {0,2,3,4,5,7} in Lemma S7 meet systems of 8 pairs, and with 9 pairs the certificate fails. The difference between θ and the least value of V is 0.0172. `seven_circ.cpp` assumes that the C library computes cos, arccos and atan2 with an error below 10⁻¹³, `far.cpp` and `side_high.cpp` assume this for cos and sin. `blow_up.cpp` and the programs for Lemma S9 other than `plane.cpp` use double precision with a safety margin and not directed rounding. In Proposition L5S the bound for {0,1,2,3,4} is 127, close to 129. In Proposition L5R both ranges of c use the whole bound 129, and some programs for nonspecial points recognise identical distances by comparing numerical values with 106 bits, not by a symbolic proof; the chapter and the supplement say where. The largest 5-free set that I know has 25 points, so the numbers near 129 cannot be tested with real sets.

Worked out with the help of an AI assistant.

# Any 13 points of the plane contain four with six different distances: a computer-assisted proof

## Abstract

Let f₂(4) be the least m such that any m distinct points of the plane contain four points whose six pairwise distances are all different. We give a computer-assisted proof that f₂(4) = 13. The lower bound is the regular 11-gon with its centre. For the upper bound, let S be a set of 13 points in which any four points repeat a distance. We list all possible patterns of equal distances among six points of S. An exact computation with polynomials decides for each pattern whether it is impossible, or fixes the six points up to finitely many shapes, or neither. With 57 exceptions, the fixed shapes have only finitely many possible further points and never extend to more than 12 points. The exceptions and the undecided patterns are excluded by a purely combinatorial search: no 13 points can be coloured with them. The reductions are proved by hand; the lists, the algebra, the extension of the shapes and the search are done by programs. No step is randomised. The equations are solved exactly, and the extension of the shapes uses certified enclosures. Several steps rest on one program each; Section 9 says which. The proof has not been read by a human expert.

## 1. Statement, background and credit

**Theorem 1** (computer-assisted). f₂(4) = 13. That is, any 13 distinct points of the plane contain four whose six pairwise distances are all different, and some set of 12 points does not.

Call a set S of points of the plane *tame* if among any four distinct points of S two of the six pairwise distances are equal. Every subset of a tame set is tame. The upper bound is equivalent to: *no tame set has exactly 13 points.*

**Lower bound.** The regular 11-gon together with its centre is tame. Four vertices of the polygon determine at most 5 different distances, because the 11-gon has only 5 chord lengths; three vertices and the centre repeat the radius. So f₂(4) ≥ 13.

**Earlier work.** The question belongs to Erdős problem 1088. Yitzchak Shmalo, *Structural bounds and exact cube certificates for rainbow distances* (repository github.com/yspennstate/rainbow-distance-cube-certificates, Zenodo record 24733737), proved R₂(4) ≤ 280, in the present notation f₂(4) ≤ 280. That proof uses the covering idea on which Section 5 rests: once three points with three different mutual distances are fixed, all other points of a tame set lie on a short list of perpendicular bisectors and circles. Earlier versions of the present work proved f₂(4) ≤ 30, 26, 22, 17, 16 and 15. The proof below does not use them.

**Order of the argument.** Suppose S is tame and |S| = 13.

1. Every six points of S have one of 561,432 patterns (Section 3).
2. For 536,090 of them an exact computation gives a verdict: *empty* (no such six points exist), *rigid* (finitely many shapes), or *undecided* (Section 4).
3. If six points of S have a rigid pattern, then |S| ≤ 12, with a few patterns excepted (Section 5).
4. So all six-point subsets of S have patterns in a list L: the undecided ones, the exceptions of step 3, and the patterns with at least 8 distances that were not judged. A search shows that no set of 13 points can be coloured with patterns of L only (Sections 6 and 7).

There is no distinction of cases by lines, circles or special positions.

## 2. Patterns

Let V be a finite set. A *colouring* of V gives each pair of points of V a colour; only equality of colours matters, so a colouring is a partition of the pairs. A *pattern* of n points is a colouring of n points up to renaming the points. The *exact pattern* of a set Q of points of the plane is the pattern in which two pairs have the same colour if and only if their distances are equal. Thus different colours mean different distances. We say that a pattern is *realised* if it is the exact pattern of some set of distinct points of the real plane.

A *shape* of a pattern p is a class, up to similarity, of labelled sets of distinct real points with exact pattern p. A pattern of six points is a *hub pattern* if one point has the same colour to the five others, and an *axis pattern* if there are two points x, y such that zx and zy have the same colour for each of the four others z.

Three points are *scalene* if their three distances are different. In a pattern of a scalene triple the three colours are different, so being scalene can be read off the pattern.

## 3. The patterns of four, five and six points

**Four points.** In a tame set, four points have at most five colours. They do not have only one, since no four points of the plane are at equal mutual distances. *Admissible* means: the pattern of four points has between two and five colours.

**Lemma 2 (five points).** There are 1,150 patterns of five points in which all fours are admissible, 502 with at most four colours and 648 with at least five. The exact pattern of any five points of a tame set is one of 866 of them, 257 of the first and 609 of the second kind.

*Proof.* The first number is a finite count (Claim C1). The remaining 245 + 39 patterns are not realised. This is decided by the method of Section 4, which applies to five points without change. Of the 502 patterns, 233 have no solution even in complex numbers, and 12 have finitely many complex solutions, none of them real. Of the 648 patterns, 37 have no complex solution. For the other two, 0011012234 and 0011231340 (colours of the pairs 12, 13, 23, 14, 24, 34, 15, 25, 35, 45), the equations imply 4t² + 5 = 0 for one of the coordinates t, so there is no real solution. ∎

A pattern is thrown away here only because it has no real solution with the given equalities and inequalities. No pattern is thrown away because it has too many points on a line or on a circle.

**Lemma 3 (six points).** The exact pattern of any six points of a tame set belongs to the following list of 561,432 patterns, in which every five points have one of the 866 patterns of Lemma 2.

| part | description | number |
|---|---|---|
| H | hub or axis patterns | 5,601 |
| A | not in H, some five points with at most 4 colours | 216,631 |
| B | not in H, all fives with at least 5 colours, at most 7 colours in all | 314,132 |
| C | not in H, all fives with at least 5 colours, at least 8 colours in all | 25,068 |

*Proof.* Every five points of the six are five points of a tame set, so Lemma 2 applies to each of them. The programs form all patterns with this property as follows. Name the six points so that the first five have a pattern in the form in which it is stored. The five pairs with the sixth point get their colours one after the other; each gets a colour used before or the first unused one. Up to the names of new colours this gives all colourings. A colouring is kept if its other fives are in the list, and it is stored in a normal form, the least string over the 720 orders of the points. So every pattern with all fives in the list is found. The four parts are disjoint and exhaust all cases. The numbers are Claim C1. ∎

Of the 216,631 patterns of part A, 274 have 8 colours. These and part C, together 25,342 patterns, are not judged. They go into the search as they are. The other 536,090 are judged in Section 4.

## 4. Exact algebra

**The question.** Let p be a pattern of six points with colours 0, …, k. Choose a pair e₀ and put its points at (0,0) and (1,0). The other four points have 8 unknown coordinates x₁, …, x₈. For a pair e let |e|² be the squared length, a polynomial over ℚ in these unknowns. Let J be the ideal generated by all |e|² − |f|² for pairs e, f of one colour, and let D_c be |e|² for one pair e of colour c. Consider

  W = {x ∈ ℂ⁸ : all polynomials of J vanish, D_c ≠ 0 for each colour c},
  X = {x ∈ W : D_c ≠ D_c′ for any two different colours c, c′}.

**Lemma 4.** Let Q be six distinct real points with exact pattern p. Then Q is similar to a real point of X. Hence

 (E) if X has no real point, p is not realised;
 (Z) if X is finite, Q has one of finitely many shapes, namely those given by the real points of X.

*Proof.* A similarity takes the ends of e₀ to (0,0) and (1,0). It multiplies all distances by one factor, so the image has the same exact pattern. Its coordinates are real and satisfy the equations of J. Distinct real points have positive squared distance, so D_c ≠ 0. Different colours of an exact pattern belong to different distances, so D_c ≠ D_c′. ∎

*Merged points.* A complex point with D_c = 0 need not have two equal points, since u² + v² = 0 has complex solutions with (u, v) ≠ (0, 0). Such points are not real, so nothing is lost. A real solution with D_c = 0 has two equal points and is not a set of six points. It says something about five points, and Lemma 2 covers these.

*Equal colours.* A real solution in which two colours have the same length is a set of six points with another exact pattern, with fewer colours. If it occurs in S, that other pattern is itself in the list of Lemma 3. So it may be dropped for p.

**Verdicts.** We use three verdicts.

- *Empty*: it is proved that X has no real point.
- *Rigid*: X is finite and has a real point. All its real points are listed.
- *Undecided*: neither has been shown. Then nothing is claimed about p.

An undecided pattern goes into the search as an allowed pattern. This is always correct, whatever the reason: X may have positive dimension, a time limit may have been reached, or X may have positive dimension over ℂ but only isolated real points or no real point at all. An error could arise only if a pattern were called empty or rigid wrongly.

**How finite solution sets are found.** The computer algebra system Singular computes over ℚ a finite list of Gröbner bases G₁, …, G_r. The points of W are the common zeros of the G_i, apart from points at which some D_c vanishes. This is either one Gröbner basis of J, saturated by the D_c, or the result of the factorising algorithm with the D_c as polynomials that must not vanish. Saturation by D replaces an ideal I by the set of all g with D^m g ∈ I for some m. It removes exactly the components on which D is zero.

The program that starts Singular accepts an answer only if it contains no error or restart message and ends with a mark that states the number of components listed. This mark is printed by the same command line as the computation, so an interrupted computation is not read as an empty list.

If the zero set of some G_i has positive dimension, the computation is repeated with all differences D_c − D_c′ as further polynomials that must not vanish. A component is then also dropped if its basis contains a polynomial in one variable without a real root; the roots are enclosed by certified balls and none meets the real axis. Such a component has no real point. In this second computation the finite solution sets are those of X in place of W. If a component of positive dimension still remains, or the time limit is reached, the verdict is *undecided*.

Otherwise all G_i have finitely many zeros. Then A = ℚ[x]/⟨G_i⟩ is a vector space of finite dimension m over ℚ. A basis of monomials and the matrices of multiplication by x₁, …, x₈ are read off the Gröbner basis. Let T = l₁x₁ + … + l₈x₈ with integers l_j.

**Lemma 5.** Suppose 1, T, …, T^{m−1} is a basis of A. Let μ be the monic polynomial of degree m with μ(T) = 0 in A, and let x_j = g_j(T) in A with g_j ∈ ℚ[t]. Then t ↦ (g₁(t), …, g₈(t)) is a bijection from the complex roots of μ to the zeros of G_i. Real roots correspond to real zeros.

*Proof.* The map ℚ[t]/(μ) → A with t ↦ T is an isomorphism of algebras. Zeros of G_i are the homomorphisms A → ℂ, and roots of μ are the homomorphisms ℚ[t]/(μ) → ℂ. A zero x belongs to the root T(x) = Σ l_j x_j, which is real if x is real. If the root t is real, all g_j(t) are real. ∎

The hypothesis is tested by solving a linear system over ℚ. If it fails, A is replaced by A/√0. This quotient is obtained by adding for each j the squarefree part of the characteristic polynomial of x_j (Seidenberg's lemma: an ideal of dimension 0 that contains a squarefree polynomial in each variable is radical). Five different choices of l are tried. If all fail, the pattern counts as undecided.

Then μ is factored over ℚ. Let q be an irreducible factor. A polynomial h(T) vanishes at one root of q if and only if q divides h, and then it vanishes at all roots of q. So the following is decided exactly by division with remainder: that the equations of J hold, whether some D_c is zero (then q is dropped), and whether two different colours have equal D (then q is dropped, see above). The real roots of q are isolated with certified balls by FLINT, which returns every root of the squarefree polynomial q exactly once and marks the real ones. This is the complete list of real points of X, given as the pairs (q, g_j) and a real root of q. If the list is empty, the verdict is *empty*, otherwise *rigid*.

**Claim C2.** The verdicts for the 536,090 patterns are as follows.

| part | judged | empty | rigid | undecided |
|---|---|---|---|---|
| H | 5,601 | 4,974 | 544 | 83 |
| A | 216,357 | 198,842 | 16,811 | 704 |
| B | 314,132 | 203,300 | 108,657 | 2,175 |

## 5. Extending a rigid shape

In this section Q is a set of six or seven points with known coordinates (a real root of q as in Section 4) and exact pattern p. S is a tame set containing Q. For a scalene triple T = {a, b, c} ⊂ Q let C(T) be the set of the following 12 curves: the three bisectors of ab, bc, ca, and the nine circles about a, b or c with radius |ab|, |bc| or |ca|.

**Lemma 6 (covering).** Every w ∈ S∖Q lies, for each scalene triple T ⊂ Q, on a curve of C(T).

*Proof.* Two of the six distances of {a, b, c, w} are equal. The three inside T are different, so one of the equal ones involves w. If both do, w is on a bisector. If one does, w is on one of the circles. ∎

A triple that is not scalene gives no condition.

**Equality of curves.** Two circles are the same curve if and only if they have the same centre and the same colour as radius. Two bisectors are parallel, or are the same line, if and only if certain polynomials in T vanish; this is decided exactly modulo q. A circle is never a line.

**Free curves.** Fix a scalene triple T₀. Suppose a curve z ∈ C(T₀) does not belong to C(T) for some scalene T. Then S ∩ z∖Q lies in the finite set of the points of z ∩ z′ with z′ ∈ C(T), since z ≠ z′ for each of them. If z belongs to C(T) for all scalene T, we call z *free*. If Q has no scalene triple, or if there is a free curve, nothing is claimed about this shape and its pattern stays allowed in the search. If there is none, then S∖Q lies in a finite set F, the union of these intersections over z ∈ C(T₀).

**Computing F.** Every real number is represented by a ball: a midpoint with 113 binary digits and a radius that is rounded up in every operation, so that the true value lies in the ball. Two numbers *may be equal* if their balls meet. The radical line of two circles, the bisector itself for a line and a circle, reduces an intersection to that of a line n·x = k with a circle of centre c and squared radius R. With e = k − n·c, h = |n|² and E = Rh − e² the common points are

  c + (e n ± √E n^⊥)/h.

If E is certainly negative there is none. If E is certainly positive there are two, each enclosed in a box. If the ball of E contains 0, both signs of √E are enclosed in one interval; the single box obtained contains both common points if there are two. Parallel bisectors that are different, and different circles with one centre, do not meet; both are recognised exactly. For bisectors that are not parallel the determinant must be certainly different from 0; otherwise the shape is reported as not treated and the pattern stays allowed.

Boxes that meet are joined until the remaining ones are disjoint. So S∖Q is contained in a finite union of boxes. It remains to bound the number of points of S in one box, to treat the boxes that meet a point of Q, and to put boxes together.

**Lemma 7 (mirror rule).** Let B be a box with diameter at most δ, and let Q′ ⊂ Q be a set of points whose distance from every point of B is certainly larger than δ. Call a pair a, b ∈ Q′ *good* if |ab| is certainly larger than δ and for all w ∈ B the distances |wa|, |wb|, |ab| have pairwise disjoint enclosures.

 (a) If z ≠ z′ are points of S ∩ B with bisector X, then X meets B, and every good pair has a point on X.
 (b) Suppose there are r lines such that every line X through B that contains a point of every good pair is one of them. Then |S ∩ B| ≤ r + 1.

*Proof.* (a) The midpoint of zz′ is in the convex set B. Let a, b be a good pair with a, b ∉ X. Then |za| ≠ |z′a| and |zb| ≠ |z′b|. The enclosures of the distances from B to a, of those from B to b, and of |ab| are pairwise disjoint. So the five distances |za|, |z′a|, |zb|, |z′b|, |ab| are different. They are all larger than δ ≥ |zz′|. So {z, z′, a, b} has six different distances, a contradiction. (b) Fix z ∈ S ∩ B. Every other point z′ of S ∩ B is the mirror image of z in one of the r lines, and each line gives one image. ∎

The program applies (b) as follows. For each a ∈ Q′ it determines the points c ∈ Q′ that may be collinear with a and some point of B. Lines through a and B contain no points of Q′ other than a and these. If a good pair avoids all these points, no line through a and B is possible in (a). Otherwise it asks for a good pair without a; if there is none, no bound is given. If there is one, a possible line X through a contains a second point of Q′. If all points that may be collinear with a are exactly on one line with a, this is one line, and it is counted. Otherwise no bound is given. Lines that contain no point of Q′ are impossible as soon as there is a good pair.

**Lemma 8 (curve rule).** Let T₁, T₂ be scalene triples and B a box. Let P be the set of pairs (z, z′), z ∈ C(T₁), z′ ∈ C(T₂), of curves that may meet B. Suppose z ≠ z′ for all pairs in P. Then every point of S ∩ B∖Q is a common point in B of some pair in P. Moreover:

 (a) A pair counts for as many points as the enclosures of its common points that meet B can contain: one for each simple common point, two for a box in which the sign of E is not known.
 (b) For w on z and z′ let ε(z, z′) be the set of equalities between the distances |wx|, x ∈ Q, and the colours of p that follow from w ∈ z, w ∈ z′ by transitivity and by the rule: |wa| = |wb| implies |wc| = |wd| if ab and cd have the same bisector. If ε(z, z′) makes two different colours equal, the pair has no common point.
 (c) Let G be a set of pairs, each with exactly one common point of its two curves in B, and let (u, u′) ∈ G. Suppose that for every other pair (z, z′) ∈ G, ε(z, z′) contains the equalities that define u and u′, or the other way round. Then the pairs of G count together for one point.

*Proof.* The first statement is Lemma 6. (a) and (b) are clear from the definitions. (c) Let x be the common point of u and u′ in B. In the first case the common point of z and z′ in B lies on u and u′, so it is x. In the second case x lies on z and z′, so it is their common point in B. ∎

*In the program.* A common point is known only by an enclosure, and an enclosure that meets B need not have its point in B. So before (c) is used, B is replaced by a larger box that contains every enclosure of a single common point that meets it. This is repeated until nothing changes. A bound for the larger box is a bound for B.

**Boxes at points of Q.** Let B be a box that meets the ball of a point a ∈ Q. It came from two different curves z, z′. Whether both pass through a is read off the pattern: a circle about c with radius colour g passes through a if and only if ac has colour g, and the bisector of cd passes through a if and only if ac and ad have the same colour.

 (i) Suppose both pass through a and B contains exactly one common point of them, and that this point is a. Then B gives no point of S∖Q. This is used in two cases. Either E is certainly positive (or both curves are lines), and the box of the other common point does not meet the ball of a. Or the ball of E contains 0, and the curves are tangent at a, which is decided exactly, because the normals at a are the directions ac or cd of pairs of Q and their being parallel is decided modulo q. Two different curves among lines and circles that are tangent at a have only a in common.
 (ii) All other boxes that meet the ball of a are joined to it. If Lemma 7, applied to this larger box with Q′ ⊂ Q∖{a}, gives the bound 1, then a is the only point of S in it, and these boxes give no point of S∖Q. If not, nothing is claimed about the shape.

**Lemma 9 (bound).** Let B₁, …, B_N be the remaining boxes, and let m_i be an upper bound for the number of points of S∖Q in B_i (the number of common points that the box can contain by construction, or the bound of Lemma 7 or 8 if smaller). Call a set I ⊂ {1, …, N} *consistent* if every four objects chosen from the points of Q and the boxes B_i, i ∈ I, at most one time each, have two distances that may be equal. Let M be the maximum of |Q| + Σ_{i∈I} m_i over all consistent I. Then |S| ≤ M.

*Proof.* Let I be the set of all i such that S ∩ B_i is not empty, and choose a point of S in each of these boxes. Any four of the chosen points and points of Q belong to S and have two equal distances; the balls of these two distances meet. So I is consistent. All points of S∖Q lie in the boxes B_i with i ∈ I. ∎

The program first removes every box that is inconsistent with Q alone, that is, for which I = {i} is not consistent; this is allowed, since a consistent set contains no such i. Then M is found by a complete search. No step uses a bound for the number of points of S on a line or on a circle.

*Input.* The coordinates are given with an absolute error of at most 10⁻³⁶. A coordinate that is given as 0 or 1 is taken as exact; the program that writes the input stops if this is not true. The program first tests, for all pairs of pairs of Q, that the balls of two distances meet if and only if the pairs have the same colour. A shape for which this fails is reported and its pattern stays allowed. Only one of two mirror images of a shape is treated, since the extensions of the other one are the mirror images.

**Claim C3.** For every rigid pattern of parts H, A and B, each real shape has M ≤ 12 by Lemma 9, except for the shapes of 57 patterns. For these there is a free curve, or no scalene triple, or a bound M > 12, or no bound was given. They are collected in a list K. (Part H: 544 patterns, 1,035 shapes, 4 patterns in K. Part A: 16,811 patterns, 50,596 shapes, 48 patterns in K. Part B: 108,657 patterns, 420,251 shapes, 5 patterns in K.)

**Corollary 10.** Let S be tame with |S| = 13. Then all six-point subsets of S have patterns in

  L = K ∪ {undecided patterns} ∪ {the 25,342 patterns that were not judged}.

*Proof.* By Lemma 3 the pattern is in the list. It is not empty (Lemma 4). If it is rigid and not in K, then the six points have one of the listed shapes, and |S| ≤ 12 by Claim C3. ∎

## 6. The search

L has 28,361 patterns. Write them in an order q₁, …, q_N without repetition, and let T_i = {q_i, …, q_N}. Consider the statement

 r(i): no tame set of 13 points has a six-point subset with pattern q_i and all its six-point patterns in T_i.

**Lemma 11.** If r(i) holds for all i, there is no tame set of 13 points.

*Proof.* Let S be one. By Corollary 10 all its six-point patterns are in L. Let i be the least index such that q_i occurs in S. Then all patterns of S are in T_i, against r(i). ∎

The statement r(i) mentions only the pattern q_i and the set T_i, not other positions. So the positions can be treated in any order and by different runs. If r(i) is shown with a larger set than T_i, it holds for T_i. In particular, new patterns may be put in front of the list without changing the later statements.

r(i) follows from the combinatorial statement that no colouring of 13 points contains q_i and has all sixes in T_i. This is what the program tries to prove.

**Columns.** Suppose m ≥ 6 points are placed and all their pairs are coloured; R = 13 − m points are missing. The *column* of a new point x is the list of its m colours to the placed points. Colours that do not occur among the placed points are *private*; only their equalities within the column are recorded. For two new points x, y with columns u, v a *joining* consists of the colour of xy and the information which private colours of u and v are the same colour. It is *allowed* if every six points among the placed ones and x, y have a pattern in T_i. Two different missing points may have the same column.

The program keeps a set W of columns, a graph on W, and for each v ∈ W a number w(v) ≥ 1, such that for every colouring that extends the present one as required:

 (I1) the columns of all missing points are in W;
 (I2) at most w(v) missing points have the column v;
 (I3) if two missing points have different columns u and v, then uv is an edge.

At the start m = 6 and the six points have pattern q_i. W is the set of all columns such that the resulting patterns of seven points have all their sixes in T_i; all columns are adjacent and w = 7.

**Lemma 12.** The following steps keep (I1) to (I3).

 1. *Test.* Remove the edge uv if u, v have no allowed joining. If v has no allowed joining with itself, put w(v) = 1.
 2. *Multiplicity.* Place one point with column v. If it is shown that t further points with column v cannot be added, put w(v) = min(w(v), t).
 3. *Degree.* Delete v if (w(v) − 1) + Σ w(u) < R − 1, the sum taken over the neighbours u of v.
 4. *Edges.* Remove an edge uv with w(u) = w(v) = 1 if the common neighbours of u and v cannot carry R − 2 points in the sense of step 5.
 5. *Classes.* Divide a set of columns into classes in each of which no two different columns are adjacent. The set carries at most the sum, over the classes, of the largest w(v) in the class. If W carries fewer than R points in this sense, there is no extension.

*Proof.* 1. The sixes among the placed points and two missing points are in T_i, so the joining of these two points is allowed. If v has no allowed joining with itself, no two missing points both have column v. 2. The set of the missing points with column v has at most t elements, since after placing one of them at most t − 1 can be added. 3. If a missing point has column v, the other R − 1 have column v, at most w(v) − 1 of them, or the column of a neighbour u, at most w(u) of them for each u. 4. If two missing points have the columns u ≠ v, no other missing point has column u or v because of the weights, so the other R − 2 have columns adjacent to both. 5. The missing points whose columns are in one class have all the same column, by (I3); by (I2) there are at most w(v) of them. ∎

**Branching.** Choose a column v. Either no missing point has column v; then v is deleted. Or some missing point x has it. Then x is placed. In a colouring as required, every other missing point y has as its old column a neighbour u of v, or v itself if w(v) > 1, and its new column is u extended by the colour of xy, for one of the allowed joinings of v and u. All such columns form the new set W, with R replaced by R − 1. Two new columns that extend u and u′ ≠ u are adjacent only if u and u′ were. Two different new columns that extend the same u are adjacent only if w(u) > 1. The weight of a new column that extends u is at most w(u), since all points with this column had the old column u. So (I1) to (I3) hold again.

This is a finite search. If it ends without reaching R = 0, there is no colouring, and r(i) is proved. If it stops at a time limit, nothing is claimed. Rules 3 to 5 with multiplicities are needed: a column can be used by several missing points, and a rule that counts it once would exclude too much.

## 7. Patterns of seven points

For some positions i the search is made shorter as follows. Let Q be the six placed points with pattern q_i. Each column v ∈ W at the start gives a colouring of the seven points Q ∪ {x}. It is complete: private colours are different from the colours of Q and from each other as recorded. The method of Section 4 applies to seven points, with 10 unknowns in place of 8, and gives a verdict *empty*, *rigid* or *undecided* for this pattern. If it is rigid, Section 5 applies to each of its shapes.

**Lemma 13.** Suppose S is a set as in r(i), and Q ⊂ S has pattern q_i. A column whose seven-point pattern is empty, or is rigid with M ≤ 12 for each of its real shapes, is not the column of a point of S∖Q.

*Proof.* If x ∈ S∖Q has this column, then the exact pattern of Q ∪ {x} is the pattern in question, since colours are equal in it if and only if the distances are. By Lemma 4, for seven points, it is not empty. If it is rigid, then Q ∪ {x} has one of the listed shapes, and Lemma 9 gives |S| ≤ 12, but |S| = 13. ∎

So r(i) follows if the search from q_i, started with the remaining columns only, finds no colouring. Two columns that are exchanged by a symmetry of q_i, that is, by a permutation of the six points which preserves q_i, give the same pattern of seven points. One of them is judged and the verdict is used for both.

**Claim C4.** For every i = 1, …, N the search ends without a colouring; at 57 positions the columns were first reduced by Lemma 13 (60,321 patterns of seven points judged).

## 8. Proof of Theorem 1

The lower bound is in Section 1. Let S be a tame set with 13 points. By Claims C1 to C3 and Corollary 10 all its six-point patterns are in L. By Claim C4 and Lemmas 12 and 13, r(i) holds for every i. This contradicts Lemma 11. A set of more than 13 points contains 13 points. So f₂(4) ≤ 13. ∎

## 9. What is computer-assisted, and what is trusted

**By hand:** Lemmas 3 to 9 and 11 to 13, Lemma 2 and Corollary 10 given the claims, and the reduction of the theorem to the claims.

**By computer:** Claims C1 to C4.

The programs are in the folder `verify`. "Second program" means one that was written separately; these are not part of the folder.

| claim | content | programs | what the output must show | independent check |
|---|---|---|---|---|
| C1 | the 1,150 patterns of five points and the lists of Lemma 3 | `fives.py`, `sixes.cpp` | 502 and 648 patterns of five points; 5,601, 216,631, 314,132 and 25,068 patterns of six points | a second program gave equal lists |
| C2, fives | 284 patterns of five points not realised | `core.py`, `fives.py` | 245 of 502 and 39 of 648 not realised | a second program with another set of unknowns, for all 284 |
| C2, sixes | verdicts | `core.py`, `judge.py` with `data/verdicts.txt.xz` | every verdict *empty* or *rigid* is found again, one line for each pattern | **one program**, run twice; a second program (unknown squared distances in place of coordinates) for a sample of 540 patterns; a numerical search for solutions of 850 patterns called empty found none |
| C3 | extension of the rigid shapes | `shapes.py`, `grow.cpp`, `judge.py` | every rigid pattern is treated (`judge.py` stops if the number of shapes treated is not the number written; `join.py` compares the totals of each piece); every shape outside K has M ≤ 12 | **one program** with certified enclosures; a second program in floating point treated all shapes except those of 25 patterns, which it could not place, and found no extension to more than 12 points where there is no free curve |
| C4 | search | `search.cpp`, `join.py` | each of the N positions of the list is closed; every result file names the number of points, 13, and a check sum of the ordered list | **one program** for most positions; two other programs closed 46 and 15 positions of samples, and on 42,582 small random problems the program agreed with a plain enumeration |
| C4, sevens | reduction of the columns | `sevens.py`, with the programs of C2 and C3 | as C2 and C3; every remaining column is searched | **one program** |

**Nature of the arithmetic.** C1 and C4 use integers only. C2 is exact over ℚ; real roots are isolated with certified balls. C3 uses balls with a 113-bit midpoint and outward rounded radius; decisions about equal and parallel lines and about tangency at points of Q are exact.

**Tests.** The three tame sets of 12 points known to us were used as follows. Each of 83 rigid six-point patterns and 58 rigid seven-point patterns taken from them is extended by the program to 12 points. If the patterns of one of the sets are put in front of the list, the search finds the set for 12 points and nothing for 13. If one of the nine circles of Section 5 is left out on purpose, some shapes are extended to fewer than 12 points, so the error is noticed. These are tests and not proofs.

**The claims with the weakest support** are C2 and C4. In C2 the completeness of the list of solutions rests on the Gröbner bases computed by Singular; each listed solution is verified exactly, but a missed one would not be noticed. In C4 the hardest positions were closed by one program only. A wrong verdict *empty* or *rigid* or a wrongly closed position would invalidate the proof. A pattern that is wrongly left undecided would not.

**Trusted without proof:** Singular (Gröbner bases, factorising Gröbner bases, saturation); python-flint/FLINT (linear algebra over ℚ, factorisation, certified roots, ball arithmetic); the Python interpreter and the GNU C++ compiler; IEEE double precision and the 128-bit arithmetic of libquadmath, whose basic operations and square root are assumed exact within the error allowed by the programs.

**Limits.** No human expert has read or checked this proof, and no human has checked the programs line by line. No part of it has been formalised in a proof assistant. The computation took about 35 hours on one processor core.

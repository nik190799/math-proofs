# Point sets with a rotation symmetry and no five points with ten different distances

## 1. The theorem

All point sets are finite sets of different points of the Euclidean plane. A set is *rainbow* if all distances between its points are different. It is *5-free* if it has no rainbow subset of five points; in other words, if among any five of its points two of the ten distances are equal. f₂(5) is the least number m such that any m points of the plane contain five points whose ten distances are all different.

**Theorem 1** (computer-assisted). Let S be a 5-free set that is mapped to itself by a rotation of order k ≥ 5. Then |S| ≤ 25. Equality holds only, up to similarity, for two regular 12-gons with the same centre and with radii 1 and 2 sin 15° = 0.5176…, turned against each other by 15°, together with their centre.

**Theorem 2** (computer-assisted). For k ≥ 5 let M(k) be the largest size of a 5-free set that is mapped to itself by a rotation of order k. Then

| k | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 to 20 | 21 and more |
|---|---|---|---|---|---|---|---|---|---|---|
| M(k) | 21 | 25 | 15 | 17 | 19 | 21 | 12 | 25 | k + 1 | 1 |

A set with the symmetry of a regular k-gon, reflections included, is in particular mapped to itself by a rotation of order k. So both theorems cover it as well.

The 25 points of Theorem 1 show that f₂(5) ≥ 26. For sets without any symmetry only a much weaker bound is known: a 5-free set has at most 121 points, that is f₂(5) ≤ 122, see [five-122.md](../five-122/five-122.md). Theorem 1 does not improve this bound. It says that a 5-free set with more than 25 points, if there is one, has no rotation symmetry of order 5 or more. Nothing is proved here about rotations of order 2, 3 and 4 (Section 8).

## 2. Rings

Let S be mapped to itself by a rotation of order k about the point O. We use complex numbers with O = 0, and w = cos(2π/k) + i sin(2π/k). The set S without O is a union of *rings*: a ring is the set of the k points Z, Zw, …, Zwᵏ⁻¹ with Z ≠ 0, that is, a regular k-gon with centre O. So |S| is k times the number of rings, plus 1 if O belongs to S. Subsets of 5-free sets are 5-free.

We describe a ring by one of its points Z. The *radius* of the ring is |Z|. Its angle matters only modulo 360°/k. The symmetry axes of the ring Z have the directions of Z turned by multiples of 180°/k.

**Lemma 1.** The sets in this list are 5-free, and so M(k) is at least the number in Theorem 2.

- k = 6 and k = 12: two 12-gons of radii 1 and 2 sin 15°, turned by 15°, and the centre (25 points).
- k = 5 and k = 10: two 10-gons of radii 1 and 2, turned by 18°, and the centre (21 points).
- k = 7, 8, 9: two k-gons of radii 1 and 2 with the same directions, and the centre (2k + 1 points).
- k = 11 and k = 13 to 20: the k-gon and its centre (k + 1 points).

*Proof.* The program `examples.py` looks at all subsets of five points. The points are represented exactly, as integer combinations of powers of a root of unity. For the 12-gons this is possible because 1 − t with t = cos 30° + i sin 30° has the absolute value 2 sin 15° and the direction −75°, which is 15° modulo 30°. ∎

For k ≥ 21, M(k) ≥ 1 because of the set {O}. The rest of the text proves the upper bounds and the statement about equality. In the following sections "5-free" for some rings means: the union of these rings is 5-free.

## 3. One ring: k ≤ 20

**Proposition 3.** A regular k-gon with k ≥ 21 is not 5-free.

*Proof.* Number the points 0, 1, …, k − 1. The distance of i and j depends only on the step min(|i − j|, k − |i − j|), and different steps give different distances. For k ≥ 22 take the points 0, 1, 4, 9, 11. Their differences are 1, 4, 9, 11, 3, 8, 10, 5, 7, 2. They are all different and at most 11 ≤ k/2, so they are ten different steps. For k = 21 take 0, 1, 4, 14, 16. The ten steps are 1, 4, 7, 5, 3, 8, 6, 10, 9, 2. ∎

So M(k) = 1 for k ≥ 21, and from now on 5 ≤ k ≤ 20. One ring and the centre have k + 1 points.

## 4. Two rings: impossible for k = 11 and 13 ≤ k ≤ 20

**Proposition 4** (computer-assisted). For k = 11 and for 13 ≤ k ≤ 20 two different rings are never 5-free.

With Proposition 3 this gives M(k) = k + 1 for these k.

*Proof.* We may assume that the rings are 1 and z = x + iy. Put u = x² + y². The squared distances between points of the two rings are

- u + 1 − 2 Re(z wᵈ) for the points wⁱ and z wʲ, where d = j − i,
- 2 − 2 cos(2πa/k) and u(2 − 2 cos(2πb/k)) inside the rings.

All of them are linear in 1, u, x, y. So the equality of two of them is the equation of a plane in the space of the coordinates (u, x, y), and a given z lies on the paraboloid u = x² + y². Two different planes that are not parallel meet in a line, and the line meets the paraboloid in at most two points. Parallel planes have no common point. Two different distances inside the ring 1 are never equal, and two different distances inside the ring z are equal only for z = 0.

The program `two.py` takes a set W₀ of five points that is rainbow for general z. If z is 5-free, then one of the 45 equalities between the ten distances of W₀ holds. For each of these equalities, let E be the set of all equalities with the same plane. The program looks for a set W₁ of five points that is rainbow for general z, such that no equality of E occurs among its ten distances. Then z also satisfies one of the 45 equalities of W₁, whose plane is different. For each of the first 45 equalities this gives at most 90 points z. If there were no set W₁, a whole curve of solutions could exist; for the k of the proposition this does not happen. Finally each of the finitely many points z is tested. It is excluded only if some five points have ten squared distances that are apart by more than 10⁻⁷ times 1 + u. All points z with z ≠ 0 that do not give the ring 1 itself are excluded.

The numbers are computed as balls with 600 digits. The program must decide whether certain numbers are zero. These numbers are polynomials with small integer coefficients in 2cos(2πj/k) and 2sin(2πj/k). They are algebraic integers of degree at most 20, and all their conjugates are smaller than 10¹⁶. So they are zero or larger than 10⁻³²⁰ in absolute value. The program calls a number zero if the ball contains 0 and lies below 10⁻⁴⁰⁰. Points z with |z| below this size, and points that agree with a point of the ring 1 up to 10⁻¹², are left out by `two.py`. The second program of Section 9 treats all z, also those near O and near the ring 1, and finds no 5-free z there. ∎

*Remark.* The same program gives the following lists for the other k ≥ 8; they are not used in the proof. For k = 8 and 9 two rings are 5-free if and only if they have the same symmetry axes. For k = 10 they are 5-free if they are turned by 18° (any radii), or if they have the same directions and the ratio of the radii is g or g², where g = (1 + √5)/2. For k = 12 the only ratio is 2 sin 15°, and the turn is 15°. For k = 5, 6 and 7 two rings are always 5-free.

## 5. Three rings: impossible for k = 7, 8, 9, 10

**Proposition 5** (computer-assisted). For k = 7, 8, 9, 10 three different rings are never 5-free.

So S has at most two rings, and M(k) = 2k + 1 for these k.

### 5.1 The method

Scale and turn the three rings so that they are A = 1, B, C with 1 ≥ |B| ≥ |C| and so that the angles of B and C are at most 180°/k in absolute value. There are four real parameters, the coordinates of B and C. The program `box.cpp` cuts a box of parameters into smaller and smaller boxes. Apart from boxes outside the range of the chart or in a part left to another chart, a box is thrown away only if there is one set of five points whose ten distances are different everywhere in the box. The squared distances are polynomials in the parameters. To see that two of them are different in a box, the program expands their difference at the centre of the box, and bounds all terms except the constant one. If nothing is left, the box contains no 5-free triple.

This cannot work near parameters where two rings coincide or where a ring shrinks to O, because there some distances become equal or zero. We call a configuration *honest* if the rings are different and different from O. Near the dishonest limits we use other parameters, such that one parameter s measures the distance from the limit. Then the differences that vanish in the limit are divided by s. This is allowed because s ≠ 0 for honest configurations, and the quotient is again a polynomial. A parameter is used as such a *factor* only if it cannot vanish for an honest configuration. For example, the difference of two radii is never used as a factor, because rings with equal radii are honest.

Whether a division is exact is decided in double precision: coefficients below 10⁻¹⁰ are taken as zero, and the program stops with an error if there is a coefficient between 10⁻¹⁰ and 10⁻⁶. The coefficients are algebraic integers of degree at most 6 whose conjugates are smaller than 16, so they are zero or larger than 16⁻⁵ > 9·10⁻⁷; the decision is correct. Before each chart, the program also compares all distance polynomials at 40 random points with the true distances, and each difference with the product of the quotient and the factors.

### 5.2 The charts

A system of parameters together with its range is called a *chart*. Let D = 0.04 and D₁ = 0.1. "X is within r of Y" means here that both coordinates of X − Y are at most r in absolute value, where X is the point of its ring nearest to Y. The charts are the following; in brackets is their number.

1. *Nothing near* (1). The four coordinates of B and C. The boxes where B − 1, C − 1, C, C − B or C − w^(±1)B has both coordinates at most D are left out.
2. *C near B* (2). C = B + s(1, m) or C = B + s(m, 1) with |m| ≤ 1. Here C was within D of a point wʲB with j ∈ {0, 1, −1}, and had to be turned by w⁻ʲ to come next to B. So only the Euclidean bound |C − B| ≤ √2·D is known, and the chart has |s| ≤ 1.5 D and the condition |C − B|² ≤ 2D² + 10⁻⁵. Left out are the cases that B is within D₁ of 1 (case 7) or of 0 (case 6).
3. *C near O* (3). C = s(1, m). Left out are the cases that B is within D₁ of 1 (case 5) or of 0 (case 6), and that |1 − |B|²| ≤ D. In this last case the three rings are turned so that A = (1, −t), B = (1 − e)(1, t), C = s(1, m), with |t| ≤ tan(90°/k). Since |C| ≤ D/cos 30° < 0.0462 and the scaling factor is at most 1.036, we have s ≤ 0.048; and 1 − e ≥ √0.96 gives e ≤ 0.0203. The two charts e = sc and s = ec with 0 ≤ c ≤ 1 cover the range up to 0.054. The value e = 0 is honest, so in the first of them c is not a factor. Parameters with |t| ≤ D₁/3 may be left out, because then B is within D₁ of 1.
4. *One of B, C near 1* (2). Call it X, and the other one Y. X = 1 + s(1, m) or 1 + s(m, 1) with |s| ≤ D. Left out are the cases that Y is within D₁ of 1 (case 7) or of 0 (case 5).
5. *X within D₁ of 1 and Y within D₁ of 0* (6). If the real part of X − 1 dominates, X = 1 + s(1, m), Y = y(1, b), with the two charts s = yc and y = sc. If the imaginary part dominates, the rings are turned so that A = (1, −t), X = (1 − th)(1, t), Y = y(1, b) with t ≠ 0. Here |t| ≤ 0.0554, |h| ≤ 2.01 and y ≤ 0.116. The charts are t = yc and y = tc, with the ranges |t| ≤ 0.1, |h| ≤ 2.5 and y ≤ 0.13. In the second one the part with |c| ≤ D and |h| ≤ D is replaced by the two charts h = cr and c = hr.
6. *B within D₁ of 0* (4). B = a(1, b), C = a(c, d) with |(c, d)| ≤ |(1, b)|, and a is a factor. If (c, d) is near 0, or near wʲ(1, b), the distance from this limit becomes one more factor. The ranges are as in case 2, with a times the lengths.
7. *All three near each other* (6). Name the rings so that P₁, P₂ have the greatest distance and P₃ is nearer to P₁ than to P₂, and scale to P₁ = 1. Then |P₂ − P₁| ≤ 0.233. P₂ = 1 + s(1, m) or 1 + s(m, 1) with |s| ≤ 0.238, and P₃ = 1 + s(c, d) with |c|, |d| ≤ 1.42. If (c, d) is near 0, the distance from this limit becomes one more factor. The boxes where (c, d) is within D of (1, m) or (m, 1), that is, where P₃ is next to P₂, are left out: there P₃ would be nearer to P₂ than to P₁.

Every honest triple is in one of these 24 charts: start with case 1, and go to the case that describes what is near. The bounds given above follow from D, D₁ and the fact that the angles of B and C are at most 180°/k ≤ 30°.

For k = 7, 8, 9, 10 the program `charts.py` finds that all 24 charts are empty. The numbers of boxes are 189,208, 34,074, 27,650 and 16,056. This proves Proposition 5. ∎

## 6. The case k = 6

**Proposition 6** (computer-assisted). For k = 6 a 5-free set has at most four rings. If it has four rings, they form the two 12-gons of Theorem 1.

So M(6) = 25, with equality only for the set of Theorem 1. A rotation of order 12 contains one of order 6, so the same holds for k = 12. Since M(k) < 25 for all other k ≥ 5, this proves the statement about equality in Theorem 1.

*Proof.* We use the 24 charts of Section 5 again. Now some of them are not empty. In the first chart the program cuts down to boxes of half-width 10⁻⁵; the boxes that are left lie in 24 small groups. These 24 triples A = 1, B, C are the *list L*. Up to reflections and the choice of the points in the rings they are nine; we give radius and angle of B and C:

- 0.8660 at 30° and 0.5 at 0°;
- 0.6271 at 30° and 0.2032 at 30°;
- 0.7420 at 12.37° and 0.3178 at 30°;
- 0.6604 at 0° and 0.4929 at 30°;
- 0.4716 at 30° and 0.4280 at 0°;
- 1 at 30° and 0.5176 at 15°;
- 1 at 20° and 1 at −20°;
- 0.7071 at 15° and 0.7071 at −15°;
- 0.5176 at 15° and 0.5176 at −15°.

In L the smallest ratio of two radii |C|/|A| is 0.203. Two rings of a triple of L have distance at least 0.236, if the largest radius is 1. In the other charts all boxes that are left belong to one of two kinds; the program checks this for each box with interval arithmetic:

- *type α*: one ring is within distance 0.15 of A, and the other one has radius at most 0.15 (case 5);
- *type β*: C has distance at most 0.06 from B, and B has distance at most 0.02 from A/2 (case 2).

So each 5-free triple is in L (up to the size of the small groups), or of type α, or of type β. It is not claimed that triples of type α or β exist.

*Four rings contain no triple of type α.* Suppose that A, X, Y is such a triple, with A the largest ring, X near A and Y small, and that Z is a fourth ring. In the triple A, Y, Z the ring Y has at most 0.15 of the largest radius. So this triple is not in L and not of type β. Hence it is of type α with the small ring Y, and Z is near A, within 0.15 times the larger of the two radii. So X and Z are both near A. The triple A, X, Z then contains two rings whose distance is at most 0.18 of the largest radius, so it is not in L. All its radii are within 20 % of the radius of A, so it is not of type α and not of type β. This is a contradiction.

*Four rings contain no triple of type β.* Suppose that A, B, C is such a triple, B and C near A/2, and that Z is a fourth ring. In the triple B, C, Z the rings B and C have a distance of at most 0.13 times the largest radius. So this triple is not in L, and we have just excluded type α. So it is of type β, and Z is near 2B or 2C. Hence Z has distance at most 0.21 from A, if A has radius 1. The triple A, Z, B then contains two rings that are too near to each other for L, while B has about half their radius. So it is not of type α, and not of type β, where the two rings near each other are the small ones. This is a contradiction.

So for four or more rings all triples are in L. Let A = 1 be the largest ring. The other rings are then among the 18 positions that occur in L, and any two of them occur together in a triple of L. These positions are at least 0.021 apart, while the program treats positions as equal up to 10⁻³. `charts.py` goes through all possibilities. There is exactly one possibility for three further rings, namely 1 at 30° and 0.5176 at 15° and −15°. There is none for four further rings. So S has at most four rings.

If S has four rings, then the triple A, B, C is within 3·10⁻⁴ of the exact triple V₀ = (1, 1 at 30°, 2 sin 15° at 15°). Four more charts show that V₀ is isolated: the four parameters are written as v = V₀ + s·(w₁, w₂, w₃, w₄), where one of the wᵢ is 1, the others are at most 1 in absolute value, and |s| ≤ 0.01. The factor s vanishes only for V₀ itself. These charts are empty. (Here the coefficients of the differences, multiplied by 4, are algebraic integers in the field of √3, so that the zero decisions are again correct.) So the triple is equal to V₀. By reflection the same holds for the fourth ring. The four rings are the two 12-gons. ∎

## 7. The case k = 5

**Proposition 7** (computer-assisted). Five different regular pentagons with a common centre are never 5-free.

So S has at most four rings, and M(5) = 21.

### 7.1 Classes

The *class* of a pentagon Z is its angle modulo 36°. Two pentagons are in the same class if and only if they have the same symmetry axes. If the axes of a class contain the real line, its pentagons are given by real numbers x ≠ 0, where −x is the pentagon x turned by 36°. Two pentagons x and −x form a regular 10-gon.

Five pentagons are distributed over the classes in one of these ways: 5; 4+1, 3+2, 3+1+1; 2+2+1, 2+1+1+1, 1+1+1+1+1. So Proposition 7 follows from three statements.

- **A.** Five different pentagons of one class are not 5-free.
- **B.** Three different pentagons of one class and one pentagon of another class are not 5-free. This excludes 4+1, 3+2 and 3+1+1.
- **D.** Four different pentagons X₁, X₂, Y, Z are not 5-free if Y, Z, X₁ are in three different classes and Y, Z, X₂ are in three different classes. In the last three distributions there are such pentagons: take Y and Z from two classes, and X₁, X₂ from the rest, such that neither is in the class of Y or Z. (In 2+2+1, Y is the single pentagon, Z is in one of the pairs, and X₁, X₂ are the other pair.)

In this section a configuration is honest if its pentagons are different, different from O, and distributed over the classes as stated.

### 7.2 Sorted charts

In each of the three cases the configuration is described by certain numbers that are not negative: the gaps between neighbouring points on an axis, and heights over this axis. We sort these numbers by size and scale the largest one to 1. Then they are 1, a, ab, abc, … with a, b, c, … between 0 and 1. For each order of the numbers there is one chart. So the charts cover everything, and the dishonest limits are included. A parameter is used as a factor only if the numbers that vanish with it cannot all vanish for an honest configuration.

- *Case A.* The five pentagons are real numbers x₁ < … < x₅. After multiplication with −1, if necessary, at most two of them are negative. The numbers are the five gaps of the set {0, x₁, …, x₅}. They are all positive. There are 3·120 = 360 charts.
- *Case B.* The three pentagons of one class are real numbers X₁, X₂, X₃. By a rotation by a multiple of 36° and a reflection the fourth one is Y = (y, q) with 0 < q ≤ y tan 18°. The numbers are the four gaps of {0, X₁, X₂, X₃, y} and the height q. There are 10·120 = 1200 charts, because 0 stands left of y. A gap between y and one of the Xᵢ may be zero. If such gaps are last in the order, the corresponding parameters are not factors, with one exception: if the two gaps on both sides of y are the last ones, their sum is the difference of two Xᵢ and not zero, so the larger one is not zero.
- *Case D, three pentagons of three classes.* The three classes divide the circle of length 36° into three arcs. The largest arc is at least 12°. We take the pentagon A whose class lies between the two smaller arcs as axis, A = (r, 0). The others are B = ±(b, h) and C = ±(c, −h′) with b, c, h, h′ > 0. Their angles against the axis are at most 24°, and so is their sum. By reflection we may assume b ≤ c. The numbers are the three gaps of {0, r, b, c} and the heights h and h′. There are 3·120·4 = 1440 charts. The gaps between r, b and c may be zero; if they are last in the order, their parameters are not factors. The conditions on the angles are used in the form h ≤ b·tan 24°, h′ ≤ c·tan 24° and tan β + tan γ ≤ tan 24°, which hold whenever β + γ ≤ 24°.

One part of case D has its own charts: the smallest projection r, b or c is at most 0.08 times the gap to the next one, which is the largest of the five numbers, and the squared radii of the other two pentagons differ by at most 0.08 in this scale. Then the smallest pentagon has at most 0.0876 of the radius of the others, and the ratio of the radii of the others is at most √1.08 < 1.04. This *tube* is covered by ten charts of its own. They use the small radius, the ratio 1 + h of the two other radii, the tangent of half the angle between these two pentagons, and the tangent of half the direction of the small one. The value h = 0 is honest, so h is not used as a factor.

At a few points P of the charts so many distances coincide that the factors are not sufficient. Then the surroundings of P are left out and treated in new charts: the parameters are P + s·w, where one of the coordinates of w is ±1 and the others are at most 1 in absolute value. The additional factor s is allowed, because P itself is not honest. This is done

- in 8 charts of case A, for two points each: one or two 10-gons of the class, with all other rings shrunk to O;
- in 6 charts of case B, for one point each: a 10-gon, or two pentagons of equal radius turned by 18°, with all other rings shrunk to O;
- in case D for 30 pairs of a chart and a point: two or three pentagons that come together in one point, or two of the three classes becoming equal.

### 7.3 Results

*Case A.* All charts are empty (46,666 boxes). *Case B.* All charts are empty (135,351 boxes). This proves the statements A and B.

*Case D.* The charts of the tube and the charts at the points P are empty. In the other charts 108 boxes of size 3·10⁻⁶ are left. Up to similarity and reflection they are 56 small boxes. We call them the *list T*. So each 5-free triple of pentagons of three classes is in one of the boxes of T. The proof does not use that there really is a 5-free triple in each box. In the boxes of T two pentagons always have distance at least 0.061, if the largest radius is 1.

*Gluing.* Let X₁, X₂, Y, Z be as in statement D, and suppose that they are 5-free. Then Y, Z, X₁ and Y, Z, X₂ are both in T. So we put together any two triples of T, also reflected and with the pentagons in any order, whose first two pentagons agree. Pairs are treated as equal if their positions agree up to 4·10⁻³; the error of the boxes is much smaller. This gives two cases.

- X₂ is not within 2 % of X₁. The program finds 4,208 such combinations of boxes (many of them are the same up to similarity). In each of them there are five points whose ten squared distances are apart by more than 0.03, if the largest radius is 1. For the error of the boxes, 4.4·10⁻⁴ would be enough.
- X₂ is within 2 % of X₁. If X₁ and X₂ were in different classes, then X₁, X₂, Y would be a 5-free triple of three classes and hence in T, which is impossible because of the distance 0.061. So they are in the same class, and X₂ = X₁(1 + e) with a real number e ≠ 0. For each of the 56 triples and each of its three pentagons, which is doubled, there is one chart around this configuration, with the factor e. The position may vary by 0.002, and |e| ≤ 0.03. These 168 charts are empty.

This proves statement D, and Proposition 7. ∎

*Zero decisions.* Without other constants the coefficients of the differences are small integer combinations of 1, 2cos 72°j and 2 sin 72°j, as in Section 5. In the charts of the tube and in those at the points P, other constants occur: sines, cosines and tangents of multiples of 9° and 18°, √5, and the ratios of the radii for which certain two distances of two pentagons of one class are equal. In the 168 charts for doubled pentagons the constants are decimal fractions. For all these charts the program repeats all differences and divisions with 70 digits. Each coefficient is smaller than 10⁻⁵⁵ or larger than 10⁻⁶ in absolute value, in agreement with the decisions of `box.cpp`.

## 8. What is not proved: k = 2, 3, 4

For rotations of order 2, 3 and 4 the question stays open. A 5-free set with 26 points and such a symmetry would have at least 13 rings of two points, or 9 rings of three points, or 7 rings of four points. For these k two rings are always 5-free, and there are many more parameters. So there is no short list of triples from which one could start, and the method of this text does not reach these cases.

## 9. What has been checked

The proof depends on computer programs. They are in the folder `verify`. All boxes are treated in ordinary double precision. The rounding errors are covered by fixed margins (10⁻¹¹ or 10⁻¹² for numbers of moderate size), which are much larger than the errors to be expected. The programs do not use directed rounding, so this is not a formally guaranteed interval arithmetic.

| part | first program | second check |
|---|---|---|
| Lemma 1 | `examples.py`, exact | none |
| Proposition 3 | proof in the text | `two.py`, for k = 21 and 22 only |
| Proposition 4 | `two.py`, 600 digits | `two_2.cpp`, subdivision, all z |
| Proposition 5 | `charts.py`, `box.cpp` | `check.cpp`, in radii and angles, with ratios of radii down to e⁻³ and rings at least 0.04 apart (relative to the larger radius) |
| Section 6, list L | the same | `check.cpp`, rings at least 0.15 apart: the same 24 triples |
| Section 6, four rings | `charts.py` | `glue.py`: of all ways to glue two triples of L only the two 12-gons remain |
| Section 7, case A | `k5.py`, `box.cpp` | `check.cpp`, complete, with exact coefficients; `tri.cpp` away from the limits |
| Section 7, case B | the same | `tri.cpp`, ratios at least 0.015, rings at least 0.008 apart, classes at least 0.1° apart; `check.cpp` in a smaller range |
| Section 7, list T | the same | `tri.cpp`, same range as in case B, and `check.cpp` in a smaller range: nothing outside T |
| Section 7, gluing | `k5.py` | `glue.py` |

**What rests on one program only.** The second checks do not reach the surroundings of the dishonest limits: rings that are very near to each other, very small rings, and classes that are almost equal. In Propositions 5 to 7, apart from case A, these regions are covered only by `box.cpp` with the charts of `charts.py` and `k5.py`. The statement in Section 6 that V₀ is isolated also rests on this program only. So this text does not contain two independent proofs.

**Do the charts cover everything?** An empty chart says nothing about a region that lies in no chart. That every configuration lies in a chart is argued in the text, and it is also tested with random configurations; such a test is not a proof.

- For k = 6 to 10, `cover.py` takes 2 million random honest triples for each k, with gaps between 10⁻⁹ and 1. All of them lie in a chart. For each chart some triples lie in no other chart, so the loss of a chart would be noticed.
- For k = 5, one test inside `k5.py` concerns the sorted charts only. The separate program `cover5.py` tests the sorted charts, the charts at the points P and the tube, with its own formulas. It also takes random zeros of the factors, and each of them belongs to a dishonest configuration. The random configurations meet all 360 charts of case A, but only about 750 of the 1200 charts of case B and about 630 of the 1440 charts of case D. The others are probably excluded by the conditions on the heights; this has not been proved, and it is not needed, because all charts are run.
- The list of all 3,872 chart runs is compared with the file `expected_charts.txt`.

**The 56 boxes of T.** Numerically, `tri.cpp` finds in each of them a triple in which no five points have ten different distances, up to an accuracy of 10⁻⁹. So T is probably a list of 56 true 5-free triples. This is a numerical observation and is not needed in the proof.

**Planted errors.** `run_all.sh` also runs seven tests in which something is wrong on purpose: two charts left out, one range too small, a wrong sign in a distance, one family of charts at the points P left out, a part of the tube left out, and one triple deleted from T. Each of them must be noticed. In addition 300,000 random sets of five pentagons, many of them close to the limits, are tested with 33 digits; each contains five points with ten different distances.

Trusted without proof are Python, numpy, python-flint, the C++ compiler and its libraries.

To repeat the whole computation: `bash verify/run_all.sh [OUTDIR] [J]`, where OUTDIR is an empty or new folder for the output and J is the number of processes, 4 if nothing is given. This needs g++ and Python 3 with numpy and python-flint, and takes about 5 minutes on 4 cores. The last line must begin with `CLOSED`.

No human expert has read this proof, and it has not been formalised in a proof assistant. Worked out with the help of an AI assistant.

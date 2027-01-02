# Every 122 points of the plane contain five with ten different distances

## 1. The theorem

All point sets are finite sets of different points of the Euclidean plane. A set is *good* if all its distances are different. It is *5-free* if it has no good subset of five points; in other words, if among any five of its points two of the ten distances are equal. f₂(5) is the least number m such that any m points of the plane contain five points whose ten distances are all different.

**Theorem 1** (computer-assisted). f₂(5) ≤ 122. In other words: a 5-free set has at most 121 points.

A *chain* is a finite set of points such that, after a suitable rotation of the plane, any two of its points differ in both coordinates and the one further to the right is also the higher one.

**Theorem 2** (computer-assisted). A 5-free chain has at most 11 points. This is the best possible bound: 0, 1, …, 10 on a line is a 5-free chain.

Theorem 1 improves the bound f₂(5) ≤ 130 of [five-130.md](../five-130/five-130.md). The proof here is different, much shorter, and uses nothing from that text. The best known lower bound is f₂(5) ≥ 26, see [all-n.md](../all-n.md).

*The example.* Suppose that five of the points 0, 1, …, 10 have ten different distances. These are then the numbers 1, …, 10, so the largest distance is 10 and the four gaps between neighbouring points are different with sum 10. The gaps are 1, 2, 3 and 4. The gap 1 cannot stand next to 2 or 3, because 1 + 2 = 3 and 1 + 3 = 4 are gaps. So it stands at one end, next to 4, and the gaps 2 and 3 are neighbours. But 1 + 4 = 2 + 3, a contradiction. So the set 0, 1, …, 10 is 5-free.

## 2. From chains to all sets

**Lemma 1.** If every 5-free chain has at most L points, then every 5-free set has at most L² points.

*Proof.* Let S be a 5-free set. Rotate the plane so that no two points of S have the same x-coordinate or the same y-coordinate. Write p < q if q lies to the right of p and above p. This is a partial order on S. A totally ordered subset is a chain. A subset without comparable pairs is a chain too: of any two of its points, the one further to the right is the lower one, and after a rotation by 90° it is the higher one. Subsets of S are 5-free, so totally ordered subsets and subsets without comparable pairs have at most L points. Give every p in S the number of points in a longest totally ordered subset with largest element p. This is one of the numbers 1, …, L. Two points with the same number are not comparable, so each number occurs at most L times. Hence |S| ≤ L². ∎

Theorem 1 follows from Theorem 2 and Lemma 1, because 11² = 121.

## 3. Distances in a chain

Let P₀, P₁, …, P₍ₘ₋₁₎ be the points of a chain from left to right, and vᵢ = Pᵢ₊₁ − Pᵢ the *steps*. Both coordinates of every step are positive (in the rotated plane), so vₐ·v_b > 0 for all a and b: the steps make angles of less than 90° with each other. We write ij for the distance of Pᵢ and Pⱼ, i < j, and also for the interval [i, j]. Since

(ij)² = Σ vₐ·v_b, the sum over all a and b with i ≤ a, b < j,

and all terms are positive, we have

**Lemma 2.** If the interval ij is contained in the interval kl and different from it, then ij < kl. ∎

Now suppose that there is a 5-free chain with 12 points. Its 66 distances are ordered by size, with ties. This order has the following properties.

- (O1) It is a total preorder: of two intervals the first is smaller, or larger, or they are equal; and the order is transitive.
- (O2) A larger interval, in the sense of inclusion, has a larger distance (Lemma 2).
- (O3) For any five points i < j < k < l < m, two of the ten distances are equal.

These properties do not exclude 12 points. We need in addition that certain combinations of equal distances are impossible in the plane. A *pattern* is a list of equalities between distances of a chain of five, six or seven points P₀, P₁, …

**Proposition 3** (computer-assisted). In no chain do all equalities of one of the following 16 patterns hold.

| no. | equalities | proof |
|---|---|---|
| 2 | 01=12 03=24 12=23 12=34 | certificates |
| 4 | 01=12 01=23 02=25 03=14 23=45 | Section 4.4 |
| 6 | 01=12 01=23 03=35 04=15 12=34 | Section 4.3 |
| 12 | 01=12 02=13 02=24 03=15 12=45 23=34 | certificates |
| 15 | 01=12 02=24 03=14 03=35 12=23 23=45 | certificates |
| 18 | 01=12 02=25 04=15 12=23 12=34 | certificates |
| 22 | 01=12 04=35 12=45 13=34 | certificates |
| 23 | 01=13 01=24 01=45 03=15 12=23 14=35 23=34 | certificates |
| 24 | 01=13 01=24 02=15 12=45 23=45 | certificates |
| 27 | 01=13 02=25 04=15 12=34 13=24 23=34 | certificates |
| 28 | 01=14 03=25 12=23 12=34 23=45 | certificates |
| 32 | 01=23 01=45 03=35 12=23 12=34 | certificates |
| 33 | 01=23 02=13 02=24 04=15 12=23 23=35 | certificates |
| 34 | 01=23 02=24 03=15 12=45 13=34 | certificates, and Section 4.5 |
| 39 | 01=45 02=13 03=14 04=25 12=23 13=24 | certificates, two cases |
| 43 | 01=34 01=45 01=56 04=16 13=26 24=35 25=36 35=46 | Section 4.6 |

(The numbers are only names.) Every subset of a chain is a chain. A chain read from right to left is again a chain, after a rotation by 180°, and the interval ij of k points becomes (k−1−j)(k−1−i). So we have a fourth property:

- (O4) For every choice of 5, 6 or 7 points of the chain, in the given order or read backwards, not all equalities of a pattern hold.

**Proposition 4** (computer). There is no order of the 66 intervals of 12 points with the properties (O1) to (O4).

Propositions 3 and 4 prove Theorem 2. They are proved in Sections 4 and 5.

## 4. The patterns are impossible

### 4.1 Certificates

Let a pattern with n steps v₀, …, v₍ₙ₋₁₎ be given (n = 4 or 5). Suppose that a chain satisfies its equalities. Arrange the steps by angle, v_σ(0), v_σ(1), …, v_σ(n−1); if several steps have the same direction, choose any order of them. A reflection of the plane in the line x = y maps the chain to a chain with the same distances and reverses the order of the angles. So it is enough to treat one of every two opposite orders σ, that is n!/2 orders.

Rotate the plane so that v_σ(0) points in the direction of the positive x-axis. The other steps then have angles from 0° to less than 90°. So

v_σ(j) = r_σ(j)·(1, s₁ + s₂ + … + sⱼ) with all rᵢ > 0 and all sⱼ ≥ 0.

Steps with the same direction correspond to sⱼ = 0. Every equality ij = kl becomes an equation Q(r, s) = 0, where Q = (ij)² − (kl)² is a polynomial with integer coefficients in the 2n − 1 variables rᵢ and sⱼ.

A *certificate* for the pattern and the order σ is a list of polynomials h_e(r, s) with integer coefficients, one for each equality e, such that the polynomial P = Σ h_e·Q_e has no negative coefficient and has a positive coefficient at some monomial that contains no variable sⱼ. Such a P is positive for all rᵢ > 0, sⱼ ≥ 0. But P = 0 if all equalities hold. So a certificate proves that the pattern does not occur with the order σ.

The file `verify/certificates.jsonl.xz` contains 848 certificates. They cover all orders, up to reversal, of the patterns marked "certificates" in the table, with one exception: the order of pattern 34 that is treated in Section 4.5. There are also certificates for 57 of the 60 orders of pattern 4; they are not needed. Their degree is 1 to 3 in r and at most 2 in s. The programs `check_certificates.py` and `check_certificates_2.py` compute P for each of them with exact integers, check the signs, and check that no order is missing. They have no code in common. ∎

*Pattern 39* needs one more equation. Write × for the cross product, x₁y₂ − x₂y₁. The equality 12=23 says |v₁| = |v₂|, the equalities 02=13=24 say |v₀+v₁| = |v₁+v₂| = |v₂+v₃|, and 03=14 together with 02=24 gives v₀·v₂ = v₁·v₃. So (v₀+v₁)·v₂ = (v₂+v₃)·v₁. Since |a|²|b|² = (a·b)² + (a×b)², also (v₀+v₁)×v₂ = ±(v₂+v₃)×v₁. This means

- case M: v₀×v₂ = v₁×v₃, or
- case N: v₀×v₂ + v₁×v₃ + 2·v₁×v₂ = 0.

In each case the equation is added to the equations of the pattern. There is a certificate for each of the 60 orders in each of the two cases. Both equations change only their sign under a reflection, so again half of the orders suffice.

### 4.2 Notation for the proofs by hand

c_ij is the cosine of the angle between vᵢ and vⱼ; 0 < c_ij ≤ 1. All angles between steps are less than 90°, so all steps lie in an open sector of 90°. Angles are in degrees.

**Lemma 5.** For three unit vectors in such a sector the sum of the three cosines is at least 1.

*Proof.* Let a and b be the angles between neighbours, a + b < 90°. Then cos b ≥ sin a, and cos a + cos b + cos(a+b) ≥ cos a + sin a ≥ 1. ∎

The main identities and the polynomial inequalities in one variable are also checked exactly by `verify/hand.py`; the remaining steps are short and are given in full.

### 4.3 Pattern 6

Scale so that |v₀| = |v₁| = |v₂| = |v₃| = 1, and let L = |v₄|. The difference of 04=15 and 03=35 is

v₄·(v₁+v₂) = v₀·v₃ − v₁·v₂ − 1/2.

The left side is positive, so v₁·v₂ < 1/2, and v₁ and v₂ make an angle of more than 60°. Also |v₁+v₂|² ≥ 2. By Lemma 5, |v₀+v₁+v₂|² ≥ 3 + 2 = 5. So 03=35 gives 1 + L ≥ |v₃+v₄| = |v₀+v₁+v₂| ≥ √5, that is L > 1.23. The cosine of the angle between v₄ and v₁+v₂ is at most 0.5/(1.23·√2) < 0.29, so this angle is more than 73°. The vector v₁+v₂ bisects the angle between the unit vectors v₁ and v₂. So one of these two lies more than 30° from v₁+v₂ on the side that is opposite to v₄, and its angle with v₄ is more than 103°. This is a contradiction. ∎

### 4.4 Pattern 4

This proof does not use the certificates. Scale so that |v₀| = |v₁| = |v₂| = |v₄| = 1, and let x = |v₃|. The equality 02=25 is

(ii) x² + 2x(c₂₃ + c₃₄) + 2c₂₄ = 2c₀₁,

and 03=14 together with (ii) gives

(i) x·c₁₃ = 1/2 + x·c₃₄ + c₂₄ + c₀₂.

If x ≥ 1, the left side of (ii) is at least 1 + 2(c₂₃ + c₃₄ + c₂₄) ≥ 3 by Lemma 5, and the right side is at most 2. So x < 1. Then the left side of (ii) is at least x² + 2x(c₂₃ + c₃₄ + c₂₄) ≥ x² + 2x. So x² + 2x ≤ 2 and x ≤ √3 − 1 < 0.7321.

By (i), x > 1/2; c₃₄ ≤ 1 − 1/(2x) ≤ 0.3171; and c₂₄ and c₀₂ are at most x − 1/2 ≤ 0.2321. So v₃ makes an angle of at least 71.5° with v₄, and v₂ an angle of at least 76.5° with v₄. They lie on the same side of v₄, because otherwise their angle would be more than 90°. So both lie in a sector of 18.5°, and c₂₃ ≥ cos 18.5° > 0.948.

Let v₄ have the angle 0, and let v₂ and v₃ have positive angles. All steps then have angles less than 90°. Let 90° − A be the angle of v₃, so 0 < A ≤ 18.5° and c₃₄ = sin A. Let d be the angle of v₀, which may be negative. The angle between v₀ and v₂ is at least 76.5°, and v₂ has an angle less than 90°, so d < 13.5°. Put d′ = max(d, 0). Then c₀₂ ≥ sin d′. Let E be the angle between v₁ and v₃. We divide (i) by x and use x < 1:

cos E ≥ 1/(2x) + sin A + sin d′ ≥ 1/(2x) + sin(A + d′).

In particular cos E ≥ 1/(2x) > 0.68 and E < 48°. The angle between v₀ and v₁ is at least 90° − A − d′ − E, and this is positive, since A + d′ + E < 80°. So

c₀₁ ≤ sin(A + d′ + E) ≤ sin(A + d′) + sin E ≤ cos E + sin E − 1/(2x) ≤ √2 − 1/(2x).

With this and c₂₃ > 0.948, (ii) gives x² + 1.896x + 1/x < 2√2 < 2.8285. But x³ + 1.896x² − 2.8285x + 1 > 0 for 1/2 ≤ x ≤ 0.7321. This is a contradiction. ∎

### 4.5 Pattern 34 with the order v₂, v₄, v₀, v₁, v₃ of the angles

Scale so that |v₀| = |v₂| = 1, and let q = |v₁| = |v₄|. The equality 13=34 gives |v₃|² = |v₁+v₂|² ≥ 1 + q². With it, 02=24 becomes

(1) 2v₀·v₁ = 1 + 2v₁·v₂ + 2v₂·v₃,

and 03=15 together with 02=24 becomes

(2) 1 + 2c₀₂ = 2q² + 2(v₁·v₃ + v₁·v₄ + v₂·v₄ + v₃·v₄).

In this order v₄ lies between v₂ and v₀, so c₂₄ ≥ c₀₂. So (2) gives

(3) 1 + 2(1 − q)c₀₂ ≥ 2q² + 2q√(1+q²)·c₁₃.

If q ≥ 1, the left side is at most 1 and the right side at least 2. So q < 1. Let A be the angle between v₂ and v₁, and B the angle between v₀ and v₁. By (1), cos B ≥ cos A + 1/(2q). So q > 1/2, cos B ≥ 1/(2q) and cos A ≤ 1 − 1/(2q). Since v₀ lies between v₂ and v₁, c₀₂ = cos(A − B). The step v₃ lies between v₁ and the direction that makes 90° with v₂, so c₁₃ ≥ sin A.

| q | A | B | left side of (3) | right side of (3) |
|---|---|---|---|---|
| 0.6 ≤ q < 1 | ≥ 60° | – | ≤ 1.8 | ≥ 1.92 |
| 0.55 ≤ q < 0.6 | ≥ 80.4° | ≤ 33.6° | ≤ 1.62 | ≥ 1.84 |
| 0.5 < q < 0.55 | ≥ 84.7° | ≤ 24.7° | ≤ 1.5 | ≥ 1.61 |

In the last two lines A − B is at least 46.8° and 60°, so c₀₂ is at most 0.685 and 0.5. Every line is a contradiction. ∎

### 4.6 Pattern 43

Here there are seven points and six steps. Scale so that |v₀| = |v₃| = |v₄| = |v₅| = 1. By 35=46, v₃·v₄ = v₄·v₅. Let this number be c = cos t, and s = sin t ≥ 0. Put W = v₁+v₂, w = |W|, U = v₃+v₄+v₅ and p = v₄+v₅. The equality 13=26 is w = |v₂+U|. The equality 04=16 gives |W+U| = |v₀+W+v₃| ≤ 1 + |W+v₃|. We square this. Because W+U = (W+v₃)+p, the result is

(∗) 2W·p + |U|² − 2 ≤ 2|W+v₃|, where |W+v₃|² = w² + 1 + 2W·v₃.

We show that (∗) is false. Since v₁·vⱼ > 0, we have W·vⱼ > v₂·vⱼ for all j.

The equalities 24=35 and 25=36 give v₂·v₄ = v₃·v₅ =: e and |v₂+v₃| = |v₃+v₄|. Let v₄ = (1, 0), v₃ = (c, s) and v₂ = (e, y). Then

y² + 2sy + e² + 2ec − 1 − 2c = 0.

Since v₅·v₄ = c, either v₅ = v₃, or v₅ = (c, −s). If v₅ = v₃, then e = 1, and y = 0 or y = −2s. If v₅ = (c, −s), then e = 2c² − 1, and y = 2cs or y = −(2+2c)s. These are four cases. In each of them the left side of (∗) turns out to be positive, and we show that its square is larger than 4(w² + 1 + 2W·v₃). Put q = W·p.

**Case A: v₅ = v₃, v₂ = (1, 0) = v₄.** Let k = cos(t/2), so c = 2k² − 1 and 1/2 ≤ k² ≤ 1. Then |U|² = 5 + 4c = 1 + 8k² and w = |2v₃ + 2v₄| = 4k. Since W·v₄ ≥ v₂·v₄ = 1, W·v₃ ≤ q − 1. So it is enough that

f(q) = (2q + 8k² − 1)² − 64k² + 4 − 8q > 0.

This increases in q for q ≥ 0, because 8k² ≥ 4. We have q ≥ v₂·v₄ + v₂·v₃ = 1 + c = 2k², and so f ≥ 144k⁴ − 104k² + 5, which is positive for k² ≥ 0.671. If k² ≤ 3/4, we use that W makes angles of at most 90° with v₃ and v₄. Its angle with the bisector p of these vectors is at most 90° − t/2, and |p| = 2k. So q ≥ 4k·2k·sin(t/2) = 8k²√(1−k²) ≥ 4k², and f ≥ 256k⁴ − 128k² + 5, which is positive for 1/2 ≤ k² ≤ 3/4.

**Case B: v₅ = v₃, v₂ = (1, −2s).** Since v₂·v₃ = c − 2s² ≥ 0, c ≥ 0.78. Here |U|² = 5 + 4c and w = |(2+2c, 0)| = 2 + 2c. Again W·v₃ ≤ q − 1, and q ≥ v₂·v₄ + v₂·v₃ = 1 + c − 2s². The difference (2q + 3 + 4c)² − 4(w² + 2q − 1) increases in q, and at the least value of q it is (1 + 6c + 4c²)² − 4 − 40c − 32c². This is positive for 0.78 ≤ c ≤ 1.

**Case C: v₅ = (c, −s).** Since e = v₃·v₅ > 0, c² > 1/2. Let a = W·v₄ and b = W·v₅. Then q = a + b, and W·v₃ = 2ca − b because v₃ + v₅ = 2c·v₄, and |U| = 1 + 2c. We need

g(a, b) = (2a + 2b + 4c² + 4c − 1)² − 4(w² + 1 + 4ca − 2b) > 0.

For a, b ≥ 0 this increases in b, and it increases in a because 4(4c² + 4c − 1) − 16c = 16c² − 4 > 0.

*Case C−: y = −(2+2c)s.* Then v₂·v₃ = 4c³ + 2c² − 3c − 2, which is negative for 0.7 ≤ c ≤ 0.9. So c > 0.9. Further v₂ + U = (2+2c)·(c, −s), so w = 2 + 2c. We have a ≥ v₂·v₄ = e and b ≥ v₂·v₅ = ec + (2+2c)s². For these values g = (4c² + 6c + 1)² − 4(1 + 2c + 8c² + 8c³), which is positive for 0.9 ≤ c ≤ 1.

*Case C+: y = 2cs.* Then v₂ = (cos 2t, sin 2t), and v₂·v₅ = cos 3t ≥ 0 gives t ≤ 30°, c > 0.866. Further v₂ + U = 2c·(1+c, s), so w² = 8c²(1+c).

- For c ≥ 0.92 we use a ≥ v₂·v₄ = cos 2t and b ≥ v₂·v₅ = cos 3t. For these values g = (8c³ + 8c² − 2c − 3)² − 4(1 + 2c + 8c² + 8c³), which is positive for 0.92 ≤ c ≤ 1.
- For c ≤ 0.93 we use that W makes angles of at most 90° with v₂, which has the angle 2t, and with v₅, which has the angle −t. So the angle of W is between 2t − 90° and 90° − t, and a ≥ w·min(sin 2t, sin t) = ws =: m. With b ≥ 0 this gives g ≥ 4m² + 4m(4c² − 1) + (4c² + 4c − 1)² − 4 − 32c² − 32c³, where m² = 8c²(1+c)(1−c²). This is positive for 0.866 ≤ c ≤ 0.93.

So (∗) is false in all cases. This proves that pattern 43 is impossible, and completes the proof of Proposition 3. ∎

## 5. The order problem has no solution

Proposition 4 is a question about finitely many yes–no variables, and is decided by a SAT solver. The program `order_sat.py` writes the properties (O1) to (O4) for 12 points as a formula in two different ways.

- Encoding A has three variables for each pair of intervals: smaller, larger, equal. The formula has 313,907 clauses.
- Encoding B has one variable "at least as large" for each ordered pair of intervals of which none contains the other, and one variable for each possible tie, which may be true only if the tie holds. The formula has 146,718 clauses.

Both formulas have no solution (CaDiCaL 1.5.3 for A, CaDiCaL 1.9.5 for B). The solvers write a proof as a list of clauses. The program `rup.cpp` checks that each clause follows from the earlier ones by unit propagation, until the contradiction is reached. Both proofs pass. A separately written program, `order_sat_2.py`, reads the patterns from the table in Section 3. It builds the formula of encoding A again, up to the names of the variables, and comes to the same answer with the solver Glucose 4.

For 11 points the formulas have solutions, as they must: the 11 points on a line are an example. Without any one of the 16 patterns, the formula for 12 points has a solution, so the proof needs all of them (`order_sat_2.py 12 cadical195 drop NUMBER`; not part of `run_all.sh`). ∎

## 6. What has been checked

| part | checked by |
|---|---|
| Lemmas 1, 2, 5; Sections 4.3 to 4.6 | proof in the text; main identities and the polynomial inequalities in one variable also exactly by `hand.py` |
| 848 certificates | two programs without common code, in exact integer arithmetic |
| Proposition 4 | two encodings, one of them programmed twice; three solvers; two proofs checked by `rup.cpp` |

Trusted without proof are Python, python-flint, sympy, the C++ compiler, and, for the run of `order_sat_2.py`, the solver.

To repeat the whole proof: `bash verify/run_all.sh`. This needs Python 3 with python-flint, python-sat and sympy, and g++, and takes a few minutes. The last line must begin with `CLOSED`.

No human expert has read this proof, and it has not been formalised in a proof assistant. Worked out with the help of an AI assistant.

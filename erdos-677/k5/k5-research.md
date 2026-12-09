# Erdős 677, k = 5: structure of the problem and computed data

This note records what was established about the case k = 5 beyond the bound in `k5-theorem.md`. It is not a proof of the case k = 5. Complete proofs of k = 5 have been announced by others (see "Relation to other work" in the folder README); everything below was obtained independently and agrees with those papers wherever they overlap.

Tags: [checked] = verified by a computation recorded here; [by hand] = derived by hand, not machine-checked; [assumed] = taken from the literature or from a single software run.

## 1. Reduction

Write s = a + 2, f(x) = x⁵ − 5x³ + 4x, so the product of the block a, …, a+4 is f(s).

- lcm = f(s) / D(a mod 12), with D = 24, 2, 12, 6, 8, 6, 12, 2, 24, 6, 4, 6 for a ≡ 0, …, 11. D splits as D₂(a mod 4)·D₃(a mod 3), D₂ = [8, 2, 4, 2], D₃ = [3, 1, 3]. [checked, `code/k5struct.py`]
- A collision a < b therefore needs f(t) = r·f(s) with r = A/B in {4/3, 3/2, 2, 3, 4, 6, 12}, together with residue conditions on a, b mod 4 and mod 3.
- The equal-lcm condition is exactly this product equation plus those residue classes. For every ratio there are 2-adic and 3-adic solutions in every allowed class, so no congruence obstruction exists. [checked mod 2¹¹–2¹³ and 3⁷–3⁸; Hensel lifting by hand for r = 12 only]

## 2. The curves

- C_r: B·f(t) = A·f(s) is a smooth plane quintic of genus 6. [by hand]
- The involution (s, t) → (−s, −t) has 6 fixed points; the quotient D_r has genus 2. With u = t/s, v = s²:
  (B u⁵ − A) v² − 5 (B u³ − A) v + 4 (B u − A) = 0, and
  D_r: w² = 9B²u⁶ + 16AB u⁵ − 50AB u³ + 16AB u + 9A² = 9(B u³ − A)² + 16AB u (u² − 1)². [by hand; map checked on known solutions]
- Identity on C_r: [B t(t²−4) − A s(s²−4)]·[B t(t²−1) − A s(s²−1)] = AB·s·t·(t² − s²)². [checked]
- Jac(C_r) is isogenous to Jac(D_r) × (a 4-dimensional Prym). The Prym's degree-8 Frobenius polynomial is irreducible at the primes tested and Jac(D_r) is simple, so C_r has no map to a curve of genus 1 and no other genus-2 quotient. [checked by point counts, two methods]
- Galois group of the sextic: S₆ for r = 3/2, 2, 3, 4, 6, 12; order 72 for r = 4/3, where the sextic is 27·g·g′ over Q(√−5) with g = u³ + (32 − 20w)/27·u² + (−56 + 8w)/27·u + (−4 + 16w)/27, w = √−5. [checked, PARI]

## 3. Mordell–Weil data for Jac(D_r)

Magma V2.30 (`RankBounds`, `ReducedBasis`, `TwoCoverDescent`), one run each. [assumed: Magma]

| r | rational points (height ≤ 500) | rank | two-covers |
|---|---|---|---|
| 4/3 | 28 | 4 | 8 |
| 3/2 | 30 | 5 | 12 |
| 2 | 30 | 4 | 5 |
| 3 | 32 | 4 | 6 |
| 4 | 36 | 5 | 8 |
| 6 | 42 | 6 | 20 |
| 12 | 44 | 6 | 18 |

- Torsion is trivial in all seven cases.
- All ranks exceed genus − 1 = 1, so Chabauty's method in its classical form does not apply to D_r.
- The known small rational points generate a subgroup of full rank. For r = 3 (regulator 0.0285), generators in Mumford form: (x² − 1, −3x + 9), (x + 1, −3x³ + 9), (x² − 1, 9x − 3), (x − 3, 3x³ + 39). For r = 12 the 44 points give rank 6 (regulator 1.58). Saturation was not checked.
- The differences of the points at infinity of C_r are non-torsion for all seven ratios, so C_r carries no non-constant units supported at infinity. [checked once]

## 4. Solutions of the product equation

- Exact continued-fraction search (see `k5-theorem.md`): for s up to 10¹⁰⁰⁰ the only solutions of f(t) = r·f(s) with r in the list are (a, b) = (15, 16), (10, 11), (5, 6), (1, 2), (3, 5), (3, 6). The first four are overlapping collisions; (3, 5) and (3, 6) have the wrong residues and are not collisions. [checked; independently re-implemented to 10¹⁰⁰⁸]
- All six have gcd(s, t) = 1 and t − s ≤ 3.
- Expansion: with α = r^(1/5), α − t/s = c₁/s² + c₂/s⁴ + …, c₁ = α − 1/α, c₂ = (α² − 1)(6α² + 1)/(5α³). Approximations of exponent 2 always exist, so an irrationality measure for α alone cannot bound the solutions. [checked numerically]
- Non-integral rational points of C_r lie on the lines t = s + 1 (s = (2r + 3)/(r − 1)) and t = 1 − s (s = (3 − 2r)/(r + 1)); for example r = 3: (9/2, 11/2), (−3/4, 7/4); r = 12: (27/11, 38/11), (−21/13, 34/13). A sporadic one for r = 2: (10/23, −32/23). [checked exactly]
- Composition: a solution with ratio r from s to t and one with ratio r′ from t to t′ give ratio r·r′ from s to t′; (3, 6) = (3, 5) followed by (5, 6). [by hand]

## 5. Ratio 3: two-cover classes with local conditions at 2 and 3

A ratio-3 collision gives a point u = t/s of D₃ in a specific 2-adic region (s, t both odd, or both ≡ 0, or both ≡ 2 mod 4) and 3-adic region (3 | s, 3 ∤ t).

Result [checked, `code/r3/`]: the classes of u − θ in A_p*/(A_p*²·Q_p*) for p = 2, 3 of the rational points u = 3, 11/9, −7/3 of D₃ agree with classes occurring in the region at both primes. So a two-cover descent with these local conditions cannot exclude ratio 3; finer 2-adic information (classes modulo 4·J(Q₂)) is required.

Ratios 3 and 12 are the only ratios for which no rational point of C_r of height ≤ 500 satisfies all the local conditions of a collision (for r = 12 including integrality at 11 and 13). [checked]

## 6. A stronger statement that holds in the tested range

[checked to 10⁸, `code/soft.py`, about 45 s] No two disjoint blocks of five consecutive positive integers below 10⁸ have a product ratio of the form 2^x·3^y. The only pairs with such a ratio are the eleven overlapping ones (1,2), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6), (10,11), (15,16), (27,28), (40,41).

- This would imply the case k = 5 without the list of seven ratios.
- It fails if the prime 5 is allowed: 24·25·26·27·28 = (45/2)·12·13·14·15·16.
- Disjoint blocks of five with the same set of prime factors: (12, 24) and (13, 48) are the only ones with both blocks starting below 3·10⁵. [checked]
- Overlapping case [by hand; assumed: Størmer's theorem]: for b = a + 1 the condition is that (a + 5)/a is a {2, 3}-unit, which gives a = 1, 3, 4, 27 and a = 5, 10, 15, 40; for b − a = 2, 3, 4 a shared prime ≥ 5 divides a difference ≤ 7 and the list is finite.

## 7. Further divisibility relations

For a solution with δ = t − s: δ | (A − B)·f(s) and (s + t) | (A + B)·f(s); also d³ | 4(A s − B t) when t = d p, s = d q with gcd(p, q) = 1. [by hand, from B(f(t) − f(s)) = (A − B) f(s) and f odd; checked on the known solutions]

## Code

- `code/k5struct.py`: the table D and the ratios.
- `code/k5triage.py`: rational points on D_r.
- `code/k5cf.py`, `code/k5theorem.py`: continued-fraction search.
- `code/r3/samples.py`, `code/r3/local.py`: local classes for ratio 3.
- `code/soft.py`: product ratios 2^x·3^y.

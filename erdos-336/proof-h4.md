# h(4) = 10 (Erdős problem 336, the case r = 4)

Status: every step of the Theorem below is formalised in `H4.lean` (Lean 4, no external libraries), which
compiles with no `sorry` and depends only on the axioms `propext`, `Classical.choice`, `Quot.sound`.
Sections 1.1 and 1.2 (the link to the definition of h(4), and the lower-bound example) are short hand arguments;
the example is also checked by `code/example.py`. Not peer reviewed.

## 1. Statement

Throughout, B is a set of non-negative integers, and jB is the set of sums of exactly j elements of B
(repetition allowed).

- Reach(h): there is N0 such that every integer n >= N0 lies in B ∪ 2B ∪ … ∪ hB.
- Spread: the differences b − b' (b, b' in B) have greatest common divisor 1.

**Theorem.** If B satisfies Reach(4) and Spread, then every sufficiently large integer lies in 10B.

### 1.1 Why this gives h(4) = 10

On [erdosproblems.com/336](https://www.erdosproblems.com/336), A ⊆ N is a basis of order r if every large
integer is a sum of at most r elements of A, A has exact order k if k is least such that every large integer is
a sum of exactly k elements of A, and h(r) is the largest exact order of a basis of order r that has one.
The known bounds were 10 <= h(4) <= 11 (Plagne 2004).

- A basis of order 4 satisfies Reach(4) (a sum of no elements is 0, which is irrelevant for large n).
- If A has an exact order k, then A satisfies Spread: if d divides all differences then every element of kA is
  congruent to k·a mod d for a fixed a ∈ A, and kA contains two consecutive integers, so d = 1.
- If kA contains all large integers then so does (k+1)A. So by the Theorem the exact order is at most 10.

Hence h(4) <= 10.

### 1.2 The lower bound

Let A be the set of positive integers congruent to 2 or 3 mod 11. Mod 11, the sums of exactly j elements fill the
classes 2j, …, 3j. For j = 1, 2, 3, 4 these are {2,3}, {4,5,6}, {6,…,9}, {8,…,12}, whose union is everything, and
without j = 4 the classes 0, 1, 10 are missing: A is a basis of order 4. For j = 9 the classes 18, …, 27 miss
the class 6; for j = 10 the classes 20, …, 30 are everything: the exact order is 10. (`code/example.py` checks
this on [0, 6000].) Hence h(4) >= 10, as in Plagne (2004).

### 1.3 Remarks

- If 0 ∈ B then B ∩ 2B ≠ ∅ and only the first case of the proof is needed. In the cases e = 3 and e = 4 below, B
  consists of positive integers.
- Spread is necessary for any kB to contain all large integers, so nothing is lost by assuming it.
- The same method gives the classical values h(2) = 4 (Erdős–Graham) and h(3) = 7 (Nash); see Section 6.
- Scope. Erdős and Graham's function X(h) is the largest order of A∖{a} over exact bases A of order h and
  a ∈ A for which A∖{a} is still a basis. The statement here corresponds to removing the least element. Removing
  another element leads, after translation, to sets with finitely many negative elements, which the Theorem as
  stated does not cover. X(4) = 10 in that generality is not claimed here; see `deletion/proof.md` for it.

## 2. Fixed data

Fix B with Reach(4) and Spread, and N0 as in Reach(4).
Fix a finite set Φ ⊂ B whose differences have gcd 1, put R = max Φ, and fix an identity

    1 = (β_1 − β'_1) + … + (β_L − β'_L),   β_i, β'_i ∈ Φ.

Put A1 = N0 + R + LR and N* = 9·A1 + 1. All of these depend only on B.

Two trivial rules are used constantly:
- (add) if x ∈ iB and y ∈ jB then x + y ∈ (i+j)B;
- (cut) if n ∉ 10B and z ∈ iB then n − z ∉ (10 − i)B.

## 3. Three lemmas

**Lemma L (ladder).** If some integer y lies in 6B ∩ 7B ∩ 8B ∩ 9B, then every n >= N0 + y lies in 10B.

Proof. n − y >= N0, so n − y ∈ jB for some j in {1,2,3,4}, and y ∈ (10 − j)B. ∎

**Lemma D (drift).** Let X be a set of integers and N1 <= N2 <= ∞. Suppose that for every x ∈ X with
N1 <= x <= N2 and all β, β' ∈ Φ we have x + β − β' ∈ X. If x0 ∈ X and N1 + LR <= x0 <= N2 − LR, then X contains
every integer in [x0, N2 − LR].

Proof. Let x ∈ X with N1 + LR <= x <= N2 − LR. The points x + Σ_{i<=t} (β_i − β'_i), t = 0, …, L, are all within LR
of x, hence in [N1, N2], so by induction on t each of them is in X. The last one is x + 1. Repeat from x + 1. ∎

**Lemma E (exchange).** Assume B ∩ 2B = ∅ and 2B ∩ 3B = ∅. Let Z ∈ 4B ∩ 5B. If n = Z + y1 + y2 + y3 with
y1, y2, y3 ∈ B and T := y1 + y2 + y3 >= N*, then n ∈ 10B.

Proof. Suppose n ∉ 10B. Call (z1, z2, z3) ∈ B³ good if z1 + z2 + z3 = T. So (y1, y2, y3) is good.

Claim 1. If (z1, z2, z3) is good, b' ∈ B and ρ := z1 + z2 − b' >= N0, then ρ ∈ B, hence (ρ, b', z3) is good.
Indeed n = ρ + (Z + z3 + b') and Z + z3 + b' ∈ 6B ∩ 7B. By Reach, ρ ∈ jB for some j <= 4. j = 4 and j = 3 would
give n ∈ 10B. If j = 2 then z1 + z2 = ρ + b' ∈ 3B, while z1 + z2 ∈ 2B, contradicting 2B ∩ 3B = ∅. So j = 1.

Claim 2. For every β ∈ Φ there is a good triple containing β. Order y1 >= y2 >= y3; then
y1 + y2 − β >= 2T/3 − R >= N0, and Claim 1 with b' = β gives the good triple (y1 + y2 − β, β, y3).

Claim 3. If c ∈ B, N0 + R <= c <= T − R − N0, and β, β' ∈ Φ, then c + β − β' ∈ B.
Take a good triple (α, γ, β) (Claim 2). Since α + γ − c = T − β − c >= N0, Claim 1 with b' = c shows that
(T − β − c, c, β) is good. Since c + β − β' >= N0, Claim 1 applied to the pair (c, β) with b' = β' gives c + β − β' ∈ B.

Claim 4. Contradiction. By Claim 3 and Lemma D (X = B, N1 = N0 + R, N2 = T − R − N0), B contains [c0, T − A1]
for every c0 ∈ B with A1 <= c0 <= T − A1. Such a c0 exists with c0 <= 4·A1: the integer 4·A1 >= N0 is a sum of at
most four elements of B, the largest of which is >= A1 and <= 4·A1. As T >= 9·A1 + 1, the integers 4·A1, 4·A1 + 1
and 8·A1 + 1 all lie in B, so 8·A1 + 1 ∈ B ∩ 2B. This contradicts B ∩ 2B = ∅. ∎

**Lemma I (insertion).** Assume 2B ∩ 3B = ∅ and 3B ∩ 4B = ∅, and let K >= min B. Let n ∉ 10B, n ∈ 8B, and
n >= 8(N0 + 7K). Then for all b1, …, b6 ∈ B with b_i <= K we have n − (b1 + … + b6) ∈ 2B.
Consequently (adding back b6, or b5 + b6; for five or four given elements, complete them with min B)
n − (b1 + … + b5) ∈ 3B and n − (b1 + … + b4) ∈ 4B.

Proof. Triple rule: if n = z1 + … + z8 with z_i ∈ B, b' ∈ B and ρ := z1 + z2 + z3 − b' >= N0, then ρ ∈ 2B.
Indeed n = ρ + (z4 + … + z8 + b') with the bracket in 6B, so ρ ∉ 4B. If ρ ∈ B then z1 + z2 + z3 ∈ 2B ∩ 3B;
if ρ ∈ 3B then z1 + z2 + z3 ∈ 3B ∩ 4B. Both are excluded, so ρ ∈ 2B, say ρ = c + c', and
n = b' + c + c' + z4 + … + z8 is again a sum of 8 elements of B.
Start with a representation in which z1 is the largest term, so z1 >= n/8. Apply the rule to (z1, z2, z3) with
b' = b1, obtaining free terms c, c' with c + c' >= n/8 − K. Apply it to (c, c', z4) with b' = b2, and so on,
six times in all, using z4, …, z8 and finally the last free pair with one more term; at step i the two free
terms have sum >= n/8 − iK >= N0 + K, so each ρ is >= N0. After six steps n = b1 + … + b6 + g + g' with
g, g' ∈ B. The consequences follow by (add). ∎

(Bookkeeping for the six steps: the terms are consumed in the order (z1,z2,z3), then the free pair with z4,
z5, z6, z7, z8 in turn, which is five more steps; six steps in total, leaving b1..b6 and one free pair.)

## 4. The first echo

Let e be the least i >= 1 with iB ∩ (i+1)B ≠ ∅ (e = ∞ if there is none).

**Lemma F (echo bound).** e <= 4.

Proof. Suppose jB ∩ (j+1)B = ∅ for j = 1, 2, 3, 4. Let X = 2B ∪ 4B. Let x ∈ X, x >= N0 + R, and β, β' ∈ Φ.
- If x ∈ 2B: x + β ∈ 3B. Put y = x + β − β' >= N0; y ∈ jB for some j <= 4, so x + β ∈ (j+1)B ∩ 3B.
  j + 1 = 2 or 4 is excluded, so j ∈ {2, 4} and y ∈ X.
- If x ∈ 4B: put y' = x − β' >= N0; y' ∈ jB for some j <= 4, so x ∈ (j+1)B ∩ 4B. j + 1 = 3 or 5 is excluded,
  so j ∈ {1, 3}, and y' + β ∈ 2B ∪ 4B = X.
So X is invariant under x ↦ x + β − β' for x >= N0 + R. X ⊇ 2B is unbounded, so it has an element
x0 >= N0 + R + LR, and by Lemma D (N2 = ∞) X contains all integers >= x0.
But 3B contains arbitrarily large integers, so 3B meets 2B or 4B. Contradiction. ∎

## 5. Proof of the Theorem

Suppose n ∉ 10B with n large (how large is specified in each case; every bound depends only on B).

**Case e <= 2.** There is m ∈ 2B ∩ 3B (if m' ∈ B ∩ 2B, take m = m' + b). Then 3m ∈ 6B ∩ 7B ∩ 8B ∩ 9B
(write 3m as m + m + m using the 2- or 3-representation of each copy). Lemma L: no failure n >= N0 + 3m.

**Case e = 3.** B ∩ 2B = ∅ = 2B ∩ 3B, and there is m = p + q + r ∈ 3B ∩ 4B (p, q, r ∈ B). Then
2m ∈ 6B ∩ 7B ∩ 8B. Let n >= 2m + N* + N0. By Reach, x := n − 2m ∈ jB for some j <= 4; by (cut), j = 4, 3, 2 are
excluded. So x ∈ B. Now n = (m + p) + (q + r + x) with m + p ∈ 4B ∩ 5B and q + r + x >= N*. Lemma E gives n ∈ 10B.
Contradiction.

**Case e = 4.** B ∩ 2B = 2B ∩ 3B = 3B ∩ 4B = ∅, and there is ω = p1 + p2 + p3 + p4 = q1 + … + q5 ∈ 4B ∩ 5B.
Let b0 = min B and K = max{p_i, q_i, b0}. Let n >= max{ω + 2·b0 + N*, 8(N0 + 7K)}. By Reach, w := n − ω − 2·b0 ∈ jB for some j <= 4.
Since ω + 2·b0 ∈ 6B ∩ 7B, (cut) excludes j = 4 and j = 3.
- If w ∈ B: n = ω + (b0 + b0 + w) with ω ∈ 4B ∩ 5B and b0 + b0 + w >= N*. Lemma E gives n ∈ 10B. Contradiction.
- If w ∈ 2B: n = ω + 2·b0 + w ∈ 8B. By Lemma I with (b1..b5) = (q1..q5): n − ω ∈ 3B. By Lemma I with
  (b1..b4) = (p1..p4): n − ω ∈ 4B. So n − ω ∈ 3B ∩ 4B, contradicting 3B ∩ 4B = ∅.

**Case e >= 5** does not occur (Lemma F).

Hence every sufficiently large n lies in 10B. ∎

## 6. The smaller cases by the same method

(Sketches; not formalised.)

h = 2 (Reach(2) and Spread ⟹ 4B contains all large n). If B ∩ 2B = ∅ = 2B ∩ 3B, then for x ∈ B large and
y = x + β − β': y ∈ 2B would put x + β in 2B ∩ 3B, so y ∈ B; B is invariant, hence cofinite, hence meets 2B.
So some m ∈ 2B ∩ 3B exists, and n − m ∈ B ∪ 2B gives n ∈ 4B.

h = 3 (Reach(3) and Spread ⟹ 7B). e <= 2: 2m ∈ 4B ∩ 5B ∩ 6B. e >= 4 is impossible: 2B is invariant.
e = 3 with m = p + q + r ∈ 3B ∩ 4B: for a failure n, c := n − m − b0 must be in B; then n = (p + q) + (r + b0 + c)
and the analogue of Lemma E with Z ∈ 2B (bracket in 4B, same four claims) gives n ∈ 7B.

## 7. The Lean file

`H4.lean` defines `S B j n` (n is a sum of exactly j elements of B) and proves

    theorem erdos336_h4 (B : Nat → Prop)
        (reach : ∃ N0, ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n)
        (spread : ∀ d, (∀ b b', B b → B b' → b' ≤ b → d ∣ b - b') → d = 1) :
        ∃ N, ∀ n, N ≤ n → S B 10 n

following Sections 2 to 5. It uses core Lean 4 only. It compiles under Lean 4.36 and in the Lean 4 web editor
(live.lean-lang.org, December 2026); `#print axioms erdos336_h4` reports `propext`, `Classical.choice`,
`Quot.sound`. Sections 1.1, 1.2 and 6 are not formalised.

## 8. The next case

The analogue of Lemma F fails for h = 5 (for example the classes {6, 15} mod 16 have first echo 6), so the
argument above does not carry over unchanged. The case h = 5 is treated in `proof-h5.md`.

## References

- P. Erdős, R. L. Graham, On bases with an exact order, Acta Arith. 37 (1980), 201–207.
- J. C. M. Nash, Some applications of a theorem of M. Kneser, J. Number Theory 44 (1993), 1–8.
- A. Plagne, À propos de la fonction X d'Erdős et Graham, Ann. Inst. Fourier 54 (2004), 1717–1767. Gives
  10 <= X(4) <= 11 and records that a proof of X(4) = 10 was announced by Li around 1989 and never published.
- V. Lambert, T. H. Lê, A. Plagne, Additive bases in groups, arXiv:1508.02662. See Section 5.3 there for
  arguments on the sets iA ∩ (i+1)A without Kneser's theorem, in general groups.

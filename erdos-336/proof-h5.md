# h(5) = 15 (Erdős problem 336, the case r = 5)

Status: the Theorem below is formalised in `H5.lean` (Lean 4, no external libraries), which compiles with no
`sorry` and depends only on the axioms `propext`, `Classical.choice`, `Quot.sound`. Sections 1.1 and 1.2 (the
link to the definition of h(5), and the lower-bound example) are short hand arguments; the example is also
checked by `code/example.py`. Not peer reviewed.

The argument extends the one for h(4) in `proof-h4.md`. The exchange and insertion lemmas used there are
replaced by a single statement, the Engine Lemma of Section 3.

## 1. Statement

B is a set of non-negative integers; jB is the set of sums of exactly j elements of B (repetition allowed);
0B = {0}.

- Reach(5): there is N0 such that every integer n ≥ N0 lies in B ∪ 2B ∪ 3B ∪ 4B ∪ 5B.
- Spread: the differences of elements of B have gcd 1.

**Theorem.** Reach(5) and Spread imply that 15B contains every sufficiently large integer.

### 1.1 Why this gives h(5) = 15

With the definitions of [erdosproblems.com/336](https://www.erdosproblems.com/336) (see `proof-h4.md`,
Section 1.1): a basis of order 5 satisfies Reach(5); a set with an exact order satisfies Spread; and if kA
contains all large integers then so does (k+1)A. So by the Theorem h(5) <= 15. The known bounds were
15 <= h(5) <= 17 (Plagne 2004).

### 1.2 The lower bound

Let A be the set of positive integers congruent to 2 or 5 mod 16. Mod 16, the sums of exactly j elements are
the classes 2j + 3i, 0 <= i <= j. For j = 1, …, 5 these cover every class, and without j = 5 the classes 0, 3, 13
are missing: A is a basis of order 5. For j = 14 there are 15 classes and the class 9 is missing; for j = 15 all 16
classes occur: the exact order is 15. (`code/example.py` checks this on an initial segment.) Hence h(5) >= 15,
which is the lower bound of Plagne (2004).

### 1.3 Scope

As for h(4): the statement corresponds to removing the least element of an exact basis. The Erdős–Graham
function X(5) for the removal of an arbitrary element is not claimed here.

"(i, j) is absent" means iB ∩ jB = ∅; "(i, j) is present" means iB ∩ jB ≠ ∅. Note: if (i+1, j+1) is absent
then (i, j) is absent (add one element of B).

The first echo e is the least i ≥ 1 with iB ∩ (i+1)B ≠ ∅ (e = ∞ if there is none). So (j, j+1) is absent for
all j < e.

## 2. Fixed data and the two basic lemmas

Fix N0 as in Reach(5) (N0 ≥ 1). Fix a finite Φ ⊂ B whose differences have gcd 1, R = max Φ, and an identity

    1 = (β_1 − β'_1) + … + (β_L − β'_L),   β_i, β'_i ∈ Φ.

Put b0 = min B and

    A = N0 + R + L·R.

So N0 ≤ A and b0 ≤ R ≤ A. Everything depends only on B.

Rules used constantly:
- (add) x ∈ iB, y ∈ jB ⟹ x + y ∈ (i+j)B.
- (cut) if n ∉ 15B and z ∈ iB then n − z ∉ (15 − i)B.
- (reach) every integer ≥ N0 lies in jB for some j ∈ {1,…,5}.

**Lemma L (ladder).** If y ∈ 10B ∩ 11B ∩ 12B ∩ 13B ∩ 14B then every n ≥ N0 + y
lies in 15B. (n − y ∈ jB with j ≤ 5 and y ∈ (15 − j)B.)

**Lemma D (drift).** Let X be a set of integers and N1 ≤ N2 ≤ ∞. Suppose that for
every x ∈ X with N1 ≤ x ≤ N2 and all β, β' ∈ Φ we have x + β − β' ∈ X. If x0 ∈ X and
N1 + LR ≤ x0 ≤ N2 − LR, then X contains every integer of [x0, N2 − LR].

Proof. Let x ∈ X with N1 + LR ≤ x ≤ N2 − LR. The points x + Σ_{i≤t} (β_i − β'_i), t = 0, …, L, are all within LR
of x, hence in [N1, N2], so by induction on t each of them is in X. The last one is x + 1. Repeat from x + 1. ∎

**Lemma M (medium element).** B contains an element b* with A ≤ b* ≤ 5A.
Proof: 5A ≥ N0, so 5A is a sum of at most five elements of B; the largest is ≥ A and ≤ 5A. ∎

## 3. The Engine Lemma (the new tool)

It replaces both the exchange lemma E (which is its case s = 2) and the insertion lemma I (s = 3) of `proof-h4.md`,
and it adds the cases s = 4, 5 needed here.

**Engine Lemma.** Let s ∈ {2,3,4,5,6}, r = s − 1, and k ≥ 2s − 1. Assume

  (E0) rB ∩ sB = ∅.

Let Z ≥ 0 be an integer and n = Z + V with V ∈ kB and V ≥ (3k + 8)·A. Assume that for every
j ∈ {1,2,3,4,5} with j ≠ r, at least one of the following holds:

  (A_j) sB ∩ (j+1)B = ∅;
  (C_j) Z ∈ aB with a = 15 − (k − s + 1 + j)   (a ≥ 0; recall 0B = {0}).

Then n ∈ 15B.

(If every j ≠ r satisfies (A_j), the hypothesis on Z is empty and the lemma says: no such V exists at all,
i.e. kB has no element ≥ (3k+8)A, which is absurd. That degenerate use is not needed below.)

**Proof.** Suppose n ∉ 15B. Call (y_1, …, y_k) ∈ B^k *good* if y_1 + … + y_k = V. Good tuples exist.

*Rule.* Let (y_i) be good, I a set of s indices, b' ∈ B, and ρ := Σ_{i∈I} y_i − b'. If ρ ≥ N0 then ρ ∈ rB;
consequently, writing ρ = ρ_1 + … + ρ_r (ρ_i ∈ B), the tuple obtained by replacing the s coordinates
(y_i)_{i∈I} by the s coordinates (b', ρ_1, …, ρ_r) is good.

Proof of the Rule: by (reach) ρ ∈ jB for some j ≤ 5. Suppose j ≠ r. If (A_j) holds: Σ_{i∈I} y_i = ρ + b' lies
in (j+1)B and in sB, contradiction. If (C_j) holds: n = Z + ρ + Σ_{i∉I} y_i + b' is a sum of
a + j + (k − s) + 1 = 15 elements of B, contradiction. So j = r.

*The set G.* Let G be the set of integers x such that x is the sum of r coordinates of some good tuple.
By definition G ⊂ rB.

*Invariance.* Put N1 = N0 + R and N2 = V − k(N0 + R). Claim: if x ∈ G, N1 ≤ x ≤ N2 and β, β' ∈ Φ, then
x + β − β' ∈ G.
Take a good tuple and r coordinates g_1, …, g_r of it with sum x. There are k − r ≥ s other coordinates;
their sum is V − x ≥ k(N0 + R). Let I be the set of the s largest of the *other* coordinates; their sum S
satisfies S ≥ (s/(k−r))·(V − x) ≥ N0 + R, so S − β ≥ N0. By the Rule (with b' = β) we get a good tuple which
still contains g_1, …, g_r and now contains β. Apply the Rule to the s coordinates (g_1, …, g_r, β) with
b' = β': ρ = x + β − β' ≥ N0, so ρ ∈ rB and the new good tuple has r coordinates with sum x + β − β'.
Hence x + β − β' ∈ G.

*A starting point.* Claim: there is x0 ∈ G with A ≤ x0 and x0 + b0 ≤ N2 − LR.
Order a good tuple y_1 ≥ … ≥ y_k and let σ be the sum of the r smallest coordinates; σ ≤ rV/k ≤ V/2
(as r/k ≤ (s−1)/(2s−1) < 1/2).
 - If σ ≥ A, take x0 = σ. Then x0 + b0 + LR + k(N0+R) ≤ V/2 + (k+1)A ≤ V, because V ≥ 2(k+1)A.
 - If σ < A: the s largest coordinates y_1, …, y_s are disjoint from the r smallest (k ≥ s + r), and their
   sum is ≥ sV/k. Take b* from Lemma M. Then y_1 + … + y_s − b* ≥ sV/k − 5A ≥ N0 because
   V ≥ 3kA ≥ (k/s)(5A + N0). By the Rule, there is a good tuple containing b* and the r smallest old
   coordinates. Let x0 = b* + (the r − 1 smallest old coordinates) (x0 = b* if r = 1). Then
   A ≤ x0 < 5A + A = 6A, and x0 + b0 + LR + k(N0+R) ≤ 6A + (k+1)A ≤ V.

*Contradiction.* N1 + LR = A ≤ x0 ≤ N2 − LR, so by Lemma D, G ⊇ [x0, N2 − LR] ∩ ℤ. In particular
x0 + b0 ∈ G ⊂ rB. But x0 ∈ rB gives x0 + b0 ∈ (r+1)B = sB. This contradicts (E0). ∎

Remarks. (1) For s = 2 this is Lemma E of `proof-h4.md` (G ⊂ B, a long interval inside B). For s = 3 it supersedes
Lemma I: instead of extracting "n − (b_1+…+b_6) ∈ 2B", the same triple rule is fed into the drift lemma and
produces a long interval inside 2B, which is already absurd. (2) The requirement k ≥ 2s − 1 is used twice:
to bring β into the tuple without touching g_1..g_r, and to build x0.

## 4. A structural lemma

**Lemma P.** If (j, j+1) is absent for j = 1, 2, 3, 4, 5 (i.e. e ≥ 6), then 2B ∩ 5B ≠ ∅ (indeed it is unbounded).

**Proof.** Suppose 2B ∩ 5B contains no element ≥ M, where M ≥ N0. Let X = B ∪ 3B ∪ 5B. Let x ∈ X,
x ≥ M + R, β, β' ∈ Φ, y = x + β − β' (so y ≥ M and x − β' ≥ M ≥ N0).
 - x ∈ 3B: y ∈ jB for some j ≤ 5, so x + β ∈ 4B ∩ (j+1)B; j + 1 ∈ {3, 5} is excluded, so j ∈ {1, 3, 5}: y ∈ X.
 - x ∈ 5B: x − β' ∈ iB for some i ≤ 5, so x ∈ (i+1)B ∩ 5B; i + 1 ∈ {4, 6} is excluded, and i + 1 = 2 is
   excluded because x ≥ M. So i ∈ {2, 4} and y = (x − β') + β ∈ 3B ∪ 5B ⊂ X.
 - x ∈ B: y ∈ jB for some j ≤ 5, so x + β ∈ 2B ∩ (j+1)B; j + 1 = 3 is excluded, and j + 1 = 5 is excluded
   because x + β ≥ M. So j ∈ {1, 3, 5}: y ∈ X.
X ⊇ B is unbounded, so by Lemma D (N1 = M + R, N2 = ∞) X contains all integers ≥ some x0. Take z ∈ 2B,
z ≥ max(x0, M): z ∈ B, 3B or 5B, i.e. z ∈ B ∩ 2B, 2B ∩ 3B, or (z ≥ M) 2B ∩ 5B. All three are excluded. ∎


## 5. Proof of the Theorem

Suppose n ∉ 15B. In each case a bound n < (explicit constant depending only on B) is derived.

### Case e ≤ 2
There is m ∈ 2B ∩ 3B (if m' ∈ B ∩ 2B take m = m' + b0). Then 4m ∈ 8B ∩ 9B ∩ 10B ∩ 11B ∩ 12B. For
n' ≥ N0 + 4m, n' − 4m ∈ jB with j ≤ 5 and 4m ∈ (13 − j)B: so 13B contains all n' ≥ N0 + 4m, hence 15B contains
all integers ≥ N0 + 4m + 2b0. So n < N0 + 4m + 2b0.

### Case e = 3
B ∩ 2B = 2B ∩ 3B = ∅ and m ∈ 3B ∩ 4B. Then 2m ∈ 6B ∩ 7B ∩ 8B and 3m ∈ 9B ∩ 10B ∩ 11B ∩ 12B.
Let n ≥ 3m + 23A. x := n − 3m ≥ N0, so x ∈ jB, j ≤ 5; (cut) with 3m ∈ 12B, 11B, 10B excludes j = 3, 4, 5.
So x ∈ B ∪ 2B, and V := n − 2m = x + m ∈ 5B (x ∈ B: use m ∈ 4B; x ∈ 2B: use m ∈ 3B).
Engine Lemma with s = 2 (r = 1), k = 5, Z = 2m, V ≥ 23A = (3·5+8)A:
(E0) B ∩ 2B = ∅. j = 2: (A) 2B ∩ 3B = ∅. j = 3, 4, 5: (C) needs Z ∈ aB with a = 15 − (5−2+1+j) = 11 − j
= 8, 7, 6. True. Hence n ∈ 15B, contradiction. So n < 3m + 23A.

### Case e = 4
(1,2), (2,3), (3,4) absent; ω = p_1+…+p_4 = q_1+…+q_5 ∈ 4B ∩ 5B. 2ω ∈ 8B ∩ 9B ∩ 10B.
Let n ≥ 2ω + 32A and x := n − 2ω ≥ 32A. By (reach) and (cut) with 2ω ∈ 10B: x ∈ jB with j ∈ {1,2,3,4}.

Claim: x ∈ 3B ∪ 4B.
 - x ∈ B: x − b0 ≥ N0, so x − b0 ∈ jB. j = 1: x ∈ B ∩ 2B, excluded. j = 4: x ∈ 5B, n = 2ω + x ∈ (10+5)B.
   j = 5: x ∈ 6B, n ∈ (9+6)B. So j ∈ {2, 3}: x ∈ 3B ∪ 4B.
 - x ∈ 2B, x = c + c', c ≥ c': c − b0 ≥ x/2 − b0 ≥ N0, so c − b0 ∈ jB and x ∈ (j+2)B. j = 1: x ∈ 2B ∩ 3B,
   excluded. j = 3, 4, 5: x ∈ 5B, 6B, 7B and n ∈ (10+5)B, (9+6)B, (8+7)B. So j = 2: x ∈ 4B.
So V := n − ω = x + ω ∈ 8B (x ∈ 4B: use ω ∈ 4B; x ∈ 3B: use ω ∈ 5B), V ≥ 32A = (3·8+8)A.
Engine Lemma with s = 3 (r = 2), k = 8 ≥ 5, Z = ω: (E0) 2B ∩ 3B = ∅. j = 1: (A) 3B ∩ 2B = ∅.
j = 3: (A) 3B ∩ 4B = ∅. j = 4: (C) a = 15 − (8−3+1+4) = 5. j = 5: (C) a = 4. True. Contradiction.
So n < 2ω + 32A.

(No case distinction on other echoes is needed. For h(4) this case needed both lemmas E and I.)

### Case e = 5
(j, j+1) absent for j ≤ 4; m ∈ 5B ∩ 6B; 2m ∈ 10B ∩ 11B ∩ 12B.
Let n ≥ 2m + 29A, x := n − 2m. (cut) with 10, 11, 12 excludes x ∈ 5B, 4B, 3B; so x ∈ B ∪ 2B and
V := n − m = x + m ∈ 7B (x ∈ B: m ∈ 6B; x ∈ 2B: m ∈ 5B), V ≥ 29A = (3·7+8)A.
Engine Lemma with s = 3, k = 7, Z = m: (E0) 2B ∩ 3B = ∅; j = 1, 3: (A); j = 4: (C) a = 15 − (7−3+1+4) = 6;
j = 5: (C) a = 5. Contradiction. So n < 2m + 29A.

### Case e = 6
(j, j+1) absent for j ≤ 5; m ∈ 6B ∩ 7B; 2m ∈ 12B ∩ 13B ∩ 14B.
Let n ≥ 2m + 41A, x := n − 2m. (cut) with 14, 13, 12 excludes x ∈ B, 2B, 3B; so x ∈ 4B ∪ 5B and
V := n − m = x + m ∈ 11B (x ∈ 4B: m ∈ 7B; x ∈ 5B: m ∈ 6B), V ≥ 41A = (3·11+8)A.
Engine Lemma with s = 5 (r = 4), k = 11 ≥ 9, Z = m: (E0) 4B ∩ 5B = ∅. j = 3: (A) 5B ∩ 4B = ∅.
j = 5: (A) 5B ∩ 6B = ∅. j = 1: (C) a = 15 − (11−5+1+1) = 7. j = 2: (C) a = 6. Contradiction.
So n < 2m + 41A.

(Sanity check of sharpness: with target 14 instead of 15 the same argument needs n − m ∈ 10B, which fails
exactly when x ∈ 5B only; in B = {2,5} mod 16 the missing class of 14B is of that type.)

### Case e ≥ 7 (including e = ∞)
(j, j+1) is absent for j = 1, …, 6. By Lemma P fix g ∈ 2B ∩ 5B. Four sub-cases; they are exhaustive because
(iv) is the negation of (i) ∨ (ii) ∨ (iii).

**(i) (2,4) present.** Take h ∈ 2B ∩ 4B. 3h ∈ 6B ∩ 8B ∩ 10B ∩ 12B, so y := 3h + g lies in
(8+2)B, (6+5)B, (10+2)B, (8+5)B, (12+2)B = 10B, …, 14B. Lemma L: n < N0 + 3h + g.

**(ii) (2,4) absent, (3,5) present.** Take h' ∈ 3B ∩ 5B. Z1 := g + h' ∈ 7B ∩ 8B (7 = 2+5, 8 = 5+3) and
Z2 := g + 2h' ∈ 10B ∩ 11B ∩ 12B ∩ 13B (10 = 2+3+5, 11 = 5+3+3, 12 = 2+5+5, 13 = 5+3+5).
Let n ≥ g + 2h' + 20A, u' := n − Z2 ≥ 20A ≥ N0 and u := n − Z1 = u' + h' ≥ 20A.
 - (cut) with Z2 ∈ 13B, 12B, 11B, 10B: u' ∉ 2B, 3B, 4B, 5B. So u' ∈ B, hence u = u' + h' ∈ 4B (use h' ∈ 3B).
 - Engine Lemma with s = 2 (r = 1), k = 4 ≥ 3, Z = Z1, V = u ≥ 20A = (3·4+8)A: (E0) B ∩ 2B = ∅.
   j = 2: (A) 2B ∩ 3B = ∅. j = 3: (A) 2B ∩ 4B = ∅ (sub-case hypothesis). j = 4: (C) a = 15 − (4−2+1+4) = 8,
   Z1 ∈ 8B. j = 5: (C) a = 7, Z1 ∈ 7B. So n ∈ 15B, contradiction.
 Hence n < g + 2h' + 20A.

**(iii) (2,4) absent, (3,5) absent, (4,6) present.** Take h ∈ 4B ∩ 6B. Z1 := g + h ∈ 8B (8 = 2+6) and
Z2 := 2g + h ∈ 10B ∩ 11B ∩ 13B ∩ 14B (2g ∈ 4B ∩ 7B ∩ 10B; 10 = 4+6, 11 = 7+4, 13 = 7+6, 14 = 10+4).
Let n ≥ 2g + h + 47A, u' := n − Z2 ≥ N0 and u := n − Z1 = u' + g.
 - (cut) with Z2 ∈ 14B, 13B, 11B, 10B: u' ∉ B, 2B, 4B, 5B. So u' ∈ 3B, hence u = u' + g ∈ 5B (use g ∈ 2B),
   and n = Z1 + u ∈ (8+5)B = 13B.
 - Engine Lemma with s = 4 (r = 3), k = 13 ≥ 7, Z = 0, V = n ≥ 47A = (3·13+8)A: (E0) 3B ∩ 4B = ∅.
   j = 1: (A) 4B ∩ 2B = ∅ (sub-case hypothesis). j = 2: (A) 4B ∩ 3B = ∅. j = 4: (A) 4B ∩ 5B = ∅.
   j = 5: (C) a = 15 − (13−4+1+5) = 0, Z = 0 ∈ 0B. So n ∈ 15B, contradiction.
 Hence n < 2g + h + 47A.
 (The hypothesis "(3,5) absent" is not used in the argument of (iii); see the remark after (iv).)

**(iv) (2,4) absent and (4,6) absent** (then (3,5) is absent too). This cannot happen.
Let x ∈ 3B, x ≥ N0 + R, β, β' ∈ Φ. ρ := x + β − β' ≥ N0 lies in jB for some j ≤ 5, and x + β = ρ + β' lies in
4B ∩ (j+1)B. j + 1 = 2, 3, 5, 6 are all absent with 4. So j = 3: ρ ∈ 3B. By Lemma D (X = 3B, N1 = N0 + R,
N2 = ∞) and since 3B is unbounded, 3B contains all integers ≥ some x0 ∈ 3B. Then x0 + b0 ∈ 3B ∩ 4B.
Contradiction.

Remark. Since (iii) does not use "(3,5) absent", the sub-cases could be reorganised as: (i) (2,4) present;
(iii') (2,4) absent, (4,6) present; (iv) (2,4), (4,6) absent. Sub-case (ii) is then redundant ((3,5) present
implies (4,6) present). It is kept as an independent second argument for part of the range.

This completes the proof: in every case n is bounded by a constant depending only on B. ∎

Summary of the thresholds: a failure n ∉ 15B satisfies
n < N0 + 4m + 2b0 (e ≤ 2), 3m + 23A (e = 3), 2ω + 32A (e = 4), 2m + 29A (e = 5), 2m + 41A (e = 6),
and for e ≥ 7: N0 + 3h + g, g + 2h' + 20A, or 2g + h + 47A in sub-cases (i), (ii), (iii),
where m, ω, g, h, h' are any fixed elements of the stated intersections and A = N0 + R + LR.

## 6. The Lean file

`H5.lean` defines `S B j n` (n is a sum of exactly j elements of B) and proves

    theorem erdos336_h5 (B : Nat → Prop)
        (reach : ∃ N0, ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n)
        (spread : ∀ d, (∀ b b', B b → B b' → b' ≤ b → d ∣ b - b') → d = 1) :
        ∃ N, ∀ n, N ≤ n → S B 15 n

It uses core Lean 4 only. It compiles under Lean 4.36 and in the Lean 4 web editor (live.lean-lang.org,
December 2026). The formal proof follows Sections 2 to 5 with these differences: the Engine Lemma is proved
once in a form that takes the s-rule as a hypothesis and is then instantiated for (s, k) = (2,5), (3,8), (3,7),
(5,11), (4,13); the thresholds are different constants; in the case e ≥ 7 it uses the split (i), (iii), (iv).
Sections 1.1 and 1.2 are not formalised.

## References

- P. Erdős, R. L. Graham, On bases with an exact order, Acta Arith. 37 (1980), 201–207.
- J. C. M. Nash, Some applications of a theorem of M. Kneser, J. Number Theory 44 (1993), 1–8.
- A. Plagne, À propos de la fonction X d'Erdős et Graham, Ann. Inst. Fourier 54 (2004), 1717–1767. Gives
  15 <= X(5) <= 17.
- V. Lambert, T. H. Lê, A. Plagne, Additive bases in groups, arXiv:1508.02662.

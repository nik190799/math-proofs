# h(6) = 20 (Erdős problem 336, the case r = 6)

Status: the Theorem below is formalised in `H6.lean` (Lean 4, no external libraries), which compiles with no
`sorry` and depends only on the axioms `propext`, `Classical.choice`, `Quot.sound`. The formal file contains
the lemmas of Sections 2 to 4, all 46 cases of Section 6 and the proof that the cases are exhaustive.
Sections 1.1 and 1.2 (the link to the definition of h(6), and the lower-bound example) are short hand
arguments; the example is also checked by `code/example.py`. Not peer reviewed.

The argument extends the one for h(5) in `proof-h5.md`. The Engine Lemma used there appears in a form without
a target (Lemma R), and the structural lemma is stated for arbitrary sets of lengths (Lemma I). The case
analysis is longer: 46 cases, listed in full in Appendix A.

## 1. Statement and conventions

B is a set of non-negative integers; jB is the set of sums of exactly j elements of B (repetition allowed).

- Reach(6): there is N0 such that every integer n ≥ N0 lies in B ∪ 2B ∪ … ∪ 6B.
- Spread: the differences of elements of B have gcd 1.

**Theorem.** Reach(6) and Spread imply that 20B contains every sufficiently large integer.

### 1.1 Why this gives h(6) = 20

With the definitions of [erdosproblems.com/336](https://www.erdosproblems.com/336) (see `proof-h4.md`,
Section 1.1): a basis of order 6 satisfies Reach(6); a set with an exact order satisfies Spread; and if kA
contains all large integers then so does (k+1)A. So by the Theorem h(6) <= 20. The known bounds were
20 <= h(6) <= 23 (Plagne 2004).

### 1.2 The lower bound

Let A be the set of positive integers congruent to 3 or 5 mod 21. Mod 21, the sums of exactly j elements are
the classes 3j + 2i, 0 <= i <= j. For j = 1, …, 6 these cover every class, and without j = 6 they do not: A is
a basis of order 6. For j = 19 there are 20 classes and the class 13 is missing; for j = 20 all 21 classes
occur: the exact order is 20. (`code/example.py` checks this on an initial segment.) Hence h(6) >= 20, which
is the lower bound of Plagne (2004).

### 1.3 Scope

As for h(4) and h(5): the statement corresponds to removing the least element of an exact basis. The
Erdős–Graham function X(6) for the removal of an arbitrary element is not claimed here.

### 1.4 Conventions

Throughout, h = 6, T = 20 and K = 20 (levels are only considered up to K). B is infinite (by Reach).

**Present / absent (note the change from the case r = 5).** For 1 ≤ i < j ≤ 20 the pair (i, j) is *present* if
iB ∩ jB is **infinite** and *absent* if iB ∩ jB is **finite**. Fix an integer M* larger than every element of
every finite intersection iB ∩ jB (1 ≤ i < j ≤ 20). So:

  (abs) if (i, j) is absent, then no integer x ≥ M* lies in iB ∩ jB.

**Fact 1.** If iB ∩ jB ≠ ∅ then (i+1, j+1) is present (add the infinitely many b ∈ B). Hence: present
(i, j) ⟹ present (i+1, j+1); absent (i+1, j+1) ⟹ absent (i, j) (indeed iB ∩ jB = ∅).

So for each difference d the pairs (a, a+d) are absent for a < t_d and present for a ≥ t_d, for some threshold
t_d ∈ {1, 2, …, ∞}. The *first echo* is e = t_1: (j, j+1) is absent for j < e, and (e, e+1) is present if e < ∞.

**Witnesses and known elements.** Whenever a pair (a, b) is assumed present we fix a *witness*
w ∈ aB ∩ bB with w ≥ M* (possible: the intersection is infinite). A *known element* is a sum z of finitely
many witnesses and finitely many copies of b0 = min B. Its *level set* L(z) ⊂ {1..20} is computed from the
level sets {a, b} of the witnesses and {1} of b0 by L(z + z') ⊇ L(z) + L(z'): z ∈ ℓB for every ℓ ∈ L(z).

**Fact 2.** If a known element z contains at least one witness and has two levels a < b in L(z), then
(a, b) is present. (z ≥ M* and z ∈ aB ∩ bB; use (abs).) A set of case hypotheses in which some known element
has two levels forming an absent pair is therefore contradictory ("impossible pattern").

**Types.** For an integer x, τ(x) = { k ∈ {1..20} : x ∈ kB }.

**compat.** For levels a, b: compat(a, b) means a = b or the pair {a, b} is not absent.

## 2. Fixed data and the basic lemmas

Fix N0 as in Reach(6) (N0 ≥ 1). Fix a finite Φ ⊂ B whose differences have gcd 1, R = max Φ, and an identity
1 = (β_1 − β'_1) + … + (β_L − β'_L) with β_i, β'_i ∈ Φ. b0 = min B ≤ R.

**Lemma D (drift).** (As for r = 4 and r = 5.) Let X be a set of
integers and N1 ≤ N2 ≤ ∞. Suppose that for every x ∈ X with N1 ≤ x ≤ N2 and all β, β' ∈ Φ we have
x + β − β' ∈ X. If x0 ∈ X and N1 + LR ≤ x0 ≤ N2 − LR, then X contains every integer of [x0, N2 − LR].
(Proof: for x ∈ X ∩ [N1 + LR, N2 − LR] walk x → x + β_1 − β'_1 → … → x + 1; all intermediate points are within
LR of x, hence in [N1, N2], hence in X by induction along the walk.)

**Reach sets.** A set F ⊂ {1..6} is a *reach set* with threshold N_F if every integer x ≥ N_F lies in jB for
some j ∈ F (i.e. τ(x) ∩ F ≠ ∅). By Reach(6), H := {1,…,6} is a reach set with threshold N0.

**Lemma M (medium element).** For every A' ≥ N0 there is b* ∈ B with A' ≤ b* ≤ 6A'.
(6A' ≥ N0 is a sum of at most six elements of B; the largest is ≥ A' and ≤ 6A'.)

**Subtraction rule (cut).** If z ∈ ℓB and x − z ∈ kB then x ∈ (k + ℓ)B. Hence, for a known
element z: τ(x − z) + L(z) ⊂ τ(x) as far as levels ≤ 20 are concerned. Equivalently, if τ(x) ⊂ D then
τ(x − z) ⊂ D ⊖ L(z) := { k : for every ℓ ∈ L(z), k + ℓ ∈ D or k + ℓ > 20 }.

## 3. Lemma R (the s-rule; the Engine Lemma in pure form)

**Lemma R.** Let F be a reach set with threshold N_F. Let s ≥ 1 and k ≥ max(1, 2s − 1) be integers with
s ≤ 7, k ≤ 20. If s ≥ 2 assume that (s − 1, s) is absent. Put

    N' = max(N0, N_F, M*),   A' = N' + R + LR,   C = (4k + 8)·A'.

Then every V ∈ kB with V ≥ C satisfies: there is j ∈ F with j ≠ s − 1 such that

    (s, j+1) is present   and   V ∈ (k − s + 1 + j)B.

(In words: take s of the k summands of V, remove one element of B from their sum, and re-represent the rest
with j ∈ F summands; the "trivial" outcome j = s − 1 cannot be the only one that ever occurs.)

How it is used: for x large and k ∈ τ(x), the lemma gives a level k' = k − s + 1 + j which is in τ(x) if
k' ≤ 20. If for every j ∈ F \ {s−1} either (s, j+1) is absent or k' ≤ 20 is known not to be in τ(x), we get
a contradiction, i.e. k ∉ τ(x). This is the line "k out: s=…, F=…" of Appendix A.

**Proof.**
*Case s = 1* (no hypothesis on pairs; k ≥ 1). Write V = y_1 + … + y_k with y_i ∈ B, y_1 the largest. Then
y_1 ≥ V/k ≥ N' + b0, so y_1 − b0 ≥ N' ≥ N_F lies in jB for some j ∈ F. So y_1 ∈ B ∩ (j+1)B with y_1 ≥ M*
and j + 1 ≥ 2: by (abs), (1, j+1) is present. And V = (y_1 − b0) + b0 + y_2 + … + y_k ∈ (j + 1 + k − 1)B
= (k − s + 1 + j)B. Note j ≠ 0 = s − 1.

*Case s ≥ 2.* Put r = s − 1. Suppose the conclusion fails for V:

  (†) for every j ∈ F with j ≠ r: (s, j+1) is absent, or V ∉ (k − s + 1 + j)B.

Call (y_1, …, y_k) ∈ B^k *good* if y_1 + … + y_k = V. Good tuples exist.

*Rule.* Let (y_i) be good, I a set of s indices, b' ∈ B, and ρ := Σ_{i∈I} y_i − b'. If ρ ≥ N' then ρ ∈ rB;
consequently, writing ρ = ρ_1 + … + ρ_r (ρ_i ∈ B), the tuple obtained by replacing the s coordinates
(y_i)_{i∈I} by the s coordinates (b', ρ_1, …, ρ_r) is good.
Proof of the Rule: ρ ≥ N_F, so ρ ∈ jB for some j ∈ F. Suppose j ≠ r. Then σ := Σ_{i∈I} y_i = ρ + b' lies in
sB ∩ (j+1)B, j + 1 ≠ s, and σ ≥ ρ ≥ M*; by (abs) the pair (s, j+1) is not absent, i.e. present. Also
V = ρ + b' + Σ_{i∉I} y_i is a sum of j + 1 + (k − s) elements of B. This contradicts (†). So j = r.

*The set G.* Let G be the set of integers x such that x is the sum of r coordinates of some good tuple.
G ⊂ rB.

*Invariance.* Put N1 = N' + R and N2 = V − k(N' + R). Claim: if x ∈ G, N1 ≤ x ≤ N2 and β, β' ∈ Φ, then
x + β − β' ∈ G. Take a good tuple and r coordinates g_1, …, g_r of it with sum x. There are k − r ≥ s other
coordinates (as k ≥ 2s − 1); their sum is V − x ≥ k(N' + R). Let I be the set of the s largest of the other
coordinates; their sum S satisfies S ≥ (s/(k−r))·(V − x) ≥ (s/k)·k(N' + R) ≥ N' + R, so S − β ≥ N'. By the Rule
(with b' = β) we get a good tuple which still contains g_1, …, g_r and now contains β. Apply the Rule to the s
coordinates (g_1, …, g_r, β) with b' = β': ρ = x + β − β' ≥ N1 − R = N', so ρ ∈ rB and the new good tuple has r
coordinates with sum x + β − β'. Hence x + β − β' ∈ G.

*A starting point.* Claim: there is x0 ∈ G with A' ≤ x0 and x0 + b0 ≤ N2 − LR. Order a good tuple
y_1 ≥ … ≥ y_k and let σ be the sum of the r smallest coordinates; σ ≤ rV/k ≤ V/2 (as r/k ≤ (s−1)/(2s−1) < 1/2).
 - If σ ≥ A', take x0 = σ. Then x0 + b0 + LR + k(N' + R) ≤ V/2 + (k+1)A' ≤ V, because V ≥ 2(k+1)A'.
 - If σ < A': the s largest coordinates y_1, …, y_s are disjoint from the r smallest (k ≥ s + r), and their
   sum is ≥ sV/k. Take b* from Lemma M (A' ≤ b* ≤ 6A'). Then y_1 + … + y_s − b* ≥ sV/k − 6A' ≥ N', because
   V ≥ (k/s)·7A' (true: (k/s)·7 ≤ 3.5k ≤ 4k + 8). By the Rule there is a good tuple containing b* and the r
   smallest old coordinates. Let x0 = b* + (the r − 1 smallest old coordinates) (x0 = b* if r = 1). Then
   A' ≤ x0 < 6A' + A' = 7A', and x0 + b0 + LR + k(N' + R) ≤ 7A' + (k+1)A' = (k+8)A' ≤ V.

*Contradiction.* N1 + LR = A' ≤ x0 ≤ N2 − LR, so by Lemma D, G ⊇ [x0, N2 − LR] ∩ ℤ. In particular
x0 + b0 ∈ G ⊂ rB. But x0 ∈ rB gives x0 + b0 ∈ (r+1)B = sB. So x0 + b0 ∈ rB ∩ sB and x0 + b0 ≥ A' ≥ M*,
contradicting (abs) for the absent pair (r, s). Hence (†) is false. ∎

**Relation to the Engine Lemma of `proof-h5.md`.** Same proof. Differences:
(1) h = 6 instead of 5, so Lemma M gives b* ≤ 6A' and the constant is (4k+8) instead of (3k+8);
(2) the reach set F replaces {1..5} (only used in the first line of the Rule);
(3) "absent" means "finite intersection", which costs the constant M* inside N';
(4) there is no n, Z or target: hypothesis (C_j) "Z ∈ aB, so n would be in 15B" of the case r = 5 is replaced by the
    plain statement V ∈ (k − s + 1 + j)B in the conclusion. The earlier lemma is recovered by adding Z;
(5) the case s = 1 (largest summand) is included; for r = 5 it was used inline (case e = 4).


## 4. Lemma I (invariant reach sets; the general form of Lemma P)

**Lemma I.** Let 𝓕 be a finite list of reach sets containing H = {1..6}. Let I ⊂ {1..6} be non-empty.
Suppose that for every i ∈ I at least one of the following holds:

  (J)  there is no pair (j, c) with j ∈ {1..6} \ I, c ∈ {2..7} \ I, compat(i+1, j+1), compat(i, c) and
       compat(j, c);
  (U)  for some F ∈ 𝓕 there is no j ∈ F \ I with compat(i+1, j+1);
  (Dn) for some F ∈ 𝓕 there is no c ∈ {2..7} \ I with c − 1 ∈ F and compat(i, c).

Then I is a reach set.

**Proof.** Let N1 = max(M*, N_F : F ∈ 𝓕) + R and X = ⋃_{i∈I} iB. Claim: if x ∈ X, x ≥ N1 and
β, β' ∈ Φ then y := x + β − β' ∈ X. Suppose not. Fix i ∈ I with x ∈ iB. Note x, y, x + β ≥ M* and y, x − β'
are ≥ every N_F.
 - For each F ∈ 𝓕, y ∈ jB for some j ∈ F, and j ∉ I since y ∉ X. Then x + β = y + β' lies in
   (i+1)B ∩ (j+1)B, so compat(i+1, j+1) by (abs). (We call such j an *up-level*.)
 - For each F ∈ 𝓕, x − β' ∈ i'B for some i' ∈ F. Put c = i' + 1 ∈ {2..7}. Then x ∈ iB ∩ cB, so compat(i, c);
   and y = (x − β') + β ∈ cB, so c ∉ I. (We call such c a *down-level*.)
 - Any up-level j and down-level c obtained in this way satisfy y ∈ jB ∩ cB, so compat(j, c).
 Taking F = H in the first two items and using the third gives a pair (j, c) contradicting (J). The first
 item contradicts (U), the second contradicts (Dn). So the claim holds.
 X contains iB for some i, which is unbounded; take x0 ∈ X with x0 ≥ N1 + LR. By Lemma D (N2 = ∞), X contains
 every integer ≥ x0. So I is a reach set with threshold N_I = x0. ∎

The structural lemma of `proof-h5.md` is the case h = 5, I = {1,3,5}, 𝓕 = {H}, with (J) for each i. If a singleton {a} is a
reach set and a < e, the hypotheses are contradictory (large elements of (a+1)B would lie in aB ∩ (a+1)B);
Appendix A reaches this contradiction through Lemma R with s = 1.


## 5. How a case is closed (the format of Appendix A)

A *case* is a set of hypotheses "pair present" / "pair absent" (with Fact 1 applied: A(a,b) makes
(a', a'+b−a) absent for all a' ≤ a). Pairs not mentioned are *unknown*; an unknown pair is never used as
absent and never used as present. In each case we must show that all large n lie in 20B. Suppose n is large
and n ∉ 20B, and let S = τ(n) ⊂ {1,…,19}. For every integer x that is large enough, S_x = τ(x) satisfies:

 (T1) S_x meets every reach set (reach sets are produced by Lemma I, starting from H);
 (T2) S_x contains no absent pair (by (abs));
 (T3) for every k ∈ S_x and every admissible (s, F) of Lemma R: some level k − s + 1 + j, with j ∈ F \ {s−1}
      and (s, j+1) not absent, is in S_x or exceeds 20;
 (T4) for every known element z: τ(x − z) ⊂ D ⊖ L(z) whenever S_x ⊂ D, and τ(x − z) again satisfies (T1)-(T4).

The derivation for a leaf keeps a set D of levels "still possible" for the current type and shrinks it:

 - `k out: s=…,F=… [ … ]`  : level k is removed from D by (T3): the bracket lists, for each j ∈ F \ {s−1},
   either "(s,j+1)abs" or the level k − s + 1 + j, which is ≤ 20 and not (or no longer) in D.
 - `no level of the reach set F is left. []` : D ∩ F = ∅, contradiction with (T1). The goal is closed.
 - `Subtract an element z with levels L: … lies within D'` : by (T4), the type S' of x − z lies within
   D' = D ⊖ L; the indented lines below derive a contradiction for S'.
 - `Case k in S (so C not in S)` / `Case k not in S` : case split; C consists of levels that form an absent
   pair with k (T2).
 - `reach set I: …` : I is a reach set by Lemma I; for each i ∈ I the line names which of (J), (U), (Dn) holds
   ("no compatible (j,c)", "no up-level in reach set F", "no down-level c with c−1 in reach set F").
 - `impossible pattern. … ` : Fact 2.

**Thresholds.** Each leaf uses finitely many reach sets (thresholds N_F given by Lemma I), finitely many
instances of Lemma R with k ≤ 20 (threshold 88·A' with A' = max(N0, M*, N_F) + R + LR, the maximum over the
reach sets of the leaf), and at most two nested subtractions of known elements z, z'. So the derivation
applies to every n ≥ 88·A' + z + z'. Hence in each leaf, n ∉ 20B implies n < C_leaf := 88·A' + 2·Z_leaf where
Z_leaf is the largest known element subtracted in that leaf. All these constants depend only on B (through N0,
R, L, M*, the chosen witnesses and the thresholds of the reach sets). Unlike for r = 5 they are not fully
explicit, because M* and the starting points x0 of Lemma I are existence statements.

## 6. Proof of the Theorem

Let e be the first echo. Cases: e ≤ 2; e = 3, 4, 5, 6, 7; e ≥ 8 (this includes e = ∞). They are exhaustive.

### Case e ≤ 2
(e, e+1) is present, so there is m ∈ 2B ∩ 3B (if m' ∈ B ∩ 2B take m = m' + b0). Then 5m ∈ 10B ∩ 11B ∩ … ∩ 15B.
For n' ≥ N0 + 5m, n' − 5m ∈ jB with j ≤ 6 and 5m ∈ (16 − j)B. So 16B contains all n' ≥ N0 + 5m, and 20B
contains all integers ≥ N0 + 5m + 4b0.

### Cases e = 3, …, 7 and e ≥ 8: the case tree
The tree splits on pairs (a, b) with b ≤ 6 only. Notation: P(a,b) = "(a,b) present", A(a,b) = "(a,b) absent".
Leaves (46): "closed, depth d" means a derivation with at most d nested subtractions; "impossible" means Fact 2.


The full derivations of all 46 leaves are in Appendix A. Seven of them are written out here in prose as
worked examples. Throughout, n is large, n ∉ 20B.

**e = 3.** (1,2), (2,3) absent; m ∈ 3B ∩ 4B, so z := 4m has levels 12, 13, 14, 15, 16. Let x = n − 4m
and S' = τ(x). By (cut), S' contains none of 4, …, 8, so S' ∩ {1..6} ⊂ {1, 2, 3}.
 - 2 ∉ S': Lemma R with s = 1, k = 2, F = H gives a level 2 + j ∈ S' with (1, j+1) present; j = 1 is excluded
   ((1,2) absent), and j = 2, …, 6 give levels 4, …, 8.
 - 3 ∉ S': Lemma R with s = 2, k = 3 ((1,2) absent, k ≥ 3): a level 2 + j ∈ S', j ≠ 1, (2, j+1) present; j = 2
   is excluded ((2,3) absent), and j = 3, …, 6 give levels 5, …, 8.
 - 1 ∉ S': Lemma R with s = 1, k = 1: a level 1 + j ∈ S' with j ≥ 2: levels 3, …, 7, all excluded now.
 So S' ∩ {1..6} = ∅, contradicting Reach(6).

**e = 4.** (1,2), (2,3), (3,4) absent; m ∈ 4B ∩ 5B. Let x = n − 2m; 2m has levels 8, 9, 10, so
S' = τ(x) ⊂ {1..9} ∪ {13..20}.
 - 8 ∉ S': Lemma R with s = 3, k = 8 ((2,3) absent, k ≥ 5): a level 6 + j ∈ S' with j ∈ {1,3,4,5,6} and
   (3, j+1) present; j = 1 needs (2,3), j = 3 needs (3,4), both absent; j = 4, 5, 6 give 10, 11, 12 ∉ S'.
 - Now let x' = x − (m + 2b0); m + 2b0 has levels 6, 7. If x' ∈ jB with j ≤ 6 then j + 6, j + 7 ∈ S'. But
   S' ⊂ {1..7, 9, 13..20} contains no two consecutive levels j + 6, j + 7 with 7 ≤ j + 6 ≤ 12.
 Contradiction with Reach(6).

**e = 5, (1,3) present.** m ∈ 5B ∩ 6B, w ∈ B ∩ 3B. z := 2m + 2w + b0 has levels
{10,11,12} + {2,4,6} + 1 = {13, …, 19}. For j ≤ 6, 20 − j ∈ L(z), so n − z ∈ jB would give n ∈ 20B. (A ladder.)

**e = 5, (1,3) and (2,4) absent.** m ∈ 5B ∩ 6B; x = n − 2m, 2m has levels 10, 11, 12, so
S' = τ(x) ⊂ {1..7} ∪ {11..20}. Lemma R, in this order:
 - 5 ∉ S' (s = 2, k = 5): levels 4 + j, j ≠ 1; j = 2, 3 need (2,3), (2,4), absent; j = 4, 5, 6 give 8, 9, 10.
 - 6 ∉ S' (s = 3, k = 6): levels 4 + j, j ≠ 2; j = 1, 3 need (2,3), (3,4), absent; j = 4, 5, 6 give 8, 9, 10.
 - 7 ∉ S' (s = 4, k = 7): levels 4 + j, j ≠ 3; j = 1, 2, 4 need (2,4), (3,4), (4,5), absent; j = 5, 6 give 9, 10.
 - 2, 3, 4, 1 ∉ S' (s = 1): levels k + j with j ≥ 3 (j = 1, 2 need (1,2), (1,3)): for k = 2: 5, 6, 7, 8;
   k = 3: 6, …, 9; k = 4: 7, …, 10; k = 1: 4, 5, 6, 7. All excluded.
 So S' ∩ {1..6} = ∅. Contradiction.

**e ≥ 8, (3,5) and (3,6) present** (the leaf containing the extremal example {3, 5} mod 21).
w ∈ 3B ∩ 5B, w' ∈ 3B ∩ 6B. z := 3w + w' has levels {9,11,13,15} + {3,6} = {12,14,15,16,17,18,19}, and beyond 20.
For j ≤ 6, 20 − j ∈ L(z). Ladder: n − z ∈ jB gives n ∈ 20B. (With target 19 this fails at j = 6: 13 ∉ L(z).)

**e ≥ 8, (4,6) and (3,6) present, (1,3), (2,4), (3,5), (1,4), (2,5), (1,5) absent.** S = τ(n).
 - For even k ∈ {10, 12, …, 18}: Lemma R with s = 5 ((4,5) absent, k ≥ 9) gives a level k − 4 + j ∈ S, j ≠ 4,
   (5, j+1) present; j = 1, 2, 3, 5 need (2,5), (3,5), (4,5), (5,6), absent; so j = 6 and k + 2 ∈ S. Starting
   from k = 18 (which would give 20 ∈ S) and going down: 18, 16, 14, 12, 10 ∉ S.
 - z := w' + 6b0 has levels 9, 12 (w' ∈ 3B ∩ 6B). If n − z ∈ jB, j ≤ 6, then j + 9, j + 12 ∈ S ⊂
   {1..9, 11, 13, 15, 17, 19}: j + 9 odd forces j even, then j + 12 ∈ {14, 16, 18} is even. Contradiction.

**e ≥ 8, all of (1,3), (2,4), (3,5), (4,6), (1,4), (2,5), (1,5) absent** (the analogue of sub-case (iv) for
r = 5). This pattern is impossible. Claim: {4} is a reach set. Use Lemma I with I = {4}, i = 4,
condition (J): an up-level j ≠ 4 needs compat(5, j+1), and (2,5), (3,5), (4,5), (5,6) are absent, so j = 6;
a down-level c ≠ 4 needs compat(4, c), and (2,4), (3,4), (4,5), (4,6) are absent, so c = 7; but (6, 7) is
absent. So every large integer lies in 4B. Then a large element of 5B lies in 4B ∩ 5B: contradiction with
(4,5) absent. (Appendix A phrases the last step through Lemma R with s = 1, F = {4}.)

### Table of leaves

| first echo | case | how it is closed |
|---|---|---|
| e = 3 | - | closed, depth 1 |
| e = 4 | - | closed, depth 2 |
| e = 5 | P(1,3) | closed, depth 1 |
| e = 5 | A(1,3)P(2,4) | closed, depth 1 |
| e = 5 | A(1,3)A(2,4) | closed, depth 1 |
| e = 6 | P(1,3) | closed, depth 1 |
| e = 6 | A(1,3)P(2,4) | closed, depth 1 |
| e = 6 | A(1,3)A(2,4) | closed, depth 2 |
| e = 7 | P(1,3) | closed, depth 1 |
| e = 7 | A(1,3)P(2,4) | closed, depth 1 |
| e = 7 | A(1,3)A(2,4)P(1,4)P(3,5) | impossible: w{1,4}+w{3,5} has levels {4,6,7,9}, so (6,7) is present, but it is absent. |
| e = 7 | A(1,3)A(2,4)P(1,4)A(3,5) | closed, depth 2 |
| e = 7 | A(1,3)A(2,4)A(1,4)P(3,5) | closed, depth 1 |
| e = 7 | A(1,3)A(2,4)A(1,4)A(3,5) | closed, depth 2 |
| e ≥ 8 | P(1,3)P(1,4) | impossible: w{1,3}+w{1,4} has levels {2,4,5,7}, so (4,5) is present, but it is absent. |
| e ≥ 8 | P(1,3)A(1,4)P(2,5) | impossible: w{1,3}+w{2,5} has levels {3,5,6,8}, so (5,6) is present, but it is absent. |
| e ≥ 8 | P(1,3)A(1,4)A(2,5)P(1,5)P(3,6) | impossible: w{1,3}+w{3,6} has levels {4,6,7,9}, so (6,7) is present, but it is absent. |
| e ≥ 8 | P(1,3)A(1,4)A(2,5)P(1,5)A(3,6) | closed, depth 0 |
| e ≥ 8 | P(1,3)A(1,4)A(2,5)A(1,5)P(3,6) | impossible: w{1,3}+w{3,6} has levels {4,6,7,9}, so (6,7) is present, but it is absent. |
| e ≥ 8 | P(1,3)A(1,4)A(2,5)A(1,5)A(3,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)P(2,4)P(1,4) | impossible: w{2,4}+w{1,4} has levels {3,5,6,8}, so (5,6) is present, but it is absent. |
| e ≥ 8 | A(1,3)P(2,4)A(1,4)P(2,5) | impossible: w{2,4}+w{2,5} has levels {4,6,7,9}, so (6,7) is present, but it is absent. |
| e ≥ 8 | A(1,3)P(2,4)A(1,4)A(2,5)P(1,5)P(3,6) | impossible: w{2,4}+w{3,6} has levels {5,7,8,10}, so (7,8) is present, but it is absent. |
| e ≥ 8 | A(1,3)P(2,4)A(1,4)A(2,5)P(1,5)A(3,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)P(2,4)A(1,4)A(2,5)A(1,5)P(3,6) | impossible: w{2,4}+w{3,6} has levels {5,7,8,10}, so (7,8) is present, but it is absent. |
| e ≥ 8 | A(1,3)P(2,4)A(1,4)A(2,5)A(1,5)A(3,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)A(2,4)P(1,4)P(3,5) | impossible: w{1,4}+w{3,5} has levels {4,6,7,9}, so (6,7) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)P(1,4)A(3,5)P(1,5) | impossible: w{1,4}+w{1,5} has levels {2,5,6,9}, so (5,6) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)P(1,4)A(3,5)A(1,5)P(4,6) | impossible: w{1,4}+w{4,6} has levels {5,7,8,10}, so (7,8) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)P(1,4)A(3,5)A(1,5)A(4,6)P(2,6) | impossible: w{1,4}+w{2,6} has levels {3,6,7,10}, so (6,7) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)P(1,4)A(3,5)A(1,5)A(4,6)A(2,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)P(3,5)P(2,5) | impossible: w{3,5}+w{2,5} has levels {5,7,8,10}, so (7,8) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)P(3,5)A(2,5)P(1,5)P(3,6) | impossible: w{1,5}+w{3,6} has levels {4,7,8,11}, so (7,8) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)P(3,5)A(2,5)P(1,5)A(3,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)P(3,5)A(2,5)A(1,5)P(3,6) | closed, depth 1 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)P(3,5)A(2,5)A(1,5)A(3,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)P(2,5)P(1,5) | impossible: w{2,5}+w{1,5} has levels {3,6,7,10}, so (6,7) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)P(2,5)A(1,5)P(4,6) | closed, depth 1 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)P(2,5)A(1,5)A(4,6)P(2,6) | impossible: w{2,5}+w{2,6} has levels {4,7,8,11}, so (7,8) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)P(2,5)A(1,5)A(4,6)A(2,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)P(1,5)P(4,6)P(3,6) | impossible: w{1,5}+w{3,6} has levels {4,7,8,11}, so (7,8) is present, but it is absent. |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)P(1,5)P(4,6)A(3,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)P(1,5)A(4,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)A(1,5)P(4,6)P(3,6) | closed, depth 1 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)A(1,5)P(4,6)A(3,6) | closed, depth 0 |
| e ≥ 8 | A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)A(1,5)A(4,6) | closed, depth 0 |

This completes the proof, given Appendix A: in every leaf, n ∉ 20B implies n < C_leaf. ∎

## 7. The Lean file

`H6.lean` defines `S B j n` (n is a sum of exactly j elements of B) and proves

    theorem erdos336_h6 (B : Nat → Prop)
        (reach : ∃ N0, ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n ∨ S B 6 n)
        (spread : ∀ d, (∀ b b', B b → B b' → b' ≤ b → d ∣ b - b') → d = 1) :
        ∃ N, ∀ n, N ≤ n → S B 20 n

It uses core Lean 4 only and compiles under Lean 4.36. "Absent" is formalised as
`Ab B i j := ∃ M, ∀ x, M ≤ x → S B i x → S B j x → False` and "present" as its negation. The formal proof
follows Sections 2 to 6: Lemma R, Lemma I, the subtraction rule and Facts 1 and 2 are proved once; each of
the 46 leaves of Appendix A is a separate lemma; the main theorem is a nested case distinction on `Ab B a b`,
so that the exhaustiveness of the case tree is checked by Lean. Lemma M is not needed in the formal proof.
Sections 1.1 and 1.2 are not formalised.

## References

- P. Erdős, R. L. Graham, On bases with an exact order, Acta Arith. 37 (1980), 201–207.
- J. C. M. Nash, Some applications of a theorem of M. Kneser, J. Number Theory 44 (1993), 1–8.
- A. Plagne, À propos de la fonction X d'Erdős et Graham, Ann. Inst. Fourier 54 (2004), 1717–1767. Gives
  20 <= X(6) <= 23.
- V. Lambert, T. H. Lê, A. Plagne, Additive bases in groups, arXiv:1508.02662.

## Appendix A. The complete case analysis

Header of a leaf: the case, then for information the final minimal reach sets, the witnesses, and the absent pairs
in the form {d: 'a<t'} meaning "(a, a+d) is absent for a < t". `w{a,b}` is the witness of the present pair (a,b), `b` is b0.

```
=== first echo e = 3 ===
LEAF e3 - : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{3,4}']. Absent: {1: 'a<3'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {12,13,14,15,16}: the type S' of the difference lies within {1,2,3,9,10,11,12,13,14,15,16,17,18,19,20}.
    2 out: s=1,F={1,2,3,4,5,6} [j=1:(1,2)abs; j=2:4; j=3:5; j=4:6; j=5:7; j=6:8]
    3 out: s=2,F={1,2,3,4,5,6} [j=2:(2,3)abs; j=3:5; j=4:6; j=5:7; j=6:8]
    1 out: s=1,F={1,2,3,4,5,6} [j=1:(1,2)abs; j=2:3; j=3:4; j=4:5; j=5:6; j=6:7]
    no level of the reach set {1,2,3,4,5,6} is left. []
=== first echo e = 4 ===
LEAF e4 - : closed at depth 2. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{4,5}']. Absent: {1: 'a<4'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {8,9,10}: the type S' of the difference lies within {1,2,3,4,5,6,7,8,9,13,14,15,16,17,18,19,20}.
    8 out: s=3,F={1,2,3,4,5,6} [j=1:(2,3)abs; j=3:(3,4)abs; j=4:10; j=5:11; j=6:12]
    left: S within {1,2,3,4,5,6,7,9,13,14,15,16,17,18,19,20}. Subtract an element z with levels {6,7}: the type S' of the difference lies within {7,8,9,10,11,12,13,14,15,16,17,18,19,20}.
      no level of the reach set {1,2,3,4,5,6} is left. []
=== first echo e = 5 ===
LEAF e5 P(1,3) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{5,6}', '{1,3}']. Absent: {1: 'a<5'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {13,14,15,16,17,18,19}: the type S' of the difference lies within {8,9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e5 A(1,3)P(2,4) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{5,6}', '{2,4}']. Absent: {1: 'a<5', 2: 'a<2'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {12,13,14,15,16,17,18,19}: the type S' of the difference lies within {9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e5 A(1,3)A(2,4) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{5,6}']. Absent: {1: 'a<5', 2: 'a<3'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {10,11,12}: the type S' of the difference lies within {1,2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20}.
    5 out: s=2,F={1,2,3,4,5,6} [j=2:(2,3)abs; j=3:(2,4)abs; j=4:8; j=5:9; j=6:10]
    6 out: s=3,F={1,2,3,4,5,6} [j=1:(2,3)abs; j=3:(3,4)abs; j=4:8; j=5:9; j=6:10]
    7 out: s=4,F={1,2,3,4,5,6} [j=1:(2,4)abs; j=2:(3,4)abs; j=4:(4,5)abs; j=5:9; j=6:10]
    2 out: s=1,F={1,2,3,4,5,6} [j=1:(1,2)abs; j=2:(1,3)abs; j=3:5; j=4:6; j=5:7; j=6:8]
    3 out: s=1,F={1,2,3,4,5,6} [j=1:(1,2)abs; j=2:(1,3)abs; j=3:6; j=4:7; j=5:8; j=6:9]
    4 out: s=1,F={1,2,3,4,5,6} [j=1:(1,2)abs; j=2:(1,3)abs; j=3:7; j=4:8; j=5:9; j=6:10]
    1 out: s=1,F={1,2,3,4,5,6} [j=1:(1,2)abs; j=2:(1,3)abs; j=3:4; j=4:5; j=5:6; j=6:7]
    no level of the reach set {1,2,3,4,5,6} is left. []
=== first echo e = 6 ===
LEAF e6 P(1,3) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{6,7}', '{1,3}']. Absent: {1: 'a<6'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {12,13,14,15,16,17,18,19}: the type S' of the difference lies within {9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e6 A(1,3)P(2,4) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{6,7}', '{2,4}']. Absent: {1: 'a<6', 2: 'a<2'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {14,15,16,17,18,19}: the type S' of the difference lies within {7,8,9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e6 A(1,3)A(2,4) : closed at depth 2. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{6,7}']. Absent: {1: 'a<6', 2: 'a<3'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {6,7}: the type S' of the difference lies within {1,2,3,4,5,6,7,8,9,10,11,12,15,16,17,18,19,20}.
    11 out: s=4,F={1,2,3,4,5,6} [j=1:(2,4)abs; j=2:(3,4)abs; j=4:(4,5)abs; j=5:13; j=6:14]
    left: S within {1,2,3,4,5,6,7,8,9,10,12,15,16,17,18,19,20}. Subtract an element z with levels {6,7}: the type S' of the difference lies within {1,2,3,9,10,11,12,13,14,15,16,17,18,19,20}.
      1 out: s=1,F={1,2,3,4,5,6} [j=1:(1,2)abs; j=2:(1,3)abs; j=3:4; j=4:5; j=5:6; j=6:7]
      2 out: s=1,F={1,2,3,4,5,6} [j=1:(1,2)abs; j=2:(1,3)abs; j=3:5; j=4:6; j=5:7; j=6:8]
      3 out: s=2,F={1,2,3,4,5,6} [j=2:(2,3)abs; j=3:(2,4)abs; j=4:6; j=5:7; j=6:8]
      no level of the reach set {1,2,3,4,5,6} is left. []
=== first echo e = 7 ===
LEAF e7 P(1,3) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{7,8}', '{1,3}']. Absent: {1: 'a<7'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {12,13,14,15,16,17,18,19}: the type S' of the difference lies within {9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e7 A(1,3)P(2,4) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{7,8}', '{2,4}']. Absent: {1: 'a<7', 2: 'a<2'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {14,15,16,17,18,19}: the type S' of the difference lies within {7,8,9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e7 A(1,3)A(2,4)P(1,4)P(3,5) : impossible pattern. w{1,4}+w{3,5} has levels {4,6,7,9}, so (6,7) is present, but it is absent. []
LEAF e7 A(1,3)A(2,4)P(1,4)A(3,5) : closed at depth 2. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{7,8}', '{1,4}']. Absent: {1: 'a<7', 2: 'a<4'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {7,8}: the type S' of the difference lies within {1,2,3,4,5,6,7,8,9,10,11,14,15,16,17,18,19,20}.
    9 out: s=3,F={1,2,3,4,5,6} [j=1:(2,3)abs; j=3:(3,4)abs; j=4:(3,5)abs; j=5:12; j=6:13]
    10 out: s=4,F={1,2,3,4,5,6} [j=1:(2,4)abs; j=2:(3,4)abs; j=4:(4,5)abs; j=5:12; j=6:13]
    6 out: s=3,F={1,2,3,4,5,6} [j=1:(2,3)abs; j=3:(3,4)abs; j=4:(3,5)abs; j=5:9; j=6:10]
    7 out: s=4,F={1,2,3,4,5,6} [j=1:(2,4)abs; j=2:(3,4)abs; j=4:(4,5)abs; j=5:9; j=6:10]
    left: S within {1,2,3,4,5,8,11,14,15,16,17,18,19,20}. Subtract an element z with levels {7,8}: the type S' of the difference lies within {7,8,9,10,11,12,13,14,15,16,17,18,19,20}.
      no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e7 A(1,3)A(2,4)A(1,4)P(3,5) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{7,8}', '{3,5}']. Absent: {1: 'a<7', 2: 'a<3', 3: 'a<2'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {14,15,16,17,18,19}: the type S' of the difference lies within {7,8,9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e7 A(1,3)A(2,4)A(1,4)A(3,5) : closed at depth 2. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{7,8}']. Absent: {1: 'a<7', 2: 'a<4', 3: 'a<2'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {7,8}: the type S' of the difference lies within {1,2,3,4,5,6,7,8,9,10,11,14,15,16,17,18,19,20}.
    9 out: s=3,F={1,2,3,4,5,6} [j=1:(2,3)abs; j=3:(3,4)abs; j=4:(3,5)abs; j=5:12; j=6:13]
    10 out: s=4,F={1,2,3,4,5,6} [j=1:(2,4)abs; j=2:(3,4)abs; j=4:(4,5)abs; j=5:12; j=6:13]
    6 out: s=3,F={1,2,3,4,5,6} [j=1:(2,3)abs; j=3:(3,4)abs; j=4:(3,5)abs; j=5:9; j=6:10]
    7 out: s=4,F={1,2,3,4,5,6} [j=1:(2,4)abs; j=2:(3,4)abs; j=4:(4,5)abs; j=5:9; j=6:10]
    left: S within {1,2,3,4,5,8,11,14,15,16,17,18,19,20}. Subtract an element z with levels {7,8}: the type S' of the difference lies within {7,8,9,10,11,12,13,14,15,16,17,18,19,20}.
      no level of the reach set {1,2,3,4,5,6} is left. []
=== first echo e >= 8 ===
LEAF e8 P(1,3)P(1,4) : impossible pattern. w{1,3}+w{1,4} has levels {2,4,5,7}, so (4,5) is present, but it is absent. []
LEAF e8 P(1,3)A(1,4)P(2,5) : impossible pattern. w{1,3}+w{2,5} has levels {3,5,6,8}, so (5,6) is present, but it is absent. []
LEAF e8 P(1,3)A(1,4)A(2,5)P(1,5)P(3,6) : impossible pattern. w{1,3}+w{3,6} has levels {4,6,7,9}, so (6,7) is present, but it is absent. []
LEAF e8 P(1,3)A(1,4)A(2,5)P(1,5)A(3,6) : closed at depth 0. Reach sets: ['{5}', '{6}', '{2}', '{3}', '{4}', '{1}']. Witnesses: ['{1,3}', '{1,5}']. Absent: {1: 'a<8', 3: 'a<4'}
  reach set {2,4,6}: i=2: up-levels j in [], down-levels c in [7], no compatible (j,c); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: up-levels j in [1, 3], down-levels c in [], no compatible (j,c)
  reach set {5,6}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3]); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {5}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3])
  reach set {6}: i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {2}: i=2: no up-level in reach set [5] (up-levels [4, 6])
  reach set {3}: i=3: no down-level c with c-1 in reach set [5] (down-levels [5, 7])
  reach set {4}: i=4: no up-level in reach set [5] (up-levels [2, 6])
  reach set {1}: i=1: no up-level in reach set [2] (up-levels [3, 5, 6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={3} [j=3:(1,4)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16,17 out: s=1,F={3} [j=3:(1,4)abs]
  18 out: s=1,F={2} [j=2:20]
  19 out: s=1,F={3} [j=3:(1,4)abs]
  no level of the reach set {5} is left. []
LEAF e8 P(1,3)A(1,4)A(2,5)A(1,5)P(3,6) : impossible pattern. w{1,3}+w{3,6} has levels {4,6,7,9}, so (6,7) is present, but it is absent. []
LEAF e8 P(1,3)A(1,4)A(2,5)A(1,5)A(3,6) : closed at depth 0. Reach sets: ['{5}', '{6}', '{2}', '{3}', '{4}', '{1}']. Witnesses: ['{1,3}']. Absent: {1: 'a<8', 3: 'a<4', 4: 'a<2'}
  reach set {2,4,6}: i=2: up-levels j in [], down-levels c in [7], no compatible (j,c); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: up-levels j in [1, 3], down-levels c in [], no compatible (j,c)
  reach set {5,6}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3]); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {5}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3])
  reach set {6}: i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {2}: i=2: no up-level in reach set [5] (up-levels [4, 6])
  reach set {3}: i=3: no down-level c with c-1 in reach set [5] (down-levels [5, 7])
  reach set {4}: i=4: no up-level in reach set [5] (up-levels [2, 6])
  reach set {1}: i=1: no up-level in reach set [2] (up-levels [3, 5, 6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={3} [j=3:(1,4)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16,17 out: s=1,F={3} [j=3:(1,4)abs]
  18 out: s=1,F={2} [j=2:20]
  19 out: s=1,F={3} [j=3:(1,4)abs]
  no level of the reach set {5} is left. []
LEAF e8 A(1,3)P(2,4)P(1,4) : impossible pattern. w{2,4}+w{1,4} has levels {3,5,6,8}, so (5,6) is present, but it is absent. []
LEAF e8 A(1,3)P(2,4)A(1,4)P(2,5) : impossible pattern. w{2,4}+w{2,5} has levels {4,6,7,9}, so (6,7) is present, but it is absent. []
LEAF e8 A(1,3)P(2,4)A(1,4)A(2,5)P(1,5)P(3,6) : impossible pattern. w{2,4}+w{3,6} has levels {5,7,8,10}, so (7,8) is present, but it is absent. []
LEAF e8 A(1,3)P(2,4)A(1,4)A(2,5)P(1,5)A(3,6) : closed at depth 0. Reach sets: ['{5}', '{6}', '{2}', '{3}', '{4}', '{1}']. Witnesses: ['{2,4}', '{1,5}']. Absent: {1: 'a<8', 2: 'a<2', 3: 'a<4'}
  reach set {2,4,6}: i=2: up-levels j in [], down-levels c in [7], no compatible (j,c); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: up-levels j in [1, 3], down-levels c in [], no compatible (j,c)
  reach set {5,6}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3]); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {5}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3])
  reach set {6}: i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {2}: i=2: no up-level in reach set [5] (up-levels [4, 6])
  reach set {3}: i=3: no down-level c with c-1 in reach set [5] (down-levels [5, 7])
  reach set {4}: i=4: no up-level in reach set [5] (up-levels [2, 6])
  reach set {1}: i=1: no up-level in reach set [2] (up-levels [3, 5, 6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={2} [j=2:(1,3)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16,17,18,19 out: s=1,F={2} [j=2:(1,3)abs]
  no level of the reach set {5} is left. []
LEAF e8 A(1,3)P(2,4)A(1,4)A(2,5)A(1,5)P(3,6) : impossible pattern. w{2,4}+w{3,6} has levels {5,7,8,10}, so (7,8) is present, but it is absent. []
LEAF e8 A(1,3)P(2,4)A(1,4)A(2,5)A(1,5)A(3,6) : closed at depth 0. Reach sets: ['{5}', '{6}', '{2}', '{3}', '{4}', '{1}']. Witnesses: ['{2,4}']. Absent: {1: 'a<8', 2: 'a<2', 3: 'a<4', 4: 'a<2'}
  reach set {2,4,6}: i=2: up-levels j in [], down-levels c in [7], no compatible (j,c); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: up-levels j in [1, 3], down-levels c in [], no compatible (j,c)
  reach set {5,6}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3]); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {5}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3])
  reach set {6}: i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {2}: i=2: no up-level in reach set [5] (up-levels [4, 6])
  reach set {3}: i=3: no down-level c with c-1 in reach set [5] (down-levels [5, 7])
  reach set {4}: i=4: no up-level in reach set [5] (up-levels [2, 6])
  reach set {1}: i=1: no up-level in reach set [2] (up-levels [3, 5, 6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={2} [j=2:(1,3)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16,17,18,19 out: s=1,F={2} [j=2:(1,3)abs]
  no level of the reach set {5} is left. []
LEAF e8 A(1,3)A(2,4)P(1,4)P(3,5) : impossible pattern. w{1,4}+w{3,5} has levels {4,6,7,9}, so (6,7) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)P(1,4)A(3,5)P(1,5) : impossible pattern. w{1,4}+w{1,5} has levels {2,5,6,9}, so (5,6) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)P(1,4)A(3,5)A(1,5)P(4,6) : impossible pattern. w{1,4}+w{4,6} has levels {5,7,8,10}, so (7,8) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)P(1,4)A(3,5)A(1,5)A(4,6)P(2,6) : impossible pattern. w{1,4}+w{2,6} has levels {3,6,7,10}, so (6,7) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)P(1,4)A(3,5)A(1,5)A(4,6)A(2,6) : closed at depth 0. Reach sets: ['{6}', '{1}', '{2}', '{3}', '{4}', '{5}']. Witnesses: ['{1,4}']. Absent: {1: 'a<8', 2: 'a<5', 4: 'a<3'}
  reach set {2,5}: i=2: up-levels j in [6], down-levels c in [7], no compatible (j,c); i=5: up-levels j in [], down-levels c in [7], no compatible (j,c)
  reach set {3,5}: i=3: no up-level in reach set [2, 5] (up-levels [6]); i=5: no down-level c with c-1 in reach set [2, 5] (down-levels [2, 7])
  reach set {4,5}: i=4: no up-level in reach set [2, 5] (up-levels [1, 6]); i=5: no down-level c with c-1 in reach set [2, 5] (down-levels [2, 7])
  reach set {6}: i=6: no down-level c with c-1 in reach set [3, 5] (down-levels [3])
  reach set {1}: i=1: no up-level in reach set [2, 5] (up-levels [4, 6])
  reach set {2}: i=2: no down-level c with c-1 in reach set [2, 5] (down-levels [5, 7])
  reach set {3}: i=3: no up-level in reach set [3, 5] (up-levels [6])
  reach set {4}: i=4: no up-level in reach set [4, 5] (up-levels [1, 6])
  reach set {5}: i=5: no up-level in reach set [6] (up-levels [2])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={1} [j=1:(1,2)abs]
  14 out: s=1,F={6} [j=6:20]
  15,16,17,18,19 out: s=1,F={1} [j=1:(1,2)abs]
  no level of the reach set {6} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)P(3,5)P(2,5) : impossible pattern. w{3,5}+w{2,5} has levels {5,7,8,10}, so (7,8) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)A(1,4)P(3,5)A(2,5)P(1,5)P(3,6) : impossible pattern. w{1,5}+w{3,6} has levels {4,7,8,11}, so (7,8) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)A(1,4)P(3,5)A(2,5)P(1,5)A(3,6) : closed at depth 0. Reach sets: ['{5}', '{6}', '{2}', '{3}', '{4}', '{1}']. Witnesses: ['{3,5}', '{1,5}']. Absent: {1: 'a<8', 2: 'a<3', 3: 'a<4'}
  reach set {2,4,6}: i=2: up-levels j in [], down-levels c in [7], no compatible (j,c); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: up-levels j in [1, 3], down-levels c in [], no compatible (j,c)
  reach set {5,6}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3]); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {5}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3])
  reach set {6}: i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {2}: i=2: no up-level in reach set [5] (up-levels [4, 6])
  reach set {3}: i=3: no down-level c with c-1 in reach set [5] (down-levels [5, 7])
  reach set {4}: i=4: no up-level in reach set [5] (up-levels [2, 6])
  reach set {1}: i=1: no up-level in reach set [2] (up-levels [5, 6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={2} [j=2:(1,3)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16,17,18,19 out: s=1,F={2} [j=2:(1,3)abs]
  no level of the reach set {5} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)P(3,5)A(2,5)A(1,5)P(3,6) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{3,5}', '{3,6}']. Absent: {1: 'a<8', 2: 'a<3', 3: 'a<3', 4: 'a<2'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {12,14,15,16,17,18,19}: the type S' of the difference lies within {7,9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)P(3,5)A(2,5)A(1,5)A(3,6) : closed at depth 0. Reach sets: ['{5}', '{6}', '{2}', '{3}', '{4}', '{1}']. Witnesses: ['{3,5}']. Absent: {1: 'a<8', 2: 'a<3', 3: 'a<4', 4: 'a<2'}
  reach set {2,4,6}: i=2: up-levels j in [], down-levels c in [7], no compatible (j,c); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: up-levels j in [1, 3], down-levels c in [], no compatible (j,c)
  reach set {5,6}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3]); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {5}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3])
  reach set {6}: i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {2}: i=2: no up-level in reach set [5] (up-levels [4, 6])
  reach set {3}: i=3: no down-level c with c-1 in reach set [5] (down-levels [5, 7])
  reach set {4}: i=4: no up-level in reach set [5] (up-levels [2, 6])
  reach set {1}: i=1: no up-level in reach set [2] (up-levels [5, 6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={2} [j=2:(1,3)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16,17,18,19 out: s=1,F={2} [j=2:(1,3)abs]
  no level of the reach set {5} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)P(2,5)P(1,5) : impossible pattern. w{2,5}+w{1,5} has levels {3,6,7,10}, so (6,7) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)P(2,5)A(1,5)P(4,6) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{2,5}', '{4,6}']. Absent: {1: 'a<8', 2: 'a<4', 3: 'a<2', 4: 'a<2'}
  S = type of n (20 not in S).
  left: S within {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19}. Subtract an element z with levels {12,14,15,16,17,18,19,20}: the type S' of the difference lies within {7,9,10,11,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)P(2,5)A(1,5)A(4,6)P(2,6) : impossible pattern. w{2,5}+w{2,6} has levels {4,7,8,11}, so (7,8) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)P(2,5)A(1,5)A(4,6)A(2,6) : closed at depth 0. Reach sets: ['{6}', '{1}', '{2}', '{3}', '{4}', '{5}']. Witnesses: ['{2,5}']. Absent: {1: 'a<8', 2: 'a<5', 3: 'a<2', 4: 'a<3'}
  reach set {2,5}: i=2: up-levels j in [6], down-levels c in [7], no compatible (j,c); i=5: up-levels j in [], down-levels c in [7], no compatible (j,c)
  reach set {3,5}: i=3: no up-level in reach set [2, 5] (up-levels [6]); i=5: no down-level c with c-1 in reach set [2, 5] (down-levels [2, 7])
  reach set {4,5}: i=4: no up-level in reach set [2, 5] (up-levels [1, 6]); i=5: no down-level c with c-1 in reach set [2, 5] (down-levels [2, 7])
  reach set {6}: i=6: no down-level c with c-1 in reach set [3, 5] (down-levels [3])
  reach set {1}: i=1: no up-level in reach set [2, 5] (up-levels [4, 6])
  reach set {2}: i=2: no down-level c with c-1 in reach set [2, 5] (down-levels [5, 7])
  reach set {3}: i=3: no up-level in reach set [3, 5] (up-levels [6])
  reach set {4}: i=4: no up-level in reach set [4, 5] (up-levels [1, 6])
  reach set {5}: i=5: no up-level in reach set [6] (up-levels [2])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={1} [j=1:(1,2)abs]
  14 out: s=1,F={6} [j=6:20]
  15,16,17,18,19 out: s=1,F={1} [j=1:(1,2)abs]
  no level of the reach set {6} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)P(1,5)P(4,6)P(3,6) : impossible pattern. w{1,5}+w{3,6} has levels {4,7,8,11}, so (7,8) is present, but it is absent. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)P(1,5)P(4,6)A(3,6) : closed at depth 0. Reach sets: ['{5}', '{6}', '{2}', '{3}', '{4}', '{1}']. Witnesses: ['{1,5}', '{4,6}']. Absent: {1: 'a<8', 2: 'a<4', 3: 'a<4'}
  reach set {2,4,6}: i=2: up-levels j in [], down-levels c in [7], no compatible (j,c); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: up-levels j in [1, 3], down-levels c in [], no compatible (j,c)
  reach set {3,4,6}: i=3: no up-level in reach set [2, 4, 6] (up-levels [5]); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2])
  reach set {5,6}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3]); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {5}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3])
  reach set {6}: i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {2}: i=2: no up-level in reach set [5] (up-levels [6])
  reach set {3}: i=3: no down-level c with c-1 in reach set [5] (down-levels [7])
  reach set {4}: i=4: no up-level in reach set [5] (up-levels [6])
  reach set {1}: i=1: no up-level in reach set [2] (up-levels [5, 6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={2} [j=2:(1,3)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16,17,18,19 out: s=1,F={2} [j=2:(1,3)abs]
  no level of the reach set {5} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)P(1,5)A(4,6) : closed at depth 0. Reach sets: ['{4}', '{5}', '{6}', '{1}', '{2}', '{3}']. Witnesses: ['{1,5}']. Absent: {1: 'a<8', 2: 'a<5', 3: 'a<3'}
  reach set {4}: i=4: up-levels j in [6], down-levels c in [7], no compatible (j,c)
  reach set {5}: i=5: no up-level in reach set [4] (up-levels [1, 2])
  reach set {6}: i=6: no down-level c with c-1 in reach set [4] (down-levels [2, 3])
  reach set {1}: i=1: no up-level in reach set [4] (up-levels [5, 6])
  reach set {2}: i=2: no up-level in reach set [4] (up-levels [5, 6])
  reach set {3}: i=3: no up-level in reach set [4] (up-levels [6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={1} [j=1:(1,2)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16 out: s=1,F={4} [j=4:20]
  17,18,19 out: s=1,F={1} [j=1:(1,2)abs]
  no level of the reach set {4} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)A(1,5)P(4,6)P(3,6) : closed at depth 1. Reach sets: ['{1,2,3,4,5,6}']. Witnesses: ['{4,6}', '{3,6}']. Absent: {1: 'a<8', 2: 'a<4', 3: 'a<3', 4: 'a<2'}
  S = type of n (20 not in S).
  18 out: s=5,F={1,2,3,4,5,6} [j=1:(2,5)abs; j=2:(3,5)abs; j=3:(4,5)abs; j=5:(5,6)abs; j=6:20]
  16 out: s=5,F={1,2,3,4,5,6} [j=1:(2,5)abs; j=2:(3,5)abs; j=3:(4,5)abs; j=5:(5,6)abs; j=6:18]
  14 out: s=5,F={1,2,3,4,5,6} [j=1:(2,5)abs; j=2:(3,5)abs; j=3:(4,5)abs; j=5:(5,6)abs; j=6:16]
  12 out: s=5,F={1,2,3,4,5,6} [j=1:(2,5)abs; j=2:(3,5)abs; j=3:(4,5)abs; j=5:(5,6)abs; j=6:14]
  10 out: s=5,F={1,2,3,4,5,6} [j=1:(2,5)abs; j=2:(3,5)abs; j=3:(4,5)abs; j=5:(5,6)abs; j=6:12]
  left: S within {1,2,3,4,5,6,7,8,9,11,13,15,17,19}. Subtract an element z with levels {9,12}: the type S' of the difference lies within {10,12,13,14,15,16,17,18,19,20}.
    no level of the reach set {1,2,3,4,5,6} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)A(1,5)P(4,6)A(3,6) : closed at depth 0. Reach sets: ['{5}', '{6}', '{2}', '{3}', '{4}', '{1}']. Witnesses: ['{4,6}']. Absent: {1: 'a<8', 2: 'a<4', 3: 'a<4', 4: 'a<2'}
  reach set {2,4,6}: i=2: up-levels j in [], down-levels c in [7], no compatible (j,c); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: up-levels j in [1, 3], down-levels c in [], no compatible (j,c)
  reach set {3,4,6}: i=3: no up-level in reach set [2, 4, 6] (up-levels [5]); i=4: up-levels j in [], down-levels c in [7], no compatible (j,c); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2])
  reach set {5,6}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3]); i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {5}: i=5: no up-level in reach set [2, 4, 6] (up-levels [1, 3])
  reach set {6}: i=6: no down-level c with c-1 in reach set [2, 4, 6] (down-levels [2, 4])
  reach set {2}: i=2: no up-level in reach set [5] (up-levels [6])
  reach set {3}: i=3: no down-level c with c-1 in reach set [5] (down-levels [7])
  reach set {4}: i=4: no up-level in reach set [5] (up-levels [6])
  reach set {1}: i=1: no up-level in reach set [2] (up-levels [5, 6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13 out: s=1,F={2} [j=2:(1,3)abs]
  14 out: s=1,F={6} [j=6:20]
  15 out: s=1,F={5} [j=5:20]
  16,17,18,19 out: s=1,F={2} [j=2:(1,3)abs]
  no level of the reach set {5} is left. []
LEAF e8 A(1,3)A(2,4)A(1,4)A(3,5)A(2,5)A(1,5)A(4,6) : closed at depth 0. Reach sets: ['{4}', '{5}', '{6}', '{1}', '{2}', '{3}']. Witnesses: []. Absent: {1: 'a<8', 2: 'a<5', 3: 'a<3', 4: 'a<2'}
  reach set {4}: i=4: up-levels j in [6], down-levels c in [7], no compatible (j,c)
  reach set {5}: i=5: no up-level in reach set [4] (up-levels [1, 2])
  reach set {6}: i=6: no down-level c with c-1 in reach set [4] (down-levels [2, 3])
  reach set {1}: i=1: no up-level in reach set [4] (up-levels [5, 6])
  reach set {2}: i=2: no up-level in reach set [4] (up-levels [5, 6])
  reach set {3}: i=3: no up-level in reach set [4] (up-levels [6])
  S = type of n (20 not in S).
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19 out: s=1,F={4} [j=4:(1,5)abs]
  no level of the reach set {4} is left. []
```

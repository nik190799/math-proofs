# h(7) = 25, h(8) = 32 and h(9) = 39 (Erdős problem 336, the cases r = 7, 8, 9)

Status: the three Theorems below are formalised in `H7.lean`, `H8.lean` and `H9.lean` (Lean 4, no external
libraries), which compile with no `sorry` and depend only on the axioms `propext`, `Classical.choice`,
`Quot.sound`. The formal files contain the general lemmas, every case of the case analysis and the proof that
the cases are exhaustive. Sections 1.1 and 1.2 (the link to the definition of h(r), and the lower-bound
examples) are short hand arguments; the examples are also checked by `code/example.py`. Not peer reviewed.

The method is the one of `proof-h6.md`. Only the case analysis changes; it has 129, 337 and 996 cases for
r = 7, 8, 9 and is given in the Lean files only.

## 1. Statements

B is a set of non-negative integers; jB is the set of sums of exactly j elements of B (repetition allowed).

- Reach(r): there is N0 such that every integer n ≥ N0 lies in B ∪ 2B ∪ … ∪ rB.
- Spread: the differences of elements of B have gcd 1.

**Theorem (r = 7).** Reach(7) and Spread imply that 25B contains every sufficiently large integer.

**Theorem (r = 8).** Reach(8) and Spread imply that 32B contains every sufficiently large integer.

**Theorem (r = 9).** Reach(9) and Spread imply that 39B contains every sufficiently large integer.

In each case the number is T(r) = ⌊r(r+4)/3⌋, as for r = 2, …, 6 (4, 7, 10, 15, 20).

### 1.1 Why this gives h(7) = 25, h(8) = 32, h(9) = 39

With the definitions of [erdosproblems.com/336](https://www.erdosproblems.com/336) (see `proof-h4.md`,
Section 1.1): a basis of order r satisfies Reach(r); a set with an exact order satisfies Spread; and if kA
contains all large integers then so does (k+1)A. So by the Theorems h(7) <= 25, h(8) <= 32, h(9) <= 39. The
known bounds were 25 <= h(7) <= 30, 32 <= h(8) <= 39 and 39 <= h(9) <= 48 (Plagne 2004:
⌊r(r+4)/3⌋ <= h(r) <= r(r+1)/2 + ⌈(r−1)/3⌉).

### 1.2 The lower bounds

Let A be the set of positive integers congruent to a or a + 1 mod N, where (r, N, a) is (7, 26, 7),
(8, 33, 9) or (9, 40, 11). Mod N, the sums of exactly j elements are the classes ja + i, 0 <= i <= j. For
j = 1, …, r these cover every class, and without j = r they do not: A is a basis of order r. For j = N − 2
there are N − 1 classes, and one class is missing (11, 14 and 17 respectively); for j = N − 1 all N classes
occur: the exact order is N − 1 = 25, 32, 39. (`code/example.py` checks this on an initial segment.) Hence
h(7) >= 25, h(8) >= 32, h(9) >= 39, which are the lower bounds of Plagne (2004).

### 1.3 Scope

As for r = 4, 5, 6: the statements correspond to removing the least element of an exact basis. The
Erdős–Graham function X(r) for the removal of an arbitrary element is not claimed here.

## 2. The proof

Notation and lemmas are those of `proof-h6.md`, Sections 1.4 to 5, with 6 replaced by r and 20 by T(r):
"present" and "absent" pairs, witnesses, known elements and their level sets, Facts 1 and 2, Lemma D (drift),
the subtraction rule, Lemma R (the s-rule, for a reach set F ⊂ {1, …, r}) and Lemma I (reach sets, for
I ⊂ {1, …, r}, with down-levels c ∈ {2, …, r+1}). Their proofs do not depend on r except through constants.

**Case e ≤ 2** (e is the first echo). There is m ∈ 2B ∩ 3B. Then (r−1)m has the levels 2(r−1), …, 3(r−1), and
z = (r−1)m + (T − 3r + 2)·b0 has the r consecutive levels T − r, …, T − 1 (note 3r − 2 ≤ T(r)). For large n,
n − z lies in jB for some j ≤ r, and z ∈ (T − j)B, so n ∈ TB.

**Cases e ≥ 3.** A binary case tree on which pairs (a, b) are present or absent, as in Section 6 of
`proof-h6.md`. Each leaf is either an impossible pattern (Fact 2) or is closed by a derivation consisting of
instances of Lemma R, Lemma I, the subtraction rule and, from r = 8 on, one further elementary step: a
distinction "k ∈ τ(x)" / "k ∉ τ(x)" for a level k, using that τ(x) contains no absent pair. The trees have
129 leaves (r = 7), 337 leaves (r = 8) and 996 leaves (r = 9). In the Lean files each leaf is a separate
lemma (`leaf_1`, `leaf_2`, …; `leaf_0` is the case e ≤ 2), and the main theorem is a nested case distinction
on the absent pairs, so that the exhaustiveness of the tree is checked by Lean.

## 3. The Lean files

`H7.lean`, `H8.lean`, `H9.lean` define `S B j n` (n is a sum of exactly j elements of B) as in `H6.lean` and
prove

    theorem erdos336_h7 (B : Nat → Prop)
        (reach : ∃ N0, ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n ∨ S B 6 n ∨ S B 7 n)
        (spread : ∀ d, (∀ b b', B b → B b' → b' ≤ b → d ∣ b - b') → d = 1) :
        ∃ N, ∀ n, N ≤ n → S B 25 n

and the analogous `erdos336_h8` (lengths 1 to 8, conclusion `S B 32 n`) and `erdos336_h9` (lengths 1 to 9,
conclusion `S B 39 n`). They use core Lean 4 only and compile under Lean 4.36 (about 15 seconds, 40 seconds
and 3 minutes). `H9.lean` is 3.5 MB and may be too large for the Lean 4 web editor. Sections 1.1 and 1.2 are
not formalised.

## References

- P. Erdős, R. L. Graham, On bases with an exact order, Acta Arith. 37 (1980), 201–207.
- J. C. M. Nash, Some applications of a theorem of M. Kneser, J. Number Theory 44 (1993), 1–8.
- A. Plagne, À propos de la fonction X d'Erdős et Graham, Ann. Inst. Fourier 54 (2004), 1717–1767.
- V. Lambert, T. H. Lê, A. Plagne, Additive bases in groups, arXiv:1508.02662.

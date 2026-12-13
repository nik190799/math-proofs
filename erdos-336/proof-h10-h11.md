# h(10) = 46 and h(11) = 55 (Erdős problem 336, the cases r = 10, 11)

Status: the two Theorems below are formalised in `H10.lean` and `H11.lean` (Lean 4, no external libraries),
which compile with no `sorry` and depend only on the axioms `propext`, `Classical.choice`, `Quot.sound`.
Sections 1.1 and 1.2 (the link to the definition of h(r), and the lower-bound examples) are short hand
arguments; the examples are also checked by `code/example.py`. Not peer reviewed.

The method is the one of `proof-h6.md` and `proof-h7-h9.md`. Only the case analysis changes; it has 2777 cases
for r = 10 and 8664 cases for r = 11.

## 1. Statements

B is a set of non-negative integers; jB is the set of sums of exactly j elements of B (repetition allowed).
Reach(r) and Spread are as in `proof-h7-h9.md`.

**Theorem (r = 10).** Reach(10) and Spread imply that 46B contains every sufficiently large integer.

**Theorem (r = 11).** Reach(11) and Spread imply that 55B contains every sufficiently large integer.

In each case the number is T(r) = ⌊r(r+4)/3⌋.

### 1.1 Why this gives h(10) = 46 and h(11) = 55

As in `proof-h4.md`, Section 1.1, the Theorems give h(10) <= 46 and h(11) <= 55. The known bounds were
46 <= h(10) <= 58 and 55 <= h(11) <= 70 (Plagne 2004).

### 1.2 The lower bounds

Let A be the set of positive integers congruent to a or a + 1 mod N, where (r, N, a) is (10, 47, 10) or
(11, 56, 12). Mod N the sums of exactly j elements are the classes ja + i, 0 <= i <= j. For j = 1, …, r these
cover every class, and without j = r they do not: A is a basis of order r. For j = N − 2 one class is missing
(26 and 31 respectively); for j = N − 1 all classes occur: the exact order is N − 1 = 46, 55. Hence
h(10) >= 46 and h(11) >= 55. (For r = 10 the sets with a = 13 and a = 17 mod 47 are also extremal.)

### 1.3 Scope

As before: the statements correspond to removing the least element of an exact basis. The Erdős–Graham
function X(r) for the removal of an arbitrary element is not claimed here.

## 2. The proof

The lemmas and the case e ≤ 2 are as in `proof-h7-h9.md`, Section 2. For e ≥ 3 the case tree is built in the
same way. In these two files the case analysis is stored as data: each leaf is either an impossible pattern
(Fact 2) or a derivation made of instances of Lemma R, Lemma I, the subtraction rule and the distinction
"k ∈ τ(x) / k ∉ τ(x)". A Boolean checker, built from the formal versions of these lemmas, is proved sound in
the file ("a successful check implies the conclusion"), and the check of the whole tree, including its
exhaustiveness, is carried out by the Lean kernel (`decide +kernel`).

## 3. The Lean files

`H10.lean` and `H11.lean` define `S B j n` as in `H6.lean` and prove `erdos336_h10` (lengths 1 to 10,
conclusion `S B 46 n`) and `erdos336_h11` (lengths 1 to 11, conclusion `S B 55 n`), in the same form as
`erdos336_h7` in `proof-h7-h9.md`. They use core Lean 4 only. Under Lean 4.36 the checks take about 6 minutes
(`H10.lean`) and 31 minutes with about 4 GB of memory (`H11.lean`); they are too large for the Lean 4 web
editor. Sections 1.1 and 1.2 are not formalised.

## References

As in `proof-h7-h9.md`.

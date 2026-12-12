# Erdős problem 336: h(4) = 10, h(5) = 15 and h(6) = 20

[Erdős problem 336](https://www.erdosproblems.com/336) concerns additive bases. A set A of natural numbers is a basis of order r if every large integer is a sum of at most r elements of A, and it has exact order k if k is the least number such that every large integer is a sum of exactly k elements of A. h(r) is the largest exact order that a basis of order r can have. Erdős and Graham proved h(2) = 4, Nash proved h(3) = 7, and Plagne (2004) proved 10 ≤ h(4) ≤ 11, 15 ≤ h(5) ≤ 17 and 20 ≤ h(6) ≤ 23.

**Results.** h(4) = 10, h(5) = 15 and h(6) = 20.

Archived version with DOI: [10.5281/zenodo.25119232](https://doi.org/10.5281/zenodo.25119232).

**Theorem (r = 4).** Let B be a set of non-negative integers such that every large integer is a sum of at most 4 elements of B, and such that the differences of elements of B have greatest common divisor 1. Then every large integer is a sum of exactly 10 elements of B.

**Theorem (r = 5).** The same with at most 5 elements in the hypothesis and exactly 15 elements in the conclusion.

**Theorem (r = 6).** The same with at most 6 elements in the hypothesis and exactly 20 elements in the conclusion.

The proofs are elementary. They do not use Kneser's theorem and make no periodicity assumption on B.

| File | Content |
|---|---|
| `proof-h4.md` | The proof for r = 4, the link to the definition of h(4), and the lower-bound example |
| `H4.lean` | Lean 4 formalisation of the Theorem for r = 4 (core Lean only, no Mathlib) |
| `proof-h5.md` | The proof for r = 5, the link to the definition of h(5), and the lower-bound example |
| `H5.lean` | Lean 4 formalisation of the Theorem for r = 5 (core Lean only, no Mathlib) |
| `proof-h6.md` | The proof for r = 6, the link to the definition of h(6), the lower-bound example, and the full case analysis |
| `H6.lean` | Lean 4 formalisation of the Theorem for r = 6 (core Lean only, no Mathlib) |
| `code/example.py` | Checks the three examples showing that 9, 14 and 19 summands are not enough |
| `figures/` | Three explanatory pictures for r = 4 |

## Checking the Lean files

Paste `H4.lean`, `H5.lean` or `H6.lean` into [live.lean-lang.org](https://live.lean-lang.org), or run `lean H4.lean`, `lean H5.lean` and `lean H6.lean` with Lean 4. The expected output is the single line

    'erdos336_h4' depends on axioms: [propext, Classical.choice, Quot.sound]

respectively the same line with `erdos336_h5` or `erdos336_h6`.

## Status and caveats

- Not peer reviewed.
- The Lean files prove the three Theorems. The short steps that turn them into h(4) = 10, h(5) = 15 and h(6) = 20 (a set with an exact order has differences with gcd 1; the examples mod 11, mod 16 and mod 21) are proved by hand in Sections 1.1 and 1.2 of the three write-ups, and are not formalised.
- The statements are about h(r) as defined on the problem page. The values of the Erdős–Graham function X(4), X(5), X(6) for the removal of an arbitrary element of a basis are not claimed; see `proof-h4.md`, Section 1.3.
- Plagne (2004) records that a proof of X(4) = 10 was announced by Li around 1989 and never published. No published proof of h(4) = 10, h(5) = 15 or h(6) = 20 was found in a search of the literature, preprint servers and public repositories in December 2026.
- h(7) is not settled here. The archived version (DOI above) covers r = 4 and r = 5 only.
- Worked out with the help of an AI assistant.

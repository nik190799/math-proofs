# Erdős problem 336: h(4) = 10

[Erdős problem 336](https://www.erdosproblems.com/336) concerns additive bases. A set A of natural numbers is a basis of order r if every large integer is a sum of at most r elements of A, and it has exact order k if k is the least number such that every large integer is a sum of exactly k elements of A. h(r) is the largest exact order that a basis of order r can have. Erdős and Graham proved h(2) = 4, Nash proved h(3) = 7, and Plagne (2004) proved 10 ≤ h(4) ≤ 11.

**Result.** h(4) = 10.

**Theorem.** Let B be a set of non-negative integers such that every large integer is a sum of at most 4 elements of B, and such that the differences of elements of B have greatest common divisor 1. Then every large integer is a sum of exactly 10 elements of B.

The proof is elementary. It does not use Kneser's theorem and makes no periodicity assumption on B.

| File | Content |
|---|---|
| `proof-h4.md` | The proof, the link to the definition of h(4), and the lower-bound example |
| `H4.lean` | Lean 4 formalisation of the Theorem (core Lean only, no Mathlib) |
| `code/example.py` | Checks the example showing that 9 summands are not enough |
| `figures/` | Three explanatory pictures |

## Checking the Lean file

Paste `H4.lean` into [live.lean-lang.org](https://live.lean-lang.org), or run `lean H4.lean` with Lean 4. The expected output is the single line

    'erdos336_h4' depends on axioms: [propext, Classical.choice, Quot.sound]

## Status and caveats

- Not peer reviewed.
- The Lean file proves the Theorem. The two short steps that turn it into h(4) = 10 (a set with an exact order has differences with gcd 1; the example mod 11) are proved by hand in `proof-h4.md`, Sections 1.1 and 1.2, and are not formalised.
- The statement is about h(4) as defined on the problem page. The value of the Erdős–Graham function X(4) for the removal of an arbitrary element of a basis is not claimed; see `proof-h4.md`, Section 1.3.
- Plagne (2004) records that a proof of X(4) = 10 was announced by Li around 1989 and never published. No published proof of h(4) = 10 was found in a search of the literature, preprint servers and public repositories in December 2026.
- The method does not settle h(5).
- Worked out with the help of an AI assistant.

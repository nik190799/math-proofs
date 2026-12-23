# Erdős problem 336: h(r) = ⌊r(r+4)/3⌋

**New: for every r ≥ 2.** A computer-assisted proof that h(r) = ⌊r(r+4)/3⌋ for all r is in [`all-r/`](all-r/) (paper and all programs and certificates), archived at [doi:10.5281/zenodo.25250461](https://doi.org/10.5281/zenodo.25250461). **Deleting one element:** the related function X(h) of Erdős and Graham, and its version for abelian groups, are treated in [`deletion/`](deletion/). The material below covers r = 4, …, 11 with Lean 4 proofs.

[Erdős problem 336](https://www.erdosproblems.com/336) concerns additive bases. A set A of natural numbers is a basis of order r if every large integer is a sum of at most r elements of A, and it has exact order k if k is the least number such that every large integer is a sum of exactly k elements of A. h(r) is the largest exact order that a basis of order r can have. Erdős and Graham proved h(2) = 4, Nash proved h(3) = 7, and Plagne (2004) proved ⌊r(r+4)/3⌋ ≤ h(r) ≤ r(r+1)/2 + ⌈(r−1)/3⌉ for all r, in particular 10 ≤ h(4) ≤ 11, 15 ≤ h(5) ≤ 17, 20 ≤ h(6) ≤ 23, 25 ≤ h(7) ≤ 30, 32 ≤ h(8) ≤ 39, 39 ≤ h(9) ≤ 48, 46 ≤ h(10) ≤ 58 and 55 ≤ h(11) ≤ 70.

**Results.** h(4) = 10, h(5) = 15, h(6) = 20, h(7) = 25, h(8) = 32, h(9) = 39, h(10) = 46 and h(11) = 55. In each case h(r) = ⌊r(r+4)/3⌋, the lower bound of Plagne (2004); the same holds for the known values h(2) = 4 and h(3) = 7.

Archived version (r = 4, 5, 6) with DOI: [10.5281/zenodo.25132805](https://doi.org/10.5281/zenodo.25132805). The DOI [10.5281/zenodo.25119231](https://doi.org/10.5281/zenodo.25119231) always points to the latest archived version.

**Theorem (r = 4).** Let B be a set of non-negative integers such that every large integer is a sum of at most 4 elements of B, and such that the differences of elements of B have greatest common divisor 1. Then every large integer is a sum of exactly 10 elements of B.

**Theorem (r = 5).** The same with at most 5 elements in the hypothesis and exactly 15 elements in the conclusion.

**Theorem (r = 6).** The same with at most 6 elements in the hypothesis and exactly 20 elements in the conclusion.

**Theorems (r = 7, …, 11).** The same with at most 7, 8, 9, 10, 11 elements in the hypothesis and exactly 25, 32, 39, 46, 55 elements in the conclusion.

The proofs are elementary. They do not use Kneser's theorem and make no periodicity assumption on B.

| File | Content |
|---|---|
| `proof-h4.md` | The proof for r = 4, the link to the definition of h(4), and the lower-bound example |
| `H4.lean` | Lean 4 formalisation of the Theorem for r = 4 (core Lean only, no Mathlib) |
| `proof-h5.md` | The proof for r = 5, the link to the definition of h(5), and the lower-bound example |
| `H5.lean` | Lean 4 formalisation of the Theorem for r = 5 (core Lean only, no Mathlib) |
| `proof-h6.md` | The proof for r = 6, the link to the definition of h(6), the lower-bound example, and the full case analysis |
| `H6.lean` | Lean 4 formalisation of the Theorem for r = 6 (core Lean only, no Mathlib) |
| `proof-h7-h9.md` | The cases r = 7, 8, 9: statements, the link to the definition of h(r), the lower-bound examples, and how the proof for r = 6 extends |
| `H7.lean`, `H8.lean`, `H9.lean` | Lean 4 formalisations of the Theorems for r = 7, 8, 9 (core Lean only, no Mathlib), including the full case analyses |
| `proof-h10-h11.md` | The cases r = 10, 11 |
| `H10.lean`, `H11.lean` | Lean 4 formalisations of the Theorems for r = 10, 11 (core Lean only); the case analysis is stored as data and checked by a verified checker |
| `code/example.py` | Checks the eight examples showing that 9, 14, 19, 24, 31, 38, 45 and 54 summands are not enough |
| `figures/` | Three explanatory pictures for r = 4 |

## Checking the Lean files

Paste a file into [live.lean-lang.org](https://live.lean-lang.org), or run `lean H4.lean`, …, `lean H11.lean` with Lean 4. `H9.lean`, `H10.lean` and `H11.lean` are too large for the web editor; locally they take about 3, 6 and 31 minutes (the last needs about 4 GB of memory). The expected output is the single line

    'erdos336_h4' depends on axioms: [propext, Classical.choice, Quot.sound]

respectively the same line with `erdos336_h5`, …, `erdos336_h11`.

## Status and caveats

- Not peer reviewed.
- The Lean files prove the eight Theorems. The short steps that turn them into the values of h(r) (a set with an exact order has differences with gcd 1; the examples mod 11, 16, 21, 26, 33, 40, 47 and 56) are proved by hand in Sections 1.1 and 1.2 of the write-ups, and are not formalised.
- The statements are about h(r) as defined on the problem page. The values of the Erdős–Graham function X(r) for the removal of an arbitrary element of a basis are not covered by these files; they are treated separately in [`deletion/`](deletion/).
- Plagne (2004) records that a proof of X(4) = 10 was announced by Li around 1989 and never published. No published proof of any of these eight values was found in a search of the literature, preprint servers and public repositories in December 2026.
- The archived version for r = 4, 5, 6 has the DOI above; the proof for every r is archived separately at doi:10.5281/zenodo.25250461.
- Worked out with the help of an AI assistant.

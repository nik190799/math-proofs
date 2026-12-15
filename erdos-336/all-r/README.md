# Erdős problem 336 for every r: h(r) = ⌊r(r+4)/3⌋

Archived version: [doi:10.5281/zenodo.25250461](https://doi.org/10.5281/zenodo.25250461) (Zenodo; paper, programs and certificates).

**Theorem.** For every r ≥ 2, the largest exact order of a basis of order r is h(r) = ⌊r(r+4)/3⌋.

Equivalently (upper bound): if B is a set of non-negative integers such that every large integer is a sum of at most r elements of B, and the differences of elements of B have greatest common divisor 1, then every large integer is a sum of exactly ⌊r(r+4)/3⌋ elements of B. The lower bound is Plagne's construction (2004). As a corollary, lim h(r)/r² = 1/3.

The proof is computer-assisted. A reduction valid for every r turns the upper bound into a finite combinatorial statement (Lemma CX), which is proved by a case analysis: each case is closed on its range of r by a written proof, by an exact finite computation, or by both, and the ranges meet. Every finite computation was carried out by two independently written programs, or by one program whose certificates are verified by a separately written checker. The cases r = 4, …, 11 also have Lean 4 proofs (in the parent folder); r = 3 and the lower bound for r > 80 rest on the literature.

| File | Content |
|---|---|
| `paper.pdf`, `paper.md` | The paper: statement, reduction, case analysis, full proofs (appendices), description of every computation |
| `ancillary/` | Programs, checkers, enumerators, tables and certificates, with `README.md` (how to build and re-run) and `MANIFEST.txt` (checksums) |

Worked out with the help of an AI assistant. Not peer reviewed.

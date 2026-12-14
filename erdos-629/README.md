# Erdős problem 629: the smallest bipartite graph that is not 4-choosable

Let n(k) be the least number of vertices of a bipartite graph that is not k-choosable
([erdosproblems.com/629](https://www.erdosproblems.com/629)). Known: n(2) = 6, n(3) = 14, and n(4) ≤ 40
(Hanson, MacGillivray and Toft, 1996). The best published lower bound is n(4) ≥ 25 (Erdős, Rubin and Taylor,
1980, with m(4) = 23 by Östergård, 2014); an unreviewed computer-assisted claim online gives n(4) ≥ 31.
The proofs here do not use it.

## Result

**n(4) ≥ 33.** Every bipartite graph with at most 32 vertices is 4-choosable. So 33 ≤ n(4) ≤ 40.

- [proof-n4-33.md](proof-n4-33.md) with [certificates-n4-33/](certificates-n4-33/): the proof of n(4) ≥ 33. It uses
  n(4) ≥ 32 once.
- [proof-n4-32.md](proof-n4-32.md) with [certificates/](certificates/): the proof of n(4) ≥ 32. Sections 2–4 are by
  hand and reduce the theorem to finitely many cells on palettes of 13 to 19 colours. Each cell is closed by
  explicit probability laws whose inequalities are checked in exact integer arithmetic.

## Check it yourself

For n(4) ≥ 33 (about 20 minutes on 4 cores; it can also be run palette by palette, see its README):

    cd certificates-n4-33
    sha256sum -c SHA256SUMS
    python3 verify_all.py        # last line: ALL PALETTES CERTIFIED

For n(4) ≥ 32:

    cd certificates
    sha256sum -c SHA256SUMS
    python3 verify_all.py        # Python >= 3.9 + numpy, about 1–2 minutes; last line: ALL PALETTES CERTIFIED

| colours | largest N_out·p (must be < 1) |
|---|---|
| 13 | 0.955862 |
| 14 | 0.994548 |
| 15 | 0.993823 |
| 16 | 0.993942 |
| 17 | 0.993843 |
| 18 | 0.999695 |
| 19 | 0.949015 |

Archived on Zenodo: [doi:10.5281/zenodo.25167012](https://doi.org/10.5281/zenodo.25167012) (all versions; version 2 = n(4) ≥ 33 is [doi:10.5281/zenodo.25176576](https://doi.org/10.5281/zenodo.25176576), version 1 = n(4) ≥ 32 is [doi:10.5281/zenodo.25167013](https://doi.org/10.5281/zenodo.25167013)).

Not peer reviewed. Not formalised in Lean.

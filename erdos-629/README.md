# Erdős problem 629: the smallest bipartite graph that is not 4-choosable

Let n(k) be the least number of vertices of a bipartite graph that is not k-choosable
([erdosproblems.com/629](https://www.erdosproblems.com/629)). Known: n(2) = 6, n(3) = 14, and n(4) ≤ 40
(Hanson, MacGillivray and Toft, 1996). The best published lower bound is n(4) ≥ 25 (Erdős, Rubin and Taylor,
1980, with m(4) = 23 by Östergård, 2014); an unreviewed computer-assisted claim online gives n(4) ≥ 31.
The proofs here do not use it.

**Later claim of the exact value.** On 22 December 2026 A. Castro Puertas posted a computer-assisted preprint claiming
**n(4) = 40** ([Hexagon 2612.06139v1](https://hexagonmath.org/2612.06139v1)), which would settle this case and is stronger than the
bound below. It is not peer reviewed. Its published check was rerun here and passes; no separate second program has been written.

## Result

**n(4) ≥ 33.** Every bipartite graph with at most 32 vertices is 4-choosable. With the known upper bound, 33 ≤ n(4) ≤ 40.

- [proof-n4-33.md](proof-n4-33.md) with [certificates-n4-33/](certificates-n4-33/): the proof of n(4) ≥ 33. It uses
  n(4) ≥ 32 once.
- [proof-n4-32.md](proof-n4-32.md) with [certificates/](certificates/): the proof of n(4) ≥ 32. Sections 2–4 are by
  hand and reduce the theorem to finitely many cells on palettes of 13 to 19 colours. Each cell is closed by
  explicit probability laws whose inequalities are checked in exact integer arithmetic.

## Where a smaller example could be

**Any jam of total at most 39 has between 12 and 21 colours.** In the list form of the problem (see the proofs),
a counterexample to n(4) = 40 is a pair of families of 4-sets of colours. The note below proves lower bounds
palette by palette: at most 11 colours, or exactly 22, need total 40; 12 colours need 36; 13 need 35; 20 need 35;
21 need 37. This does not improve 33 ≤ n(4) ≤ 40.

- [proof-palettes.md](proof-palettes.md) ([PDF](proof-palettes.pdf)) with [certificates-palettes/](certificates-palettes/): statements,
  proofs and a verifier (`python3 verify_all.py`, about 1 minute, Python with numpy and gcc; last line:
  ALL THEOREMS CERTIFIED).

## Lower bounds for larger k

**n(5) ≥ 68, n(6) ≥ 138, n(7) ≥ 287 and n(8) ≥ 596.** For example, every bipartite graph with at most 67 vertices is 5-choosable. The best earlier lower bounds found are 53, 113 and 237, by
[Plasma AI](https://github.com/plasma-ai/erdos) (November 2026, by hand, not peer reviewed), and 320, by [Ivaj1](https://github.com/Ivaj1/erdos-629-lower-bounds) (December 2026, Lean 4). For k = 5 the best upper bound is 102.

- [larger-lists/note.md](larger-lists/note.md): the proof ([PDF](larger-lists/note.pdf), archived at [doi:10.5281/zenodo.25613495](https://doi.org/10.5281/zenodo.25613495)). The method, a random order of the colours with a bound for each colour from the numbers of lists that contain it, is known for Property B ([A. Ledesma Márquez](https://doi.org/10.5281/zenodo.25378480), December 2026, and earlier work); here it is carried to two sides.
  The programs are listed at the end of the note; together they take about 40 minutes on 4 cores (Python 3 with numpy, and gcc).

## Lists of 3 colours on one side, 4 on the other

**n(3,4) = 25.** Every bipartite graph with at most 24 vertices can be coloured whenever the vertices on one side have lists
of 3 colours and those on the other side lists of 4 colours, and for 25 vertices this is false. The lower bound is also implicit in a
preprint of A. Castro Puertas ([Hexagon 2612.06139v1](https://hexagonmath.org/2612.06139v1), December 2026); the proof here is separate.

- [lists-3-4/proof.md](lists-3-4/proof.md) ([PDF](lists-3-4/proof.pdf)), with the programs in [lists-3-4/](lists-3-4/): `python3 verify.py` (Python 3 and g++ with OpenMP,
  about two hours on 4 cores; last line: ALL CHECKS PASSED).

## Lists of 2 colours on one side, b on the other

**M · log₂N ≥ b² for every b.** If M vertices with lists of 2 colours on one side and N vertices with lists of b colours on the other
form a complete bipartite graph that cannot always be coloured, then M · log₂N ≥ b², and the constant is best possible. This proves Conjecture 4.12 of
D. G. Zhu ([Annals of Combinatorics 27, 2023](https://doi.org/10.1007/s00026-022-00633-z)), where the bound is shown with about 0.79 b². It gives the least number of vertices exactly for 17 values
of b up to 60 and for an infinite family of b.

- [lists-2-b/proof.md](lists-2-b/proof.md) ([PDF](lists-2-b/proof.pdf)): the proof, by hand. The inequality and its sharpness are also proved in Lean 4 ([lists-2-b/lean/](lists-2-b/lean/TwoLists.lean)). `python3 lists-2-b/check.py` recomputes the table (last line: ALL CHECKS PASSED).
- [lists-2-b/exact-values/](lists-2-b/exact-values/exact-values.md) ([PDF](lists-2-b/exact-values/exact-values.pdf)): the least number of vertices n(2,b) is within a factor 1 − 1/(6 log₂ b) of the simple formula
  min over k of 2^k + b₁² + … + b_k² (b split into k near-equal parts), for every b ≥ 2, and equals it for 13 more values of b, among them 5, 10, 11, 21, 22, 23, 26, 37, 40, 43 and 64. So the formula is
  exact for every b ≤ 26 except possibly 17, 18 and 19. The note also shows which examples give equality in M · log₂N ≥ b². `python3 check.py` there takes about two minutes (Python 3 and g++), and `python3 check10.py` a few seconds.
- [lists-2-b/five-lists/](lists-2-b/five-lists/five-lists.md) ([PDF](lists-2-b/five-lists/five-lists.pdf)): with five vertices on the side with lists of b colours, a bad choice of lists exists exactly when M ≥ b²/2, for every b.
  A fifth vertex does not help: four already give the same number. The proof ends in a finite search, checked in exact integers (C++, about a minute).
- [lists-2-b/six-lists/](lists-2-b/six-lists/six-lists.md) ([PDF](lists-2-b/six-lists/six-lists.pdf)): with six vertices on that side, M ≥ 3b²/7 for every b, and this is the exact answer after rounding up unless b is 2 or 5 mod 7, where it may be one more.
  `python3 verify6.py cert6.json` checks the certificate in about 10 seconds.
- [lists-2-b/seven-lists/](lists-2-b/seven-lists/seven-lists.md): with seven vertices on that side, the least M is at least 0.38 b² for every b, and about 5b²/12 is enough. The exact value is open.
  `python3 verify7.py cert7.json` checks the certificate in about 4 minutes.

## Lists of 3 against five lists of b

**13b³/27.** If five vertices on one side have lists of b colours and the vertices on the other side have lists of 3 colours, a bad choice of lists needs at least 13b³/27 vertices
on the other side, for every b. This is exact when 3 divides b, and otherwise the answer is at most (6b + 8)/27 above it. For b = 3 the value 13 was known (Allagan, Bobga, Pereyra, Ngwane and Gao, 2026).

- [lists-3-against-five/note.md](lists-3-against-five/note.md): the proof, by hand up to 14 polynomial inequalities. `python3 check.py` there checks their certificates exactly in about 15 seconds.

## Lists of 4 against six lists of b

**0.46543…·b⁴.** If six vertices on one side have lists of b colours and the vertices on the other side have lists of 4 colours, a bad choice of lists needs at least e₄·b⁴ vertices
on the other side, for every b, where e₄ = 0.4654336476… is the minimum of an explicit polynomial. The constant is best possible: e₄·b⁴ + O(b²) vertices are enough. For b = 5 the answer is exactly 291;
for b = 4 the value 122 was known (Allagan, Bobga, Pereyra, Ngwane and Gao, 2026).

- [lists-4-against-six/note.md](lists-4-against-six/note.md): the proof, by hand up to 12 polynomial inequalities. `python3 check.py` there checks their certificates exactly in about 10 seconds.

## The exact minimum of the five-list problem

**Ω_S = 0.464246435636….** This minimum comes from the paper of Allagan, Bobga, Pereyra, Ngwane and Gao ([arXiv:2612.00371](https://arxiv.org/abs/2612.00371)) on the least n for which K(ℓ+2, n) is not ℓ-choosable.
Y.-J. Lee ([Zenodo, 2026](https://doi.org/10.5281/zenodo.24837339)) found the value numerically and named the exact value as open. It is a root of an explicit polynomial of degree 4, and it is attained at exactly one point.
The limit (1 − 1/e)² for these graphs, proved by Lee, does not need it.

- [five-list-minimum/note.md](five-list-minimum/note.md): the proof, by hand up to 8 polynomial inequalities. `python3 check.py` there checks their certificates exactly in about 30 seconds.

## Upper bounds for larger k

**n(8) ≤ 2176, n(11) ≤ 45562, n(12) ≤ 96040, n(13) ≤ 327146, n(14) ≤ 835942, n(16) ≤ 6400000 and n(17) ≤ 16446766.** Each comes from an explicit
example, put together from small ones whose two sides have lists of different sizes. The rules used are cases of the "full substitution" described by
[Plasma AI](https://github.com/plasma-ai/erdos/blob/main/wiki/research/bipartite_four_list_search/_index.md) (2026). The bound for k = 8 follows from D. G. Zhu's 2023 paper and the 1996 paper of
Hanson, MacGillivray and Toft. The bounds are not claimed to be best possible. On 24 December 2026
[rolottr](https://github.com/rolottr/erdos-629-bipartite-choosability-bounds) claimed smaller ones for three of them: n(13) ≤ 321002, n(14) ≤ 815134 and n(17) ≤ 16443166 (not checked here).

- [upper-bounds/proof.md](upper-bounds/proof.md): the rules, their proofs and the seven examples. `python3 upper-bounds/check.py` builds every example in full
  (seconds, Python 3.10 or later with numpy; last line: ALL CHECKS PASSED).

## Opposite lists without a common colour

**A second question from the 1996 paper.** Hanson, MacGillivray and Toft asked whether, in a smallest example, every list on one side must share a colour with
every list on the other side. The note gives a 40-vertex example with lists of 4 colours, from which no vertex can be removed, where 24 pairs of opposite lists have no
common colour. So the answer is no if n(4) = 40, the value claimed in the preprint above.

- [opposite-lists/note.md](opposite-lists/note.md), with `python3 opposite-lists/check.py` (seconds; last line: ALL CHECKS PASSED).

## The gap above Property B

**n(k) > m(k) + 0.12 · 2^k / √(k ln k) for every k ≥ 6**, where m(k) is the least number of k-sets without property B. Erdős, Rubin and Taylor showed
m(k) ≤ n(k) ≤ 2m(k). The best earlier bound found on the difference, by
[Plasma AI](https://github.com/plasma-ai/erdos/blob/main/wiki/theory/combinatorics/L276_bipartite_choosability_property_b_excess/_index.md) (2026), has order 2^k / k and is
better for small k. This does not determine n(k) or improve the known lower bounds for n(k) alone.

- [property-b-gap/proof.md](property-b-gap/proof.md): the proof, by hand. `python3 property-b-gap/check.py` tests the inequalities and computes the table
  (seconds; last line: ALL CHECKS PASSED).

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
The palette note is archived separately: [doi:10.5281/zenodo.25210874](https://doi.org/10.5281/zenodo.25210874).
The proof of n(3,4) = 25 is archived separately: [doi:10.5281/zenodo.25572980](https://doi.org/10.5281/zenodo.25572980).
The lists-of-2 inequality, with the Lean proof, the exact values and the cases of five and six lists, is archived separately: [doi:10.5281/zenodo.25574161](https://doi.org/10.5281/zenodo.25574161) (all versions).

Not peer reviewed. Not formalised in Lean.

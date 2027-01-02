# Programs for "Five points with ten different distances among 130 points"

    bash run_all.sh OUTDIR [J]

runs all programs of [five-130.md](../five-130.md) and of its chapters with J processes at a time (default 1). OUTDIR is a new or empty folder; after an interruption the same command goes on where it stopped. The six parts run in the order of the table. The last line is `CLOSED: every 130 points …` and the exit code is 0 only if every part is closed. Otherwise the last line is `NOT CLOSED` with the names of the open parts, and the exit code is 1.

Needed: Linux, bash, Python 3 with sympy, mpmath, numpy and networkx, g++ 13 or newer with C++17, `__float128` and libquadmath, an x86-64 processor with AVX2, and 8 GB of memory (one program of the part `lines`, `curves_second 0`, uses 6 GB and runs alone; the others use less).

| part | statement | text | processor time |
|---|---|---|---|
| `lines` | Lemmas 9 to 15 and Proposition S | five-130.md, Sections 3 to 5 | about 3.5 hours |
| `certificate` | the contradiction for 130 points | five-130.md, Section 7 | about 15 minutes |
| `good` | Proposition L5G | [lines5-good.md](../lines5-good.md) | about 12 hours |
| `sets` | Proposition L5S | [lines5-sets.md](../lines5-sets.md) | about 3.5 hours |
| `ratio` | Proposition L5R for 0 < c ≤ 0.968 | [lines5-ratio.md](../lines5-ratio.md) | about 2.5 hours |
| `ratio-c1` | Proposition L5R for 0.9639 ≤ c < 1 | [lines5-ratio-c1.md](../lines5-ratio-c1.md) | about 1 hour |

The folder `good-results` holds the result files of a complete run of the part `good`. To repeat only the final count, copy them into an empty folder OUT and run `bash good/run.sh OUT count`.

Each part can be run alone: `bash PART/run.sh OUTDIR [J]`. The parts `good`, `sets`, `ratio` and `ratio-c1` have a README of their own. The following holds for `lines` and `certificate`.

OUTDIR gets for every program a file NAME.log with its output and a file NAME.ok if it has ended with exit code 0 and with a last line that begins with CLOSED. `run.log` has one line for every program. The files that one program writes and another one reads are checked by the reader against a known SHA-256 or a known number of entries. `ONLY="seven gaps" sh lines/run.sh OUTDIR` runs only some of the groups `five`, `seven`, `six`, `gaps` of the part `lines`; then the last line says so.

## Files of `lines`

| file | what it checks |
|---|---|
| `five/line.cpp` | Lemma 10: all 5-free sets on a line that contain a good four-point set |
| `five/line2.py` | the same by a second program; with argument 4 also Lemma 9 |
| `five/line_bruteforce.py` | brute-force test of the list for integer sets up to span 18 |
| `five/off_line.py`, `five/off_line2.py` | Lemma 11, two programs |
| `five/circle.py` | Lemma 12: at most 20 points on a circle |
| `seven/isolated.py`, `seven/seven_circ.cpp` | Lemma 13: {0,…,6} on a line |
| `seven/seven_types.py`, `seven/seven_join.py` | Lemma 14: the other sets of 7 points on a line |
| `seven/symmetric.py`, `seven/blow.py`, `seven/box.cpp`, `seven/charts.txt` | Lemma 15 (b): {0,±a,±b,±c} |
| `seven/lines.py`, `seven/lines205.txt` | Lemma 15 (a): the 254 lines of ratios |
| `seven/irrational.py` | Lemmas 14 and 15: exact number of places at the irrational ratios where the count of `seven_types.py` or `lines.py` is too large |
| `seven/sha256.h` | SHA-256 of a file, for the C++ programs |
| `seven/test_places.py` | test of the output of `symmetric.py` at 273 integer ratios (`seven/test_ratios.txt`) |
| `seven/test_charts.py` | exact test of the 31 charts that `blow.py` writes |
| `six/types_six.py` | Lemma S1: the list of six-point sets on a line |
| `six/types_second.py`, `six/test_types.py` | the same list by a second program; test for sets of integers up to span 24 |
| `six/exact.h`, `six/sets.cpp` | Lemma S3: the sets of integers, exact arithmetic |
| `six/sets_second.py` | Lemma S3 by a second program |
| `six/one_ratio.cpp` | Lemma S4: the types with one free ratio, uses `exact.h` |
| `six/two_ratios.py` | Lemma S5: places, items and polynomials for the types with two free ratios |
| `six/centres.txt`, `six/centres.py` | Lemma S5: the 1440 irrational centres, their check, and their residues modulo 12 primes |
| `six/blow_up.cpp` | Lemma S5: boxes and blow-ups |
| `six/special_ratios.cpp` | Lemma S5: the ratios at the centres |
| `six/interval.h` | interval arithmetic and the bound of Lemma S6 |
| `six/curves_input.py`, `six/curves.cpp` | Lemma S7: the 23 sets with many common curves |
| `six/test_arcs.py` | test of parts (d) and (f) of the proof of Lemma S7 |
| `six/curves_second.cpp` | Lemma S7 by a second program with another method: exact fractions for the places and the common curves, and cells of the curves in place of arcs with moving ends; `./curves_second K test N` looks for pairs of points with the equal distances numerically and checks that no such pair is excluded |
| `equal-gaps/plane.cpp` | Lemma S9, Step 1: the open places |
| `equal-gaps/linear.h`, `equal-gaps/solver.h`, `equal-gaps/nodes.h` | Lemma S9: linear algebra modulo a prime, systems of equations for points in boxes, the list of nodes |
| `equal-gaps/near.cpp` | Step 2: at most 8 pairs without a far pair |
| `equal-gaps/near_second.cpp` | Step 2 by a second program with its own boxes, system solver and search; `./near_second test N` checks with numerically found pairs and triples that no compatible pair or triple is excluded |
| `equal-gaps/near_high.cpp`, `equal-gaps/near_high_second.py` | Step 3 and the number 4 in Step 7, two programs |
| `equal-gaps/vertical.cpp`, `equal-gaps/vertical_second.py` | Step 4, two programs |
| `equal-gaps/far_solver.h`, `equal-gaps/side_high.cpp` | Step 5 (a) |
| `equal-gaps/far.cpp`, `equal-gaps/horizontal.py` | Step 6, `far.cpp` uses `far_solver.h` |
| `equal-gaps/sampler.h`, `equal-gaps/test_solver.cpp`, `equal-gaps/test_far.cpp`, `equal-gaps/test_planted.cpp` | tests of the two solvers on configurations found numerically; they print the numbers of cases and fail if there are too few |
| `equal-gaps/test_near.cpp` | numerical search for sets of mirrored pairs that contradict Lemma S9 |

**Format of `charts.txt`.** One row for the triangle 0 < a < b < 1 and one for each chart: file, range of r, range of m (for the first row the ranges of a and b), SHA-256 of the file.

## Files of `certificate`

| file | what it checks |
|---|---|
| `cert.json` | the certificate |
| `certificate.py`, `colourings.cpp` | Section 7: the inequality of Lemma 16, the conditions of Lemma 20, all models, θ < V(H); four parts |
| `second.py`, `second.cpp` | the same by a second program, with all partitions of the 15 pairs up to renaming; two parts and a sum |
| `facts.py`, `facts.txt` | the 469 rooted inequalities in words; "20 - 1 labelled" means n − n' in Lemma 20, with n = 20 and n' = 1 |
| `test_sets.py` | test of the sums (2) to (5), of Lemmas 19 and 20 and of the squares on eight sets with 11 to 25 points |
| `third.py`, `classes.cpp`, `evaluate.cpp` | a third program for the certificate, written from the statements of Section 7 alone: the inequalities, the list of all models up to renaming, V(H) for each of them; with `invariance` a test of V under renaming of the points |
| `test_damage.py` | changed certificates, 9 mirrored pairs in place of 8, and N = 129 are refused |

**Format of the certificate.** The number of points is `N`, the largest number of pairs that a line with 6 points mirrors is `K6`, and `a0` is a₀. `line` contains p, u, v of Lemma 16. The multipliers in `facts` and `rooted` are scaled by 2^`unit_bits`. In `facts` they belong to the inequalities (F1) to (F9) after both sides are divided by 6, (28/5)·D/(N−2), 8·(28/5)²·D/(N−2)², 30, 30, 5, 5, 40 and 4, in this order, with D as in Section 7.2. An entry of `rooted` is [pattern, condition, condition, c, multiplier]; the pattern gives the colours of the pairs 12, 13, …, 23, …; a condition is 8i + j for *line (i,j)*, 64 + 16i + q for *circle (i,q)*, −1 for none, and here the points are numbered from 0. In `squares`, each function g has the entries `code` (the patterns), `states` (for each pattern a list of pairs [row, factor]) and `L`; the value g of a pattern is the sum of the rows of `L` times the factors, divided by 2^`L_bits`. The codes 0, 1, 2 of `triple` mean three different distances, exactly two equal ones, three equal ones. The code of a pattern of four points a, b, c, d (roots a, b) is the sequence of the colours of ab, ac, ad, bc, bd, cd, numbered from 0 in the order of their first appearance, read in base 6. The code of a pattern with four roots has four decimal digits, the colours of p₁v, …, p₄v: 0 to 5 are colours of the pattern of the roots, the digits 6, 7, … are new colours in the order of their first appearance.

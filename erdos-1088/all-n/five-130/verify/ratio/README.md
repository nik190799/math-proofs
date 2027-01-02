# Programs for "Lines with the points 0, ±c, ±1"

The text is [lines5-ratio.md](../../lines5-ratio.md). For every c with 0 < c ≤ 0.968, c ≠ 1/2, 1/3, the programs prove the two bounds |Sp| + 5 ≤ CAP and |K| ≤ G with CAP + G ≤ 129 (Section 2 of the text). The range 0.9639 ≤ c < 1 is treated by the programs in [../ratio-c1](../ratio-c1/).

## How to run

Needed: Linux, Python 3 (standard library only), g++ with C++17 and libquadmath, an x86-64 processor with AVX2. A program needs up to about 300 MB of memory.

    bash run.sh OUTDIR J          everything, J units at a time, then the count
    ONLY="E M" bash run.sh ...    only units of these kinds (for several machines; put the files results.txt together afterwards)
    bash tests/run_tests.sh       the tests

OUTDIR is empty at the beginning. If a run is stopped, the same command continues it: closed units are not computed again. OUTDIR gets two files: `results.txt` with one line per unit, and `log.txt`.

A line of `results.txt` contains the unit, the word `closed` or `open`, a tag, the processor time and the last line of the program. The tag is computed from the programs (without comments) and from their options in `one.sh`. Lines with another tag are not counted. A unit that reaches its time limit is open.

The last line is `CLOSED: 351 units, |S|<=129 for all c in (0,0.968], c!=1/2, 1/3` (exit code 0) only if all units are closed and the closed strips leave no gap in exact fractions. Otherwise it is `NOT CLOSED: …` (exit code 1), and the gaps are printed.

## The units

| kind | number | program | processor time |
|---|---|---|---|
| V (Lemma 10) | 28 | `special.cpp` | about 95 min |
| W (Lemma 10, strips that end at 2/3) | 2 | `special.cpp` | 3 min |
| E (Lemma 9) | 128 | `special.cpp` | about 14 min |
| G (Lemma 9, strips at 1/4, 2/3 and (√5−1)/2) | 7 | `special.cpp` | 1 min |
| M (middle region) | 132 | `kb.cpp` | about 17 min |
| F, L (far region) | 51 | `kf.cpp` | about 4 min |
| S1, S2, S3 (c ≤ 0.00471) | 3 | `vmp`, `loc`, `locp`; `k0sw`, `sw`; `ktsw2`, `vm`, `vm2` | about 4 min |

## The files

| file | content |
|---|---|
| `run.sh`, `one.sh`, `small.sh` | build, distribution of the units, the options of one unit, the units S1 to S3 with the check of their output |
| `units.py` | the list of the units |
| `results.txt` | the lines of one complete run of `run.sh` from an empty folder; `run.sh` does not read this file |
| `cover.py` | the count |
| `src/special.cpp` | special points: crossings, cells, couples, colours, elimination |
| `src/fixv.h` | one place fixed (Lemma 10) |
| `src/ring.h`, `src/group.h` | rings (Lemma 6); the sum (5) |
| `src/eng.h`, `aff.h`, `mi.h`, `mi2.h` | identities, interval arithmetic with linear terms, bounds of the form const·s^k |
| `src/check_e.h`, `check_v.h` | brute-force tests inside `special` (used only by the tests) |
| `src/kk.h`, `iv3.h` | relations of two nonspecial points (Lemma 11), interval arithmetic |
| `src/kb.cpp`, `kf.h`, `kf.cpp` | middle and far region, c ≥ 0.00465 |
| `src/sw.cpp`, `ke.h`, `clq.h`, `k0sw.cpp`, `k0.h` | near part, c ≤ 0.00471 |
| `src/qs.h` | numbers with 106 bits for the recognition of identities in the near and far part, c ≤ 0.00471 |
| `src/ktsw2.cpp`, `kt2.h`, `clqt.h`, `vm.cpp`, `vm2.cpp` | far part, c ≤ 0.00471 |
| `src/vmp.cpp`, `loc.cpp`, `locp.cpp` | small sets (Lemma 15, paragraph M) |
| `tests/` | brute-force tests and damaged versions |

## Tests

`tests/run_tests.sh` prints one line with `ok` or `FAILED` for each test, and below it the numbers that were counted.

- Special points (`E …`, `G …`, `V …`): random points on special curves and at crossings, in strips at and away from the limits 1/2, 1/3, 0, and in the strips at 1/4, 2/3 and (√5−1)/2. All partners are computed from the definition with 113 bits. Every partner has to lie in a place that is joined to the place of y, every couple and triple that can occur must be allowed, and sets that can occur must not be bounded by less than their size. In the lines `V …` the step that leaves out the far part of a line is tested with far points above and below l: a far part that occurs together with v and with a set of places that is large enough must stay.
- Nonspecial points: the same with the lists of candidates. For c ≥ 0.00465 `mid` and `far`; for c ≤ 0.00471 `near0` (program `sw`), `cluster0` (`k0sw`), `far0` (`ktsw2`), `cone1` (`vm`), `cone2` (`vm2`), `patch` (`loc`), `pairs` (the list of `vmp`), and `clique` (the exact search for the largest set). Two partners of a point of the cone are possible together only for single values of c, and random points do not meet them. So `cone1` and `cone2` also write every true couple (y,z) as two states of a third point with a larger abscissa; `vm` and `vm2` must not exclude it (about 20,000 couples each, some 250 of them by edges only, with y at a special abscissa). Two damaged versions of each, without the distance 1−c and without the edge (0,0), are noticed.
- Identities (`identities S2`, `identities S3`): every comparison of two quantities at four points is recorded. Those that are accepted as identities must differ by less than 10⁻²⁶, and the others by more than 10⁻²⁰ at one of the points. The programs use the limit 10⁻²⁵.
- Damaged versions: the step for far parts with a look at one side of l only, a dropped relation, a wrong coefficient, one colour less, a wrong sign in Lemma 7, a wrong sign at (√5−1)/2, a count that is too small, dropped candidates, and so on. Each has to be noticed.
- The count with single units removed: each has to give `NOT CLOSED`.

In the strips that are one number the random points are taken at this number itself, computed with 113 bits; for this the test builds a second copy of `special` in which only the choice of the point s in `check_e.h` is different.

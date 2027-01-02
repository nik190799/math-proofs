# Programs for "Lines with exactly five points that contain a good four-set"

The text is [lines5-good.md](../../lines5-good.md). The programs prove the following finite statements.

- **Units** (`src/units.py`, whole numbers): the list of 666 charts, 164 half edges and 4 single sets of Lemma 2, and the list of the sets without a good four-set.
- **Part A** (`src/chart.cpp`, `corner.cpp`, `box.cpp`, `golden/golden.cpp`): |S| ≤ 129 for all sets A in the 666 charts.
- **Part B** (`src/line.cpp`): |S| ≤ 129 for all sets A on the 164 half edges, and for the 4 single sets. The strips are listed in `strips.txt`.

## How to run

Needed: Linux, Python 3 (standard library only), g++ with C++17 and libquadmath, an x86-64 processor with AVX2. A program needs up to about 200 MB of memory.

    bash run.sh OUTDIR J            everything with J processes, then the count
    bash run.sh OUTDIR J K/M        share K of M (K = 1, …, M) with J processes, for several machines
    bash run.sh OUTDIR count        the count; copy the files part-K-of-M.txt of all shares into OUTDIR first
    bash run.sh OUTDIR test         the tests

OUTDIR is an empty folder at the beginning. If a run is stopped, the same command continues it: closed units are not computed again. Each share writes one file, `part-K-of-M.txt`, with one line per unit. The shares are independent of each other and take about the same time.

The last line of the count is `CLOSED: …` (exit code 0) only if

- every chart is closed, or every open box that it lists is covered by a corner all of whose parts are closed, by the neighbourhood of an algebraic point all of whose parts are closed, or by a closed single box;
- the closed strips cover (0,1] for every half edge and for the single sets (exact fractions);
- the numbers of charts, half edges, single sets and strips agree with the expected ones. (The count also shows in which way the charts were closed; these four numbers are for information only.)

Otherwise the last line is `NOT CLOSED: …` (exit code 1). A unit that reaches a time limit is open. Every line ends with a tag, which is computed from all files in `src` and the compiler options. Lines with another tag are not counted. The options of the method for a strip are fixed in `line.cpp` by the letter G, N or V, which is written into the line, too.

## Time

About 12 CPU hours, and more on a busy machine: Part A about 1 hour, Part B the rest. The two half edges with options V (I16.0- and M0.0-) need about 9 of the 11 hours of Part B; the longest single strip takes 20 to 35 minutes. So with four processes the complete run takes about 3 hours, and with four shares of four processes each (`run.sh OUTDIR 4 K/4`, K = 1, …, 4) less than one hour, apart from the slowest strips. The tests take about 10 CPU minutes.

## The files

| file | content |
|---|---|
| `run.sh`, `drive.py` | compile the programs, distribute and run the units |
| `common.py` | list of the strips, corners, algebraic points, tag |
| `count.py` | the count |
| `strips.txt` | the strips of Part B with options and approximate times |
| `src/aff.h` | affine arithmetic with outward rounding; polynomials in two variables |
| `src/golden/aff.h`, `src/golden/plane.h` | the same and the engine of Part A for the neighbourhoods of the algebraic points |
| `src/plane.h` | Part A: places, Lemma T, classes, elimination |
| `src/mono.h` | monomial bounds |
| `src/curves.h` | good sets, special curves, exact identities for Part B |
| `src/line.cpp`, `src/fixv.h` | Part B: cells, crossings, Lemmas T and 4 to 10; Lemma 11 |
| `tests/` | the tests of Section 11; `run_tests.sh` runs them all |
| `tests/pairs.h`, `partners.h`, `farcliques.h` | tests compiled into `line.cpp`: pairs and far parts; partners of a point for Lemma 11; planted cliques with far points above and below l |

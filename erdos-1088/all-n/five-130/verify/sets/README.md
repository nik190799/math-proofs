# Programs for the chapter "Lines with exactly five points: seven sets of integers"

The programs prove Proposition L5S of [lines5-sets.md](../../lines5-sets.md). They need bash, a C++17 compiler (g++), and Python 3 with numpy and networkx. Nothing is read from outside this folder. There are no stored intermediate results.

## Run

    bash run.sh OUTDIR [J]

OUTDIR is a new or empty folder on a local disk. J is the number of sets that are treated at the same time (default 1). After an interruption the same command continues. Squares, sectors and ends that are finished are not computed again. The last line is

    CLOSED: no line with exactly 5 points similar to one of the seven sets if |S| >= 130 (counts as expected)

with exit code 0. If anything is open, missing or larger than 129, the last line is `NOT CLOSED`, and the exit code is 1. `SETS="02458 01247" bash run.sh OUTDIR` treats only these sets. OUTDIR/result.txt has one line for each set. `expected.txt` has the expected bounds for |S|.

The running time is about 3.5 hours of one processor core for all sets, about half of it for {0,1,2,3,4}. The output is below 50 MB in about 70 files.

## Files in `src`

| file | what it does | chapter |
|---|---|---|
| `core.h` | interval arithmetic, the 30 curves of a good four-set, places, classes | 2, 10 |
| `charts.h` | the same for polar charts, with the limit s = 0 included | 2 |
| `plane.cpp` | step N | 2 |
| `charts.cpp` | steps L (`sweep`) and E (`cur`); `chk` is a test | 2 |
| `special.cpp` | step S; writes the list of live places | 2 |
| `near.py` | types, usable triples, caps for the points in D(m) | Lemmas 1, 2, 5, 6, 7, 8 |
| `circles.py` | several circles at one integer | Lemma 4 |
| `cones.py` | far points in cones | Lemmas 10, 11, 12 |
| `lines.py` | far ends of the special lines | Lemma 13 |
| `weakcells.py` | which half integers outside A need a chart | 2 |
| `report.py` | checks that the logs are complete; writes the list of near and far types (`model`); final result (`check`) | 2, 9 |
| `given.py` | types that are impossible if one more point is known | Lemmas 14, 15 |
| `elim.cpp`, `nested.h` | elimination | 7, Lemmas 9, 16 to 20 |
| `lattice.py` | last step for {0,1,2,3,4}: lists of types in the discs | Lemma 21 |
| `forbidden.cpp` | sets of typed points that cannot occur | Lemma 22 |
| `solve.cpp` | branch and bound search in whole numbers | 8 |

`set.sh` runs all steps for one set.

## Logs

For a set, for example 01245, OUTDIR/logs has: `N.01245` (one line for each square: number of boxes and of open cells) and `N.01245.cells` (open cells); `E.01245` (ends of curves); `L.01245` and `L.01245.cells` (sectors of charts); `S.01245` and `T.01245` (special curves; live places); `M.01245` (near and far types with their caps); `NX.01245` (impossible types and pairs for each place); `X.01245` (elimination); for 01234 also `Z.01234` (last step).

## Who counts which points

On a paid line every point of S is counted with the line: with 6 (less the points of A on it), or with the places of the line, which include its crossings with other special curves. `elim.cpp` therefore takes the crossings on a paid line out of the list of live places. On a paid circle only the points on no other special curve are counted with the circle: with 20 less the points of A + y on it, with the caps of Lemmas 3 and 18, or with places. Its crossings are live places of their own. Only points that are in the base are taken off the price of a curve.

`report.py check` does not trust that a program has finished. It makes its own lists of squares, sectors and ends, and compares them with the logs. An open cell must be in the list of cells, and is a live place in step S or lies in a disc that a lemma of Section 3 treats. The list of types is computed again and compared with the list used in the elimination.

## Tests

    bash tests/run_tests.sh WORKDIR OUTDIR/logs [J]

uses the logs of a finished run (J tests at the same time, default 1; about 14 minutes of processor time). The places on paid lines are tested as in the program, with their crossings; the damaged versions include a program that loses these crossings and programs that charge 18 points for a circle through y. Section 11 of the chapter describes the tests. The last line is `TESTS PASSED`.

# Programs for `lines5-ratio-c1.md` (the sets {0, ±c, ±1}, 0.9639 ≤ c < 1)

`bash run.sh OUTDIR [J]` builds all programs, runs the 43 units of `units.txt` with J processes (default 2), and ends with `CLOSED: …` and exit code 0, or with the list of the open units and exit code 1. It starts from an empty folder and can be continued after a stop: units that are closed with the same sources and parameters (results.txt holds a check sum) are skipped. Needed: g++ 13 or newer with quadmath, python3, a processor of the level x86-64-v3. Time: about 55 minutes on one core.

| file | content |
|---|---|
| `special.cpp`, `fixv.h`, other `*.h`, `special.sh` | Lemma 1; `fixv.h` is the step "one place fixed" (L5R, Lemma 10), `groupr.h` the count |
| `k/sw2.cpp`, `k/ke2.h`, `k/mid.sh` | Section 5, middle part |
| `k/kf6.cpp`, `k/kf6.h`, `k/far.sh` | Section 5, far part |
| `k/disc.cpp`, `k/pl.cpp`, `k/spot.cpp` | Section 6 and Lemma 8 (`spot`: four runs, one disc and two discs, each about x = 0 and x = 1/2); for two candidates `spot` and `pl` use the heights of both |
| `k/kb.cpp`, `k/kf.cpp`, `k/kk.h`, `k/kf.h` | Lemma 10 |
| `k/clq0.h`, `k/iv3.h`, `k/qs.h` | exact search with caps; interval arithmetic; sample points with 106 bits for the recognition of identities in `sw2` and `kf6` (limit 10⁻²⁵) |
| `check.py` | every unit closed; the strips cover (0,0.01] with CAP ≤ 96, [0.01,0.0361] with CAP ≤ 101, and [0.01,0.0361] for Lemma 10 |

## Tests (`bash tests/run.sh OUTDIR [J]`, last line `TESTS PASSED`)

1. *All partners of a crossing* (`tests/xpair.h`, `tests/dq.h`). For crossings y of two special curves (default: every 4th, with XP=1 all), all partners z on special curves are computed from the definition: those that exist for all s, and those that exist only at single values of s. For the second kind s is solved from a further equation (every change of sign on a grid of 12 intervals of s); a random choice of s and y meets few of these couples. Every z has to lie in a place that the program joins with y, also after the cells are halved four times. If z is a crossing, this crossing itself has to be joined. The decisions (possible or not, crossing or not) are made with 220 bits: different points can be as close as s⁵/128. A value between "equal" (< 10⁻⁵⁰) and "different" (> 10⁻⁴²) counts as undecided, and the test fails.
   `tests/couple.py` shows such a close couple with 200 digits: for |y−1| = |y−c| = 2 the point z with |z−y| = |z+c| = 2−s is possible together with y for all s, the crossing z′ of |z+c| = 2−s and |z−1| = s, which is s⁵/128 away from z (up to higher terms), is impossible because of {0,c,−1,y,z′} and {0,−c,−1,y,z′}. The program joins y with the cell that contains z, and excludes z′ with exactly these two fives.
2. *Random points* (`tests/fchk.h`). A random point y of a random place at a random s, with all its partners z. Every z has to be in a joined place, every couple z, z′ that is possible together with y has to be joined, and the bound must not be smaller than the largest set found.
3. *Second count* (`tests/dump.h`, `tests/count.py`). For a sample of the places v the graph of the compatible places is written out. A separate program looks for large sets of pairwise joined places in which the lines and circles hold no more points than allowed, also together with far points of some lines (on one side, compatible with all places of the set, and not more than Lemma 8(b) of L5R allows), and adds the fixed parts. If `special` takes v out, such a set must not have more than CAP points. It also computes its own upper bound. Here the program runs without the triples {a,b,u} for a second fixed point u in N(v): they exclude sets of three places, which a graph does not show; so this part of the count is not tested here.
4. *Damaged versions.* In one the crossings are stored before their differences (|ya|²−|yb|²)/s are computed; test 1 has to notice it. In the other the count is lowered by 30; test 3 has to notice it.
5. *Middle part of Section 5* (`tests/near.cpp`). Random points y in all charts of `k/ke2.h`, half of those in the plane and the strips at an abscissa for which three edges of one couple hold together, with all partners z from the definition. Every z has to be in the list of the program, no possible couple of partners may be separated, and the bound with its caps must not be smaller than the largest set found. Two damaged versions are noticed.
6. *Couples of two candidates* (`tests/f1.cpp`, `tests/f4.cpp`). Random couples a, b of points with |ab| = s, given in 113 bits, in the coordinates of `spot` (Lemma 8: heights up to 2·radius away from the height of y, h up to 20) and of `pl` (Section 6 (3)). The test for |ab| = s of the program must never exclude them. Versions that take the height of y for both points (spot) or the error of a couple y, z for every couple (pl), fail this test. `tests/f6.cpp` does the same for `disc` (Section 6), with known heights, and checks also that couples whose heights differ by 1.5s are refused.
7. *Boxes left out* (`tests/f3.cpp`). In the chart |y−P| ≤ s of `disc` a box may be left out only inside D (P = 0) or inside the discs of radius 0.01s about 1 and c (P = 1). A radius of 0.33s fails.
8. *Lemma 8 for large h* (`tests/f5.py`). The classes of edges, the couples of edges between the groups and the bounds for the heights used in the text, on a grid in the coordinates u, u′, s, t = 1/h (t = 0 included).
9. *Coverage* (`tests/cover.py`). The calls of `k/mid.sh` and `k/far.sh` are recorded with stand-ins for the programs; the charts read from them, with the strata files, together with the discs of radius 0.1 about 0 and 1, cover every (x,h), x ≥ 0, h > 0, for all s in (0,0.01] (cells with the boundaries of all charts, exact rules where two charts meet). With strips at x = 1/2 that begin at height 0.05 it fails.
10. *Open parts* (`tests/open.sh`). `k/part.sh`, `mid.sh`, `far.sh` with stand-ins: with correct output every part is closed; if one call (first, middle, last) crashes, reports no box, reaches its time limit or is left out, the part is open. Scripts that only look at the last line fail.

**Recognition of identities** (`bash tests/gap.sh WORKDIR`, about 6 minutes, last line `GAP TEST PASSED`). It records all comparisons of sample values in the units Kmid and Kfar. Accepted pairs must agree up to 10⁻²⁶, all others must differ by more than 10⁻²⁰ at one of the points. Result:

| unit | accepted | largest difference | refused | smallest difference |
|---|---|---|---|---|
| Kmid | 508,641,796 | 4.5·10⁻³⁰ | 719,966,954 | 2.3·10⁻⁹ |
| Kfar | 221,440,736 | 2.4·10⁻³⁰ | 421,714,136 | 8.9·10⁻¹² |

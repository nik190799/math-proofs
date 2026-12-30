# Programs for "Points in the plane with all distances different: bounds for f₂(n)"

    sh run_all.sh results

needs Python 3 with the packages sympy and numpy, and g++ with C++17 (with `__float128`), uses at most four processes, or fewer with `JOBS=2 sh run_all.sh results`, takes about two and a half hours with two processes (measured while other programs were running), and ends with `ALL CLOSED` and exit code 0 only if every one of the 274 parts closes; otherwise it names the parts that failed and ends with exit code 1. With a second argument only one group of parts is run: `sh run_all.sh results five` (everything but the groups that follow), `colour` (Sections 5.4 to 5.8), `seven` (Section 5.2), `six` (Section 5.3 without Lemma S9), `gaps` (Lemma S9) or `table` (Section 6, the values for 6 ≤ n ≤ 12). Such a run ends with `closed: the K parts of the group NAME` and exit code 0. The numbers of parts are 13, 9, 36, 58, 20 and 138. The group `table` alone takes about 80 minutes with two processes, measured in the same way, and 40 minutes with three. The folder for results must be new or empty. Each part writes its output to `NAME.log`, whose last line begins with `CLOSED` if it closes. Most programs read files that earlier ones have written to the current folder. They accept only the expected files, by their SHA-256 sums, or compare them with a fixed count. The parts of the long stage do not depend on each other.

| file | what it checks |
|---|---|
| `examples/ring25.py` | the 25 points for n = 5, all 53,130 five-point subsets, in ℤ[ζ₁₂] |
| `examples/lattice.cpp` | the lattice sets of 37, 61, 84, 121 points for n = 6, 7, 8, 9 |
| `every-n/every_n.py`, `every-n/rec.cpp` | Theorem 3 for 5 ≤ n ≤ 1000; `table/table.py` uses both for the table |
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
| `seven/test_charts.py` | exact test of the 28 charts that `blow.py` writes |
| `six/types_six.py` | Lemma S1: the list of six-point sets on a line |
| `six/types_second.py`, `six/test_types.py` | the same list by a second program; test for sets of integers up to span 24 |
| `six/exact.h`, `six/sets.cpp` | Lemma S3: the sets of integers, exact arithmetic |
| `six/sets_second.py` | Lemma S3 by a second program |
| `six/one_ratio.cpp` | Lemma S4: the types with one free ratio, uses `exact.h` |
| `six/two_ratios.py` | Lemma S5: places, items and polynomials for the types with two free ratios |
| `six/centres.txt`, `six/centres.py` | Lemma S5: the 943 irrational centres, their check, and their residues modulo 12 primes |
| `six/blow_up.cpp` | Lemma S5: boxes and blow-ups |
| `six/special_ratios.cpp` | Lemma S5: the ratios at the centres |
| `six/interval.h` | interval arithmetic and the bound of Lemma S6 |
| `six/curves_input.py`, `six/curves.cpp` | Lemma S7: the 22 sets with many common curves |
| `six/test_arcs.py` | test of parts (d) and (f) of the proof of Lemma S7 |
| `equal-gaps/plane.cpp` | Lemma S9, Step 1: the open places |
| `equal-gaps/linear.h`, `equal-gaps/solver.h`, `equal-gaps/nodes.h` | Lemma S9: linear algebra modulo a prime, systems of equations for points in boxes, the list of nodes |
| `equal-gaps/near.cpp` | Step 2: at most 8 pairs without a far pair |
| `equal-gaps/near_high.cpp`, `equal-gaps/near_high_second.py` | Step 3 and the number 4 in Step 7, two programs |
| `equal-gaps/vertical.cpp`, `equal-gaps/vertical_second.py` | Step 4, two programs |
| `equal-gaps/far_solver.h`, `equal-gaps/side_high.cpp` | Step 5 (a) |
| `equal-gaps/far.cpp`, `equal-gaps/horizontal.py` | Step 6, `far.cpp` uses `far_solver.h` |
| `equal-gaps/sampler.h`, `equal-gaps/test_solver.cpp`, `equal-gaps/test_far.cpp`, `equal-gaps/test_planted.cpp` | tests of the two solvers on configurations found numerically; they print the numbers of cases and fail if there are too few |
| `equal-gaps/test_near.cpp` | numerical search for sets of mirrored pairs that contradict Lemma S9 |
| `colour/cert.json` | the certificate |
| `colour/certificate.py`, `colour/colourings.cpp` | Sections 5.5 to 5.8: the inequality of Lemma 16, the conditions of Lemma 20, all models, θ < V(H); four parts |
| `colour/second.py`, `colour/second.cpp` | the same by a second program, with all partitions of the 15 pairs up to renaming; two parts and a sum |
| `colour/facts.py`, `colour/facts.txt` | the 356 rooted inequalities in words |
| `colour/test_sets.py` | test of the sums (2) to (5), of Lemmas 19 and 20 and of the squares on eight sets with 11 to 25 points |

The programs for Section 6 are in the folder `table`. The group also uses `five/line.cpp` and `every-n/rec.cpp`. In the third column are the names of the parts.

| file | what it checks | parts |
|---|---|---|
| `table/part.py` | runs one part, `python3 v/table/part.py NAME`, and compares the results with the expected ones | all |
| `table/lists.txt` | the expected number of lines and SHA-256 sum of every list that later parts read | |
| `table/classify6.cpp`, `table/canon.py` | Lemma 23: the 6-free sets with 11, 12, 13 points on a line; normal form of the families | `cls11*`, `cls12*`, `cls13*`, `lists11` to `lists13` |
| `table/classify.cpp` | Lemmas 23 and 24: 14 to 18 points; Lemma 31 (a), (b); Lemma 33 | `xm14` to `xm18`, `listK7`; `n7_*`, `lists22`; `n8_*` |
| `table/line18.py` | Lemma 24, second proof | `line18` |
| `table/exhaustive.cpp` | second check of Lemmas 23 and 31: all sets of integers up to a given width | `ex11` to `ex13`, `ex22` |
| `table/second_line.cpp`, `table/second_generic.py` | second program for Lemma 31 (a), for the starting sets that are sets of integers, and for Lemma 33 | `s7_*`, `s8_*` |
| `table/places.cpp`, `table/exceptional.py` | Lemma 26: sets of integers, and the exceptional t of the families | `places11` to `places13` |
| `table/signs.py`, `table/families.cpp` | Lemma 26: the families at all other t | `fam11_*`, `fam12_*`, `fam13_0` |
| `table/critical.txt`, `table/special.py`, `table/compatible.py`, `table/arcs.cpp` | Lemma 27: the 26 sets with 11 points and {0,…,11} | `critical0` to `critical8` |
| `table/outside2.py`, `table/outside3.py` | Lemma 28 | `outside2`, `outside3` |
| `table/eleven.txt`, `table/arcs.cpp` | Lemma 29: {0,…,10}, first and second pass | `arcs0` to `arcs21`, `arcs_second` |
| `table/places_n.cpp` | Lemma 31 (c) | `places22` |
| `table/table.py`, `table/table_second.py` | the values for 6 ≤ n ≤ 12, two programs for the recursion | `table`, `table_second` |
| `table/test_damage.py` | optional, not part of `run_all.sh` | |

The parts `sample11` to `sample13` build random 6-free sets on a line and look for them in the lists.

    python3 table/test_damage.py results

works on the folder of a complete run (or of a run of the group `table`). It damages lists, limits and programs one at a time in a copy and checks that the part concerned does not close.

**Format of the certificate.** The number of points is `N`, the largest number of pairs that a line with 6 points mirrors is `K6`, and `a0` is a₀. `line` contains p, u, v of Lemma 16. The multipliers in `facts` and `rooted` are scaled by 2^`unit_bits`. In `facts` they belong to the inequalities (F1) to (F9) after both sides are divided by 6, (28/5)·D/(N−2), 8·(28/5)²·D/(N−2)², 30, 30, 5, 5, 40 and 4, in this order, with D as in Section 5.6. An entry of `rooted` is [pattern, condition, condition, c, multiplier]; the pattern gives the colours of the pairs 12, 13, …, 23, …; a condition is 8i + j for *line (i,j)*, 64 + 16i + q for *circle (i,q)*, −1 for none, and here the points are numbered from 0. In `squares`, each function g has the entries `code` (the patterns), `states` (for each pattern a list of pairs [row, factor]) and `L`; the value g of a pattern is the sum of the rows of `L` times the factors, divided by 2^`L_bits`. The codes 0, 1, 2 of `triple` mean three different distances, exactly two equal ones, three equal ones. The code of a pattern of four points a, b, c, d (roots a, b) is the sequence of the colours of ab, ac, ad, bc, bd, cd, numbered from 0 in the order of their first appearance, read in base 6. The code of a pattern with four roots has four decimal digits, the colours of p₁v, …, p₄v: 0 to 5 are colours of the pattern of the roots, the digits 6, 7, … are new colours in the order of their first appearance.

**Format of `charts.txt`.** One row for the triangle 0 < a < b < 1 and one for each chart: file, range of r, range of m (for the first row the ranges of a and b), SHA-256 of the file.

**Lists of the group `table`.** A line `P a b c …` is a set of integers. A line of `fam11.txt`, `fam12.txt` or `fam13.txt` is a family; after the first number, which is always 1, every entry u,w stands for the point u + wt. In `K7.txt` a family begins with `F`, and its entries are u:w. The input of `arcs.cpp` has the lines `P` (the set), `c i d` (special circle with centre i and radius d), `l c` (special line 2X = c), `z S Q D` (the two isolated points with 2u = S/D and u² + v² = Q/D), `S` (use the symmetry of the set) and, for the second pass, `OPEN` (an open window).

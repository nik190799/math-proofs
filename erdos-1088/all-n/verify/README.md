# Programs for "Points in the plane with all distances different: bounds for f₂(n)"

These programs belong to [all-n.md](../all-n.md) and [cubic.md](../cubic.md). The groups `five`, `seven`, `six`, `gaps` and `colour` prove f₂(5) ≤ 140 (Section 5 of all-n.md). The programs for the better bound f₂(5) ≤ 130 are in [five-130/verify](../five-130/verify/) and are not run from here.

    sh run_all.sh results

needs Python 3 with the packages sympy (with mpmath) and numpy, and g++ with C++17 (with `__float128`), uses at most four processes, or fewer with `JOBS=2 sh run_all.sh results`, takes about three and a half hours with two processes (added up from runs of the groups, measured while other programs were running), and ends with `ALL CLOSED` and exit code 0 only if every one of the 325 parts closes; otherwise it names the parts that failed and ends with exit code 1. With a second argument only one group of parts is run: `sh run_all.sh results examples` (Section 2, Theorem 2), `five` (Section 5.1), `formula` (Section 4, Theorem 3), `cubic` (the text `cubic.md`, Theorem C), `colour` (Sections 5.4 to 5.8), `seven` (Section 5.2), `six` (Section 5.3 without Lemma S9), `gaps` (Lemma S9), `table` (Section 6 without 6.7 and 6.10: Proposition 30, the points on a line for n = 7 and 8, and the values for 9 ≤ n ≤ 15), `count` (Section 6.7, the value for n = 6; it needs Proposition 30 from the group `table`) or `count78` (Section 6.10, the values for n = 7 and 8; it needs Lemma 31, Proposition 32 and Lemma 33 from the group `table`). Such a run ends with `closed: the K parts of the group NAME` and exit code 0. The numbers of parts are 26, 7, 4, 4, 9, 36, 58, 20, 138, 9 and 14. The group `examples` takes about 25 minutes with two processes, and each of its parts at most about six minutes; the group `cubic` takes less than a minute. The group `count78` takes about six minutes with two processes. The group `table` alone takes about 80 minutes with two processes, measured in the same way, and 40 minutes with three. The folder for results must be new or empty. Each part writes its output to `NAME.log`, whose last line begins with `CLOSED` if it closes. Most programs read files that earlier ones have written to the current folder. They accept only the expected files, by their SHA-256 sums, or compare them with a fixed count. The parts of the long stage do not depend on each other.

| file | what it checks |
|---|---|
| `examples/ring25.py` | the 25 points for n = 5, all 53,130 five-point subsets, in ℤ[ζ₁₂] |
| `examples/lattice.cpp` | the lattice sets of 37, 61, 84, 121 points for n = 6, 7, 8, 9 |
| `examples/patch.cpp` | the lattice sets of 162, 211, 253, 271, 313, 349 points for n = 10, …, 15, and those for n = 6, …, 9 again; `./patch n k m` is part k of m, and the names of the parts are `p<n>_<k>`; the part `control` runs the same search on three sets that are not free and closes only if it finds a good subset in each |
| `formula/formula.py` | Theorem 3 for 5 ≤ n ≤ 1000 (Section 4.4), with Lemmas R2, R3, R4; with the argument `conditional` the bound 5.1·n^3.75 of the remark in Section 4.5 |
| `formula/rec.cpp` | the recursion of Lemmas 7 and 8; also used for the table |
| `formula/conditional_table.py` | the four conditional values of the remark in Section 4.5 |
| `formula/test_circles.py` | test of Lemmas R1 to R4 on 13 sets |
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
| `colour/facts.py`, `colour/facts.txt` | the 356 rooted inequalities in words; "20 - 1 labelled" means n − n' in Lemma 20, with n = 20 and n' = 1 |
| `colour/test_sets.py` | test of the sums (2) to (5), of Lemmas 19 and 20 and of the squares on eight sets with 11 to 25 points |

The parts `conditional` and `conditional_table` of the group `formula` close if the computation is right. The statements themselves hold only if the corollary cited in Section 4.5 is correct.

The programs for the text `cubic.md` (Theorem C) are in the folder `cubic`; they are the group `cubic`.

| file | what it checks | parts |
|---|---|---|
| `cubic/data.json` | the numbers that the two programs check | |
| `cubic/cubic.py` | Lemmas C7 and C8 and the other numbers in Sections 5 to 8 of `cubic.md`, in interval arithmetic and whole numbers | `cubic_cubic` |
| `cubic/second.py` | the same by a second program | `cubic_second` |
| `cubic/test_sets.py` | test of Lemmas C1 and C2 and of the inequalities (5) and (6) on ten sets, in exact arithmetic | `cubic_test_sets` |
| `cubic/test_damage.py` | changed copies of `data.json` are refused by both programs | `cubic_test_damage` |

The programs for Section 6.7 are in the folder `count-six`; they are the group `count`.

| file | what it checks | parts |
|---|---|---|
| `count-six/cert.json` | the certificate for 507 points | |
| `count-six/certificate.py`, `count-six/models.cpp` | the inequality of Lemma 16 with (1b), the conditions of Lemma 20 with 10 and 34, all models of Lemma U1, θ < V(H) | `count0` to `count3` |
| `count-six/second.py`, `count-six/second.cpp` | the same by a second program, with all partitions of the 15 pairs up to renaming | `count_second0`, `count_second1`, `count_second_sum` |
| `count-six/facts.py`, `count-six/facts.txt` | the 900 rooted inequalities in words; "34 - 1 labelled" means n − n' in Lemma 20, with n = 34 and n' = 1 | `count_facts` |
| `count-six/test_sets.py` | test of the sums (2) to (5), of the inequalities (F1) to (F7), (F9), (G1) to (G4), of Lemma 20 and of the squares on eleven sets with 11 to 37 points | `count_sets` |

The programs for Section 6.10 are in the folder `count-seven-eight`; they are the group `count78`.

| file | what it checks | parts |
|---|---|---|
| `count-seven-eight/seven.json`, `count-seven-eight/eight.json` | the certificates for 1855 points (n = 7) and 6055 points (n = 8) | |
| `count-seven-eight/certificate.py`, `count-seven-eight/models.cpp` | the inequality of Lemma 16 with (1c), the numbers B_s of Lemma 35, the conditions of Lemma 20 with the numbers of Lemma 34, all models, θ < V(H) | `seven0` to `seven3`, `eight0` to `eight3` |
| the same with the argument `step` | the conditions (10) of Lemma 36 and (14) of Lemma 37 for all 17,858,632 colourings | `seven_step`, `eight_step` |
| `count-seven-eight/facts.py`, `count-seven-eight/facts7.txt`, `count-seven-eight/facts8.txt` | the 977 and the 668 rooted inequalities in words | `seven_facts`, `eight_facts` |
| `count-seven-eight/test_sets.py` | test of the sums (2) to (5), of Lemma 35 and of the inequality for E[V(H)] without (H_s) and (J_s) on five sets for each n, with 37 to 121 points (the set with 121 points without (15); for n = 8 with f and b adapted) | `seven_sets`, `eight_sets` |
| `count-seven-eight/test_damage.py` | optional, not part of `run_all.sh`: changed certificates are refused | |

    python3 count-seven-eight/test_damage.py results

works on the folder of a run of the group `count78` or of a complete run.

The programs for the rest of Section 6 are in the folder `table`. The group also uses `five/line.cpp` and `formula/rec.cpp`. In the third column are the names of the parts.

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
| `table/critical.txt`, `table/special.py`, `table/compatible.py`, `table/arcs.cpp` | Lemma 27: the 37 sets in `critical.txt` | `critical0` to `critical8` |
| `table/outside2.py`, `table/outside3.py` | Lemma 28 | `outside2`, `outside3` |
| `table/eleven.txt`, `table/arcs.cpp` | Lemma 29: {0,…,10}, first pass; second and third pass | `arcs0` to `arcs21`, `arcs_second` |
| `table/places_n.cpp` | Lemma 31 (c) | `places22` |
| `table/bounds.py` | the bounds of Lemmas 5 and 6 in exact arithmetic | |
| `table/table.py`, `table/table_second.py` | the values for 9 ≤ n ≤ 15, two programs for the recursion | `table`, `table_second` |
| `table/test_damage.py` | optional, not part of `run_all.sh` | |

The parts `sample11` to `sample13` build random 6-free sets on a line and look for them in the lists.

    python3 table/test_damage.py results

works on the folder of a complete run (or of a run of the group `table`). It damages lists, limits and programs one at a time in a copy and checks that the part concerned does not close.

**Format of the certificate.** The number of points is `N`, the largest number of pairs that a line with 6 points mirrors is `K6`, and `a0` is a₀. `line` contains p, u, v of Lemma 16. The multipliers in `facts` and `rooted` are scaled by 2^`unit_bits`. In `facts` they belong to the inequalities (F1) to (F9) after both sides are divided by 6, (28/5)·D/(N−2), 8·(28/5)²·D/(N−2)², 30, 30, 5, 5, 40 and 4, in this order, with D as in Section 5.6. An entry of `rooted` is [pattern, condition, condition, c, multiplier]; the pattern gives the colours of the pairs 12, 13, …, 23, …; a condition is 8i + j for *line (i,j)*, 64 + 16i + q for *circle (i,q)*, −1 for none, and here the points are numbered from 0. In `squares`, each function g has the entries `code` (the patterns), `states` (for each pattern a list of pairs [row, factor]) and `L`; the value g of a pattern is the sum of the rows of `L` times the factors, divided by 2^`L_bits`. The codes 0, 1, 2 of `triple` mean three different distances, exactly two equal ones, three equal ones. The code of a pattern of four points a, b, c, d (roots a, b) is the sequence of the colours of ab, ac, ad, bc, bd, cd, numbered from 0 in the order of their first appearance, read in base 6. The code of a pattern with four roots has four decimal digits, the colours of p₁v, …, p₄v: 0 to 5 are colours of the pattern of the roots, the digits 6, 7, … are new colours in the order of their first appearance.

The file `count-six/cert.json` has the same format, with these differences. `on_line` and `on_circle` are the largest numbers 10 and 34 of points on a line and on a circle, and there is no `K6`. The multipliers in `facts` belong to (F1), (F2), (F3), (F4), (F5'), (F6), (F7), (F9), (G1), (G2), (G3), (G4) after both sides are divided by 9, (19/2)·D/(N−2), 8·(19/2)²·D/(N−2)², 80, 60, 9, 9, 4, N/3, N/3, 20 and 20, in this order. In the file (F5') has the name F5.

The files `count-seven-eight/seven.json` and `count-seven-eight/eight.json` have the format of `count-six/cert.json`, with these differences. `n` is 7 or 8, and `on_line` and `on_circle` are the numbers μ and ν of Section 6.10. The entries of `facts` have names. F1 to F4, F6, F7, F9, G1, G2 and G4 are the inequalities with these names, F5 is (F5''), G3 is (G3'), and Hs and Js are (H_s) and (J_s) with the number s; so H16 is (H_s) with s = 16. The multipliers belong to these inequalities after both sides are divided by a positive number: with ρ = μ/(N−2) and D as in Section 5.6 it is μ for F1, F6 and F7, ρD for F2, 8ρ²D for F3, μ² for F4 and F5, 4 for F9, N/3 for G1 and G2, 20 for G3 and G4, 1 for Hs and 10 for Js. `types` is the list of the 114 types. A type is a number with 20 binary digits. The points of the five-point set are numbered 0 to 4; the digits 0 to 9 stand for the pairs 01, 02, 03, 04, 12, …, 34, the digits 10 to 19 for the triples 012, 013, …, 234, both in lexicographic order; a digit is 1 if the pair or triple is a reason. Of all renamings of the five points the one with the least number is taken. Each entry of `last` is an inequality (15). `sf` contains the numbers 2¹⁶·√f(t) in the order of `types`, `sa` is 2¹⁶·√a, `sb` (only for n = 8) is 2¹⁶·√b, and the multiplier of Φ is (10/6)·`y`/2^`unit_bits`.

**Format of `charts.txt`.** One row for the triangle 0 < a < b < 1 and one for each chart: file, range of r, range of m (for the first row the ranges of a and b), SHA-256 of the file.

**Lists of the group `table`.** A line `P a b c …` is a set of integers. A line of `fam11.txt`, `fam12.txt` or `fam13.txt` is a family; after the first number, which is always 1, every entry u,w stands for the point u + wt. In `K7.txt` a family begins with `F`, and its entries are u:w. The input of `arcs.cpp` has the lines `P` (the set), `c i d` (special circle with centre i and radius d), `l c` (special line 2X = c), `z S Q D` (the two isolated points with 2u = S/D and u² + v² = Q/D), `S` (use the symmetry of the set) and, for the second pass, `OPEN` (an open window).

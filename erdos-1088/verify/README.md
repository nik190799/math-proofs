# Programs for "Any 22 points of the plane contain four with six different distances"

Requirements: Python 3 with python-flint (0.9.0 was used), sympy, numpy, scipy, networkx, mpmath; g++ with C++17, on an x86-64 processor with SSSE3.

    sh run_all.sh short              # the quick part: everything except the long parts, about 65 minutes on one core
    sh run_all.sh                    # everything, several hours on one core
    sh run_all.sh 5 11               # single parts
    sh run_all.sh 8long 8edges       # the certificate of Claim C17, Claim C18(ii) and statement (E'), about 40 minutes
    sh run_all.sh 8long 8orders      # the certificate and the randomised check of its orders (Appendix A), about 70 minutes
    CHARTS="3 99" sh run_all.sh 8long 8orders    # the same for two charts, with the planted-error test, a few minutes
    sh run_all.sh 13long             # Claim C19, complete, 4 to 5 hours
    SLABS="1:40 3:20" sh run_all.sh 13long       # two slabs only (chart:slab), without the check of the cover

Run it in a copy of this folder if the recorded output is to be kept: output goes to `output/`, one file per program, and `output/times.txt`
lists exit status and seconds. Some programs leave `.pkl` files in their folder, which later programs of the same folder read.
C++ programs are compiled into a scratch directory. Every program ends with exit status 0, with these exceptions, where status 1 is expected:
`11b_families` (some boxes stay open at the number 12; `11b_check` combines this run with two others) and `13_test_planted_1` to `_4` (a wrong rule is planted and must be found).

*Independence.* In the parts 1, 2, 6 and 10 the folders `first/` and `second/` share no code. In part 4 they share no code for Claims C4, C5 and C6(ii); C6(i) has one program.
In part 9 the folders `first/`, `second/`, `third/` share no code with each other or with part 12. In part 11 `first/` and `second/` share no code, except that `second/make_families.py` reads the
list of families written by `first/enumerate_fives.py` (`compare.py` checks that both enumerations agree).
`9_rigid_ratios/third/` and `11_other_fives/second/families.cpp` have the interval arithmetic and the cluster bounds in common, so they do not support each other.
Part 3 has one program for each half of C3, and the parts 5, 7 (except for the main type of pairs), 8 (except for the lists of names) and 13 (except for the check of the cover) have one program for each claim.

| part | claim | output file | line to look for |
|---|---|---|---|
| 1 | C1 | 1a_max_on_line, 1b_max_on_line | `L = 6`, only the set 0,1,2,3,4,5; n = 6: one subspace, n = 7: none |
| | | 1a_five_point_shapes, 1b_five_point_shapes, 1b_five_point_brute | the 5 asymmetric sets and the symmetric family |
| 2 | C2 | 2a_line5 | at most 7 for the asymmetric sets; 7 for 0,2,3,4,6; 22 for 0,1,2,3,4; 4 for six points |
| | | 2a_symmetric_family | off the line: generic 4; special r: 33 (r=1/2), 10 (r=1/3), 7 (r=1/4), then at most 6 |
| | | 2a_equal_spacing_clique | `(44, 6) (8, 2)` |
| | | 2b_line_ref | first two columns: real pairs off the line, all pairs off the line: 22, 33 (r=1/2); 7, 10 (r=1/3); then at most 5, 7 |
| | | 2b_line_clique | largest cliques 6 for 0,1,2,3,4 and 2 for 0..5 |
| 3 | C3(i) | 3_tame_on_circle | `n 7 maximal flats by dimension {0: 38}` (also n = 5: 43 lines and one plane; the largest n is 11) |
| | C3(ii) | 3_seven | 38 lines (order of the polygon, vertices, candidates, largest compatible set, smallest distance); last line `RESULT: 7 points of S on a circle about a point of S: |S| <= 12` |
| 4 | C4 | 4a_special, 4a_sweep | largest clique 8 (A) and 6 (B); the value 8 listed for B is the excluded t = 1/3 |
| | | 4b_all_parameters_A, _B | `max clique (8,` for A, `(6,` for B |
| | C5 | 4a_circles_0124, 4b_circles_4 | largest cliques 12 |
| | C6(i) | 4b_line_near | `arcs that may hold two points: []`, `near points <= 2` |
| | C6(ii) | 4a_circles_0123_far | `max size 8` for 240 and 500 |
| | | 4b_line_far_240, _500 | `cells that may hold two points 0 clique 8`, `RESULT OK at most 8 points` |
| | tests | 4b_line_near_identities, 4b_line_far_test | error below 1e-11; `lost 0` |
| 5 | C7 | 5_plane_names, 5_plane_curves | 1184 systems with at least 3 conditions, 12 generic names; `generic distinct 0`; 116 curves, at most 6 points on each |
| | | 5_plane_denominators | the list of denominator factors; the program stops if another factor occurs |
| | | 5_plane_cand, 5_plane_count_exact | 6404 candidates; largest count 12 among the lines not marked SP |
| | | 5_plane_special_lines | `SP candidates on a special line: 123`; the 4 lines `NOT PROVED` have a count of at most 12 |
| | C8(i) | 5_family_AP_refined, _T3_refined, _PI_refined | first entry (largest sum) 11, 8, 8 |
| | | 5_family_TW | `MAX points 6` |
| | C8(ii) | 5_isolated_shapes | first column (largest clique) 10 for 120, 60, at most 4 otherwise; free conditions only for 108, 36 and 135, 45 |
| 6 | C9 | 6a_... (five files) | `RESULT if no line contains four points of S:` 13, 4, 12, 4, 2 further points for 01235, 01236, 01245, 01247, 02458 |
| | | 6b_angles_..., 6b_generic_..., 6b_special_... | `generic with line cap` and `LINE CAP: at most (` ...: the larger one is 13, 4, 12, 4, 2 |
| 7 | C11 | 7_pairs_... (15 files) | the numbers of kept solutions, 424 in total, and nine infinite families |
| | | 7_clique | `vertices 1120`, `MAX CLIQUE 5 => |S| <= 11` in the last part |
| | | 7_compare | the lists of the two programs agree (off-axis type) |
| | | 7_random_test | no entry `MISSING` |
| 8 | C17, name lists and covering | 8a_names, 8a_names_same_0..2, 8b_names_check | 120, 177, 177 names; the comparisons print nothing; `RESULT all lists identical` |
| | | 8a_covering | last line `COVERED` |
| | C18(i) | 8a_exact_shapes | `RESULT largest cliques 6 (sym) and 6 (out)`, no ambiguous comparison |
| 8long | C17, certificate | 8a_certificate | `TOTAL 103 charts, NOT CLOSED 0` |
| | C18(ii) | 8a_curves | `RESULT all four edges closed` |
| 8edges | C17, statement (E') | 8a_edges_check | `TOTAL 96 charts with tables, 132 edges, PROBLEMS 0` |
| 8orders | C17, statement (O), Appendix A | 8o_orders, 8o_summary (recorded: `8_generic_arcs/first/orders/logs/summary.txt`) | `RESULT all charts accepted`; 64054892 positive entries, rejected 0; `P(fail) <= 2^-104.096` |
| | | 8o_lattice_claim | `charts 96 edges 132 failures 0` |
| | | 8o_logs/planted.txt (with CHARTS) | `unmodified accepted 2 of 2; planted rejected 24 of 24` |
| 9 | C13 | 9c_0124, 9c_0123_a, 9c_0123_b | last line `|S|<=5+14 ... open 0 CLOSED` (460, 634, 68 boxes) |
| | C14 | 9a_1 to 9a_17 | last line `covered x of x fails 0` |
| | | 9b_1 to 9b_14 | `FAILED 0` |
| | test | 9a_contain | test with brute-force data: nothing missing |
| 10 | C16 | 10a_inequalities, 10b_balls | `ALL OK`; `failures 0` |
| 11 | C10 | 11a_enumerate, 11b_enumerate, 11_compare | `43 43 families 1 1 plane; IDENTICAL` |
| | C12(i) | 11b_check | last line `RESULT OK` (it combines 11b_families, 11b_ends, 11b_m40; the first of these ends with `NOT CLOSED` and exit status 1, as expected) |
| | test | 11b_test_curves | `lost 0` |
| | C12(ii) | 11a_cover | `RESULT OK at most 15 further points`; `FREE curves ... main intervals 0 sides 0 points 0` (no curve serves all scalene triples) |
| | | 11a_zeros | `RESULT OK sides left to the second program: ['M37@1/18+|s']`: two claims on this side are not zero, and its bound is not used |
| | | 11a_zeros_den | `claims at or above 1800: 0` |
| 12 | C15 | 12_search_30 | `max weight 13` |
| | test | 12_test_pairs_30, 12_test_pairs_30.00004 | `rejected 0` |
| 13 | Lemma 37 and constants of Section 9 (checks only) | 13_isosceles_sets | three lines, each ends with `OK` |
| | Proposition 46, table | 13_longest_edge_count | `cases in which (1) can hold 0`, `smallest L - R 6` |
| | Lemmas 35, 36 (checks only) | 13_four_point_circle, 13_lens, 13_lens_identities | violations 0; ok, and the control with radius² 0.36 fails; four zeros |
| | test for C19 | 13_test | `lost 0` twice, `boxes wrongly closed 0` |
| | control of the test | 13_test_planted_1, _2, _3, _4 | with one of four wrong rules planted: `lost` or `boxes wrongly closed` greater than 0 (exit status 1 is expected) |
| | sample of C19, one slab of each chart | 13_sample_1, _2, _3; 13_sample_cover_1, _2, _3 | `open 0`; `problems 0`, last line `PART` |
| 13long | C19 | 13_slabs/chart1, chart2, chart3 | last line `DONE ...` in each file |
| | | 13_cover_1, 13_cover_2, 13_cover_3 | `problems 0`, last line `COVERED` |

Times on one core of the recorded runs (the machine was busy with other programs): part 1: 2 s; part 2: 7 s; part 3: 23 s; part 4: 1.5 min; part 5: 11 min; part 6: 7 min; part 7: 5 min; part 8: 2 s; part 9: 21 min; part 10: 1 s;
part 11: 11 min; part 12: 19 s; part 13: 7 min; 8long: 26 min; 8edges: 8 min; 8orders: 4 min for the two charts 3 and 99, about 40 min for all charts; 13long: 4.2 h of search (the slabs were run three at a time) and about 25 minutes for the checks of the cover.

*Recorded output.* `output/` holds the output of the parts named in `output/times.txt`, from runs on 2026-12-24 with the present programs (up to changed comment lines).
The complete run of `8orders` (all 96 charts with tables, 5 runs each) was made in two halves, the charts with even and with odd numbers; its logs are `8_generic_arcs/first/orders/logs/runs.txt` (without the long reports on square roots, which nothing uses) and `summary.txt`. The files `8o_...` in `output/` are from a run for the charts 3 and 99 only, with the planted errors; the messages in `8o_logs/planted.txt` are those of rejected tables. `8a_orders_tables.txt` lists the tables of 8long.
The lists of boxes of `13long` (all 267 slabs, from the present program) are in `13_longest_edge/recorded/charts.tgz`; the checks of the cover are `output/13_cover_1.txt`, `13_cover_2.txt` and `13_cover_3.txt`.

## Notes on part 8

An entry of `first/charts.json` is: name, family (0 = sym, 1 = in, 2 = out), t0, sign, range of U, range of T, first subdivision, options. With d = U^c T^e:
CH=7: L = U, t = t0 + sign T. CH=9: L = L0 + LS U^a T^b, t = t0 + sign d, where EP = a,b,c,e; L0 is 2pi/3, or pi with the option PI, or LCV pi/360.
With LA=2 the number L0 is replaced by L0/(1-d), with LA=3 by L0/(1-d/2). EU, ES: how close to the edge U = 0 or T = 0 the division by the
order of vanishing is tried. NOU, NTT: no orders on U = 0, on T = 0. FT: orders on T = 0 also if the chart does not touch it. These options
affect only success, not correctness. `certificate.cpp` is compiled twice, for intervals and, with -DFP, for the field with p^2 elements (`field.h`).
Intervals are stored as (-lower end, upper end) and rounded upwards; the flags -frounding-math and -ffp-contract=off are needed.
`driver.py` uses the targets 14 (sym) and 16 (in, out); `on_edges/curves.py` patches and compiles `certificate.cpp` itself.
`8edges` and `8orders` need the tables of `8long`, from the same call or from the folder `W8`; each table must have the hash listed in `orders/stored_tables.sha256`.
`run_orders.py` makes 5 runs for each chart, each with its own random prime, point, E and y.

## Notes on parts 9, 11 and 12

`cells T K depth t0 t1` with the environment variables DEL = 0.05 (points closer than this to O are left out) and HD = 6;
`cells2 shape K t0 t1 slabs 0 depth 0.05`; `clusters 30 g halfwidth levels file`. A cell that is not settled at the largest depth is reported as a failure.
`all_points 0123|0124 g t0 t1 MINWIDTH CELLS LEVELS`, environment variable N0: number of intervals at the start.
`families 5 TARGET 3 MINWIDTH 1 < FILE`: five points, number of further points to be shown, points of S allowed on a line, smallest length of a box; one line for each family.
Lines `special t=...` name special parameters left open. `all_points` and `families` change the rounding mode; -frounding-math is needed.
A further test for part 12, not called by `run_all.sh`: `python3 random_sets.py 30 SEED SECONDS | test_pairs 30` (random tame sets at t = 30°, exact in ℤ[ζ₁₂]); it must report `rejected 0`.

## Notes on part 13

Section 10 of the text describes the method. `shared_radius CHART K OWN OUT` treats the slab [K/96, (K+1)/96] of the first parameter of a chart (charts 1 and 2: the common radius r,
K = 6 to 95; chart 3: the height y, K = -3 to 83) and writes the list of all boxes to OUT; the head of the source explains the format. OWN = 1 (used for the slabs 55 and 95 of chart 1 and the slab 83 of chart 3)
lets the fixed discs always own the vertices in them, OWN = 0 only if this lowers the first bound; both are correct, they differ in strength. With OWN = 0 three boxes of the slab 83 of chart 3 stay open.
Limits: 10 s of CPU time for a box, 300000 nodes for a search, boxes not narrower than 1e-4. A box that reaches a limit is halved and never counted as closed; so on another machine
the lists can differ, and `cover_check.py` has to be run on them again. `cover_check.py CHART FILE...` ends with `COVERED` if the files are right and fill the whole range of the first
parameter, with `PART` if they are right but do not fill it, and with `PROBLEMS` otherwise. Finished slabs in `output/13_slabs` are kept by `run_all.sh 13long`; delete the folder to start again.
The source needs an x86-64 processor (SSSE3) and g++; it does not use the library functions sin and cos.
`follow.h` is the test, compiled with -DTEST; `known_sets.txt`: known tame sets with 5 to 12 points, one per line: number of points, coordinates.
One search program supports Claim C19; only the cover is checked by a separate program.

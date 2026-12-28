# Programs for "Any 15 points of the plane contain four with six different distances"

Requirements: Python 3 with python-flint (0.9.0 was used), sympy, numpy, scipy, networkx, mpmath and python-sat (1.9.dev27 was used); g++ with C++17 and libquadmath, on an x86-64 processor with SSSE3. The programs of Lemma 34 (`13_longest_edge/one_far/`, part `13one`) need Singular as well; this part is run only when it is named. The second program for Lemma 34 (`13_longest_edge/one_far_second/`, part `13two`) does not need Singular.

    sh run_all.sh short              # the quick part: everything except the long parts, about 3 hours on one core
    sh run_all.sh                    # everything; the longest part is 13long, about 17 hours of CPU time for the search and as much for the solver
    sh run_all.sh 5 12               # single parts
    sh run_all.sh 8long 8edges       # the certificate of Claim C13, Claim C14(ii) and statement (E')
    sh run_all.sh 8long 8orders      # the certificate and the randomised check of its orders (Appendix A)
    CHARTS="3 99" sh run_all.sh 8long 8orders    # the same for two charts, with the planted-error test, a few minutes
    sh run_all.sh 9                  # Claim C12
    sh run_all.sh 13planted          # errors planted in the search program for Claim C15; 13plantedr: in its variant
    JOBS=4 sh run_all.sh 13long      # Claim C15, complete, with four processes, about 17 hours of CPU time and as much for the solver
    LISTS=DIR sh run_all.sh 13cover  # the check of the cover for lists of Claim C15 that exist already
    sh run_all.sh 13one              # Lemma 34, first program, needs Singular, about 8 minutes
    sh run_all.sh 13two              # Lemma 34, second program, about 9 minutes
    WORK=DIR RESUME=1 sh run_all.sh 8long 8orders    # continues an interrupted call: work files stay in DIR, programs with a line in output/times.txt are skipped

Run it in a copy of this folder if the recorded output is to be kept: output goes to `output/`, one file per program, and `output/times.txt`
lists exit status and seconds. Some programs leave `.pkl` files in their folder, which later programs of the same folder read.
C++ programs are compiled into a scratch directory. Every program ends with exit status 0, except `8a_strips_planted_1` to `_4` and `8a_strips_new_planted_1` to `_8`,
where an error is planted and must be found, the controls `13_L33_control_...`, `13_L39_twoc_control`, `13_L60_control_...` and `13_L63_control`, which must find satisfiable cases, where status 1 is expected.

*Independence.* In the parts 1, 6 and 10 the folders `first/` and `second/` share no code. In part 11 the two enumerations share no code (`compare.py` checks that they agree); Claim C10 has one program.
In part 12 `first/` and `second/` share no code; `second/famA_sym.py` reads the pair graph of `4_four_on_line/second/all_parameters.py`, and `2_five_on_line` and `12_joint/second/sym5.py` together are the exact program for Claim C2.
`5_mirror_fives/plane/` and `12_joint/first/pl.py`, `pts.py` share no code. The parts 3, 7 (except for the main type of pairs), 8 (except for the lists of names) and 9 have one program for each claim, except Claim C12a and the finite list in Lemma 27(a), which have two (parts 9three, 9near). In part 13 the Lemmas 33, 39 and 63 have two encodings each, Claim C16 at least two for each case, Claim C17 one program for the cover, three for the possible sizes and three encodings for the pentagon, Lemma 60 has two for every pattern (`second.py` with `second_large.py`, and `third.py`; `first.py`, with weaker rules, is a third one for some of them), Lemma 32 one encoding, Lemma 34 two programs that share no code (`one_far/`, `one_far_second/`) and Claim C15 one search program (with a variant for one part) with a separate check of the cover and of the refuted vectors.
The folder numbers 1 to 13 are only names; they are not the numbers of the claims.

| part | claim | output file | line to look for |
|---|---|---|---|
| 1 | C1 | 1a_max_on_line, 1b_max_on_line | `L = 6`, only the set 0,1,2,3,4,5; n = 6: one subspace, n = 7: none |
| | | 1a_five_point_shapes, 1b_five_point_shapes, 1b_five_point_brute | the 5 asymmetric sets and the symmetric family |
| 2 | C2, rigid sets and r = 1/3 | 2_line_clique | largest cliques 6 for 0,1,2,3,4; 2, 0, 2, 2, 0 for the asymmetric sets; 2 for 0..5 |
| 3 | C4(i) | 3_tame_on_circle | `n 7 maximal flats by dimension {0: 38}` (also n = 5: 43 lines and one plane; the largest n is 11) |
| | C4(ii) | 3_seven | 38 lines (order of the polygon, vertices, candidates, largest compatible set, smallest distance); last line `RESULT: 7 points of S on a circle about a point of S: |S| <= 12` |
| 5 | C7(iii), exact program | 5_plane_names, 5_plane_curves | 1184 systems with at least 3 conditions, 12 generic names; `generic distinct 0`; 116 curves |
| | | 5_plane_denominators | the list of denominator factors; the program stops if another factor occurs |
| | | 5_plane_cand, 5_plane_count_exact | 6404 candidates; largest count 12 among the lines not marked SP |
| | | 5_plane_special_lines | `SP candidates on a special line: 123`; the 4 lines `NOT PROVED` have a count of at most 12 |
| 6 | second derivation for Lemma 10 (weaker bounds 19, 10, 18, 10, 8) | 6a_... (five files) | `RESULT if no line contains four points of S:` 13, 4, 12, 4, 2 further points for 01235, 01236, 01245, 01247, 02458 |
| | | 6b_angles_..., 6b_generic_..., 6b_special_... | `generic with line cap` and `LINE CAP: at most (` ...: the larger one is 13, 4, 12, 4, 2 |
| 7 | C9 | 7_pairs_... (15 files) | the numbers of kept solutions, 424 in total, and nine infinite families |
| | | 7_clique | `vertices 1120`, `MAX CLIQUE 5 => |S| <= 11` in the last part |
| | | 7_compare | the lists of the two programs agree (off-axis type) |
| | | 7_random_test | no entry `MISSING` |
| 8 | C13, name lists and covering | 8a_names, 8a_names_same_0..2, 8b_names_check | 120, 177, 177 names; the comparisons print nothing; `RESULT all lists identical` |
| | | 8a_covering | last line `COVERED` |
| | the covering by random points, inverse maps of its own | 8a_coverage_points | `RESULT ok` |
| | strips left out of the charts 6, 11, 14, 112 | 8a_strips; 8a_strips_planted_1 to _4 | `RESULT COVERED plant 0`; `RESULT FAIL` four times (exit status 1 expected) |
| | strips left to the charts 11, 77 to 80, 88 to 91, 103 to 108, 119 to 137 | 8a_strips_new; 8a_strips_new_planted_1 to _8 | `RESULT COVERED plant 0`; `RESULT FAIL` eight times (exit status 1 expected) |
| | test of the mirror rule (Lemma 21) in C13 | 8b_mirror_test | `true rule 0`, both planted numbers greater than 0; `RESULT mirror rule passed, both planted errors found` |
| | test of the second search of C13 | 8b_second_search_test | `RESULT no wrong refusal; every planted error noticed` |
| | C14(i) | 8a_exact_shapes | `RESULT largest cliques 6 (sym) and 6 (out)`, no ambiguous comparison |
| 8long | C13, certificate | 8a_certificate | `tables with the recorded sha256: 136 of 136`, `NOT CLOSED 0`, `charts used in the covering: 132` (targets 7 sym, 9 in/out) |
| | | 8a_charts | one line for each chart: `CLOSED`, target `K`, largest accepted bound `worst` (at most K), number of rectangles, rectangles in strips or spot squares |
| | the closed rectangles and those left out fill every chart | 8a_ledger | `RESULT COVERED` |
| | every rectangle left out lies in the charts named | 8a_left_out; 8a_left_out_planted | `RESULT every box left out lies in the charts named`; `RESULT as expected` |
| | C14(ii) | 8a_curves | `RESULT both edges closed` (charts 68 and 69 at 9) |
| 8edges | C13, statement (E') | 8a_edges_check | `TOTAL ... charts with tables, 185 edges, PROBLEMS 0` |
| 8orders | C13, statement (O), Appendix A | 8o_orders, 8o_summary | `RESULT all charts accepted`, rejected 0; recorded runs in `8_generic_arcs/first/orders/logs/`: `summary.txt`, `summary_103_112.txt`, `summary_119_141.txt` with the bounds 2^-130.26, 2^-132.36 and 2^-127.69 for five given runs, together 2^-101.2 after the factor C(100,5) |
| | | 8o_lattice_claim | failures 0 |
| | | 8o_logs/planted.txt (with CHARTS) | `unmodified accepted 2 of 2; planted rejected 24 of 24` |
| 9 | C12 | 9_rigid_1 to 9_rigid_13 | last line `|S|<=5+9 ... open 0 CLOSED` |
| 9near | Lemma 27(a), at most 4 points near O, two programs | 9_near_first, 9_near_second | `RESULT ok` |
| | the rules of `all_points.cpp` on true sets, with planted errors | 9_planted_rules | `unchanged` 0 wrong on both files, five errors noticed, `RESULT as expected` |
| | the final count against complete enumeration, with planted errors | 9_planted_count | `RESULT as expected`; the lines marked (weak) are errors that are noticed in few lists or none |
| 9three | C12a, two programs | 9d_three, 9d_three2; 9d_three_near_30, 9d_three2_near_30 | last line `CLOSED` |
| | test with true and false positions | 9d_three_test, 9d_three2_test | all true positions kept, all false ones refused |
| 10 | C11 | 10a_short_arc, 10b_short_arc | `UNSAT` for the sizes (4,2,2,1) and (4,4,4), the controls `SAT`, `RESULT no set with class sizes (4,2,2,1) or (4,4,4)` |
| | test of the rules of C11 | 10a_short_arc_test | `violating 0 after swap (control) 120`, `RESULT ok` (no set of these class sizes among them) |
| 11 | C5 | 11a_enumerate, 11b_enumerate, 11_compare | `43 43 families 1 1 plane; IDENTICAL` |
| | C10 | 11a_cover | `RESULT OK at most 8 further points`; `FREE curves ... main intervals 0 sides 0 points 0` (no curve serves all scalene triples) |
| | | 11a_zeros | 133969 claims, `not zero at every conjugate/sign {}`; `RESULT OK`, the list of sides at the end is empty |
| | | 11a_zeros_den | largest value 182.2, `claims at or above 1800: 0` |
| 12 | C2, C3(i), (ii) | 12a_lines | `RESULT OK lines`; largest joint bounds 11 (S) and 11 (B), pair bounds 9 and 9 |
| | C3(iii) | 12a_free | `RESULT OK free` |
| | C6, C8 | 12a_mirror | `RESULT OK mirror` |
| | C7(i), (ii) and check of (iii) | 12a_plane | `RESULT OK plane`; 7533 special points, largest joint bound 10 |
| | C14(ii), two families of curves in (sym) | 12a_curve | `RESULT OK curve` |
| | C2 (exact, r not rigid), C3 (check) | 12b_check | the last line lists the expected values |
| 13 | Lemma 31(c), constants of Section 9 (checks) | 13_isosceles_sets, 13_constants | `OK`; `ALL TRUE` |
| | Lemma 32 | 13_compile_rup, 13_far_point | four class vectors `UNSAT` by both solvers with `rup: VERIFIED`, three controls `SAT`; last line ends with `CONFIRMED` |
| | Lemma 33, first encoding | 13_L33_rup_9_2, _8_4, _7_7, _6_9 | last line `Lemma 33 (n,k): VERIFIED` |
| | Lemma 33, second encoding | 13_L33_ktab_N_K_cadical195, _glucose4 | `UNSAT in all tables` |
| | control | 13_L33_control_8_2, _7_6, _6_8 | `SAT in ... tables` (exit status 1 expected) |
| | Lemma 39 | 13_L39_twoc, 13_L39_second | `unsatisfiable in every orientation class`; the second one with `all refutations VERIFIED` |
| | controls | 13_L39_twoc_control; 13_L39_twoc_test, 13_L39_second_controls, 13_L39_second_real | `satisfiable in 48 orientation classes` (exit status 1 expected); `RESULT ok`, `RESULT controls satisfiable`, `RESULT ok` |
| | Lemma 44 (check) | 13_L44_hand5 | `OK` |
| | Lemma 60, one encoding | 13_L60_second_... (nine patterns) | `SAT 0 time-out 0`; for PG and H `UNSAT: no 12 points`, `UNSAT: no 13 points` |
| | Lemma 60, the other encoding | 13_L60_third_... (nine patterns) | `ALL REFUTED` |
| | Lemma 60, weaker rules | 13_L60_first_... (Ta, Tb, L5, L3, Q, H) | `PROVED (all UNSAT)` |
| | controls | 13_L60_control_H_12, _P_10, _R_12, _L3_10, _H_tame, _H_second, _R_U2 | `SATISFIABLE`, `SAT` (exit status 1 expected) |
| | patterns, radii and caps in `edge_search.cpp` and `cover_check.py` against Lemma 60 | 13_L60_patterns | `OK` |
| | test of the rules of Lemma 60 | 13_L60_real; 13_L60_real_planted | no violation; violations are printed |
| 13graph | Claim C16, cases (i) to (iv) | 13_C16_first_1_443 to _10_533; second encodings 13_C16_second_1_443 to _10_533, 13_C16_third | `RESULT ... UNSAT, all ... cubes`; `UNSAT` |
| | controls | 13_C16_control_notame, _433, _442, _532 | `SAT` |
| | the rules of Claim C16 on random clusters | 13_C16_falsify_443, _533, _444; 13_C16_falsify_planted | `violating samples 0 of 60`; more than 0 |
| | Claim C17, cover | 13_C17_cover | 9314 boxes of kind (A), 16966 of kind (B), `RESULT as in Claim C17` |
| | Claim C17, pentagon | 13_C17_pentagon, _pentagon_third, _pentagon_controls | R0 = .0315, `RESULT as in Claim C17`; `RESULT as expected`; controls `True` |
| | Claim C17, possible sizes, two other programs | 13_C17_sizes_second, 13_C17_sizes_third; 13_C17_positions | `RESULT ok`; `RESULT as expected` (with three planted errors); random positions: `vectors not covered []`, `with a size<3: 0` |
| | Section 9.9 (checks) | 13_corner_bounds, 13_order_test | height >= .7000, distances >= .756; largest values below 2.001 |
| 13vectors | the refuted vectors of rule VECTOR, refuted again with another encoding | 13_vectors_recheck | `open 0`, `RESULT all refuted`; control: most vectors with one point less are satisfiable |
| | Lemma 63, two encodings; control with 12 | 13_L63_first, 13_L63_second; 13_L63_control | `RESULT all refuted` twice; `SATISFIABLE` (exit status 1 expected) |
| 13search | test of the search for C15 with artificial point sets that obey the rules | 13_e2e, 13_e2e_clusters | `lost 0; WRONGLY CLOSED 0` |
| | contents of the discs | 13_discs | `RESULT as expected` |
| | boxes about special positions, rules for pairs in force | 13_replay; 13_replay_planted | `WRONGLY CLOSED 0`; with a planted error more than 0 (the numbers vary with the speed of the machine) |
| | searches cut by a limit | 13_time_limits | `WRONGLY CLOSED 0` |
| 13planted, 13plantedr | errors planted in the search program and in its variant | 13_planted, 13_planted_r | `RESULT as expected`; a few kinds of errors are not noticed by the harness but by the other tests (see `tests/planted.py`) |
| 13one | Lemma 34 (needs Singular) | 13_L34_search, 13_L34_checks | last line `RESULT Lemma 34: no pattern on 8 points left, \|N\| <= 7`; exit status 0 |
| 13two | Lemma 34, second program | 13_L34_second | last line `RESULT Lemma 34, second program: all six types of 8 points refuted, \|N\| <= 7`; exit status 0 |
| 13long | Claim C15 | output/13_slabs; 13_long | every list ends with `DONE`; `COVERED` for the charts 4, 1, 2 |
| 13cover | Claim C15, lists in the folder LISTS | 13_cover_4, _1, _2 | `COVERED` three times |
| 13long | test of the check of the cover | 13_checker_test | `ALL AS EXPECTED` |

Times: see `output/times.txt` (seconds on one core of a busy machine).
There is no part 4 in `run_all.sh`; the program in `4_four_on_line/` is called by part 12.

*Claim C15.* The recorded lists are in `13_longest_edge/recorded/lists.tar.xz` (1038 files, 140 MB unpacked), the refuted vectors in `recorded/vectors.txt`, the programs used in `recorded/programs.txt`. A second run of the whole search with the same programs, compiled with Clang, gave no open box either; its totals, the check of its cover and the recheck of its further vectors (`recorded/vectors_second_run.txt`) are in `output/13_second_run.txt`; its lists are not included. `mkdir L; tar xf 13_longest_edge/recorded/lists.tar.xz -C L; LISTS=L sh run_all.sh 13cover` repeats the check of the cover (about an hour with three processes).

*Recorded output.* The folder `13_slabs` and `13_long.txt` of 13long are left out; the lists are in `13_longest_edge/recorded/lists.tar.xz`, and the check of the cover and its test were run on these lists and have no line in `times.txt`. `output/` holds outputs of the present programs, or, for the parts that did not change, of programs that differ from them only in comments and names. Left out because of their size: the tables of orders (2.4 GB; their hashes are in `8_generic_arcs/first/orders/stored_tables.sha256`), the lists of rectangles that are not closed (`boxes/` in the work folder of 8long), the logs `8o_logs/` of 8orders. The logs of the recorded runs of `8orders` are in `8_generic_arcs/first/orders/logs/`, without the long lists of square roots, which nothing uses: `runs.txt` (charts up to 102), `runs_103_112.txt`, `runs_119_141.txt`. `logs/planted_105_112.txt` is the test with planted errors for the charts 105 and 112; its messages are those of rejected tables.

## Notes on part 8

An entry of `first/charts.json` is: name, family (0 = sym, 1 = in, 2 = out), t0, sign, range of U, range of T, first subdivision, options. With d = U^c T^e:
CH=7: L = U, t = t0 + sign T. CH=9: L = L0 + LS U^a T^b, t = t0 + sign d, where EP = a,b,c,e; L0 is 2pi/3, or pi with the option PI, or LCV pi/360.
With LA=2 the number L0 is replaced by L0/(1-d), with LA=6 by L0/(1+d), with LA=3 by L0/(1-d/2); LA=4 is used by the charts that follow the curve |p1p2| = 1. EU, ES: how close to the edge U = 0 or T = 0 the division by the
order of vanishing is tried. NOU, NTT: no orders on U = 0, on T = 0. FT: orders on T = 0 also if the chart does not touch it. These options
affect only success, not correctness. `certificate.cpp` is compiled twice, for intervals and, with -DFP, for the field with p^2 elements (`field.h`).
Intervals are stored as (-lower end, upper end) and rounded upwards; the flags -frounding-math and -ffp-contract=off are needed.
`driver.py` uses the fixed targets 7 (sym) and 9 (in, out) and writes the chart list `cert_7_9.txt` (recorded as `8a_charts.txt`). `plan.json` says how each chart is computed: in one run, or in several regions, with or without the table of orders, with which smallest width. The charts 113 to 118 of `charts.json` are not used; for 85, 96, 99 and 109 only the table is made. In (sym) the rectangles in strips along the curves of special parameters and near their special points are left to the charts 103 to 108 and 119 to 137 (functions `strip_curves`, `strip_spots`, `strip`). `strips.py` and `strips_new.py` prove that these charts cover the strips; `left_out.py` lets the certificate print every rectangle that it may leave out and proves that it lies in the charts named; `ledger.py` checks in rational arithmetic that the closed rectangles and those left out fill every chart.
In the tables of the charts 103 to 106 the orders of four names each are set to 0 (list LOWER in `driver.py`), because the sign of their discriminants near the corner U = T = 0 is not decided by `edges_check.py`; `edges_check.py` skips exactly these names. In the tables of 135 to 137 two orders are lowered from 3 to 2 (list LOWER2).
`certificate.cpp` has a second search (functions `expand2`, `T3`, `T4`), made only where the clique bound exceeds the target; its limit is 3000 nodes (NOD2; `run_all.sh` removes this variable from the environment). It uses undivided differences only, so it does not change the tables of orders.
`second/second_search_test.py` compiles `certificate.cpp` with an output of the decisions of the second search and compares them with the geometry in 40 digits; it is a test, not a proof.
The joining rule of the certificate is the mirror rule of Lemma 21 (function `mirror` and the loop marked MIRROR RULE in `certificate.cpp`);
the bound 9 for points near O (Lemma 20(b)) is the block marked NINE RULE, the bound 6 (Lemma 20(c)) the block marked SIX RULE. `on_edges/curves.py` patches and compiles `certificate.cpp` itself.
`8edges` and `8orders` need the tables of `8long`, from the same call or from the folder `W8`; each table must have the hash listed in
`orders/stored_tables.sha256`. The tables do not depend on the joining rule. `8long` keeps them in the scratch directory; they need about 2.4 GB. HAVE=1 makes `driver.py` use tables that are already in its work folder. `driver.py` compares the hash of every table, new or taken over, with the list; a chart with another table counts as not closed. DROP=1 deletes the table of a chart after its certificate, except those of the charts 68 and 69, which `curves.py` needs; `8edges` and `8orders` need all tables. The recorded run of `8orders` (logs in `orders/logs/`) applies to the tables with these hashes.
`orders/certificate_deg.cpp` has its own copy of the formulas.
`run_orders.py` makes 5 runs for each chart, each with its own random prime, point, E and y.

## Notes on part 9

`all_points 0123|0124 g t0 t1 MINWIDTH CELLS LEVELS`, environment variables N0: number of intervals at the start, VB=1: print every interval. `all_points` changes the rounding mode; -frounding-math is needed.
Near t = pi/3 the program uses Lemma 27: the object `nearO` with weight 4 (part (a), `near_centre/`), the function `nearEnd` (part (b)), and in the functions `bnd` and `clique` the count by cases (parts (c), (d), (f)). The environment variables WN (weight of `nearO`), LIST and NOTHREE are for tests only and must not be set. The count printed for an interval is valid only as "at most g".
`tests/`: `sets.txt` holds true tame sets, `near.txt` true sets with points near O; `tame_sets.py` and `sets_near_centre.py` make them. `rules_test.cpp` asks whether `all_points.cpp` keeps every true point and pair, `count_test.cpp` compares the final count with a complete enumeration on random lists.
`three_points/`: Claim C12a, two programs without common code; `three.cpp` treats part (ii) with CH=2, where the chord of two steps takes the place of the chord of one step. `test.txt` holds true and false positions (tag, t, s, number of points, polar coordinates).

## Notes on part 10

Class sizes (4,2,2,1) and (4,4,4); `sym`, `out`, `in` are the three cases of (W8).

## Notes on parts 11 and 12

`cover.py BIN 8`: the target is 8 further points, sides of width 1e-3; it writes every number that it assumes to be zero to a file, which `zeros.py` and `zeros_den.py` read.
`12_joint/first`: `ev.py`, `ev2.py`, `ev3.py`, `ev4.py` compute the exact lists of special parameters of the one-parameter bases (line families S, A, B; a point on a free condition of {0,1,2,3} or {0,1,2,4}; the asymmetric fives Q1 to Q5; the mirror families AP, T3, PI, TW, SX; the free shapes (108,36), (135,45); `ev_curves.py`: CE6 and CE12, two pairs of points at 60 degrees, for Claim C14(ii));
`pl.py` and `pts.py` compute the candidate points of the mirror shapes in the plane; `joint.cpp` evaluates the largest tame superset at every special value and the pair bound in every generic interval, in 128-bit floating point with tolerance 1e-14 (errors of the comparison can only add points and joins).
`run.sh BIN PART` runs one of the parts lines, free, mirror, plane, curve; `check.py` compares the maxima with Claims C2, C3, C6, C7, C8, C14(ii) and prints `RESULT OK <part>`.
`12_joint/second`: `sym5.py` and `famA_sym.py` exact; `famA_num.py` 50 digits; `near2.py` exact intervals; `cax7.cpp` padded double precision on cells.

## Notes on part 13

Part 13 belongs to Sections 9 and 10.
`far_point.py` with `rup.cpp`: Lemma 32 (one encoding, CaDiCaL and Glucose, Glucose refutations checked by `rup.cpp`). `isosceles_sets.py`: Lemma 31(c) (exact, a check). `constants.py`, `corner_bounds.py`: numerical inequalities of Section 9 (intervals, a check); `order_test.py`: random test of Lemma 56.
`far_points/`: Lemma 33, two encodings: `ruprun.py N K RUP` (with `multi.py`, `pair.py`, `nine.py`; Glucose, every refutation checked by `rup.cpp`) and `ktab.py N K none SOLVER` (CaDiCaL, Glucose); controls: `ktab.py` for (8,2), (7,6), (6,8) must find satisfiable tables (exit status 1 expected).
`one_far/`: Lemma 34, part `13one` of `run_all.sh`. Needs Singular (4.4.1 was used; `Singular` on the PATH, or its full name in the environment variable SINGULAR; the Singular that comes with SageMath works), SymPy and SciPy. `lemma34.sh WORK` is the complete computation in a scratch directory: `lib5.py` (exact decision of all five-point patterns, function `refute` of `ceg.py`), `bad5.py` (list of the impossible ones), `ext.cpp` (adds one point), `filt.py` (exact decision and hull rule), `compare.py` (nothing may be left; comparison with the recorded lists in `data/`). `lemma34_checks.sh WORK`, after it: second route (`ceg.py` for (3,2,2,1), (2,2,2,2), (3,3,1,1), `sat332.py` for (3,3,2); rules in `ktab.py`), `allsat6.py` (the lists of the search against all solutions found by a SAT solver), `ctl322.py` (control), `chklem.py` (second formulation of the five-point lemmas), `grow.py` (real tame sets with a far point must occur in the lists).
The exact decision has a time limit, and an undecided pattern is kept; so the lists q6, e7, q7, e8 can be longer on a slower machine (then `compare.py` says DIFFERENT for them, which is no error), but the last line must be `RESULT Lemma 34: no pattern on 8 points left, |N| <= 7`.
`one_far_second/`: Lemma 34, second program, part `13two`; it shares no code with `one_far/` and needs python-flint, python-sat, NumPy and SciPy, but not Singular. `lemma34_second.sh [WORK]` runs four programs. `search.py`: for each of the six types of class sizes a loop of CaDiCaL (clauses of `encoding.py`) and exact refutations of the models: `angles.py` (linear conditions for the angles at the far point, rational certificates), `patterns.py` (impossible patterns on 4, 5, 6 points; resultants and certified roots), `extend.py` (points placed one by one in ball arithmetic). `last_patterns.py`: the patterns that are left (six, all of sizes (3,3,2)), exact. `recheck.py`: the final clauses once more with Glucose, and a planted wrong determinant. `controls.py`: tests on real point sets in floating point. The number of models and lemmas and the patterns left can depend on the machine, because single decisions have time limits; a decision that is not finished counts as "not refuted", and if a pattern is left that `last_patterns.py` does not refute, the last line is `NOT CONFIRMED` and the exit status 1. No proof log of the solvers is written.
`two_clusters/`: Lemma 39: `twoc.py 4` (Glucose) and `twoc_second.py main RUP` (CaDiCaL and Glucose, all 72 refutations of Glucose checked by `rup.cpp`): 4 points are impossible in every orientation class. Controls: `twoc.py 3`, `twoc_second.py controls` (satisfiable); `twoc.py test`, `twoc_second.py real` (the geometric rules on real clusters, with planted errors). `hand5.py`: floating point check of the circumradii and mirror pairs used in Lemma 44.
`unions/`: Lemma 60. `first.py PATTERNS N SECONDS RADIUS` (rules in `clauses.py`, Glucose); `second.py PATTERN RADIUS N [L39] [T<seconds>]` and, for the patterns PG and H with many discs, `second_large.py PATTERN RADIUS N SECONDS L39` (CaDiCaL); `third.py PATTERN N SOLVER [SKIP...]` (Glucose or CaDiCaL), written from the text only. The three share no code. A solver call of `first.py` that reaches the limit of conflicts (BUD, 10^6) counts as satisfiable; its rules are weaker than those of the text, and it is not needed for the lemma: they are not enough for P, R and PG. `real_positions_test.py RADIUS SCALE`: the rules on real points. N is one more than the number in the lemma. Names of the patterns: P = pent, R = rhomb, Ta = T2a, Tb = T2b, Q = Q366 = K9, PG = star.
`three_clusters/`: Claim C16. `by_role.py SIZES rng=...` (points labelled by their role in the isosceles form, directions in integers); `with_four.py`, `with_five.py SIZES A1,A2,B1,B2,C1,C2` (configurations sampled in cells, floating point with margins); `third_encoding.py SIZES A1,A2,B1,B2,C1,C2 STEP`. The angles are those of the triangle of the centres, in degrees. Case (iii) is covered by the ranges of (i) and by 38 to 50 with 80 to 104 and 26 to 40 with 100 to 128, case (iv) by four ranges.
`crossing/`: Claim C17. `cross.py` (cover, with `MODES=((0,1),(0,1))`: clusters and stars at both edges), `pentagon_distance.py` (with `pentagon_first.py`, `pentagon_second.py`), `pentagon_third.py`, `sizes_second.py`, `sizes_third.py`.
`edge_search.cpp`: the search for Claim C15; `edge_search_r.cpp`: a variant with the cap of Lemma 63 and boxes of their own for each partition of the base distances, used for part 16 of 51 of slab 55 of chart 4. The lists are made with `g++ -O3 -march=x86-64-v3 -ffp-contract=off -w` (the rounding analysis allows fused operations, so other flags are in order too). `run_slab.sh BIN CHART K PART PARTS OUT POOL` makes one part of a slab with an empty environment apart from the settings written there; if it was interrupted, it goes on from the unfinished list (`RESUME`). The constants of the claim (target 11, 1/46, .0217, 529.001, ...) come from these settings; those built into the program are weaker ones. `run_jobs.sh DIR PROCESSES` runs all 1038 parts of `jobs.txt` (with `run_job.sh`) and then the check of the cover.
`cover_check.py CHART FILES...` checks a chart; it ends with `COVERED` if the files are right and fill the whole range, with `PART` if they are right but do not fill it, and with `PROBLEMS` otherwise. It refuses a list with another target than 11 or another settings line than that of Section 10.5; the line of the variant, with the entry `R15=1:0`, is accepted only for the block named in the program (`VARIANT`). `test_checker.py LIST_CHART4 LIST_CHART2 [LIST_OF_THE_VARIANT]`: planted errors must all be refused.
`vectors/`: rule VECTOR. `server.py` (with `clauses.py`, `cores.py`, `larger.py`; Glucose) answers the questions of the search; `recheck.py FILE` refutes all vectors of a file again with the encoding of `unions/third.py` and CaDiCaL. A line of `recorded/vectors.txt` is: radius, number of discs, then for each disc its centre and the number of points. The file differs from run to run, because the questions depend on the search.
`tests/`: `mk_e2e.sh OUT [PLANT]` and `run_e2e.sh OUT SEED BOXES [MODE]`: artificial point sets that obey the rules (`e2e.cpp`; VARIANT=1 for `edge_search_r.cpp`); `plants.py`: the planted errors; `planted.py`, `discs.py`; `replay.cpp`, `time_limits.sh`, `special_positions.cpp`, `positions.txt`: boxes about positions with exact sets, with the constants built into the program (.0454 in place of .0217 in `replay.cpp`, 1/24 in place of 1/46 in `special_positions.cpp`). `edge_search.cpp -DUNIT` (with VC=0) compares the bounds, the elimination and the final search with complete enumeration on random graphs; `edge_search_r.cpp -DGEOT` follows random positions into the boxes for one partition.
A box that reaches a limit of time or nodes is never counted as closed, so on another machine the lists can differ, and the cover must be checked for the lists actually produced. Finished parts in `output/13_slabs` are kept by `run_all.sh 13long`; delete the folder to start again.
One search program supports Claim C15; only the cover and the refuted vectors are checked by separate programs.

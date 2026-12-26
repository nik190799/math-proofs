# Programs for "Any 16 points of the plane contain four with six different distances"

Requirements: Python 3 with python-flint (0.9.0 was used), sympy, numpy, scipy, networkx, mpmath and python-sat (1.9.dev27 was used); g++ with C++17 and libquadmath, on an x86-64 processor with SSSE3. The programs of Lemma 34 (`13_longest_edge/one_far/`, part `13one`) need Singular as well; this part is run only when it is named. The second program for Lemma 34 (`13_longest_edge/one_far_second/`, part `13two`) does not need Singular.

    sh run_all.sh short              # the quick part: everything except the long parts, about 2.5 hours on one core
    sh run_all.sh                    # everything, days on one core
    sh run_all.sh 5 12               # single parts
    sh run_all.sh 8long 8edges       # the certificate of Claim C13, Claim C14(ii) and statement (E'), about 50 minutes
    sh run_all.sh 8long 8orders      # the certificate and the randomised check of its orders (Appendix A), about 90 minutes
    CHARTS="3 99" sh run_all.sh 8long 8orders    # the same for two charts, with the planted-error test, a few minutes
    sh run_all.sh 9                  # Claim C12, about 3 hours
    JOBS=4 sh run_all.sh 13long      # Claim C15, complete, with four processes, at least 26 hours of CPU time
    sh run_all.sh 13cover            # the check of the cover for the recorded lists of Claim C15, about 10 minutes
    sh run_all.sh 13one              # Lemma 34, first program, needs Singular, about 8 minutes
    sh run_all.sh 13two              # Lemma 34, second program, about 9 minutes

Run it in a copy of this folder if the recorded output is to be kept: output goes to `output/`, one file per program, and `output/times.txt`
lists exit status and seconds. Some programs leave `.pkl` files in their folder, which later programs of the same folder read.
C++ programs are compiled into a scratch directory. Every program ends with exit status 0, except `8a_strips_planted_1` to `_4`,
where an error is planted and must be found, the controls `13_L33_control_...`, `13_L39_twoc_control` and `13_L47_control_...`, which must find satisfiable cases, and `13_e2e_planted`; there status 1 is expected.

*Independence.* In the parts 1, 6 and 10 the folders `first/` and `second/` share no code. In part 11 the two enumerations share no code (`compare.py` checks that they agree); Claim C10 has one program.
In part 12 `first/` and `second/` share no code; `second/famA_sym.py` reads the pair graph of `4_four_on_line/second/all_parameters.py`, and `2_five_on_line` and `12_joint/second/sym5.py` together are the exact program for Claim C2.
`5_mirror_fives/plane/` and `12_joint/first/pl.py`, `pts.py` share no code. The parts 3, 7 (except for the main type of pairs), 8 (except for the lists of names) and 9 have one program for each claim, except Claim C12a, which has two (part 9three). In part 13 the Lemmas 33 and 39 and Claim C16 have two encodings each, Lemma 47 has two for every pattern (`second.py` with `second_large.py`, and `third.py`; `first.py`, with weaker rules, is a third one for some of them), Lemma 32 one encoding, Lemma 34 two programs that share no code (`one_far/`, `one_far_second/`) and Claim C15 one search program with a separate check of the cover.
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
| | strips left out of the charts 6, 11, 14, 112 | 8a_strips; 8a_strips_planted_1 to _4 | `RESULT COVERED plant 0`; `RESULT FAIL` four times (exit status 1 expected) |
| | test of the mirror rule (Lemma 21) in C13 | 8b_mirror_test | `true rule 0`, both planted numbers greater than 0; `RESULT mirror rule passed, both planted errors found` |
| | test of the second search of C13 | 8b_second_search_test | `RESULT no wrong refusal; every planted error noticed` |
| | C14(i) | 8a_exact_shapes | `RESULT largest cliques 6 (sym) and 6 (out)`, no ambiguous comparison |
| 8long | C13, certificate | 8a_certificate | `tables with the recorded sha256: 113 of 113`, `TOTAL 113 charts, NOT CLOSED 0` (targets 8 sym, 10 in/out) |
| | | 8a_charts | one line for each chart: `CLOSED`, target `K`, largest accepted bound `worst` (at most K), number of rectangles |
| | C14(ii) | 8a_curves | all six edges closed (targets 8 and 10), except boxes with T <= 2.8e-4 of the charts 103 and 105 |
| 8edges | C13, statement (E') | 8a_edges_check | `TOTAL 106 charts with tables, 150 edges, PROBLEMS 0` |
| 8orders | C13, statement (O), Appendix A | 8o_orders, 8o_summary (recorded: `summary.txt` and `summary_103_112.txt` in `8_generic_arcs/first/orders/logs/`) | `RESULT all charts accepted`; 64054892 and 5655048 positive entries, rejected 0; bounds 2^-130.26 and 2^-132.36 for five given runs, together 2^-103.78 after the factor C(100,5); a run of all charts in one call prints one bound, 2^-129.960, and 2^-103.794 with the factor |
| | | 8o_lattice_claim | `charts 106 edges 150 failures 0` |
| | | 8o_logs/planted.txt (with CHARTS) | `unmodified accepted 2 of 2; planted rejected 24 of 24` |
| 9 | C12 | 9_rigid_1 to 9_rigid_10 (4a to 4e in place of 4) | last line `|S|<=5+10 ... open 0 CLOSED` |
| 9three | C12a, two programs | 9d_three, 9d_three2; 9d_three_near_30, 9d_three2_near_30 | last line `CLOSED` |
| | test with true and false positions | 9d_three_test, 9d_three2_test | all true positions kept, all false ones refused |
| 10 | C11 | 10a_short_arc, 10b_short_arc | six times `UNSAT`, the two controls `SAT`, `RESULT no set with class sizes (4,2,2,1)` |
| | test of the rules of C11 | 10a_short_arc_test | `violating 0 after swap (control) 120`, `RESULT ok` (no set of sizes (4,2,2,1) among them) |
| 11 | C5 | 11a_enumerate, 11b_enumerate, 11_compare | `43 43 families 1 1 plane; IDENTICAL` |
| | C10 | 11a_cover | `RESULT OK at most 8 further points`; `FREE curves ... main intervals 0 sides 0 points 0` (no curve serves all scalene triples) |
| | | 11a_zeros | 133969 claims, `not zero at every conjugate/sign {}`; `RESULT OK`, the list of sides at the end is empty |
| | | 11a_zeros_den | largest value 182.2, `claims at or above 1800: 0` |
| 12 | C2, C3(i), (ii) | 12a_lines | `RESULT OK lines`; largest joint bounds 11 (S) and 11 (B), pair bounds 9 and 9 |
| | C3(iii) | 12a_free | `RESULT OK free` |
| | C6, C8 | 12a_mirror | `RESULT OK mirror` |
| | C7(i), (ii) and check of (iii) | 12a_plane | `RESULT OK plane`; 7533 special points, largest joint bound 10 |
| | C14(ii), ends of two curves | 12a_curve | `RESULT OK curve`; `at most 4 points off the axis` |
| | C2 (exact, r not rigid), C3 (check) | 12b_check | the last line lists the expected values |
| 13 | Lemma 31(c), constants of Section 9 (checks) | 13_isosceles_sets, 13_constants | `OK`; `constants OK` |
| | Lemma 32 | 13_compile_rup, 13_far_point | four class vectors `UNSAT` by both solvers with `rup: VERIFIED`, three controls `SAT`; last line ends with `CONFIRMED` |
| | Lemma 33, first encoding | 13_L33_rup_9_2, _8_4, _7_7, _6_9 | last line `Lemma 33 (n,k): VERIFIED` |
| | Lemma 33, second encoding | 13_L33_ktab_N_K_cadical195, _glucose4 | `UNSAT in all tables` |
| | control | 13_L33_control_8_2, _7_6, _6_8 | `SAT in ... tables` (exit status 1 expected) |
| | Lemma 39 | 13_L39_twoc, 13_L39_second | `unsatisfiable in every orientation class`; the second one with `all refutations VERIFIED` |
| | controls | 13_L39_twoc_control; 13_L39_twoc_test, 13_L39_second_controls, 13_L39_second_real | `satisfiable in 48 orientation classes` (exit status 1 expected); `RESULT ok`, `RESULT controls satisfiable`, `RESULT ok` |
| | Lemma 41 (check) | 13_L41_hand5 | `OK` |
| | Lemma 47, one encoding | 13_L47_second_... (nine patterns) | `SAT 0 time-out 0`; for PG and H `UNSAT: no 12 points`, `UNSAT: no 13 points` |
| | Lemma 47, the other encoding | 13_L47_third_... (nine patterns) | `ALL REFUTED` |
| | Lemma 47, weaker rules | 13_L47_first_... (Ta, Tb, L5, L3, Q, H) | `PROVED (all UNSAT)` |
| | controls | 13_L47_control_H_12, _P_10, _R_12, _L3_10, _H_tame, _H_second, _R_U2 | `SATISFIABLE`, `SAT` (exit status 1 expected) |
| | patterns, radii and caps in `edge_search.cpp` and `cover_check.py` against Lemma 47 | 13_L47_patterns | `OK` |
| | test of the rules of Lemma 47 | 13_L47_real; 13_L47_real_planted | no violation; violations are printed |
| | Claim C16 | 13_C16_444, _434, _344, _glucose; second encoding 13_C16_second | `UNSAT`; `RESULT as expected` |
| | controls | 13_C16_control, 13_C16_second_controls, 13_C16_second_test; 13_C16_real | `SAT`, `RESULT as expected`; `plant None refused 0 of 1500` twice, planted errors refused; clusters three times too large, outside the hypotheses, are refused in some cases |
| | test of the search of C15 | 13_e2e; 13_e2e_planted | artificial point sets that obey the rules: `WRONGLY CLOSED 0`; with caps that are too small by 7, 202 of 1000 boxes are closed wrongly (exit status 1 expected) |
| | the same with the rules for pairs | 13_e2e_pairs | `WRONGLY CLOSED 0` |
| | boxes about special positions | 13_replay; 13_replay_planted | `WRONGLY CLOSED 0` of 1110 boxes; with a planted error 114 (exit status 0; the number can vary a little with the speed of the machine) |
| | searches cut by a limit | 13_time_limits; 13_time_limits_planted | `WRONGLY CLOSED 0` of 30 boxes, 3600 cuts; with a planted error 27 (exit status 0) |
| 13one | Lemma 34 (needs Singular) | 13_L34_search, 13_L34_checks | last line `RESULT Lemma 34: no pattern on 8 points left, \|N\| <= 7`; exit status 0 |
| 13two | Lemma 34, second program | 13_L34_second | last line `RESULT Lemma 34, second program: all six types of 8 points refuted, \|N\| <= 7`; exit status 0 |
| 13long | Claim C15 | output/13_slabs; 13_long | every list ends with `DONE`; `COVERED` for the charts 4, 1, 2 |
| 13cover | Claim C15, recorded lists | 13_recorded_cover_4, _1, _2 | `COVERED` three times |
| | test of the check of the cover | 13_checker_test | `ALL AS EXPECTED` |

Times on one core: part 1: 2 s; part 2: 1 s; part 3: 25 to 40 s; part 5: 6 min; part 6: 7 min; part 7: 5 min; part 8: 5 min; part 9: about 3 hours; part 9three: 10 s; part 10: 25 s; part 11: 10 min; part 12: 8 min; part 13: 55 min; part 13two: 9 min;
8long: 40 min; 8edges: 7 min; 8orders: 4 min for the two charts 3 and 99, about 45 min for all charts; 13long: at least 26 hours.
There is no part 4 in `run_all.sh`; the program in `4_four_on_line/` is called by part 12.

*Recorded output.* `output/` holds outputs of the present programs, or of programs that differ from them only in comments and names, from runs between 2026-12-24 and 2026-12-26.
The outputs of part 13long are not included as such: its lists are in `13_longest_edge/recorded/lists.tar.xz`, and the outputs of the check of their cover are 13_recorded_cover_4, _1, _2.
`8a_orders_tables.txt` lists tables of 8long. The complete run of `8orders` (all 106 charts with tables, 5 runs each) was made in three parts, the charts up to 102 with even and with odd numbers, and the charts 103 to 112; its logs are in `8_generic_arcs/first/orders/logs/` (without the long reports on square roots, which nothing uses). `logs/planted_105_112.txt` is the test with planted errors for the charts 105 and 112; its messages are those of rejected tables.
`13_slabs/` is made only by part 13long.

## Notes on part 8

An entry of `first/charts.json` is: name, family (0 = sym, 1 = in, 2 = out), t0, sign, range of U, range of T, first subdivision, options. With d = U^c T^e:
CH=7: L = U, t = t0 + sign T. CH=9: L = L0 + LS U^a T^b, t = t0 + sign d, where EP = a,b,c,e; L0 is 2pi/3, or pi with the option PI, or LCV pi/360.
With LA=2 the number L0 is replaced by L0/(1-d), with LA=6 by L0/(1+d), with LA=3 by L0/(1-d/2); LA=4 is used by the charts that follow the curve |p1p2| = 1. EU, ES: how close to the edge U = 0 or T = 0 the division by the
order of vanishing is tried. NOU, NTT: no orders on U = 0, on T = 0. FT: orders on T = 0 also if the chart does not touch it. These options
affect only success, not correctness. `certificate.cpp` is compiled twice, for intervals and, with -DFP, for the field with p^2 elements (`field.h`).
Intervals are stored as (-lower end, upper end) and rounded upwards; the flags -frounding-math and -ffp-contract=off are needed.
`driver.py` uses the fixed targets 8 (sym) and 10 (in, out), writes the chart list `cert_8_10.txt` (recorded as `8a_charts.txt`) and sets EXC for the charts 6, 11, 14 and 112 only: there the rectangles in the strips along the curves of special parameters are left to the charts 103 to 112. `strips.py` proves that these charts cover the strips, and `driver.py` checks in rational arithmetic that each rectangle left out lies in a strip or in a spot square. `run_all.sh` removes EXC from the environment before calling it.
In the tables of the charts 103 to 106 the orders of four names each are set to 0 (list LOWER in `driver.py`), because the sign of their discriminants near the corner U = T = 0 is not decided by `edges_check.py`; `edges_check.py` skips exactly these names.
`certificate.cpp` has a second search (functions `expand2`, `T3`, `T4`), made only where the clique bound exceeds the target; its limit is 3000 nodes (NOD2; `run_all.sh` removes this variable from the environment). It uses undivided differences only, so it does not change the tables of orders.
`second/second_search_test.py` compiles `certificate.cpp` with an output of the decisions of the second search and compares them with the geometry in 40 digits; it is a test, not a proof.
The joining rule of the certificate is the mirror rule of Lemma 21 (function `mirror` and the loop marked MIRROR RULE in `certificate.cpp`);
the bound 9 for points near O (Lemma 20(b)) is the block marked NINE RULE, the bound 6 (Lemma 20(c)) the block marked SIX RULE. `on_edges/curves.py` patches and compiles `certificate.cpp` itself.
`8edges` and `8orders` need the tables of `8long`, from the same call or from the folder `W8`; each table must have the hash listed in
`orders/stored_tables.sha256`. The tables do not depend on the joining rule. `8long` keeps them in the scratch directory; they need about 1.9 GB. HAVE=1 makes `driver.py` use tables that are already in its work folder. `driver.py` compares the hash of every table, new or taken over, with the list; a chart with another table counts as not closed. DROP=1 deletes the table of a chart after its certificate, except those of the charts 21, 68, 69, 103, 105, 107, which `curves.py` needs; `8edges` and `8orders` need all tables. The recorded run of `8orders` (logs in `orders/logs/`) applies to the tables with these hashes.
`orders/certificate_deg.cpp` has its own copy of the formulas.
`run_orders.py` makes 5 runs for each chart, each with its own random prime, point, E and y.

## Notes on part 9

`all_points 0123|0124 g t0 t1 MINWIDTH CELLS LEVELS`, environment variables N0: number of intervals at the start, VB=1: print every interval. `all_points` changes the rounding mode; -frounding-math is needed.
Near t = pi/3 the program uses Lemma 27: the object `nearO` with radius 0.19 and weight 5 (part (a)), the function `nearEnd` (part (b)), and in the functions `bnd` and `clique` the count by two cases (parts (c), (d); `out6` tells whether a disc certainly has distance at least 0.57 = 3 * 0.19 from O). The count printed for an interval is valid only as "at most g". NOTHREE=1 switches part (d) off (a test). For the set 0,1,2,3 and intervals inside [0.51, 0.535] the object `nearO` (radius 0.2) has weight 3, by part (e).
`three_points/`: Claim C12a, two programs without common code; `three.cpp` treats part (ii) with CH=2, where the chord of two steps takes the place of the chord of one step. `test.txt` holds true and false positions (tag, t, s, number of points, polar coordinates).

## Notes on part 10

Class sizes (4,2,2,1); `sym`, `out`, `in` are the three cases of (W8).

## Notes on parts 11 and 12

`cover.py BIN 8`: the target is 8 further points, sides of width 1e-3; it writes every number that it assumes to be zero to a file, which `zeros.py` and `zeros_den.py` read.
`12_joint/first`: `ev.py`, `ev2.py`, `ev3.py`, `ev4.py` compute the exact lists of special parameters of the one-parameter bases (line families S, A, B; a point on a free condition of {0,1,2,3} or {0,1,2,4}; the asymmetric fives Q1 to Q5; the mirror families AP, T3, PI, TW, SX; the free shapes (108,36), (135,45); CE6, two pairs of points at 60 degrees, for Claim C14(ii));
`pl.py` and `pts.py` compute the candidate points of the mirror shapes in the plane; `joint.cpp` evaluates the largest tame superset at every special value and the pair bound in every generic interval, in 128-bit floating point with tolerance 1e-14 (errors of the comparison can only add points and joins).
`run.sh BIN PART` runs one of the parts lines, free, mirror, plane, curve; `check.py` compares the maxima with Claims C2, C3, C6, C7, C8, C14(ii) and prints `RESULT OK <part>`.
`12_joint/second`: `sym5.py` and `famA_sym.py` exact; `famA_num.py` 50 digits; `near2.py` exact intervals; `cax7.cpp` padded double precision on cells.

## Notes on part 13

Part 13 belongs to Sections 9 and 10.
`far_point.py` with `rup.cpp`: Lemma 32 (one encoding, CaDiCaL and Glucose, Glucose refutations checked by `rup.cpp`). `isosceles_sets.py`: Lemma 31(c) (exact, a check). `constants.py`: the numerical inequalities of Section 9 (rational numbers and intervals, a check).
`far_points/`: Lemma 33, two encodings: `ruprun.py N K RUP` (with `multi.py`, `pair.py`, `nine.py`; Glucose, every refutation checked by `rup.cpp`) and `ktab.py N K none SOLVER` (CaDiCaL, Glucose); controls: `ktab.py` for (8,2), (7,6), (6,8) must find satisfiable tables (exit status 1 expected).
`one_far/`: Lemma 34, part `13one` of `run_all.sh`. Needs Singular (4.4.1 was used; `Singular` on the PATH, or its full name in the environment variable SINGULAR; the Singular that comes with SageMath works), SymPy and SciPy. `lemma34.sh WORK` is the complete computation in a scratch directory: `lib5.py` (exact decision of all five-point patterns, function `refute` of `ceg.py`), `bad5.py` (list of the impossible ones), `ext.cpp` (adds one point), `filt.py` (exact decision and hull rule), `compare.py` (nothing may be left; comparison with the recorded lists in `data/`). `lemma34_checks.sh WORK`, after it: second route (`ceg.py` for (3,2,2,1), (2,2,2,2), (3,3,1,1), `sat332.py` for (3,3,2); rules in `ktab.py`), `allsat6.py` (the lists of the search against all solutions found by a SAT solver), `ctl322.py` (control), `chklem.py` (second formulation of the five-point lemmas), `grow.py` (real tame sets with a far point must occur in the lists).
The exact decision has a time limit, and an undecided pattern is kept; so the lists q6, e7, q7, e8 can be longer on a slower machine (then `compare.py` says DIFFERENT for them, which is no error), but the last line must be `RESULT Lemma 34: no pattern on 8 points left, |N| <= 7`.
`one_far_second/`: Lemma 34, second program, part `13two`; it shares no code with `one_far/` and needs python-flint, python-sat, NumPy and SciPy, but not Singular. `lemma34_second.sh [WORK]` runs four programs. `search.py`: for each of the six types of class sizes a loop of CaDiCaL (clauses of `encoding.py`) and exact refutations of the models: `angles.py` (linear conditions for the angles at the far point, rational certificates), `patterns.py` (impossible patterns on 4, 5, 6 points; resultants and certified roots), `extend.py` (points placed one by one in ball arithmetic). `last_patterns.py`: the patterns that are left (six, all of sizes (3,3,2)), exact. `recheck.py`: the final clauses once more with Glucose, and a planted wrong determinant. `controls.py`: tests on real point sets in floating point. The number of models and lemmas and the patterns left can depend on the machine, because single decisions have time limits; a decision that is not finished counts as "not refuted", and if a pattern is left that `last_patterns.py` does not refute, the last line is `NOT CONFIRMED` and the exit status 1. No proof log of the solvers is written.
`two_clusters/`: Lemma 39: `twoc.py 4` (Glucose) and `twoc_second.py main RUP` (CaDiCaL and Glucose, all 72 refutations of Glucose checked by `rup.cpp`): 4 points are impossible in every orientation class. Controls: `twoc.py 3`, `twoc_second.py controls` (satisfiable); `twoc.py test`, `twoc_second.py real` (the geometric rules on real clusters, with planted errors). `hand5.py`: floating point check of the circumradii and mirror pairs used in Lemma 41.
`unions/`: Lemma 47. `first.py PATTERNS N SECONDS RADIUS` (rules in `clauses.py`, Glucose); `second.py PATTERN RADIUS N [L39] [T<seconds>]` and, for the patterns PG and H with many discs, `second_large.py PATTERN RADIUS N SECONDS L39` (CaDiCaL); `third.py PATTERN N SOLVER [SKIP...]` (Glucose or CaDiCaL), written from the text only. The three share no code. A solver call of `first.py` that reaches the limit of conflicts (BUD, 10^6) counts as satisfiable; its rules are weaker than those of the text, and it is not needed for the lemma: they are not enough for P, R and PG. `real_positions_test.py RADIUS SCALE`: the rules on real points. N is one more than the number in the lemma. Names of the patterns: P = pent, R = rhomb, Ta = T2a, Tb = T2b, Q = Q366 = K9, PG = star.
`three_clusters/`: Claim C16. `three_clusters.py nX nXp nC SOLVER STEP`; `second_encoding.py [controls | test]`: second encoding, without a grid, written from the text only; `real_positions_test.py`: random clusters in the plane against all geometric clauses, with planted errors.
`edge_search.cpp`: the search for Claim C15 (compile with `g++ -O3 -march=native -w`; the recorded lists were made with `clang++ -O3 -march=x86-64-v3 -ffp-contract=off -w`; the rounding analysis allows fused operations, so both are in order). `run_slab.sh BIN CHART K PART PARTS OUT` makes one part of a slab with an empty environment and least width 3e-6. If it was interrupted, it goes on from the unfinished list (`RESUME`). The recorded lists are in `recorded/lists.tar.xz`, one file cCHART_K_PART.txt for each part. `run_piece.sh` and `merge_pieces.py` were used for one part that was computed in pieces (Section 10.5). `run_jobs.sh DIR PROCESSES` runs all 828 parts of `jobs.txt` and then the check of the cover. `cover_check.py CHART FILES...` checks a chart; it ends with `COVERED` if the files are right and fill the whole range, with `PART` if they are right but do not fill it, and with `PROBLEMS` otherwise. It refuses a list with another target than 12 or another settings line than the three of Section 10.5: (I) the caps 12,12,14,13,13,13,12,12,13,13,13, (II) the same with 12,12,12,12 for the pattern H, (III) the caps of Lemma 47; it prints how many lists have which line. The recorded lists were all made with `edge_search.cpp`, compiled with Clang, and have the line (III); the lines (I) and (II) belong to earlier states of the program with weaker caps (Section 10.5). `test_checker.py LIST_CHART4 LIST_CHART2`: planted errors in two right lists must all be refused, and the three settings lines accepted. `tests/mk_e2e.sh OUT` compiles `tests/e2e.cpp` with a patched copy of the search program: artificial point sets that obey the rules (run: ORDER=4-96u SPT=1 FILTER=1 OUT SEED BOXES 0; with FACE=.47 FLO=-2.5 CH=2 or 4 the points c, d are nearly on the line ab; PLANT=13, 7 or 5 at the compilation plants an error that must be noticed). `tests/special_positions.cpp` finds positions of c, d with sets that obey the rules (`positions.txt` holds its output); `tests/replay_test.sh OUT [OLD NEW]` compiles `replay.cpp` with the search program (or a planted error), which must not close a box about such a position with the size of the set as target; `tests/time_limits.sh SOURCE OUT` does the same with a clock that runs out after a chosen number of calls.
A box that reaches a limit of time or nodes is never counted as closed, so on another machine the lists can differ, and the cover must be checked for the lists actually produced. Finished parts in `output/13_slabs` are kept by `run_all.sh 13long`; delete the folder to start again.
One search program supports Claim C15; only the cover is checked by a separate program.

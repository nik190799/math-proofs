# Programs for "Any 17 points of the plane contain four with six different distances"

Requirements: Python 3 with python-flint (0.9.0 was used), sympy, numpy, scipy, networkx, mpmath and python-sat (1.9.dev27 was used); g++ with C++17 and libquadmath, on an x86-64 processor with SSSE3. The programs of Lemma 34 (`13_longest_edge/one_far/`, part `13one`) need Singular as well; this part is run only when it is named. The second program for Lemma 34 (`13_longest_edge/one_far_second/`, part `13two`) does not need Singular.

    sh run_all.sh short              # the quick part: everything except the long parts, about 114 minutes on one core
    sh run_all.sh                    # everything, 17.4 hours and more on one core
    sh run_all.sh 5 12               # single parts
    sh run_all.sh 8long 8edges       # the certificate of Claim C13, Claim C14(ii) and statement (E'), about 35 minutes
    sh run_all.sh 8long 8orders      # the certificate and the randomised check of its orders (Appendix A), about 70 minutes
    CHARTS="3 99" sh run_all.sh 8long 8orders    # the same for two charts, with the planted-error test, a few minutes
    sh run_all.sh 13long             # Claim C15, complete, 17.4 hours
    sh run_all.sh 13cover            # the check of the cover for the recorded lists of Claim C15, about 90 minutes
    sh run_all.sh 13one              # Lemma 34, first program, needs Singular, about 8 minutes
    sh run_all.sh 13two              # Lemma 34, second program, about 9 minutes
    SLABS="4:63 1:95" sh run_all.sh 13long       # two slabs only (chart:slab), without the check of the cover

Run it in a copy of this folder if the recorded output is to be kept: output goes to `output/`, one file per program, and `output/times.txt`
lists exit status and seconds. Some programs leave `.pkl` files in their folder, which later programs of the same folder read.
C++ programs are compiled into a scratch directory. Every program ends with exit status 0, except `13_test_planted_1`,
where a wrong rule is planted and must be found, and the controls `13_L33_control_...` and `13_L39_twoc_control`, which must find satisfiable cases; there status 1 is expected.

*Independence.* In the parts 1, 6 and 10 the folders `first/` and `second/` share no code. In part 11 the two enumerations share no code (`compare.py` checks that they agree); Claim C10 has one program.
In part 12 `first/` and `second/` share no code; `second/famA_sym.py` reads the pair graph of `4_four_on_line/second/all_parameters.py`, and `2_five_on_line` and `12_joint/second/sym5.py` together are the exact program for Claim C2.
`5_mirror_fives/plane/` and `12_joint/first/pl.py`, `pts.py` share no code. The parts 3, 7 (except for the main type of pairs), 8 (except for the lists of names) and 9 have one program for each claim. In part 13 the Lemmas 33, 39 and 47 have two encodings each, Lemma 32 one encoding, Lemma 34 two programs that share no code (`one_far/`, `one_far_second/`), and Claim C15 one search program with a separate check of the cover.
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
| | test of the mirror rule (Lemma 21) in C13 | 8b_mirror_test | `true rule 0`, both planted numbers greater than 0; `RESULT mirror rule passed, both planted errors found` |
| | test of the second search of C13 | 8b_second_search_test | `RESULT no wrong refusal; every planted error noticed` |
| | C14(i) | 8a_exact_shapes | `RESULT largest cliques 6 (sym) and 6 (out)`, no ambiguous comparison |
| 8long | C13, certificate | 8a_certificate | `tables with the recorded sha256: 103 of 103`, `TOTAL 103 charts, NOT CLOSED 0` (targets 9 sym, 11 in/out) |
| | | 8a_charts | one line for each chart: `CLOSED`, target `K`, largest accepted bound `worst` (at most K), number of rectangles |
| | C14(ii) | 8a_curves | `RESULT all four edges closed` (targets 9 and 11) |
| 8edges | C13, statement (E') | 8a_edges_check | `TOTAL 96 charts with tables, 132 edges, PROBLEMS 0` |
| 8orders | C13, statement (O), Appendix A | 8o_orders, 8o_summary (recorded: `8_generic_arcs/first/orders/logs/summary.txt`) | `RESULT all charts accepted`; 64054892 positive entries, rejected 0; `P(fail) <= 2^-104.096` |
| | | 8o_lattice_claim | `charts 96 edges 132 failures 0` |
| | | 8o_logs/planted.txt (with CHARTS) | `unmodified accepted 2 of 2; planted rejected 24 of 24` |
| 9 | C12 | 9c_0124, 9c_0123_a, 9c_0123_b | last line `|S|<=5+11 ... open 0 CLOSED` |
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
| | C2 (exact, r not rigid), C3 (check) | 12b_check | the last line lists the expected values |
| 13 | Lemma 31(c), constants of Section 9, graph argument (checks) | 13_isosceles_sets, 13_constants, 13_diameter_graph | `OK`; `constants OK`; `RESULT no graph left` |
| | Lemma 32 | 13_compile_rup, 13_far_point | four class vectors `UNSAT` by both solvers with `rup: VERIFIED`, three controls `SAT`; last line ends with `CONFIRMED` |
| | Lemma 33, first encoding | 13_L33_rup_9_2, _8_4, _7_7, _6_9 | last line `Lemma 33 (n,k): VERIFIED` |
| | Lemma 33, second encoding | 13_L33_ktab_N_K_cadical195, _glucose4 | `UNSAT in all tables` |
| | control | 13_L33_control_8_2, _7_6, _6_8 | `SAT in ... tables` (exit status 1 expected) |
| | Lemma 39 | 13_L39_twoc, 13_L39_second | `unsatisfiable in every orientation class`; the second one with `all refutations VERIFIED` |
| | controls | 13_L39_twoc_control; 13_L39_twoc_test, 13_L39_second_controls, 13_L39_second_real | `satisfiable in 48 orientation classes` (exit status 1 expected); `RESULT ok`, `RESULT controls satisfiable`, `RESULT ok` |
| | Lemma 41 (check) | 13_L41_hand5 | `OK` |
| | Lemma 47 | 13_L47_spotmax_pent, _rhomb; 13_L47_spot47_pent, _rhomb | `IMPOSSIBLE for all vectors`; vectors 434 (sum 13) and 145 (sum 17), none satisfiable |
| | test of C15 | 13_test_4, 13_test_12 | `lost 0` twice, `boxes wrongly closed 0` |
| | control of the test | 13_test_planted_1 | pairs lost (exit status 1 expected) |
| | sample of C15, one whole slab | 13_sample_4_63, 13_sample_cover_4_63 | `DONE in computation 1`; `problems 0`, last line `PART` |
| 13one | Lemma 34 (needs Singular) | 13_L34_search, 13_L34_checks | last line `RESULT Lemma 34: no pattern on 8 points left, \|N\| <= 7`; exit status 0 |
| 13two | Lemma 34, second program | 13_L34_second | last line `RESULT Lemma 34, second program: all six types of 8 points refuted, \|N\| <= 7`; exit status 0 |
| 13long | Claim C15 | output/13_slabs/chart4, chart1, chart2; 13_cover_4, _1, _2 | every list ends with `DONE`; `COVERED` three times |
| 13cover | Claim C15, recorded lists | 13_recorded_cover_4, _1, _2 | `COVERED` three times |

Times on one core: part 1: 2 s; part 2: 1 s; part 3: 25 to 40 s; part 5: 6 min; part 6: 7 min; part 7: 5 min; part 8: 5 min; part 9: 41 min; part 10: 25 s; part 11: 10 min; part 12: 6.5 min; part 13: 20 min; part 13two: 9 min;
8long: 30 min; 8edges: 6 min; 8orders: 4 min for the two charts 3 and 99, about 40 min for all charts; 13long: 17.4 hours of search and about 90 minutes for the checks of the cover.
There is no part 4 in `run_all.sh`; the program in `4_four_on_line/` is called by part 12.

*Recorded output.* `output/` holds the output of the parts named in `output/times.txt`, from runs on 2026-12-24 and 2026-12-25 with the present programs (up to changed comment lines).
`8a_orders_tables.txt` lists the tables of 8long. The complete run of `8orders` (all 96 charts with tables, 5 runs each) was made in two halves, the charts with even and with odd numbers; its logs are `8_generic_arcs/first/orders/logs/runs.txt` (without the long reports on square roots, which nothing uses) and `summary.txt`. The files `8o_...` in `output/` are from a run for the charts 3 and 99 only, with the planted errors; the messages in `8o_logs/planted.txt` are those of rejected tables.
The lists of boxes for Claim C15 are in `13_longest_edge/recorded/lists.tar.xz`, one file cCHART_K.txt for each slab, made with the settings of `run_slab.sh`; part 13cover checks them.
`13_slabs/` is made only by part 13long.

## Notes on part 8

An entry of `first/charts.json` is: name, family (0 = sym, 1 = in, 2 = out), t0, sign, range of U, range of T, first subdivision, options. With d = U^c T^e:
CH=7: L = U, t = t0 + sign T. CH=9: L = L0 + LS U^a T^b, t = t0 + sign d, where EP = a,b,c,e; L0 is 2pi/3, or pi with the option PI, or LCV pi/360.
With LA=2 the number L0 is replaced by L0/(1-d), with LA=3 by L0/(1-d/2). EU, ES: how close to the edge U = 0 or T = 0 the division by the
order of vanishing is tried. NOU, NTT: no orders on U = 0, on T = 0. FT: orders on T = 0 also if the chart does not touch it. These options
affect only success, not correctness. `certificate.cpp` is compiled twice, for intervals and, with -DFP, for the field with p^2 elements (`field.h`).
Intervals are stored as (-lower end, upper end) and rounded upwards; the flags -frounding-math and -ffp-contract=off are needed.
`driver.py` uses the fixed targets 9 (sym) and 11 (in, out), writes the chart list `cert_9_11.txt` (recorded as `8a_charts.txt`) and sets EXC6=1 for chart 6 only (rectangles near the curve |p1p2| = 1 are left to the
charts 96 to 98 and checked by `driver.py` in rational arithmetic; there are 47 of them in the recorded run); `run_all.sh` removes EXC6 from the environment before calling it.
`certificate.cpp` has a second search (functions `expand2`, `T3`, `T4`), made only where the clique bound exceeds the target; its limit is 3000 nodes (NOD2; `run_all.sh` removes this variable from the environment). It uses undivided differences only, so it does not change the tables of orders.
`second/second_search_test.py` compiles `certificate.cpp` with an output of the decisions of the second search and compares them with the geometry in 40 digits; it is a test, not a proof.
The joining rule of the certificate is the mirror rule of Lemma 21 (function `mirror` and the loop marked MIRROR RULE in `certificate.cpp`);
the bound 9 for points near O (Lemma 20(b)) is the block marked NINE RULE. `on_edges/curves.py` patches and compiles `certificate.cpp` itself.
`8edges` and `8orders` need the tables of `8long`, from the same call or from the folder `W8`; each table must have the hash listed in
`orders/stored_tables.sha256`. The tables do not depend on the joining rule. `8long` keeps them in the scratch directory; they need about 1.7 GB. HAVE=1 makes `driver.py` use tables that are already in its work folder. `driver.py` compares the hash of every table, new or taken over, with the list; a chart with another table counts as not closed. The recorded files `8a_certificate.txt` and `8a_charts.txt` are from one complete run with tables made earlier (HAVE=1). DROP=1 deletes the table of a chart after its certificate, except those of the charts 21, 22, 68, 69, which `curves.py` needs; `8edges` and `8orders` need all tables. The recorded run of `8orders` (logs in `orders/logs/`) applies to the tables with these hashes.
`orders/certificate_deg.cpp` has its own copy of the formulas.
`run_orders.py` makes 5 runs for each chart, each with its own random prime, point, E and y.

## Notes on part 9

`all_points 0123|0124 g t0 t1 MINWIDTH CELLS LEVELS`, environment variables N0: number of intervals at the start, VB=1: print every interval. `all_points` changes the rounding mode; -frounding-math is needed.
Near t = pi/3 the program uses Lemma 27: the object `nearO` with radius 0.2 and weight 5 (part (a)), the function `nearEnd` (part (b)), and in the function `clique` the count by two cases (part (c); `out6` tells whether a disc certainly has distance at least 0.6 from O). The count printed for an interval is valid only as "at most g".

## Notes on part 10

Class sizes (4,2,2,1); `sym`, `out`, `in` are the three cases of (W8).

## Notes on parts 11 and 12

`cover.py BIN 8`: the target is 8 further points, sides of width 1e-3; it writes every number that it assumes to be zero to a file, which `zeros.py` and `zeros_den.py` read.
`12_joint/first`: `ev.py`, `ev2.py`, `ev3.py`, `ev4.py` compute the exact lists of special parameters of the one-parameter bases (line families S, A, B; a point on a free condition of {0,1,2,3} or {0,1,2,4}; the asymmetric fives Q1 to Q5; the mirror families AP, T3, PI, TW, SX; the free shapes (108,36), (135,45));
`pl.py` and `pts.py` compute the candidate points of the mirror shapes in the plane; `joint.cpp` evaluates the largest tame superset at every special value and the pair bound in every generic interval, in 128-bit floating point with tolerance 1e-14 (errors of the comparison can only add points and joins).
`run.sh BIN PART` runs one of the parts lines, free, mirror, plane; `check.py` compares the maxima with Claims C2, C3, C6, C7, C8 and prints `RESULT OK <part>`.
`12_joint/second`: `sym5.py` and `famA_sym.py` exact; `famA_num.py` 50 digits; `near2.py` exact intervals; `cax7.cpp` padded double precision on cells.

## Notes on part 13

Part 13 belongs to Sections 9 and 10.
`far_point.py` with `rup.cpp`: Lemma 32 (one encoding, CaDiCaL and Glucose, Glucose refutations checked by `rup.cpp`). `isosceles_sets.py`: Lemma 31(c) (exact, a check). `constants.py`: the numerical inequalities of Section 9 (rational numbers and intervals, a check). `diameter_graph.py`: the graph argument of Proposition 44 on all small graphs (a check).
`far_points/`: Lemma 33, two encodings: `ruprun.py N K RUP` (with `multi.py`, `pair.py`, `nine.py`; Glucose, every refutation checked by `rup.cpp`) and `ktab.py N K none SOLVER` (CaDiCaL, Glucose); controls: `ktab.py` for (8,2), (7,6), (6,8) must find satisfiable tables (exit status 1 expected).
`one_far/`: Lemma 34, part `13one` of `run_all.sh`. Needs Singular (4.4.1 was used; `Singular` on the PATH, or its full name in the environment variable SINGULAR; the Singular that comes with SageMath works), SymPy and SciPy. `lemma34.sh WORK` is the complete computation in a scratch directory: `lib5.py` (exact decision of all five-point patterns, function `refute` of `ceg.py`), `bad5.py` (list of the impossible ones), `ext.cpp` (adds one point), `filt.py` (exact decision and hull rule), `compare.py` (nothing may be left; comparison with the recorded lists in `data/`). `lemma34_checks.sh WORK`, after it: second route (`ceg.py` for (3,2,2,1), (2,2,2,2), (3,3,1,1), `sat332.py` for (3,3,2); rules in `ktab.py`), `allsat6.py` (the lists of the search against all solutions found by a SAT solver), `ctl322.py` (control), `chklem.py` (second formulation of the five-point lemmas), `grow.py` (real tame sets with a far point must occur in the lists).
The exact decision has a time limit, and an undecided pattern is kept; so the lists q6, e7, q7, e8 can be longer on a slower machine (then `compare.py` says DIFFERENT for them, which is no error), but the last line must be `RESULT Lemma 34: no pattern on 8 points left, |N| <= 7`.
`one_far_second/`: Lemma 34, second program, part `13two`; it shares no code with `one_far/` and needs python-flint, python-sat, NumPy and SciPy, but not Singular. `lemma34_second.sh [WORK]` runs four programs. `search.py`: for each of the six types of class sizes a loop of CaDiCaL (clauses of `encoding.py`) and exact refutations of the models: `angles.py` (linear conditions for the angles at the far point, rational certificates), `patterns.py` (impossible patterns on 4, 5, 6 points; resultants and certified roots), `extend.py` (points placed one by one in ball arithmetic). `last_patterns.py`: the patterns that are left (six, all of sizes (3,3,2)), exact. `recheck.py`: the final clauses once more with Glucose, and a planted wrong determinant. `controls.py`: tests on real point sets in floating point. The number of models and lemmas and the patterns left can depend on the machine, because single decisions have time limits; a decision that is not finished counts as "not refuted", and if a pattern is left that `last_patterns.py` does not refute, the last line is `NOT CONFIRMED` and the exit status 1. No proof log of the solvers is written.
`two_clusters/`: Lemma 39: `twoc.py 4` (Glucose) and `twoc_second.py main RUP` (CaDiCaL and Glucose, all 72 refutations of Glucose checked by `rup.cpp`): 4 points are impossible in every orientation class. Controls: `twoc.py 3`, `twoc_second.py controls` (satisfiable); `twoc.py test`, `twoc_second.py real` (the geometric rules on real clusters, with planted errors). `hand5.py`: floating point check of the circumradii and mirror pairs used in Lemma 41.
`spots/`: Lemma 47: `spotmax.py pent 13 SECONDS`, `spotmax.py rhomb 17 SECONDS` (rules in `spots.py`, Glucose) and `spot47.py pent 13 TICBO cadical153 SECONDS`, `spot47.py rhomb 17 TICBO cadical153 SECONDS` (second encoding); `spotgeo.py`: test with real point sets.
`edge_search.cpp`: the search for Claim C15 (compile with `g++ -O3 -march=native -w`). `run_slab.sh BIN CHART K OUT` makes one slab with an empty environment, with the least width 1e-4 and, if boxes are given up, again with 6e-6 (the rules are the same; the first list is kept as OUT.try1). `cover_check.py CHART FILES...` checks a chart; it prints `COVERED` when the slabs fill the range of r, and `PART` when they do not. Compiled with `-DTEST` the search program runs the test with `known_sets.txt` (`follow.h`): `t13 SEED SECONDS known_sets.txt RULE`, with the environment of chart 4 (`NOBAN=1 ORDER=6-96u`) or of charts 1, 2 (`NOBAN=1 PAIRF=7 MINCD=.08`); RULE 0 must report `lost 0` and `boxes wrongly closed 0` (exit 0), RULE 1 to 4 are planted errors (exit 1 expected). `tests/mk_e2e.sh` and `tests/e2e.cpp`: the second test harness (artificial point sets obeying the rules; `sh mk_e2e.sh BIN` builds it from a patched copy of `edge_search.cpp`); it is not in run_all.sh and was not run again for this version.
The complete computation for Claim C15 (part `13long`: 270 slabs, charts 4, 1, 2, K = 6, ..., 95) took 17.4 hours of CPU time; its lists are in `13_longest_edge/recorded/lists.tar.xz` as `c4_K.txt`, `c1_K.txt`, `c2_K.txt`, and part `13cover` checks them (about 90 minutes). 3 slabs needed the second computation with the smaller least width (4/35, 4/47, 4/48). The lists were made with the published source compiled with `-O3 -march=icelake-server` (GCC 13.3); `-march=native` gives other machine code on another processor.
`cover_check.py` refuses a list with another target than 13 or other rules than those of `run_slab.sh`. It ends with `COVERED` if the files are right and fill the whole range of r, with `PART` if they are right but do not fill it, and with `PROBLEMS` otherwise.
A box that reaches a limit of time or nodes is never counted as closed, so on another machine the lists can differ, and the cover must be checked for the lists actually produced. Finished slabs in `output/13_slabs` are kept by `run_all.sh 13long`; delete the folder to start again.
One search program supports Claim C15; only the cover is checked by a separate program.
`13_slabs/` is made only by part 13long.

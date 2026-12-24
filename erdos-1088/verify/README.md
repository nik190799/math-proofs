# Programs for "Any 26 points of the plane contain four with six different distances"

Requirements: Python 3 with python-flint (0.9.0 was used), sympy, numpy, scipy, networkx, mpmath, python-sat; g++ with C++17.

    sh run_all.sh short              # the quick part: everything except the long parts, 30 to 45 minutes on one core (recorded: 30)
    sh run_all.sh                    # everything, about 6.5 hours on one core
    sh run_all.sh 14long             # Claim C16, first program, complete, about 52 minutes
    sh run_all.sh 14second           # Claim C16, second program, complete, about 57 minutes
    SLABS="18 54" sh run_all.sh 14long 14second   # both for two slabs only (the first program has the slabs 0 to 55, the second 0 to 54)
    sh run_all.sh 5 11               # single parts
    sh run_all.sh 8long 8orders      # the certificate of Claim C9 and the randomised check of its orders (Appendix A), about 2.5 hours
    CHARTS="2 9" sh run_all.sh 8long 8orders     # the same for two charts, about 5 minutes

Run it in a copy of this folder if the recorded output is to be kept: output goes to `output/`, one file per program, and `output/times.txt`
lists exit status and seconds. Some programs leave `.pkl` files in their folder, which later programs of the same folder read.
C++ programs are compiled into a scratch directory. In the parts 1 to 4, 6 and 8 to 10 the folders `first/` and `second/` share no code
(the main program of part 8 and `edges_check.py` have no counterpart). In part 11 only the enumeration has a second program.
In part 14 the second program and its cover check are in `second/`; they share no code with the first ones.

*Recorded output.* That of the parts 1 to 14, `14long` and `14second` comes from one fresh copy of this folder with the present programs, run on 2026-12-24 in several calls
of `run_all.sh`, up to three at the same time (1 to 13; 14; 14long; 14second in three calls for the slabs 0 to 16, 53 and 54, for 17 to 36 and for 37 to 52, then `cover2.py`).
`output/times.txt` belongs to these runs; the repeated line of `14b_compile` was taken out.

The recorded output of `8long`, `8edges`, `8orders` and `8test` (Claim C9) was not produced again. It is that of the programs published with "Any 30 points of the plane contain
four with six different distances", from complete runs on 2026-12-23. The programs of these parts are the same here up to comments (changed comment lines in
`edges_check.py`, `components.py`, `orders/run_orders.py`, `orders/lattice_claim.py` and `orders/fdeg.h`; all other files are identical), with one exception: `orders/summarize.py`, which only evaluates the logs, was changed;
it was run again on the recorded logs and gives `orders/logs/summary.txt`. The run of `8long` was made as three calls with the charts split by number modulo 3 and merged in chart order.
The logs of `8orders` are in `8_generic_arcs/first/orders/logs/`. `output/8a_certificate_clang.txt` is the run of the charts 21, 77 and 78
with the interval program compiled by clang++ (Section 11). `times.txt` has no lines for these four parts.

| part | claim | output file | line to look for |
|---|---|---|---|
| 1 | C1 | 1a_max_on_line, 1b_max_on_line | `L = 6`, only the set 0,1,2,3,4,5; n = 6: one subspace, n = 7: none |
| | | 1a_five_point_shapes, 1b_five_point_shapes, 1b_five_point_brute | the 5 asymmetric sets and the symmetric family |
| 2 | C2 | 2a_line5 | at most 7 for the asymmetric sets; 7 for 0,2,3,4,6; 22 for 0,1,2,3,4; 4 for six points |
| | | 2a_symmetric_family | off the line: generic 4; special r: 33 (r=1/2), 10 (r=1/3), 7 (r=1/4), then at most 6 |
| | | 2a_equal_spacing_clique | `(44, 6) (8, 2)` |
| | | 2b_line_ref | first two columns: real pairs off the line, all pairs off the line: 22, 33 (r=1/2); 7, 10 (r=1/3); then at most 5, 7 |
| | | 2b_line_clique | largest cliques 6 for 0,1,2,3,4 and 2 for 0..5 |
| 3 | C3 | 3a_six_on_arc, 3b_six_on_arc | largest count 16 |
| 4 | C4 | 4a_special, 4a_sweep | largest clique 8 (A) and 6 (B); the value 8 listed for B is the excluded t = 1/3 |
| | | 4b_all_parameters_A, _B | `max clique (8,` for A, `(6,` for B |
| | C5 | 4a_circles_0123, 4a_circles_0124, 4b_circles_3, 4b_circles_4 | largest cliques 16 and 12 |
| 5 | C6 | 5_plane_names, 5_plane_curves | 1184 systems with at least 3 conditions, 12 generic names; `generic distinct 0`; 116 curves, at most 6 points on each |
| | | 5_plane_denominators | the list of denominator factors; the program stops if another factor occurs |
| | | 5_plane_cand, 5_plane_count_exact | 6404 candidates; largest count 12 among the lines not marked SP |
| | | 5_plane_special_lines | `SP candidates on a special line: 123`; the 4 lines `NOT PROVED` have a count of at most 12 |
| | C7(i) | 5_family_AP_refined, _T3_refined, _PI_refined | first entry (largest sum) 11, 8, 8 |
| | | 5_family_TW | `MAX points 6` |
| | C7(ii) | 5_isolated_shapes | first column (largest clique) 10 for 120, 60, at most 4 otherwise; free conditions only for 108, 36 and 135, 45 |
| | Proposition 21 (check only) | 5_six_on_circle | `six-point sets: []`, twice |
| 6 | C8 | 6a_... (five files) | RESULT: at most 19, 4, 18, 4, 2 further points for 01235, 01236, 01245, 01247, 02458 |
| | | 6b_angles_..., 6b_generic_..., 6b_special_... | generic counts 19, 0, 13, 0, 0; MAX at special angles 19, 4, 18, 4, 2 |
| 7 | C12 | 7_pairs_... (15 files) | the numbers of kept solutions, 424 in total, and nine infinite families |
| | | 7_clique | `vertices 1120`, `MAX CLIQUE 5 => |S| <= 11` in the last part |
| | | 7_compare | the lists of the two programs agree (off-axis type) |
| | | 7_random_test | no entry `MISSING` |
| 8 | C9, lists and covering | 8a_names, 8a_names_same_..., 8b_names_check | 72, 108, 108 pairs; IDENTICAL three times |
| | | 8a_covering | last line COVERED |
| 8long | C9, certificate | 8a_certificate | line `TOTAL 85 charts, NOT CLOSED 0`, then `COVERED` |
| 8edges | C9, statement (E') | 8a_edges_check | last line `TOTAL 78 charts with tables, 108 edges, PROBLEMS 0` |
| 8orders | C9, statement (O), randomised | 8o_orders, 8o_summary (recorded: `orders/logs/`) | `RESULT all charts accepted`; in `orders/logs/summary.txt` (all charts) the last two lines: P(fail) ≤ 2^-101.292 (sharper form 2^-103.507) for four given runs, and ≤ 2^-79.389 (sharper form 2^-81.604) with the factor C(100, 4) of Appendix A.5; so the bound 2^-80 of the text rests on the sharper form |
| 8test | C9, further test | 8a_components | last line `TOTAL 78 charts with tables, PROBLEMS 0` |
| 9 | C10 | 9a_0123_a to _d, 9a_0124 | last line `K=14 covered x of x fails 0`; K = 17 in 9a_0123_c, [0.88, 0.92] |
| | | 9a_contain | test with brute-force data: nothing missing |
| | | 9b_... (six files) | `FAILED 0`; K = 14, except K = 17 on [0.88, 0.92] |
| 10 | C11 | 10a_inequalities, 10b_balls | ALL OK; failures 0 |
| 11 | C13(i) | 11a_enumerate, 11b_enumerate, 11_compare | `43 43 families 1 1 plane; IDENTICAL` |
| | C13(ii) | 11a_cover | `clusters 88 not located 0`; largest bound 8 on the sides, 7 at the points; last line `RESULT OK at most 17 further points` |
| | | 11a_cover | `FREE curves ... main intervals 0 sides 0 points 0` (no curve serves all scalene triples) |
| | | 11a_zeros | the braces after `not zero at every conjugate/sign` are empty; the records `Q` (radicands assumed to vanish) are among those checked |
| | | 11a_zeros_den | largest value below 1800 (common denominator of the zero test), `claims at or above 1800: 0` |
| 12 | C14 | 12_search_30, 12_search_60 | `max weight 13`, `max weight 12` |
| | | 12_test_pairs_... | `rejected 0` |
| 13 | C15(i) | 13_multiplicities | active max below 22 and no active max below 21, except 24 for k = 3 |
| | C15(ii) | 13_radii_boxes | last line `CLOSED`, 457 nodes, 182 dead, 0 left |
| | Lemmas 30, 31 (checks only) | 13_four_point_circle, 13_lens, 13_lens_identities | violations 0; ok, and the control with radius² 0.36 fails; four zeros |
| 14 | test for C16 | 14_test | `closed although the points exist 0`, `LOST 0` |
| | control of the test | 14_test_planted | with a wrong rule planted: `LOST` greater than 0 (exit status 1 is expected) |
| | sample of C16 | 14_sample_slab_41 | last line `DONE slab 41` |
| | second program: test | 14b_test | `closed although the points exist 0`, `LOST 0` |
| | control of the test | 14b_test_planted_1, _2, _3 | with one of three wrong rules planted: `LOST` greater than 0 (exit status 1 is expected) |
| | sample | 14b_sample_slab_43 | last line `DONE 43` |
| 14long | C16 | 14_slabs/slab_0 to slab_55 | last line `DONE slab ...` in each |
| | | 14_cover | `outside T and E: 0`; `problems 0`; last line `COVERED` |
| 14second | C16, second program | 14b_slabs/slab_0 to slab_54 | last line `DONE ...` in each |
| | | 14b_cover | `problems 0`; last line `COVERED` |

Times on one core of the recorded run: part 1: 2 s; part 2: 6 s; part 3: 75 s; part 4: 47 s; part 5: 7.9 min; part 6: 4.7 min; part 7: 3.6 min; part 8: 2 s; part 9: 20 s; part 10: 0 s; part 11: 5.2 min; part 12: 34 s; part 13: 34 s; part 14: 4.8 min; 14long: 52 min; 14second: 57 min.
Not from this run: 8long about 75 min, 8edges 3 min, 8orders 80 min, 8test 80 min.

## Notes on part 8

An entry of `first/charts.json` is: name, family (0 = sym, 1 = in, 2 = out), t0, sign, range of U, range of T, first subdivision, options. With d = U^c T^e:
CH=7: L = U, t = t0 + sign T. CH=9: L = L0 + LS U^a T^b, t = t0 + sign d, where EP = a,b,c,e; L0 is 2pi/3, or pi with the option PI, or LCV pi/360.
With LA=2 the number L0 is replaced by L0/(1-d), with LA=3 by L0/(1-d/2). EU, ES: how close to the edge U = 0 or T = 0 the division by the
order of vanishing is tried. NOU, NTT: no orders on U = 0, on T = 0. FT: orders on T = 0 also if the chart does not touch it. These options
affect only success, not correctness. `certificate.cpp` is compiled twice, for intervals and, with -DFP, for the field with p^2 elements (`field.h`).
Intervals are stored as (-lower end, upper end) and rounded upwards; the flags -frounding-math and -ffp-contract=off are needed.
`certificate_deg.cpp` is `certificate.cpp` with the changes in `certificate_deg.diff`. `8edges`, `8orders` and `8test` need the tables of
`8long`, from the same call or from the folder `W8`; each table must have the hash listed in `orders/stored_tables.sha256`.

## Notes on parts 9 and 12

`cells T K depth t0 t1` with the environment variables DEL = 0.05 (points closer than this to O are left out) and HD = 6;
`cells2 shape K t0 t1 slabs 0 depth 0.05`; `clusters 30|60 g halfwidth levels file`. A cell that is not settled at the largest depth is reported as a failure.
A further test for part 12, not called by `run_all.sh`: `python3 random_sets.py 30 SEED SECONDS | test_pairs 30` (random tame sets at t = 30°, exact in ℤ[ζ₁₂]); it must report `rejected 0`.

## Notes on part 14

Section 10 of the text describes the method. `bisector_point q` treats the slab .8661 q/56 <= y <= .8661 (q+1)/56 and writes one line per closed box,
`C N k X Y H`: closed for .8661 k/N <= y <= .8661 (k+1)/N and the square with centre (X, Y)/2048 and half side H/2048, relative to the boxes before it
that hold for the same y. N is 56, 224 or (only for q = 0) 1792. `T` lines are squares in the spots T1, T3 that are taken as empty in the last step for q = 0
(the case that they are not empty is treated by hand, Lemma 36, Step 5). `O` lines are boxes left open; there must be none.
Limits per box: 0.7 s and 3000 nodes (N = 56), 6 s and 3000 nodes (N = 224), at last 600 s and 1000000 nodes, all in CPU time. A search that reaches a limit is
never counted as closed; so on another machine the list of boxes can differ, and `cover.py` has to be run on it again.
`cover.py FOLDER` reads only the `C`, `T` and `O` lines and the line `DONE`. `known_sets.txt`: known tame sets with 5 to 12 points, one per line: number of points, coordinates.

`second/bisector_point2 q` treats the slab .8661 q/55 <= y <= .8661 (q+1)/55 in three passes and writes `C N k I J S`: closed for .8661 k/N <= y <= .8661 (k+1)/N and the
square [I, I+S] x [J, J+S] in units 1/32768, relative to the squares closed before for the same y. N is 55 times a power of 2.
Pass 1: squares of side 1/32 are cut down to 1/256; then the interval of y is halved, up to 6 times, with squares down to 1/2048; 0.15 s per square at first, three times as much
after each halving; 4000 nodes. Pass 2 (up to 2 further halvings, 20 s, 200000 nodes) and pass 3 (up to 3, 250 s, 3000000 nodes) treat only what is left; each halving of y
goes with a halving of the squares. `O` lines are squares left open by a pass; those of the passes 1 and 2 are treated again in the next pass, those of pass 3 would be a failure.
The time limits are CPU time, so the list of squares depends on the machine here too. `second/cover2.py FOLDER` reads only the `C` lines and the line `DONE`.
In this program the spots about (3/4, +-sqrt(3)/4) for y <= .8661/224 are only left out and never taken as empty, and the squares in E+ and E- are closed all the same.

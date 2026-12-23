# Programs for the 30-point proof

These programs belong to [proof-30.md](../proof-30.md). They are the parts 1 to 6 and 8 to 10; there is no part 7.

| part | 1 | 2 | 3 | 4 | 5 | 6 | 8, 8edges, 8long, 8orders, 8test | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|
| claim | C1 | C2 | C3 | C4, C5 | C6, C7 | C8 | C9 | C10 | C11 |

For C8 the proof uses the numbers with the reality test (19, 4, 18, 4, 2); the first program of part 6 prints them, and also those without it (27, 4, 22, 4, 2).

Requirements: Python 3 with python-flint (0.9.0 was used), sympy, numpy, scipy, networkx, mpmath; g++ with C++17.

    sh run_all.sh                          # everything, about 4 hours 15 minutes on one core
    sh run_all.sh 1 2 3 4 5 6 8 9 10       # everything without 8long, 8edges, 8orders and 8test (the main part of Claim C9), about 15 minutes
    sh run_all.sh 8long                    # the long certificate, about 75 minutes on one core, 40 on two (NP=2)
    sh run_all.sh 8long 8orders            # the certificate and the randomised check of its orders (Appendix A), about 2.5 hours
    CHARTS="2 9" sh run_all.sh 8long 8orders   # the same for two charts, about 5 minutes (recorded: orders/logs/test_two_charts)
    CHARTS="9 77" sh run_all.sh 8long 8orders   # with a chart that has names of odd discriminant order, about 4 minutes
                                                # (recorded from a clean copy of verify/: orders/logs/test_charts_9_77)
    CHARTS="3 28 77" sh run_all.sh 8long   # the long certificate for some charts only

Output goes to `output/`, one file per program; `output/times.txt` lists exit status and seconds. Some programs leave `.pkl` files
in their folder, which the next program of the same folder reads; they can be deleted afterwards. The C++ program is compiled into a
scratch directory. In every part, `first/` and `second/` share no code (the main program of part 8 and `edges_check.py` have no counterpart). File prefix `a` = first, `b` = second.
The programs must be run in the order of `run_all.sh`. All recorded runs of the parts 1 to 10 ended with exit status 0 (the recorded `times.txt` has no lines for 8long, 8orders and 8test, which were run in separate calls). `output/8a_certificate.txt` is the recorded output of a complete run of `8long` with the present programs, made as three calls with the charts split by number modulo 3 and merged in chart order.

| part | claim | output file | line to look for | seconds |
|---|---|---|---|---|
| 1 | C1 | 1a_max_on_line | `L = 6`, only the set 0,1,2,3,4,5 | 0 |
| | | 1a_five_point_shapes | 20 isolated shapes: the 5 asymmetric ones and 15 symmetric ones; families `all symmetric ... True` | 0 |
| | | 1b_max_on_line | n = 6: one subspace (all gaps equal); n = 7: none | 1 |
| | | 1b_five_point_shapes, 1b_five_point_brute | family g1=g4, g2=g3; the 5 asymmetric shapes | 0 |
| 2 | C2 | 2a_line5 | largest number of pairs 22 (for 0,1,2,3,4); at most 7 for the asymmetric shapes; 7 for 0,2,3,4,6; 4 for six points | 1 |
| | | 2a_symmetric_family | 167 special factors; generic 9; list starts 40 (r=1/2), 15 (r=1/3), 12 (r=1/4), 11; points with h^2 <= 0 are included | 3 |
| | | 2a_equal_spacing_clique | `(44, 6) (8, 2)` | 1 |
| | | 2b_line_ref | 173 special factors; real pairs off the line at most 7 except for r=1/2 | 2 |
| | | 2b_line_clique | largest cliques 6 for 0,1,2,3,4 and 2 for 0..5 | 0 |
| 3 | C3 | 3a_six_on_arc | 159 special factors; generic 12; largest count 16 | 75 |
| | | 3b_six_on_arc | 80 factors in range; largest count 16 | 0 |
| 4 | C4 | 4a_special, 4a_sweep | largest clique 8 (A) and 6 (B); the value 8 listed for B is the excluded t = 1/3 | 15 |
| | | 4b_line_census | mismatch 0 | 0 |
| | | 4b_all_parameters_A, _B | `max clique (8,` for A (321 special t), `(6,` for B (4100 special t); generic 8 and 4 | 21 |
| | C5 | 4a_circles_0123, 4a_circles_0124 | `max size 16` and `max size 12`, each for 240 and 500 cells | 17 |
| | | 4b_circles_3, 4b_circles_4 | `MAX CLIQUE 16`, `MAX CLIQUE 12`; exceptional cells only at angles below 0.027 | 0 |
| 5 | C6 | 5a_names, 5a_curves | 1184 systems, at least 3 conditions, 12 generic names; `generic distinct 0`; 115 curves, at most 6 points on each | 1 |
| | | 5a_cand, 5a_count_exact | 996 candidates; largest count 10, and 12 among the 13 lines marked SP | 53 |
| | | 5b_systems, 5b_curves, 5b_weights | 1024 minimal systems; 12 identically solvable, all on the circle | 1 |
| | | 5b_boxes, 5b_corner | `max accepted 16`; 11 undecided boxes, all inside the neighbourhoods treated by corner.py; there `max 16 bad 0` | 21 |
| | C7 | 5a_extras, 5a_a_equals_2b, 5a_a_equals_3b | 27 and 46 special b; `max of clique+extras` starts with 16 and 11 | 14 |
| | | 5a_balls_a_equals_2b, 5a_balls_a_equals_3b | the same with certified balls: `MAX of clique + further points: 16` and `11` | 12 |
| | | 5b_line, 5b_a_equals_2b, 5b_a_equals_3b | `clique+special max` 16 and 8 | 1 |
| 6 | C8 | 6a_... (five files) | RESULT: at most 19, 4, 18, 4, 2 further points for 01235, 01236, 01245, 01247, 02458 | 120 |
| | | 6b_angles_..., 6b_generic_..., 6b_special_... | generic counts 19, 0, 13, 0, 0; MAX at special angles 19, 4, 18, 4, 2 | 75 |
| 8 | C9, lists and covering | 8a_names, 8a_names_same_... | 72, 108, 108 pairs; the three files are reproduced exactly (empty output) | 1 |
| | | 8b_names_check | IDENTICAL three times | 0 |
| | | 8a_covering | 0 uncovered cells for each family; a gap for each of the 77 charts left out; last line COVERED | 1 |
| 8long | C9, certificate | 8a_certificate | 85 lines, each with orders ok and `bad 0`, except the charts 0 and 54: `closed, bad boxes only in spot squares`; last line `TOTAL 85 charts, NOT CLOSED 0`. The output of a run for the charts 28 and 83 is in 8a_certificate_two_charts, that for 21, 77 and 78 with g++ and clang++ in 8a_certificate_clang | 2600 on one core (three calls) |
| 8edges | C9, statement (E') | 8a_edges_check | one line per chart, each `OK` (`max comps` at most 1, `undecided names 0`); last line `TOTAL 78 charts with tables, 108 edges, PROBLEMS 0`. Needs the tables of `8long`, from the same call or from the folder `W8`; it stops if a discriminant order differs from the table | 180 |
| 8orders | C9, statement (O): randomised check of the stored orders (Appendix A) | 8o_lattice_claim | `charts 78 edges 108 failures 0` | 1 |
| | | 8o_orders (logs in `output/8o_logs/`) | one line per chart `CHECK exit 0 positive ... rejected 0`; last line `RESULT all charts accepted`. Needs the tables of `8long`, from the same call or from the folder `W8`; each table must have the hash listed in `orders/stored_tables.sha256` | about 45 per chart |
| | | 8o_summary | per chart D, Λ, runs, positive and rejected entries; the bound for P(fail) for several numbers of primes | 0 |
| | | 8o_squares | census of radicands proved non-square (Legendre symbol −1) and of the others | 0 |
| | | 8o_planted (only with CHARTS) | for the first two charts: `unmodified accepted 2 of 2; planted rejected 24 of 24` | 30 |
| 8test | C9, further test at finitely many points | 8a_components | one line per chart with tables, each `OK`; last line `TOTAL 78 charts with tables, PROBLEMS 0`. The recorded output covers all 78 charts, all OK; `undecided run` marks a part of an edge where the reality of some names is not decided (seven charts) | ~80 min |
| 9 | C10 | 9a_0123, 9a_0123_near_60, 9a_0124 | last line `K=16 covered x of x fails 0` | 2 |
| | | 9a_contain | test with brute-force data: `points ... missing 0; pair tests ... missing 0` | 6 |
| | | 9b_... (six files) | last line `FAILED 0`; K = 16, except K = 22 on [0.88, 0.92] and K = 18 near 60 degrees | 6 |
| 10 | C11 | 10a_inequalities | ALL OK | 1 |
| | | 10b_balls | failures 0 | 0 |

In parts 2, 3 and 6 the two programs count slightly different things (non-real solutions, double names of tangent points, points of the
configuration itself); the first program of part 6 prints both the number with all solutions and the smaller number after the test for real points.

## Part 8: format of the charts

The shape is (sym) = family 0, (in) = family 1, (out) = family 2; L is the angle from the first to the last point. An entry of
`first/charts.json` is: name, family, t0, sign, range of U, range of T, first subdivision, options. With d = U^c T^e:

- CH=7: L = U, t = t0 + sign T.
- CH=9: L = L0 + LS U^a T^b, t = t0 + sign d, where EP = a,b,c,e. L0 is 2pi/3, or pi with the option PI, or LCV pi/360.
  With LA=2 the number L0 is replaced by L0/(1-d), with LA=3 by L0/(1-d/2).
- EU, ES: how close to the edge U = 0 or T = 0 the division by the order of vanishing is tried. NOU, NTT: no orders on U = 0, on T = 0.
  FT: orders on T = 0 also if the chart does not touch it. These options affect only success, not correctness.

`certificate.cpp` is compiled twice, for intervals and, with -DFP, for the field with p^2 elements (`field.h`). The orders of vanishing on
the edges come from an interval run and from points modulo two fixed primes; the seeds are fixed, so the output is reproducible. This step only
produces the tables. Their correctness (statement (O) of the paper) is verified by part `8orders` (folder `first/orders/`, Appendix A of the paper).
In the field build a Taylor coefficient beyond the truncation, whose interval is not a number, gets the explicit nonzero value `NANMARK`; this leaves the tables of the charts 2, 9 and 30 byte-identical. `certificate.cpp` stops with a failed assertion if two names look identical at 200 random points; this does not happen. `driver.py` needs a directory for its files; it uses one core, or two with NP=2.
Intervals are stored as (-lower end, upper end) and rounded upwards; the compiler flags -frounding-math and -ffp-contract=off are needed.

## Part 9: arguments

`cells T K depth t0 t1` with the environment variables DEL = 0.05 (points closer than this to O are left out) and HD = 6;
`cells2 shape K t0 t1 slabs 0 depth 0.05`. All comparisons that matter are padded by 1e-7 in both programs (constant PAD). In both a cell that is not settled at the largest depth is reported as a failure.

## Part 8orders: the randomised check of the stored orders

Folder `8_generic_arcs/first/orders/`. `certificate_deg.cpp` is `../certificate.cpp` with the changes in `certificate_deg.diff`; with
`fdeg.h` in place of `field.h` it carries, for every value in the field, a proved bound for the degree and the length of the polynomial
behind it, and it stops if an inverted quantity or a radicand is 0 at the random point. `run_orders.py WORK TABDIR LOGDIR [charts]` makes,
for each chart, the interval table and four independent runs (random prime p = 1 mod 144 in [2^61, 2^62), random point, E and y, from
/dev/urandom) and calls `check.py`, which applies the acceptance rules (r1), (r2). Charts 61 to 69 use Taylor coefficients up to order 12 in T, and 62,
65, 66 also in U (`-DNT=12`, `-DNU=12`); this changes only how many coefficients are carried. `lattice_claim.py` checks the lattice claim for
the angles (Appendix A.1), `summarize.py` prints the probability bound, `squares.py` the census of squares, and `plantall.sh` raises single stored
orders by one and checks that every such table is rejected. Since the runs are random, the output differs from run to run except in the
lines to look for. `orders/logs/` holds the recorded run for all charts with tables (four runs each): 78 charts accepted, 0 entries rejected
(`logs/run_s0.txt` to `logs/run_s2.txt`, `logs/summary.txt`, `logs/squares.txt`). It was made with the present programs, starting from a clean copy with `8long`, as three calls with the charts split by number modulo 3; each call writes a file `run_s0.txt`, and those of the second and third call were renamed.
`logs/earlier/` holds an earlier complete set of four runs per chart, made with several forms of the program; it gives the same `summary.txt`.

Two points of the acceptance rules are visible in the code. `check.py` caps the order m of a run at `MCAP` = 9 in the rule (r2), the number of
Taylor coefficients of the interval table, since the runs of the charts 61 to 69 carry 13 (Appendix A.5); `logs/earlier/recheck_cap.txt` is a recorded
run of `check.py` with this cap on the dumps of all 78 charts, and the two calls with too few run dumps at its end. And `check.py` exits with
status 2 if it gets fewer than `MINRUNS` run dumps (`run_orders.py` passes `MINRUNS` = `RUNS`), so that a chart whose runs stopped cannot be
reported as "rejected 0" by an empty conjunction (`logs/check_no_runs.txt`).

On the charts 77 to 80 the edge U = 0 is blown down to a single point, at which eight pairs of circles are tangent; their discriminant has odd
order on the edge, so their coordinate carries the square root of the edge coordinate itself, which is 0 there. In the DEG build such a name
gets its true value 0 and is poisoned, so that any compared coefficient using it would be counted in `badcoef` (Appendix A.4); the number of
such names is reported as `ODDNAMES` (16 = 8 names x 2 calls per run on 77-80, 0 elsewhere), and `badcoef` is 0 in all their runs.
`certificate_dbg.cpp` is `certificate_deg.cpp` with one diagnostic line, which with `SQDBG=1` prints these names, their radicand and the edge
coordinate (`logs/odd_names.txt`). `certificate.cpp` with `field.h` is unchanged and returns 0 for this square root, which is its
true value; `driver.py` reproduces the stored tables of 77 and 80 byte for byte (`logs/driver_compare_77_80.txt`).

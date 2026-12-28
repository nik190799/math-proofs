#!/bin/sh
# Runs the checks in order, on one core. Arguments: part numbers; "short" = every part except the long ones; no argument: everything.
# The long parts:
#   8long    about 60 to 90 minutes and 2.4 GB of disk: tables and certificate of all charts (Claim C13 with the targets 7 and 9), the left out rectangles, then curves.py (Claim C14(ii))
#   8edges   statement (E'); needs the tables of 8long, from the same call or from the folder W8
#   8orders  about an hour or more: the randomised check of the stored orders, statement (O); needs the tables of 8long in the same way
#   9        about 45 minutes: Claim C12, in pieces
#   13planted about 45 minutes: errors planted in the search program for Claim C15; 13plantedr: the same for its variant
#   13long   about 17 hours of CPU time for the search and as much for the solver: the complete computation for Claim C15 (11 further points, charts 4, 1, 2; 1038 parts, see jobs.txt) with the check of the cover;
#            JOBS=4 runs four processes. Finished parts in output/13_slabs are kept, so it can be started again.
#   13cover  the check of the cover for lists that exist already, in the folder LISTS (not in the default)
# CHARTS="3 99" restricts the three long parts of part 8 to these charts.
#   13one    about 8 minutes: Lemma 34. Needs Singular (on the PATH, or named in SINGULAR), and is run only when it is named (not in the default).
#   13two    about 9 minutes: Lemma 34, second program, without Singular (in the default and in "short")
# Environment: WORK=DIR keeps compiled programs and work files in DIR; with WORK, RESUME=1 skips every program that has a line in output/times.txt, so an interrupted call can be continued
# (a program that was interrupted is started again; 8long and 8orders go on chart by chart).  W8=DIR: folder with the tables of 8long.
# Each line of output/times.txt: program, exit status, seconds. Numbers in brackets below: seconds on one core. The status is 0 except where a comment says otherwise.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
if [ -n "$WORK" ]; then mkdir -p "$WORK" && BIN=$(cd "$WORK" && pwd) || exit 1; else BIN=$(mktemp -d); trap 'rm -rf "$BIN"' EXIT; RESUME=; fi   # compiled programs and work files
[ -n "$RESUME" ] && export RESUME || unset RESUME
V=$PWD; mkdir -p output; [ $# -eq 0 ] && [ -z "$RESUME" ] && : > output/times.txt; touch output/times.txt
SHORT="1 2 3 5 6 7 8 9three 9near 10 11 12 13 13graph 13vectors 13search 13two"   # there is no part 4: the program in 4_four_on_line is called by part 12
[ $# -eq 0 ] && set -- $SHORT 9 8long 8edges 8orders 13planted 13plantedr 13long
[ "$1" = short ] && set -- $SHORT
r() { # folder name command...   (changes the variables d, n, s, e)
  d=$1; n=$2; shift 2; [ -n "$RESUME" ] && grep -q "^$n exit " "$V/output/times.txt" && return; cd "$V/$d" || exit 1; s=$(date +%s)
  "$@" > "$V/output/$n.txt" 2>&1; e=$?
  echo "$n exit $e $(( $(date +%s) - s ))s" | tee -a "$V/output/times.txt"; cd "$V"; }
p="python3 -u"
for part in "$@"; do case $part in
1) r 1_line_sets/first 1a_max_on_line $p max_on_line.py
   r 1_line_sets/first 1a_five_point_shapes $p five_point_shapes.py
   r 1_line_sets/second 1b_max_on_line $p max_on_line.py
   r 1_line_sets/second 1b_five_point_shapes $p five_point_shapes.py
   r 1_line_sets/second 1b_five_point_brute $p five_point_brute.py;;
2) r 2_five_on_line/second 2_line_clique $p line_clique.py;;                                 # [1]  Claim C2: rigid sets and r = 1/3, exact
3) r 3_seven_on_circle 3_tame_on_circle $p tame_on_circle.py 12                     # [12]
   r 3_seven_on_circle 3_seven $p seven.py 7;;                                      # [27]
5) for f in names curves denominators cand count_exact special_lines; do r 5_mirror_fives/plane 5_plane_$f $p $f.py; done;;   # [360] Claim C7(iii), exact program
6) for T in 0,1,2,3,5 0,1,2,3,6 0,1,2,4,5 0,1,2,4,7 0,2,4,5,8; do
     r 6_rigid_arcs/first 6a_$T $p rigid_arc.py $T
     r 6_rigid_arcs/second 6b_angles_$T $p special_angles.py $T
     r 6_rigid_arcs/second 6b_generic_$T $p generic_count.py $T
     r 6_rigid_arcs/second 6b_special_$T $p special_count.py $T   # [all of part 6: 450]
   done;;
7) for c in off same adj far mix uoff-uoff uoff-off uoff-a0 ua0-off ua0-uoff ua0-a0 ua0-a1 ua0-a2 ua0-ua1 ua0-ua2; do
      r 7_pentagon 7_pairs_$c $p exact_pairs.py $c; done
   r 7_pentagon 7_clique $p clique.py
   r 7_pentagon 7_compile g++ -O2 -w -o "$BIN/flats" flats.cpp
   (cd 7_pentagon && "$BIN/flats" 4 > t4.txt); r 7_pentagon 7_compare $p compare.py
   r 7_pentagon 7_random_test $p random_test.py 1 40
   rm -f 7_pentagon/t4.txt;;
8) F=8_generic_arcs/first; r $F 8a_names $p names.py "$BIN"                      # [1]
   for f in 0 1 2; do r $F 8a_names_same_$f cmp names$f.txt "$BIN/names$f.txt"; done
   r 8_generic_arcs/second 8b_names_check $p names_check.py                         # [1]
   r $F 8a_covering $p covering.py charts.json                                       # [2]    Lemma 30
   r $F 8a_coverage_points $p coverage_points.py 9000                                #        random points against the charts, inverse maps of its own
   r $F 8a_strips $p strips.py                                                       # [25]   the strips left out of the charts 6, 11, 14, 112
   for q in 1 2 3 4; do r $F 8a_strips_planted_$q $p strips.py $q; done              # [100]  planted errors: exit status 1
   r $F 8a_strips_new $p strips_new.py                                               #        the strips left to the charts 11, 77 to 80, 88 to 91, 103 to 108 and 119 to 137
   for q in 1 2 3 4 5 6 7 8; do r $F 8a_strips_new_planted_$q $p strips_new.py $q; done   #  planted errors: exit status 1
   r $F/on_edges 8a_exact_shapes $p exact_shapes.py                                 # [1]
   r 8_generic_arcs/second 8b_mirror_test $p mirror_test.py "$BIN/mt"                # [95]   test of the mirror rule with two planted errors
   r 8_generic_arcs/second 8b_second_search_test $p second_search_test.py "$BIN/st";;   # [167]  test of the second search with four planted errors
8long) F=8_generic_arcs/first; T=${W8:-$BIN/w8}; mkdir -p "$T"                       # Claim C13 at 7 (sym) / 9 (in, out), then Claim C14(ii)
   r $F 8a_compile g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o "$T/cert" certificate.cpp   # [18]
   r $F 8a_compile_field g++ -O2 -march=native -std=c++17 -DFP -w -o "$T/cert_fp" certificate.cpp                  # [13]
   r $F 8a_certificate env -u EXC -u NOD2 $p driver.py "$T" $CHARTS
   cp "$T/cert_7_9.txt" "$V/output/8a_charts.txt"                                             # target K and largest accepted bound (worst) of every chart
   [ -z "$CHARTS" ] && { r $F 8a_ledger $p ledger.py "$T"                                      # the closed boxes and the boxes left out fill every chart
      r $F 8a_left_out $p left_out.py "$BIN/lo"                                             # every box that the certificate may leave out lies in the charts named
      r $F 8a_left_out_planted $p left_out_planted.py "$BIN/lop"
      r $F/on_edges 8a_curves env -u NOD2 $p curves.py "$BIN/w8c" "$T"; };;                                 # [60]
8edges) r 8_generic_arcs/first 8a_edges_check $p edges_check.py "$BIN/w8e" "${W8:-$BIN/w8}" $CHARTS;;   # statement (E')
8orders) O=8_generic_arcs/first/orders; mkdir -p "$BIN/w8o"   # randomised check of the stored orders (Appendix A); needs the tables of 8long
   r $O 8o_compile_interval g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o "$BIN/w8o/cert" ../certificate.cpp
   r $O 8o_compile_deg g++ -O2 -std=c++17 -DFP -DDEG -w -o "$BIN/w8o/cert_deg" certificate_deg.cpp
   r $O 8o_compile_deg_nt12 g++ -O2 -std=c++17 -DFP -DDEG -DNT=12 -w -o "$BIN/w8o/cert_deg_nt12" certificate_deg.cpp
   r $O 8o_compile_deg_nu12 g++ -O2 -std=c++17 -DFP -DDEG -DNT=12 -DNU=12 -w -o "$BIN/w8o/cert_deg_nu12" certificate_deg.cpp
   r $O 8o_lattice_claim $p lattice_claim.py
   [ -z "$RESUME" ] && rm -rf "$V/output/8o_logs"; r $O 8o_orders env CLEAN=1 $p run_orders.py "$BIN/w8o" "${W8:-$BIN/w8}" "$V/output/8o_logs" $CHARTS
   r $O 8o_summary $p summarize.py "$V/output/8o_logs"
   if [ -n "$CHARTS" ]; then r $O 8o_planted sh plantall.sh "$BIN/w8o" "${W8:-$BIN/w8}" "$V/output/8o_logs/planted.txt" $(echo $CHARTS | cut -d' ' -f1-2); fi;;
9three) r 9_rigid_ratios/three_points/first 9d_compile g++ -O2 -march=native -frounding-math -w -o "$BIN/three" three.cpp   # Claim C12a, two programs
   r 9_rigid_ratios/three_points/first 9d_three "$BIN/three" 1.0239308 1e-4                       # [1]
   r 9_rigid_ratios/three_points/first 9d_three_test env TEST=../test.txt "$BIN/three"            # [1]   true and false positions
   r 9_rigid_ratios/three_points/second 9d_three2 $p three2.py 1.0239308                          # [3]
   r 9_rigid_ratios/three_points/first 9d_three_near_30 env CH=2 "$BIN/three" .51 1e-4 .535       # [1]   Claim C12a(ii)
   r 9_rigid_ratios/three_points/second 9d_three2_near_30 $p three2.py .51 .535                   # [12]  Claim C12a(ii)
   r 9_rigid_ratios/three_points/second 9d_three2_test $p three2.py TEST ../test.txt;;            # [2]
9near) mkdir -p "$BIN/pr" "$BIN/pc"; r 9_rigid_ratios/near_centre 9_near_first $p near6.py        # Lemma 27(a): at most 4 points near O, two programs
   r 9_rigid_ratios/near_centre 9_near_second $p second.py
   r 9_rigid_ratios/tests 9_planted_rules sh planted_rules.sh "$BIN/pr"                             # [31]  the rules of all_points.cpp on true sets, with planted errors
   r 9_rigid_ratios/tests 9_planted_count sh planted_count.sh "$BIN/pc";;                           #       the final count against complete enumeration, with planted errors
9) r 9_rigid_ratios/third 9c_compile g++ -O3 -march=native -frounding-math -w -o "$BIN/all_points" all_points.cpp      # Claim C12, in pieces
   for z in 1:0124:.0625:.085 2:0124:.085:.3 3:0124:.3:.55 4:0124:.55:.7853982 5:0123:.0833:.1 6:0123:.1:.3 7:0123:.3:.51 8:0123:.51:.535 9:0123:.535:.55 10:0123:.55:.95 11:0123:.95:1 12:0123:1:1.0138 13:0123:1.0138:1.047197553; do
      i=${z%%:*}; z=${z#*:}; s=${z%%:*}; e=${z#*:}; N0=; case $i in 1) N0=110;; 6) N0=180;; esac
      r 9_rigid_ratios/third 9_rigid_$i env -u NOTHREE -u WN VB=1 ${N0:+N0=$N0} "$BIN/all_points" $s 9 ${e%%:*} ${e#*:} 1e-6 48 20; done;;
10) r 10_short_arcs/first 10a_short_arc $p short_arc.py                              # [9]  Claim C11
   r 10_short_arcs/first 10a_short_arc_test $p short_arc.py test                     # [5]  test of the geometric rules
   r 10_short_arcs/second 10b_short_arc $p short_arc_second.py;;                     # [7]  Claim C11, second program
11) F=11_other_fives/first; G=11_other_fives/second
   r $F 11a_enumerate $p enumerate_fives.py                                         # [1]   Claim C5
   r $G 11b_enumerate $p enumerate_fives.py                                         # [1]
   r 11_other_fives 11_compare $p compare.py                                        # [1]
   r $F 11a_compile g++ -O2 -march=native -ffp-contract=off -frounding-math -w -o "$BIN/bound" bound.cpp
   r $F 11a_cover $p cover.py "$BIN/bound" 8                                        # [86]  Claim C10: "RESULT OK at most 8 further points"
   r $F 11a_zeros $p zeros.py 0 1 1                                                 # [250] every claim zero, no side exempted
   r $F 11a_zeros_den $p zeros_den.py                                               # [256] largest value 182.2 < 1800
   rm -f $F/claims.txt $F/sides.txt;;
12) r 12_joint/first 12a_lines sh run.sh "$BIN" lines        # Claims C2 (second program), C3(i), (ii)      [65]
   r 12_joint/first 12a_free sh run.sh "$BIN" free          # Claim C3(iii)                              [14]
   r 12_joint/first 12a_mirror sh run.sh "$BIN" mirror      # Claims C6, C8                             [61]
   r 12_joint/first 12a_plane sh run.sh "$BIN" plane        # Claim C7(i)-(ii)                           [112]
   r 12_joint/first 12a_curve sh run.sh "$BIN" curve        # Claim C14(ii), two kinds of curves
   r 12_joint/second 12b_check sh run.sh "$BIN";;           # Claims C2, C3: second program (a check)   [137]
13) D=13_longest_edge
   r $D 13_isosceles_sets $p isosceles_sets.py                      # [1]    Lemma 31(c) (check)
   r $D 13_constants $p constants.py                                # [1]    numerical inequalities of Section 9 (check)
   r $D 13_compile_rup g++ -O2 -w -o "$BIN/rup" rup.cpp             # [1]
   r $D 13_far_point $p far_point.py "$BIN/rup"                     # [180]  Lemma 32
   for nk in 9:2 8:4 7:7 6:9; do N=${nk%%:*}; K=${nk#*:}            # Lemma 33, two encodings
      r $D/far_points 13_L33_rup_${N}_$K $p ruprun.py $N $K "$BIN/rup"                          # [140, 70, 45, 22]
      for z in cadical195 glucose4; do r $D/far_points 13_L33_ktab_${N}_${K}_$z $p ktab.py $N $K none $z; done; done   # [3 to 16 each]
   for nk in 8:2 7:6 6:8; do N=${nk%%:*}; K=${nk#*:}                # controls: satisfiable, exit status 1 expected
      r $D/far_points 13_L33_control_${N}_$K $p ktab.py $N $K none cadical195; done                # [10, 11, 4]
   r $D/two_clusters 13_L39_twoc $p twoc.py 4                        # [4]    Lemma 39
   r $D/two_clusters 13_L39_twoc_control $p twoc.py 3                # [2]    control: satisfiable, exit status 1 expected
   r $D/two_clusters 13_L39_twoc_test $p twoc.py test                # [71]   the rules on real positions, two planted errors
   r $D/two_clusters 13_L39_second $p twoc_second.py main "$BIN/rup"     # [20]   Lemma 39, second program, refutations checked by rup.cpp
   r $D/two_clusters 13_L39_second_controls $p twoc_second.py controls   # [31]
   r $D/two_clusters 13_L39_second_real $p twoc_second.py real           # [168]  the rules on real positions, two planted errors
   r $D/two_clusters 13_L44_hand5 $p hand5.py                        # [1]    constants of Lemma 44 (check)
   # Lemma 60, pattern by pattern; name of the pattern in the text : name in the program : one more than the cap : radius
   for z in Ta:T2a:14:.0235 Tb:T2b:14:.0235 L5:L5:11:.0235 L3:L3:11:.0235 Q:Q366:13:.0235 H:H:13:.01; do   # weaker rules, not enough for P, R and PG, [13, 14, 7, 1, 45, 186]
      set -- $(echo $z | tr : ' '); r $D/unions 13_L60_first_$1 $p first.py $2 $3 1500 $4; done
   for z in P:P:11:.015: R:R:13:.0235:L39 Ta:T2a:14:.0235: Tb:T2b:14:.0235:L39 L5:L5:11:.0235: L3:L3:11:.0235: Q:K9:13:.0235:; do   # one encoding, [1 to 30 each]
      set -- $(echo $z | tr : ' '); r $D/unions 13_L60_second_$1 $p second.py $2 $4 $3 $5 T1500; done
   r $D/unions 13_L60_second_PG $p second_large.py PG .01 12 1500 L39                              # [51]
   r $D/unions 13_L60_second_H $p second_large.py H .01 13 1500 L39                                # [150]
   for z in P:11 R:13 Ta:14 Tb:14 L5:11 L3:11 Q:13 PG:12 H:13; do r $D/unions 13_L60_third_${z%%:*} $p third.py ${z%%:*} ${z#*:} glucose4; done   # the other encoding, [28, 17, 16, 15, 145, 1, 65, 200, 314]
   for z in H:12 P:10 R:12 L3:10; do r $D/unions 13_L60_control_${z%%:*}_${z#*:} $p third.py ${z%%:*} ${z#*:} glucose4; done   # [1 to 6]  controls: satisfiable, exit status 1 expected
   r $D/unions 13_L60_control_H_tame $p third.py H 13 glucose4 tame                                # [1]
   r $D/unions 13_L60_control_R_U2 $p third.py R 13 glucose4 U2                                    # [19]
   r $D/unions 13_L60_control_H_second $p second_large.py H .01 13 1500 L39 notame
   r $D/unions 13_L60_patterns $p compare_patterns.py                                             # [1]   the table of edge_search.cpp is that of the lemma
   r $D/unions 13_L60_real $p real_positions_test.py .0235 1                                      # [20]  the rules on real positions
   r $D/unions 13_L60_real_planted $p real_positions_test.py .05 .3;;                            # [20]  planted error: violations are printed
13graph) D=13_longest_edge   # Claims C16 and C17 and the checks of Section 9
   c=0; for z in 443:46,72,46,72,48,80 434:46,72,46,72,48,80 533:46,72,46,72,48,80 444:44,74,44,74,46,84 443:38,50,38,50,80,104 443:26,40,26,40,100,128 533:22,31,64,88,64,88 533:30,40,60,84,60,84 533:39,50,56,80,56,80 533:49,66,48,76,48,76; do
      c=$((c+1)); q=${z%%:*}; w=${z#*:}; r $D/three_clusters 13_C16_first_${c}_$q $p by_role.py $q rng=$w               # [10 to 100 each]  cases (i), (ii), (iii), (iv) of Claim C16
      case $q in 444) r $D/three_clusters 13_C16_second_${c}_$q $p third_encoding.py $q $w 4;; *) r $D/three_clusters 13_C16_second_${c}_$q $p with_five.py $q $w;; esac; done   # [30 to 110 each]
   r $D/three_clusters 13_C16_third $p third_encoding.py 443 38,50,38,50,80,104 4
   r $D/three_clusters 13_C16_control_notame $p by_role.py 443 notame rng=26,40,26,40,100,128        # controls: SAT
   for q in 433 442 532; do r $D/three_clusters 13_C16_control_$q $p by_role.py $q; done              # controls: SAT
   for q in 443 533 444; do r $D/three_clusters 13_C16_falsify_$q $p by_role.py $q falsify; done      # random clusters: no geometric clause is violated
   r $D/three_clusters 13_C16_falsify_planted $p by_role.py 443 swapU falsify                         # planted error: violated by some
   r $D/crossing 13_C17_cover $p cross.py; r $D/crossing 13_C17_pentagon $p pentagon_distance.py; r $D/crossing 13_C17_pentagon_third $p pentagon_third.py; r $D/crossing 13_C17_pentagon_controls $p pentagon_second.py
   r $D/crossing 13_C17_sizes_second $p sizes_second.py; r $D/crossing 13_C17_sizes_third $p sizes_third.py; r $D/crossing 13_C17_positions $p sizes_third.py positions 1 30
   r $D 13_corner_bounds $p corner_bounds.py; r $D 13_order_test $p order_test.py;;
13vectors) D=13_longest_edge/vectors   # Lemmas 61 and 63
   r $D 13_vectors_recheck $p recheck.py ../recorded/vectors.txt                                     # [500]
   r $D 13_L63_first $p larger_discs_first.py .0222 .0128 .0111 1 1 1 13 60000 60; r $D 13_L63_second $p larger_discs_second.py 13
   r $D 13_L63_control $p larger_discs_second.py 12;;                                                # control: satisfiable, exit status 1 expected
13search) D=13_longest_edge; T="$V/$D/tests"; export VSRV="$V/$D/vectors/server.py"   # tests of the search for Claim C15
   F="-O3 -march=x86-64-v3 -ffp-contract=off -w"
   r $D 13_compile g++ $F -o "$BIN/edge_search" edge_search.cpp; r $D 13_compile_r g++ $F -o "$BIN/edge_search_r" edge_search_r.cpp
   r $D/tests 13_e2e_compile bash mk_e2e.sh "$BIN/e2e"; r $D/tests 13_e2e sh run_e2e.sh "$BIN/e2e" 2 200; r $D/tests 13_e2e_clusters sh run_e2e.sh "$BIN/e2e" 3 200 10
   r $D/tests 13_discs $p discs.py "$BIN/discs"
   r $D/tests 13_replay_compile bash replay_test.sh "$BIN/replay"; r $D/tests 13_replay sh -c "VC=0 \"$BIN/replay\" 1 200 < positions.txt"     # boxes about positions with exact sets, rules for pairs in force: WRONGLY CLOSED 0
   r $D/tests 13_replay_planted_compile bash replay_test.sh "$BIN/replayq" "bool dead = bound(t, need - 1) < need - 1 ||" "bool dead = bound(t, need) < need ||"
   r $D/tests 13_replay_planted sh -c "VC=0 \"$BIN/replayq\" 1 100 < positions.txt"                       # planted error: some boxes are closed wrongly
   r $D/tests 13_time_limits_compile bash time_limits.sh ../edge_search.cpp "$BIN/cut"; r $D/tests 13_time_limits sh -c "grep '^E [12] [12] ' positions.txt | \"$BIN/cut\" 1 80";;   # searches cut by a limit: WRONGLY CLOSED 0
13planted) r 13_longest_edge/tests 13_planted $p planted.py "$BIN/planted";;
13plantedr) r 13_longest_edge/tests 13_planted_r $p planted.py "$BIN/planted_r" variant;;
13long) O="$V/output/13_slabs"; mkdir -p "$O"; r 13_longest_edge 13_long sh run_jobs.sh "$O" ${JOBS:-1}
   r 13_longest_edge 13_checker_test $p test_checker.py "$O/c4_47_2of51.txt" "$O/c2_20_0of3.txt" "$O/c4_55_16of51.txt";;   # planted errors in lists
13one) D=13_longest_edge/one_far   # Lemma 34, needs Singular
   r $D 13_L34_search sh lemma34.sh "$BIN/one_far"                    # [315]
   r $D 13_L34_checks sh lemma34_checks.sh "$BIN/one_far";;           # [128]  second route and checks
13two) r 13_longest_edge/one_far_second 13_L34_second sh lemma34_second.sh;;   # [537]  Lemma 34, second program, without Singular
13cover) for c in 4 1 2; do r 13_longest_edge 13_cover_$c sh -c "python3 cover_check.py $c \"$LISTS\"/c${c}_*of*.txt"; done;;   # the check of the cover for the lists in LISTS
*) echo "unknown part $part"; exit 2;;
esac; done

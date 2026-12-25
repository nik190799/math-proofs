#!/bin/sh
# Runs the checks in order, on one core. Arguments: part numbers; "short" = every part except the long ones; no argument: everything.
# The long parts:
#   8long    about 30 minutes: tables and certificate of all 103 charts (Claim C13 with the targets 9 and 11), then curves.py (Claim C14(ii))
#   8edges   about 6 minutes: statement (E'); needs the tables of 8long, from the same call or from the folder W8
#   8orders  about 40 minutes: the randomised check of the stored orders, statement (O); needs the tables of 8long in the same way
#   13long   about 17.4 hours: the complete computation for Claim C15 (13 further points, charts 4, 1, 2) with the check of the cover
#   13cover  about 90 minutes: the check of the cover for the recorded lists of 13long in 13_longest_edge/recorded/lists.tar.xz (not in the default)
# CHARTS="3 99" restricts the three long parts of part 8 to these charts, SLABS="4:63 1:95" (chart:slab) restricts 13long to these slabs, without the check of the cover.
#   13one    about 8 minutes: Lemma 34. Needs Singular (on the PATH, or named in SINGULAR), and is run only when it is named (not in the default).
#   13two    about 9 minutes: Lemma 34, second program, without Singular (in the default and in "short")
# Each line of output/times.txt: program, exit status, seconds. Numbers in brackets below: seconds on one core. The status is 0 except where a comment says otherwise.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
BIN=$(mktemp -d); trap 'rm -rf "$BIN"' EXIT   # compiled programs and work files go to a scratch directory
V=$PWD; mkdir -p output; [ $# -eq 0 ] && : > output/times.txt
SHORT="1 2 3 5 6 7 8 9 10 11 12 13 13two"   # there is no part 4: the program in 4_four_on_line is called by part 12
[ $# -eq 0 ] && set -- $SHORT 8long 8edges 8orders 13long
[ "$1" = short ] && set -- $SHORT
r() { # folder name command...
  d=$1; n=$2; shift 2; cd "$V/$d" || exit 1; s=$(date +%s)
  "$@" > "$V/output/$n.txt" 2>&1; e=$?
  echo "$n exit $e $(( $(date +%s) - s ))s" | tee -a "$V/output/times.txt"; cd "$V"; }
p="python3 -u"
b13() { r 13_longest_edge 13_compile g++ -O3 -march=native -w -o "$BIN/edge_search" edge_search.cpp; }   # [6]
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
8) r 8_generic_arcs/first 8a_names $p names.py "$BIN"                              # [1]
   for f in 0 1 2; do r 8_generic_arcs/first 8a_names_same_$f cmp names$f.txt "$BIN/names$f.txt"; done
   r 8_generic_arcs/second 8b_names_check $p names_check.py                         # [1]
   r 8_generic_arcs/first 8a_covering $p covering.py charts.json                     # [2]
   r 8_generic_arcs/first/on_edges 8a_exact_shapes $p exact_shapes.py               # [1]
   r 8_generic_arcs/second 8b_mirror_test $p mirror_test.py "$BIN/mt"                # [95]  test of the mirror rule with two planted errors
   r 8_generic_arcs/second 8b_second_search_test $p second_search_test.py "$BIN/st";;   # [167]  test of the second search with four planted errors
8long) mkdir -p "$BIN/w8"                                                           # Claim C13 at 9 (sym) / 11 (in, out), then Claim C14(ii)
   r 8_generic_arcs/first 8a_compile g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o "$BIN/w8/cert" certificate.cpp   # [18]
   r 8_generic_arcs/first 8a_compile_field g++ -O2 -march=native -std=c++17 -DFP -w -o "$BIN/w8/cert_fp" certificate.cpp                  # [13]
   r 8_generic_arcs/first 8a_certificate env -u EXC6 -u NOD2 $p driver.py "$BIN/w8" $CHARTS                                          # [1416 with the tables already made; making them takes about 300 more]
   cp "$BIN/w8/cert_9_11.txt" "$V/output/8a_charts.txt"                                            # target K and largest accepted bound (worst) of every chart
   [ -z "$CHARTS" ] && r 8_generic_arcs/first/on_edges 8a_curves env -u NOD2 $p curves.py "$BIN/w8c" "$BIN/w8";;                                     # [43]
8edges) r 8_generic_arcs/first 8a_edges_check $p edges_check.py "$BIN/w8e" "${W8:-$BIN/w8}" $CHARTS;;   # statement (E') [333]
8orders) O=8_generic_arcs/first/orders; mkdir -p "$BIN/w8o"   # randomised check of the stored orders (Appendix A); needs the tables of 8long
   r $O 8o_compile_interval g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o "$BIN/w8o/cert" ../certificate.cpp
   r $O 8o_compile_deg g++ -O2 -std=c++17 -DFP -DDEG -w -o "$BIN/w8o/cert_deg" certificate_deg.cpp
   r $O 8o_compile_deg_nt12 g++ -O2 -std=c++17 -DFP -DDEG -DNT=12 -w -o "$BIN/w8o/cert_deg_nt12" certificate_deg.cpp
   r $O 8o_compile_deg_nu12 g++ -O2 -std=c++17 -DFP -DDEG -DNT=12 -DNU=12 -w -o "$BIN/w8o/cert_deg_nu12" certificate_deg.cpp
   r $O 8o_lattice_claim $p lattice_claim.py
   rm -rf "$V/output/8o_logs"; r $O 8o_orders $p run_orders.py "$BIN/w8o" "${W8:-$BIN/w8}" "$V/output/8o_logs" $CHARTS
   r $O 8o_summary $p summarize.py "$V/output/8o_logs"
   [ -n "$CHARTS" ] && r $O 8o_planted sh plantall.sh "$BIN/w8o" "${W8:-$BIN/w8}" "$V/output/8o_logs/planted.txt" $(echo $CHARTS | cut -d' ' -f1-2);;
9) r 9_rigid_ratios/third 9c_compile g++ -O3 -march=native -frounding-math -w -o "$BIN/all_points" all_points.cpp
   export N0 VB=1; N0=100; r 9_rigid_ratios/third 9c_0124 "$BIN/all_points" 0124 11 0.0625 0.7853982 3e-7 48 20   # [796]  Claim C12
   N0=100; r 9_rigid_ratios/third 9c_0123_a "$BIN/all_points" 0123 11 0.0833 1.0 3e-7 48 20   # [1039]
   N0=40; r 9_rigid_ratios/third 9c_0123_b "$BIN/all_points" 0123 11 1.0 1.0471975512 3e-7 48 20   # [636]
   unset N0 VB;;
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
   r 12_joint/second 12b_check sh run.sh "$BIN";;           # Claims C2, C3: second program (a check)   [137]
13) D=13_longest_edge
   r $D 13_isosceles_sets $p isosceles_sets.py                      # [1]    Lemma 31(c) (check)
   r $D 13_constants $p constants.py                                # [1]    numerical inequalities of Section 9 (check)
   r $D 13_diameter_graph $p diameter_graph.py                      # [3]    graph argument of Proposition 44 (check)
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
   r $D/two_clusters 13_L41_hand5 $p hand5.py                        # [1]    constants of Lemma 41 (check)
   r $D/spots 13_L47_spotmax_pent $p spotmax.py pent 13 3000         # [24]   Lemma 47
   r $D/spots 13_L47_spotmax_rhomb $p spotmax.py rhomb 17 3000       # [29]
   r $D/spots 13_L47_spot47_pent $p spot47.py pent 13 TICBO cadical153 3000    # [63]  Lemma 47, second encoding
   r $D/spots 13_L47_spot47_rhomb $p spot47.py rhomb 17 TICBO cadical153 3000  # [40]
   b13
   r $D 13_compile_test g++ -DTEST -O3 -march=native -w -o "$BIN/t13" edge_search.cpp      # [6]
   r $D 13_test_4 env NOBAN=1 ORDER=6-96u "$BIN/t13" 7 60 known_sets.txt 0                   # [60]
   r $D 13_test_12 env NOBAN=1 PAIRF=7 MINCD=.08 "$BIN/t13" 7 60 known_sets.txt 0           # [61]
   r $D 13_test_planted_1 env NOBAN=1 PAIRF=7 MINCD=.08 "$BIN/t13" 7 40 known_sets.txt 1    # [42]  must report errors: exit status 1
   r $D 13_sample_4_63 sh run_slab.sh "$BIN/edge_search" 4 63 "$BIN/c4_63.txt"                # [81]  one whole slab
   r $D 13_sample_cover_4_63 $p cover_check.py 4 "$BIN/c4_63.txt";;                         # [39]
13long) b13; D=13_longest_edge; O="$V/output/13_slabs"; mkdir -p "$O/chart4" "$O/chart1" "$O/chart2"
   for z in ${SLABS:-$(for c in 4 1 2; do for k in $(seq 6 95); do echo $c:$k; done; done)}; do
      c=${z%%:*}; k=${z#*:}; f="$O/chart$c/slab_$k.txt"
      tail -n 1 "$f" 2>/dev/null | grep -q '^DONE' || (cd "$V/$D" && sh run_slab.sh "$BIN/edge_search" $c $k "$f") >> output/13_search.txt; done
   [ -z "$SLABS" ] && for c in 4 1 2; do r $D 13_cover_$c $p cover_check.py $c "$O/chart$c"/slab_*.txt; done;;
13one) D=13_longest_edge/one_far   # Lemma 34, needs Singular
   r $D 13_L34_search sh lemma34.sh "$BIN/one_far"                    # [315]
   r $D 13_L34_checks sh lemma34_checks.sh "$BIN/one_far";;           # [128]  second route and checks
13two) r 13_longest_edge/one_far_second 13_L34_second sh lemma34_second.sh;;   # [537]  Lemma 34, second program, without Singular
13cover) D=13_longest_edge   # the check of the cover for the recorded lists [90 minutes]
   mkdir -p "$BIN/rec"; tar xJf "$V/$D/recorded/lists.tar.xz" -C "$BIN/rec"
   for c in 4 1 2; do r $D 13_recorded_cover_$c $p cover_check.py $c "$BIN/rec"/c${c}_*.txt; done;;
*) echo "unknown part $part"; exit 2;;
esac; done

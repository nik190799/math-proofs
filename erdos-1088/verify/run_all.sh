#!/bin/sh
# Runs the checks in order, on one core. Arguments: part numbers; "short" = every part except the long ones; no argument: everything.
# The long parts:
#   8long    about 30 minutes: tables and certificate of all 103 charts (Claim C17), then curves.py (Claim C18(ii))
#   8edges   about 8 minutes: statement (E'); needs the tables of 8long, from the same call or from the folder W8
#   8orders  about 40 minutes: the randomised check of the stored orders, statement (O); needs the tables of 8long in the same way
#   13long   several hours: the complete computation for Claim C19 with the check of the cover
# CHARTS="3 99" restricts the three long parts of part 8 to these charts, SLABS="1:40 3:20" (chart:slab) restricts 13long to these slabs, without the check of the cover.
# Each line of output/times.txt: program, exit status, seconds. Numbers in brackets below: seconds on one core. The status is 0 except where a comment says otherwise.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
BIN=$(mktemp -d); trap 'rm -rf "$BIN"' EXIT   # compiled programs and work files go to a scratch directory
V=$PWD; mkdir -p output; [ $# -eq 0 ] && : > output/times.txt
SHORT="1 2 3 4 5 6 7 8 9 10 11 12 13"
[ $# -eq 0 ] && set -- $SHORT 8long 8edges 8orders 13long
[ "$1" = short ] && set -- $SHORT
r() { # folder name command...
  d=$1; n=$2; shift 2; cd "$V/$d" || exit 1; s=$(date +%s)
  "$@" > "$V/output/$n.txt" 2>&1; e=$?
  echo "$n exit $e $(( $(date +%s) - s ))s" | tee -a "$V/output/times.txt"; cd "$V"; }
p="python3 -u"
b13() { r 13_longest_edge 13_compile g++ -O2 -march=native -w -o "$BIN/shared_radius" shared_radius.cpp; }
for part in "$@"; do case $part in
1) r 1_line_sets/first 1a_max_on_line $p max_on_line.py
   r 1_line_sets/first 1a_five_point_shapes $p five_point_shapes.py
   r 1_line_sets/second 1b_max_on_line $p max_on_line.py
   r 1_line_sets/second 1b_five_point_shapes $p five_point_shapes.py
   r 1_line_sets/second 1b_five_point_brute $p five_point_brute.py;;
2) r 2_five_on_line/first 2a_line5 $p line5.py
   r 2_five_on_line/first 2a_symmetric_family $p symmetric_family.py
   r 2_five_on_line/first 2a_equal_spacing_clique $p equal_spacing_clique.py
   r 2_five_on_line/second 2b_line_ref $p line_ref.py
   r 2_five_on_line/second 2b_line_clique $p line_clique.py;;
3) r 3_seven_on_circle 3_tame_on_circle $p tame_on_circle.py 12                     # [12]
   r 3_seven_on_circle 3_seven $p seven.py 7;;                                      # [27]
4) r 4_four_on_line/first 4a_special $p special.py
   r 4_four_on_line/first 4a_sweep $p sweep.py AB
   r 4_four_on_line/first 4a_circles_0123_far $p circle_clique.py 3far 240 500      # [15]
   r 4_four_on_line/first 4a_circles_0124 $p circle_clique.py 4 240 500             # [4]
   r 4_four_on_line/second 4b_line_census $p line_census.py
   r 4_four_on_line/second 4b_all_parameters_A $p all_parameters.py A
   r 4_four_on_line/second 4b_all_parameters_B $p all_parameters.py B
   r 4_four_on_line/second 4b_compile g++ -O2 -std=c++17 -o "$BIN/circles" circles.cpp
   r 4_four_on_line/second 4b_circles_4 "$BIN/circles" 4 240
   r 4_four_on_line/second 4b_line_near $p line_near.py                             # [23]
   r 4_four_on_line/second 4b_line_near_identities $p line_near_identities.py       # [1]
   r 4_four_on_line/second 4b_compile_far g++ -O2 -march=native -w -o "$BIN/line_far" line_far.cpp
   r 4_four_on_line/second 4b_compile_far_test g++ -O2 -march=native -w -o "$BIN/line_far_test" line_far_test.cpp
   r 4_four_on_line/second 4b_line_finite sh -c "$p line_finite.py > '$BIN/finite.txt'"
   for N in 240 500; do r 4_four_on_line/second 4b_line_far_$N sh -c "'$BIN/line_far' $N < '$BIN/finite.txt'"; done   # [1]
   r 4_four_on_line/second 4b_line_far_test "$BIN/line_far_test";;                  # [1]
5) for f in names curves denominators cand count_exact special_lines; do r 5_mirror_fives/plane 5_plane_$f $p $f.py; done
   for f in AP T3 PI; do r 5_mirror_fives/families 5_family_$f $p lines.py $f
      r 5_mirror_fives/families 5_family_${f}_refined $p refine.py $f 0; done
   r 5_mirror_fives/families 5_family_TW $p tw.py
   r 5_mirror_fives/families 5_isolated_shapes $p torsion.py;;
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
8) r 8_generic_arcs/first 8a_names $p names.py "$BIN"
   for f in 0 1 2; do r 8_generic_arcs/first 8a_names_same_$f cmp names$f.txt "$BIN/names$f.txt"; done
   r 8_generic_arcs/second 8b_names_check $p names_check.py
   r 8_generic_arcs/first 8a_covering $p covering.py charts.json
   r 8_generic_arcs/first/on_edges 8a_exact_shapes $p exact_shapes.py;;
8long) mkdir -p "$BIN/w8"
   r 8_generic_arcs/first 8a_compile g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o "$BIN/w8/cert" certificate.cpp
   r 8_generic_arcs/first 8a_compile_field g++ -O2 -march=native -std=c++17 -DFP -w -o "$BIN/w8/cert_fp" certificate.cpp
   r 8_generic_arcs/first 8a_certificate $p driver.py "$BIN/w8" $CHARTS
   [ -z "$CHARTS" ] && r 8_generic_arcs/first/on_edges 8a_curves $p curves.py "$BIN/w8c" "$BIN/w8";;   # Claim C18(ii); needs the tables of the charts 21, 22, 68, 69
8edges) r 8_generic_arcs/first 8a_edges_check $p edges_check.py "$BIN/w8e" "${W8:-$BIN/w8}" $CHARTS;;   # statement (E'); needs the tables of 8long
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
   export N0; N0=130; r 9_rigid_ratios/third 9c_0124 "$BIN/all_points" 0124 14 0.0625 0.7853982 3e-7 48 20   # [450]
   N0=160; r 9_rigid_ratios/third 9c_0123_a "$BIN/all_points" 0123 14 0.0833 1.0 3e-7 48 20   # [606]
   N0=40; r 9_rigid_ratios/third 9c_0123_b "$BIN/all_points" 0123 14 1.0 1.0471975512 3e-7 48 20   # [181]
   unset N0
   r 9_rigid_ratios/first 9a_compile g++ -O2 -march=native -w -o "$BIN/cells" cells.cpp
   r 9_rigid_ratios/first 9a_compile_test g++ -O2 -march=native -w -o "$BIN/contain" contain.cpp
   r 9_rigid_ratios/second 9b_compile g++ -O2 -march=native -w -o "$BIN/cells2" cells2.cpp
   export HD=6 DEL=0.05; i=0                                                        # first program: K = 14 everywhere, K = 10 where 𝒩 can be nonempty
   while read T K D a b; do i=$((i+1)); r 9_rigid_ratios/first 9a_$i "$BIN/cells" $T $K $D $a $b < /dev/null; done <<X   # [all 17 lines together about 20]
0,1,2,3 14 16 0.0833 0.523589
0,1,2,3 14 16 0.523608 0.88
0,1,2,3 14 16 0.88 0.897596
0,1,2,3 14 16 0.897599 0.92
0,1,2,3 14 16 0.92 0.9899
0,1,2,3 10 16 0.3299 0.3686
0,1,2,3 10 16 0.4949 0.523589
0,1,2,3 10 16 0.523608 0.5529
0,1,2,3 10 16 0.9898 1.0138
0,1,2,3 10 16 1.0138 1.04
0,1,2,3 10 16 1.04 1.0465
0,1,2,3 10 16 1.0465 1.047
0,1,2,3 10 16 1.047 1.047188
0,1,2,4 14 14 0.0625 0.7853982
0,1,2,4 10 14 0.2474 0.2765
0,1,2,4 10 14 0.3299 0.3686
0,1,2,4 10 14 0.4949 0.5529
X
   unset DEL; i=0
   r 9_rigid_ratios/first 9a_contain sh -c "$p contain_points.py 2>/dev/null | '$BIN/contain'"
   while read a; do i=$((i+1)); r 9_rigid_ratios/second 9b_$i "$BIN/cells2" $a < /dev/null; done <<X   # [all 14 lines together 12]
0123 14 0.0833 0.523589 20 0 14 0.05
0123 14 0.523608 0.88 14 0 14 0.05
0123 14 0.88 0.897596 4 0 14 0.05
0123 14 0.897599 0.92 4 0 14 0.05
0123 14 0.92 0.9899 4 0 14 0.05
0123 10 0.3299 0.3686 8 0 14 0.05
0123 10 0.4949 0.523589 8 0 16 0.05
0123 10 0.523608 0.5529 8 0 16 0.05
0123 10 0.9898 1.047188 8 0 14 0.05
0124 14 0.0625 0.7853982 40 0 14 0.05
0124 10 0.2474 0.2765 8 0 14 0.05
0124 10 0.3299 0.3686 8 0 14 0.05
0124 10 0.4949 0.523597 8 0 14 0.05
0124 10 0.523601 0.5529 8 0 14 0.05
X
   ;;
10) r 10_near_60/first 10a_inequalities $p inequalities.py
   r 10_near_60/second 10b_balls $p balls.py;;
11) F=11_other_fives/first; G=11_other_fives/second
   r $F 11a_enumerate $p enumerate_fives.py                                         # [1]
   r $G 11b_enumerate $p enumerate_fives.py
   r 11_other_fives 11_compare $p compare.py
   r $G 11b_make_families sh -c "$p make_families.py > families.txt"                # [1]
   r $G 11b_compile g++ -O3 -march=native -frounding-math -w -o "$BIN/families" families.cpp
   r $G 11b_families sh -c "'$BIN/families' 5 12 3 1e-7 1 < families.txt"           # [98]  exit status 1 is expected: some boxes stay open at 12, see 11b_check
   r $G 11b_ends sh -c "'$BIN/families' 5 14 3 1e-7 1 < ends.txt"                   # [1]
   r $G 11b_m40 sh -c "'$BIN/families' 5 13 3 1e-7 1 < m40.txt"                     # [1]
   r $G 11b_check $p check_families.py "$V/output/11b_families.txt" "$V/output/11b_ends.txt" "$V/output/11b_m40.txt"
   r $G 11b_compile_test g++ -O2 -march=native -frounding-math -w -o "$BIN/test_curves" test_curves.cpp -lquadmath
   r $G 11b_test_curves "$BIN/test_curves" 200000 7
   r $F 11a_compile g++ -O2 -march=native -ffp-contract=off -frounding-math -w -o "$BIN/bound" bound.cpp
   r $F 11a_cover $p cover.py "$BIN/bound" 15   # [47]
   r $F 11a_zeros $p zeros.py 0 1 1 'M37@1/18+|s'   # [197]
   r $F 11a_zeros_den $p zeros_den.py   # [246]
   rm -f $F/claims.txt $F/sides.txt;;
12) r 12_windows 12_compile g++ -O3 -march=native -ffp-contract=off -w -o "$BIN/clusters" clusters.cpp
   r 12_windows 12_compile_test g++ -O2 -w -o "$BIN/test_pairs" test_pairs.cpp
   r 12_windows 12_clusters_30 "$BIN/clusters" 30 10 1e-5 9 "$BIN/f30"
   r 12_windows 12_search_30 $p search.py "$BIN/f30" 30 1e-5 4   # [1]
   for T in 30 30.00004; do r 12_windows 12_test_pairs_$T sh -c "$p pairs.py $T 1 20000 | '$BIN/test_pairs' $T"; done;;
13) D=13_longest_edge
   r $D 13_isosceles_sets $p isosceles_sets.py                      # 1 s
   r $D 13_longest_edge_count $p longest_edge_count.py              # 1 s
   r $D 13_lens_identities $p lens_identities.py                    # 1 s
   r $D 13_lens $p lens.py                                          # 1 s
   r $D 13_four_point_circle $p four_point_circle.py                # 45 s
   b13                                                              # 4 s
   r $D 13_compile_test g++ -DTEST -O2 -march=native -w -o "$BIN/t13" shared_radius.cpp   # 4 s
   r $D 13_test "$BIN/t13" 7 60 known_sets.txt 0                    # 60 s
   for w in 1 2 3 4; do r $D 13_test_planted_$w "$BIN/t13" 7 40 known_sets.txt $w; done   # 40 s each; must report errors: exit status 1
   for z in 1:40 2:50 3:1; do c=${z%%:*}; k=${z#*:}                 # one slab of each chart, about 4 min together, with their checks
      r $D 13_sample_$c "$BIN/shared_radius" $c $k 0 "$BIN/s$c.txt"; r $D 13_sample_cover_$c $p cover_check.py $c "$BIN/s$c.txt"; done;;
13long) b13; D=13_longest_edge; O="$V/output/13_slabs"; mkdir -p "$O/chart1" "$O/chart2" "$O/chart3"
   for z in ${SLABS:-$(for k in $(seq 6 95); do echo 1:$k; done; for k in $(seq 6 95); do echo 2:$k; done; for k in $(seq -3 83); do echo 3:$k; done)}; do
      c=${z%%:*}; k=${z#*:}; own=0; case $z in 1:55|1:95|3:83) own=1;; esac
      f="$O/chart$c/slab_$k.txt"; tail -n 1 "$f" 2>/dev/null | grep -q '^DONE' || (cd "$V/$D" && "$BIN/shared_radius" $c $k $own "$f") >> output/13_search.txt; done
   [ -z "$SLABS" ] && for c in 1 2 3; do r $D 13_cover_$c $p cover_check.py $c "$O/chart$c"/slab_*.txt; done;;
*) echo "unknown part $part"; exit 2;;
esac; done

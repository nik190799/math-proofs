#!/bin/sh
# Runs the checks in order, on one core. Arguments: part numbers; "short" = every part except the long ones; no argument: everything.
# 8long takes about 75 minutes, 8orders (needs the tables of 8long, in the same call or in the folder W8) about 80, 8test about 80.
# Part 14 tests the two programs for Claim C16 and runs one slab of each; the complete runs are 14long (first program) and 14second. See README.md for the times.
# Each line of output/times.txt: program, exit status, seconds.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
BIN=$(mktemp -d); trap 'rm -rf "$BIN"' EXIT   # compiled programs and work files go to a scratch directory
V=$PWD; mkdir -p output; [ $# -eq 0 ] && : > output/times.txt
SHORT="1 2 3 4 5 6 7 8 9 10 11 12 13 14"
[ $# -eq 0 ] && set -- $SHORT 8long 8edges 8orders 8test 14long 14second
[ "$1" = short ] && set -- $SHORT
r() { # folder name command...
  d=$1; n=$2; shift 2; cd "$V/$d" || exit 1; s=$(date +%s)
  "$@" > "$V/output/$n.txt" 2>&1; e=$?
  echo "$n exit $e $(( $(date +%s) - s ))s" | tee -a "$V/output/times.txt"; cd "$V"; }
p="python3 -u"
b14() { r 14_bisector_point 14_compile g++ -O3 -march=native -w -o "$BIN/bisector_point" bisector_point.cpp; }
b142() { r 14_bisector_point/second 14b_compile g++ -O3 -march=native -w -o "$BIN/bisector_point2" bisector_point2.cpp; }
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
3) r 3_six_on_arc/first 3a_six_on_arc $p six_on_arc.py 0,1,2,3,4,5
   r 3_six_on_arc/second 3b_six_on_arc $p six_on_arc.py;;
4) r 4_four_on_line/first 4a_special $p special.py
   r 4_four_on_line/first 4a_sweep $p sweep.py AB
   r 4_four_on_line/first 4a_circles_0123 $p circle_clique.py 3 240 500
   r 4_four_on_line/first 4a_circles_0124 $p circle_clique.py 4 240 500
   r 4_four_on_line/second 4b_line_census $p line_census.py
   r 4_four_on_line/second 4b_all_parameters_A $p all_parameters.py A
   r 4_four_on_line/second 4b_all_parameters_B $p all_parameters.py B
   r 4_four_on_line/second 4b_compile g++ -O2 -std=c++17 -o "$BIN/circles" circles.cpp
   for L in 3 4; do r 4_four_on_line/second 4b_circles_$L "$BIN/circles" $L 240; done;;
5) for f in names curves denominators cand count_exact special_lines; do r 5_mirror_fives/plane 5_plane_$f $p $f.py; done
   for f in AP T3 PI; do r 5_mirror_fives/families 5_family_$f $p lines.py $f
      r 5_mirror_fives/families 5_family_${f}_refined $p refine.py $f 0; done
   r 5_mirror_fives/families 5_family_TW $p tw.py
   r 5_mirror_fives/families 5_isolated_shapes $p torsion.py
   r 5_mirror_fives 5_six_on_circle $p six_on_circle.py;;
6) for T in 0,1,2,3,5 0,1,2,3,6 0,1,2,4,5 0,1,2,4,7 0,2,4,5,8; do
     r 6_rigid_arcs/first 6a_$T $p rigid_arc.py $T
     r 6_rigid_arcs/second 6b_angles_$T $p special_angles.py $T
     r 6_rigid_arcs/second 6b_generic_$T $p generic_count.py $T
     r 6_rigid_arcs/second 6b_special_$T $p special_count.py $T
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
   r 8_generic_arcs/first 8a_covering $p covering.py charts.json;;
8long) mkdir -p "$BIN/w8"
   r 8_generic_arcs/first 8a_compile g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o "$BIN/w8/cert" certificate.cpp
   r 8_generic_arcs/first 8a_compile_field g++ -O2 -march=native -std=c++17 -DFP -w -o "$BIN/w8/cert_fp" certificate.cpp
   r 8_generic_arcs/first 8a_certificate $p driver.py "$BIN/w8" $CHARTS;;
8edges) r 8_generic_arcs/first 8a_edges_check $p edges_check.py "$BIN/w8e" "${W8:-$BIN/w8}" $CHARTS;;   # interval computation for statement (E'); needs the tables of 8long
8test) r 8_generic_arcs/first 8a_components $p components.py "${W8:-$BIN/w8}" $CHARTS;;   # test at finitely many points; needs the tables of 8long (W8 = its work folder)
8orders) O=8_generic_arcs/first/orders; mkdir -p "$BIN/w8o"   # randomised check of the stored orders (Appendix A); needs the tables of 8long
   r $O 8o_compile_interval g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o "$BIN/w8o/cert" ../certificate.cpp
   r $O 8o_compile_deg g++ -O2 -std=c++17 -DFP -DDEG -w -o "$BIN/w8o/cert_deg" certificate_deg.cpp
   r $O 8o_compile_deg_nt12 g++ -O2 -std=c++17 -DFP -DDEG -DNT=12 -w -o "$BIN/w8o/cert_deg_nt12" certificate_deg.cpp
   r $O 8o_compile_deg_nu12 g++ -O2 -std=c++17 -DFP -DDEG -DNT=12 -DNU=12 -w -o "$BIN/w8o/cert_deg_nu12" certificate_deg.cpp
   r $O 8o_lattice_claim $p lattice_claim.py
   rm -rf "$V/output/8o_logs"; r $O 8o_orders $p run_orders.py "$BIN/w8o" "${W8:-$BIN/w8}" "$V/output/8o_logs" $CHARTS
   r $O 8o_summary $p summarize.py "$V/output/8o_logs"
   r $O 8o_squares $p squares.py "$V/output/8o_logs"
   [ -n "$CHARTS" ] && r $O 8o_planted sh plantall.sh "$BIN/w8o" "${W8:-$BIN/w8}" "$V/output/8o_logs/planted.txt" $(echo $CHARTS | cut -d' ' -f1-2);;
9) r 9_rigid_ratios/first 9a_compile g++ -O2 -march=native -w -o "$BIN/cells" cells.cpp
   r 9_rigid_ratios/first 9a_compile_test g++ -O2 -march=native -w -o "$BIN/contain" contain.cpp
   r 9_rigid_ratios/second 9b_compile g++ -O2 -march=native -w -o "$BIN/cells2" cells2.cpp
   export HD=6 DEL=0.05
   c="$BIN/cells"
   r 9_rigid_ratios/first 9a_0123_a "$c" 0,1,2,3 14 16 0.0833 0.523589
   r 9_rigid_ratios/first 9a_0123_b "$c" 0,1,2,3 14 16 0.523608 0.88
   r 9_rigid_ratios/first 9a_0123_c "$c" 0,1,2,3 17 16 0.88 0.92
   r 9_rigid_ratios/first 9a_0123_d "$c" 0,1,2,3 14 16 0.92 1.047188
   r 9_rigid_ratios/first 9a_0124 "$c" 0,1,2,4 14 14 0.0625 0.7853982
   unset DEL
   r 9_rigid_ratios/first 9a_contain sh -c "$p contain_points.py 2>/dev/null | '$BIN/contain'"
   c="$BIN/cells2"
   r 9_rigid_ratios/second 9b_0123_a "$c" 0123 14 0.0833 0.523589 20 0 14 0.05
   r 9_rigid_ratios/second 9b_0123_b "$c" 0123 14 0.523608 0.88 14 0 14 0.05
   r 9_rigid_ratios/second 9b_0123_c "$c" 0123 17 0.88 0.92 4 0 14 0.05
   r 9_rigid_ratios/second 9b_0123_d "$c" 0123 14 0.92 1.0138 4 0 14 0.05
   r 9_rigid_ratios/second 9b_0123_near_60 "$c" 0123 14 1.0138 1.047188 4 0 14 0.05
   r 9_rigid_ratios/second 9b_0124 "$c" 0124 14 0.0625 0.7853982 40 0 14 0.05;;
10) r 10_near_60/first 10a_inequalities $p inequalities.py
   r 10_near_60/second 10b_balls $p balls.py;;
11) F=11_other_fives/first
   r $F 11a_enumerate $p enumerate_fives.py
   r 11_other_fives/second 11b_enumerate $p enumerate_fives.py
   r 11_other_fives 11_compare $p compare.py
   r $F 11a_compile g++ -O2 -march=native -ffp-contract=off -frounding-math -w -o "$BIN/bound" bound.cpp
   r $F 11a_cover $p cover.py "$BIN/bound" 17
   r $F 11a_zeros $p zeros.py 0 1 1
   r $F 11a_zeros_den $p zeros_den.py
   rm -f $F/claims.txt $F/sides.txt;;
12) r 12_windows 12_compile g++ -O3 -march=native -ffp-contract=off -w -o "$BIN/clusters" clusters.cpp
   r 12_windows 12_compile_test g++ -O2 -w -o "$BIN/test_pairs" test_pairs.cpp
   r 12_windows 12_clusters_30 "$BIN/clusters" 30 10 1e-5 9 "$BIN/f30"
   r 12_windows 12_search_30 $p search.py "$BIN/f30" 30 1e-5 4
   r 12_windows 12_clusters_60 "$BIN/clusters" 60 12 1e-5 9 "$BIN/f60"
   r 12_windows 12_search_60 $p search.py "$BIN/f60" 60 1e-5 4
   for T in 30 30.00004 59.9995 59.99994; do r 12_windows 12_test_pairs_$T sh -c "$p pairs.py $T 1 20000 | '$BIN/test_pairs' $T"; done;;
13) r 13_longest_edge 13_lens_identities $p lens_identities.py
   r 13_longest_edge 13_lens $p lens.py
   r 13_longest_edge 13_four_point_circle $p four_point_circle.py
   r 13_longest_edge 13_multiplicities $p multiplicities.py
   r 13_longest_edge 13_radii_boxes $p radii_boxes.py "$BIN/st.json" 1000;;
14) D=14_bisector_point; b14
   r $D 14_compile_test g++ -DTEST -O2 -march=native -w -o "$BIN/t14" bisector_point.cpp
   r $D 14_compile_plant g++ -DTEST -DPLANT -O2 -march=native -w -o "$BIN/p14" bisector_point.cpp
   r $D 14_test "$BIN/t14" 1 60 known_sets.txt
   r $D 14_test_planted "$BIN/p14" 1 30 known_sets.txt   # must report errors: exit status 1
   r $D 14_sample_slab_41 "$BIN/bisector_point" 41
   b142; r $D/second 14b_compile_test g++ -DTEST -O2 -march=native -w -o "$BIN/t142" bisector_point2.cpp
   r $D/second 14b_test "$BIN/t142" 1 60 ../known_sets.txt
   for w in 1 2 3; do r $D/second 14b_test_planted_$w "$BIN/t142" 1 20 ../known_sets.txt $w; done   # must report errors: exit status 1
   r $D/second 14b_sample_slab_43 "$BIN/bisector_point2" 43;;
14long) b14; mkdir -p output/14_slabs                    # SLABS="0 1 2": only these slabs, without the cover check
   for q in ${SLABS:-$(seq 0 55)}; do r 14_bisector_point 14_slabs/slab_$q "$BIN/bisector_point" $q; done
   [ -z "$SLABS" ] && r 14_bisector_point 14_cover $p cover.py "$V/output/14_slabs";;
14second) b142; mkdir -p output/14b_slabs               # the same with the second program, which has 55 slabs
   for q in ${SLABS:-$(seq 0 54)}; do r 14_bisector_point/second 14b_slabs/slab_$q "$BIN/bisector_point2" $q; done
   [ -z "$SLABS" ] && r 14_bisector_point/second 14b_cover $p cover2.py "$V/output/14b_slabs";;
esac; done

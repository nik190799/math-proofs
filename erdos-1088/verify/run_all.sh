#!/bin/sh
# Runs the checks in order, one core. Arguments: part numbers; no argument: all parts (1 2 3 4 5 6 8 8long 8edges 8orders 8test 9 10).
# 8long takes about 75 minutes, 8orders (needs the tables of 8long, in the same call or in W8) about 80, and 8test, which needs its tables, about 80. Each line of times.txt: program, exit status, seconds.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
BIN=$(mktemp -d); trap 'rm -rf "$BIN"' EXIT   # compiled program goes to a scratch directory
V=$PWD; mkdir -p output; [ $# -eq 0 ] && : > output/times.txt
[ $# -eq 0 ] && set -- 1 2 3 4 5 6 8 8long 8edges 8orders 8test 9 10
r() { # folder name command...
  d=$1; n=$2; shift 2; cd "$V/$d" || exit 1; s=$(date +%s)
  "$@" > "$V/output/$n.txt" 2>&1; e=$?
  echo "$n exit $e $(( $(date +%s) - s ))s" | tee -a "$V/output/times.txt"; cd "$V"; }
p="python3 -u"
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
5) for f in names curves cand count_exact extras; do r 5_symmetric_arc/first 5a_$f $p $f.py; done
   r 5_symmetric_arc/first 5a_a_equals_2b $p ap.py 4000 2
   r 5_symmetric_arc/first 5a_a_equals_3b $p ap.py 4000 3
   r 5_symmetric_arc/first 5a_balls_a_equals_2b $p ap_balls.py 4000 2
   r 5_symmetric_arc/first 5a_balls_a_equals_3b $p ap_balls.py 4000 3
   for f in systems curves weights; do r 5_symmetric_arc/second 5b_$f $p $f.py; done
   r 5_symmetric_arc/second 5b_boxes $p boxes.py 16
   r 5_symmetric_arc/second 5b_corner $p corner.py 16
   r 5_symmetric_arc/second 5b_line $p line.py
   r 5_symmetric_arc/second 5b_a_equals_2b $p clique.py 2 1000
   r 5_symmetric_arc/second 5b_a_equals_3b $p clique.py 3 1000;;
6) for T in 0,1,2,3,5 0,1,2,3,6 0,1,2,4,5 0,1,2,4,7 0,2,4,5,8; do
     r 6_rigid_arcs/first 6a_$T $p rigid_arc.py $T
     r 6_rigid_arcs/second 6b_angles_$T $p special_angles.py $T
     r 6_rigid_arcs/second 6b_generic_$T $p generic_count.py $T
     r 6_rigid_arcs/second 6b_special_$T $p special_count.py $T
   done;;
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
   r 9_rigid_ratios/first 9a_0123 "$BIN/cells" 0,1,2,3 16 16 0 1.0138
   r 9_rigid_ratios/first 9a_0123_near_60 "$BIN/cells" 0,1,2,3 16 14 1.0138 1.0471976
   r 9_rigid_ratios/first 9a_0124 "$BIN/cells" 0,1,2,4 16 14 0 0.7853982
   unset DEL
   r 9_rigid_ratios/first 9a_contain sh -c "$p contain_points.py 2>/dev/null | '$BIN/contain'"
   c="$BIN/cells2"
   r 9_rigid_ratios/second 9b_0123_a "$c" 0123 16 0.0833 0.523598 20 0 14 0.05
   r 9_rigid_ratios/second 9b_0123_b "$c" 0123 16 0.523599 0.88 14 0 14 0.05
   r 9_rigid_ratios/second 9b_0123_c "$c" 0123 22 0.88 0.92 4 0 14 0.05
   r 9_rigid_ratios/second 9b_0123_d "$c" 0123 16 0.92 1.0138 4 0 14 0.05
   r 9_rigid_ratios/second 9b_0123_near_60 "$c" 0123 18 1.0138 1.0471976 4 0 14 0.05
   r 9_rigid_ratios/second 9b_0124 "$c" 0124 16 0.0625 0.7853982 40 0 14 0.05;;
10) r 10_near_60/first 10a_inequalities $p inequalities.py
   r 10_near_60/second 10b_balls $p balls.py;;
esac; done

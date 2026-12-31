#!/bin/sh
# usage: [JOBS=4] sh run_all.sh [folder for results [examples|five|formula|cubic|colour|seven|six|gaps|table|count|count78]]      needs Python 3 with sympy and numpy, and g++ with C++17; at most JOBS processes at a time (1 to 4, without JOBS: 4)
# Without the second argument every part is run. Ends with ALL CLOSED (exit code 0) only if every part closes; otherwise names the parts that failed and ends with exit code 1.
# With a second argument only one group of parts is run: colour = Sections 5.4 to 5.8, seven = Section 5.2, six = Section 5.3 without Lemma S9, gaps = Lemma S9, table = Section 6 without 6.7 and 6.10 (Proposition 30, the points on a line for n = 7 and 8, the table for n = 9 to 15), count = Section 6.7 (n = 6), count78 = Section 6.10 (n = 7 and 8), formula = Section 4 (Theorem 3), cubic = the programs for cubic.md (Theorem C), examples = Section 2 (Theorem 2), five = all the rest (Section 5.1).
D=$(cd "$(dirname "$0")" && pwd); O=${1:-results}; G=${2:-all}; J=${JOBS:-4}; case $J in 1|2|3|4) ;; *) echo "JOBS must be 1, 2, 3 or 4"; exit 1 ;; esac
mkdir -p "$O"; cd "$O" || exit 1; [ -z "$(ls -A .)" ] || { echo "the folder for results must be empty"; exit 1; }
case $G in all) W="examples five formula cubic colour seven six gaps table count count78"; M=325 ;; examples) W=examples; M=26 ;; five) W=five; M=7 ;; formula) W=formula; M=4 ;; cubic) W=cubic; M=4 ;; colour) W=colour; M=9 ;; seven) W=seven; M=36 ;; six) W=six; M=58 ;; gaps) W=gaps; M=20 ;; table) W=table; M=138 ;; count) W=count; M=9 ;; count78) W=count78; M=14 ;; *) echo "unknown group"; exit 1 ;; esac
export PYTHONDONTWRITEBYTECODE=1; unset PYTHONOPTIMIZE; ln -s "$D" v; : > parts
g() { case " $W " in *" $1 "*) return 0 ;; esac; return 1; }
# Runs the jobs given as lines "name command arguments", J at a time. The output of a job goes to name.log; its last line must begin with CLOSED.
run() { sed 's/ *$//' > jobs; cut -d' ' -f1 jobs >> parts; xargs -r -P $J -L 1 sh -c 'n=$0; "$@" > $n.log 2> $n.err || echo "NOT CLOSED: exit code" >> $n.log' < jobs; }
c() { echo "compile_$1 g++ -std=c++17 $3 -o $1 v/$2.cpp $4"; }; A='-O2 -frounding-math'; B='-O3 -frounding-math -ffp-contract=off'
{ c line five/line "$A"
  { g formula || g table; } && c rec formula/rec "$A"
  g examples && { c lattice examples/lattice "$A"; c patch examples/patch -O3; }
  g colour && { c colourings colour/colourings -O3; c second colour/second -O3; }
  g seven && { c box seven/box "$A"; c seven_circ seven/seven_circ "$A"; }
  g six && { c sets six/sets -O3; c one_ratio six/one_ratio -O3; c curves six/curves "$B"; c special_ratios six/special_ratios "$B"; c blow_up six/blow_up '-O3 -fext-numeric-literals' -lquadmath; }
  g gaps && { c plane equal-gaps/plane "$B"; for p in near near_high side_high vertical far test_solver test_far test_planted test_near; do c $p equal-gaps/$p -O2; done; }
  g count && { c models count-six/models -O3; c second6 count-six/second -O3; }
  g count78 && c models78 count-seven-eight/models -O3
  g table && for p in classify6 classify places places_n families exhaustive second_line arcs; do c $p table/$p '-O3 -ffp-contract=off'; done; } > jobs0
run < jobs0; for p in $(cut -d' ' -f1 jobs0); do [ -s $p.log ] && { echo "FAILED: $p"; exit 1; }; done; : > parts

# the parts of the group table: t name ..., or n name k for name0 ... namek
t() { for i in "$@"; do echo "$i python3 v/table/part.py $i"; done; }; n() { for i in $(seq 0 $2); do t $1$i; done; }

# lists that several programs read; every program refuses a list that is not the expected one
g five && ./line 8 > line.txt 2> /dev/null; g seven && ./line 7 > line7.txt 2> /dev/null
{ g seven && { echo "symmetric python3 v/seven/symmetric.py"; echo "isolated python3 v/seven/isolated.py"; }
  g six && { echo "types_six python3 v/six/types_six.py"; echo "centres python3 v/six/centres.py"; }
  g table && t line5 line6; } | run
{ g seven && echo "blow python3 v/seven/blow.py"
  g six && { echo "sets ./sets"; for n in 0 1 2 3; do echo "two_ratios$n python3 v/six/two_ratios.py $n"; done; }; } | run
{ g six && echo "curves_input python3 v/six/curves_input.py"; } | run

# the independent parts, long ones first; the parts p<n>_<k> are part k of the search for n
{ g gaps && for k in 5 0 4 3 1 2; do echo "plane$k ./plane $k"; done
  g examples && { for i in 12:6 14:3 11:2 13:2 15:2; do n=${i%:*}; m=${i#*:}; for k in $(seq 0 $((m-1))); do echo "p${n}_$k ./patch $n $k $m"; done; done
    for n in 10 9 8 7 6; do echo "p${n}_0 ./patch $n 0 1"; done; echo "control ./patch control"; echo "ring25 python3 v/examples/ring25.py"; for n in 6 7 8 9; do echo "lattice$n ./lattice $n"; done; }
  g six && for n in 3 2 0 1; do for k in 0 1 2; do echo "blow_up${n}_$k ./blow_up $n $k"; done; done
  g six && for k in 0 4 2 13 14 12 18 1 6 17 5 7 21 16 19 8 3 9 20 10 15 11; do echo "curves$k ./curves $k"; done
  g colour && for k in 0 1 2 3; do echo "certificate$k python3 v/colour/certificate.py v/colour/cert.json $k"; done
  g colour && for k in 0 1; do echo "second$k python3 v/colour/second.py v/colour/cert.json $k"; done
  g six && for k in 0 1 2 3 4 5 6 7; do echo "one_ratio$k ./one_ratio $k 8"; done
  g seven && for k in 10 11 0 1 2 3 4 5 6 7 8 9; do echo "types$k python3 v/seven/seven_types.py line7.txt $k 12"; done
  g seven && { echo "lines python3 v/seven/lines.py"; echo "irrational python3 v/seven/irrational.py line7.txt"; echo "test_charts python3 v/seven/test_charts.py"; echo "test_places python3 v/seven/test_places.py"; echo "seven_circ ./seven_circ"; }
  g seven && for k in $(seq 0 28); do echo "box$k ./box v/seven/charts.txt $k"; done
  g table && { n cls11e_ 2; n cls11b_ 4; n cls12b_ 4; t cls11a_0 cls12a_0 cls13a_0 cls13e_0; n arcs 21; t line18 outside2 outside3 table table_second; n critical 8; }
  g count && { for k in 0 1 2 3; do echo "count$k python3 v/count-six/certificate.py v/count-six/cert.json $k"; done; for k in 0 1; do echo "count_second$k python3 v/count-six/second.py v/count-six/cert.json $k"; done; }
  g count78 && for n in seven eight; do for k in 0 1 2 3; do echo "$n$k python3 v/count-seven-eight/certificate.py v/count-seven-eight/$n.json $k"; done; echo "${n}_step python3 v/count-seven-eight/certificate.py v/count-seven-eight/$n.json step"; echo "${n}_sets python3 v/count-seven-eight/test_sets.py v/count-seven-eight/$n.json"; echo "${n}_facts python3 v/count-seven-eight/facts.py v/count-seven-eight/$n.json"; done
  g cubic && for p in cubic second test_sets test_damage; do echo "cubic_$p python3 v/cubic/$p.py"; done
  g formula && { echo "formula python3 v/formula/formula.py ./rec"; echo "conditional python3 v/formula/formula.py ./rec conditional"; echo "conditional_table python3 v/formula/conditional_table.py ./rec"; echo "test_circles python3 v/formula/test_circles.py ./rec"; }
  g five && { echo "line2_five python3 v/five/line2.py 5 l5.txt"; echo "line2_four python3 v/five/line2.py 4 l4.txt"; echo "off_line python3 v/five/off_line.py line.txt"
    for n in 21 22; do echo "circle$n python3 v/five/circle.py line.txt $n"; done; }
  g colour && { echo "test_sets python3 v/colour/test_sets.py v/colour/cert.json"; echo "facts python3 v/colour/facts.py v/colour/cert.json"; }
  g count && { echo "count_sets python3 v/count-six/test_sets.py v/count-six/cert.json"; echo "count_facts python3 v/count-six/facts.py v/count-six/cert.json"; }
  g six && { echo "types_second python3 v/six/types_second.py"; echo "test_types python3 v/six/test_types.py"; echo "sets_second python3 v/six/sets_second.py"; }
  g gaps && { echo "test_solver ./test_solver"; echo "test_far ./test_far"; echo "test_planted ./test_planted"; echo "vertical ./vertical"; echo "vertical_second python3 v/equal-gaps/vertical_second.py"
    echo "horizontal python3 v/equal-gaps/horizontal.py"; for k in 0 1 2; do echo "far$k ./far $k"; done; echo "side_high ./side_high"; }; } | run

# parts that read the output of the previous ones
{ g gaps && { echo "near ./near"; echo "near_high ./near_high"; echo "near_high_second python3 v/equal-gaps/near_high_second.py"; echo "test_near ./test_near"; }
  g six && { for n in 0 1 2 3; do echo "special_ratios$n ./special_ratios $n"; done; echo "test_arcs python3 v/six/test_arcs.py $(seq -s ' ' 0 21)"; }
  g five && { echo "off_line2 python3 v/five/off_line2.py line.txt"; echo "line_bruteforce python3 v/five/line_bruteforce.py"; }
  g count && echo "count_second_sum python3 v/count-six/second.py v/count-six/cert.json sum"
  g colour && echo "second_sum python3 v/colour/second.py v/colour/cert.json sum"
  g seven && echo "seven_join python3 v/seven/seven_join.py line7.txt $(seq -f types%g.log -s ' ' 0 11)"
  g table && t lists13 lists12 lists11 arcs_second; } | run

# the rest of the group table: every line reads the output of the lines before it
g table && { { n fam11_ 15; n fam12_ 3; t fam13_0 places11 places12 places13; for i in 14 15 16 17 18; do t xm$i; done; for i in 11 12 13; do t ex$i sample$i; done; } | run
  t listK7 | run; { n n7_ 13; n s7_ 13; } | run; t lists22 | run; { t ex22 places22; n n8_ 5; n s8_ 5; } | run; }

e=0; m=0
for f in $(cat parts); do
  case $f in types[0-9]*|isolated|blow) continue ;; esac      # lists, checked by the programs that read them
  m=$((m+1)); tail -n 1 $f.log | grep -q '^CLOSED' || { echo "FAILED: $f"; e=1; }
done
[ $m = $M ] || { echo "FAILED: $m parts instead of $M"; e=1; }
[ $e = 0 ] || exit 1
[ $G = all ] && echo "ALL CLOSED" || echo "closed: the $m parts of the group $G"

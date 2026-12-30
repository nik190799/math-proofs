#!/bin/sh
# usage: sh run_all.sh [folder for results [five|seven|six|gaps]]      needs Python 3 with sympy and g++ with C++17; at most 4 processes at a time
# Without the second argument every part is run. Ends with ALL CLOSED (exit code 0) only if every part closes; otherwise names the parts that failed and ends with exit code 1.
# With a second argument only one group of parts is run: five = all but the following three, seven = Section 5.2, six = Section 5.3 without Lemma S9, gaps = Lemma S9.
D=$(cd "$(dirname "$0")" && pwd); O=${1:-results}; G=${2:-all}; mkdir -p "$O"; cd "$O" || exit 1; [ -z "$(ls -A .)" ] || { echo "the folder for results must be empty"; exit 1; }
case $G in all) W="five seven six gaps"; M=130 ;; five) W=five; M=18 ;; seven) W=seven; M=32 ;; six) W=six; M=54 ;; gaps) W=gaps; M=26 ;; *) echo "unknown group"; exit 1 ;; esac
export PYTHONDONTWRITEBYTECODE=1; ln -s "$D" v; : > parts
g() { case " $W " in *" $1 "*) return 0 ;; esac; return 1; }
# Runs the jobs given as lines "name command arguments", four at a time. The output of a job goes to name.log; its last line must begin with CLOSED.
run() { sed 's/ *$//' > jobs; cut -d' ' -f1 jobs >> parts; xargs -r -P 4 -L 1 sh -c 'n=$0; "$@" > $n.log 2> $n.err || echo "NOT CLOSED: exit code" >> $n.log' < jobs; }
c() { echo "compile_$1 g++ -std=c++17 $3 -o $1 v/$2.cpp $4"; }; A='-O2 -frounding-math'; B='-O3 -frounding-math -ffp-contract=off'
{ c line five/line "$A"
  g five && { c models five/models "$A"; c models_count five/models_count "$A"; c rec every-n/rec "$A"; c lattice examples/lattice "$A"; }
  g seven && { c box seven/box "$A"; c seven_circ seven/seven_circ "$A"; }
  g six && { c sets six/sets -O3; c one_ratio six/one_ratio -O3; c curves six/curves "$B"; c special_ratios six/special_ratios "$B"; c blow_up six/blow_up '-O3 -fext-numeric-literals' -lquadmath; }
  g gaps && { c plane equal-gaps/plane "$B"; for p in near near_second vertical far test_solver test_far test_planted; do c $p equal-gaps/$p -O2; done; }; } > jobs0
run < jobs0; for p in $(cut -d' ' -f1 jobs0); do [ -s $p.log ] && { echo "FAILED: $p"; exit 1; }; done; : > parts

# lists that several programs read; every program refuses a list that is not the expected one
./line 8 > line.txt 2> /dev/null & ./line 7 > line7.txt 2> /dev/null &
g five && ./models > models.out &
g seven && { python3 v/seven/symmetric.py > symmetric.log 2> symmetric.err || echo "NOT CLOSED" >> symmetric.log; python3 v/seven/isolated.py > isolated.out; python3 v/seven/blow.py > blow.out; } &
wait; g seven && echo symmetric >> parts
{ g six && echo "types_six python3 v/six/types_six.py"; g six && echo "centres python3 v/six/centres.py"; } | run
{ g six && echo "sets ./sets"; g six && for n in 0 1 2 3; do echo "two_ratios$n python3 v/six/two_ratios.py $n"; done; } | run
{ g six && echo "curves_input python3 v/six/curves_input.py"; } | run

# the independent parts, long ones first
{ g gaps && for k in 2 3 0 1 4 5; do echo "plane$k ./plane $k"; done
  g six && for k in 0 2 11 12 1 7 5 4 6 3 10 14 9 8 13 15 16 17; do echo "curves$k ./curves $k"; done
  g six && for n in 2 3 1 0; do for k in 0 1 2; do echo "blow_up${n}_$k ./blow_up $n $k"; done; done
  g six && for k in 0 1 2 3 4 5 6 7; do echo "one_ratio$k ./one_ratio $k 8"; done
  g seven && for k in 10 11 0 1 2 3 4 5 6 7 8 9; do echo "types$k python3 v/seven/seven_types.py line7.txt $k 12"; done
  g seven && { echo "lines python3 v/seven/lines.py"; echo "irrational python3 v/seven/irrational.py line7.txt"; echo "test_charts python3 v/seven/test_charts.py"; echo "test_places python3 v/seven/test_places.py"; echo "seven_circ ./seven_circ"; }
  g seven && for k in $(seq 0 24); do echo "box$k ./box v/seven/charts.txt $k"; done
  g five && { echo "line2_five python3 v/five/line2.py 5 l5.txt"; echo "line2_four python3 v/five/line2.py 4 l4.txt"; echo "off_line python3 v/five/off_line.py line.txt"
    echo "every_n python3 v/every-n/every_n.py ./rec"; echo "certificate python3 v/five/certificate.py v/five/cert.json"; echo "models_count ./models_count"
    echo "test_counts python3 v/five/test_counts.py"; echo "test_halves python3 v/five/test_halves.py"; echo "ring25 python3 v/examples/ring25.py"; echo "final_inequality python3 v/five/final_inequality.py"
    for n in 6 7 8 9; do echo "lattice$n ./lattice $n"; done; for n in 21 22; do echo "circle$n python3 v/five/circle.py line.txt $n"; done; }
  g six && { echo "types_second python3 v/six/types_second.py"; echo "test_types python3 v/six/test_types.py"; echo "sets_second python3 v/six/sets_second.py"; }
  g gaps && { echo "test_solver ./test_solver"; echo "test_far ./test_far"; echo "test_planted ./test_planted"; echo "vertical ./vertical"; echo "vertical_second python3 v/equal-gaps/vertical_second.py"
    echo "horizontal python3 v/equal-gaps/horizontal.py"; for k in 0 1 2; do echo "far$k ./far $k"; done; }; } | run

# parts that read the output of the previous ones
{ g gaps && { for k in 0 1 2 3; do echo "near_second$k ./near_second $k"; done; echo "near ./near"; for k in 0 1 2 3 4 5; do echo "near$k ./near $k"; done; }
  g six && { for n in 0 1 2 3; do echo "special_ratios$n ./special_ratios $n"; done; echo "test_arcs python3 v/six/test_arcs.py $(seq -s ' ' 0 17)"; }
  g five && { echo "off_line2 python3 v/five/off_line2.py line.txt"; echo "line_bruteforce python3 v/five/line_bruteforce.py"; }
  g seven && echo "seven_join python3 v/seven/seven_join.py line7.txt $(seq -f types%g.log -s ' ' 0 11)"; } | run

e=0; m=0
for f in $(cat parts); do
  case $f in types[0-9]*) continue ;; esac      # lists, checked by seven_join.py
  m=$((m+1)); tail -n 1 $f.log | grep -q '^CLOSED' || { echo "FAILED: $f"; e=1; }
done
[ $m = $M ] || { echo "FAILED: $m parts instead of $M"; e=1; }
[ $e = 0 ] || exit 1
[ $G = all ] && echo "ALL CLOSED" || echo "closed: the $m parts of the group $G"

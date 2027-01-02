#!/bin/sh
# usage: sh run.sh OUTDIR [J]     J processes at a time (default 1). Parts of the groups five, seven, six, gaps; ONLY="seven gaps" restricts the run to some groups.
# OUTDIR: a new or empty folder, or one of an interrupted run with the same programs: a part that has ended with exit code 0 is not run again.
# Last line "CLOSED: ..." and exit code 0 if every part is closed, else "NOT CLOSED" and exit code 1.
[ -n "$1" ] || { sed -n 2,4p "$0"; exit 2; }
V=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1" && cd "$1" || exit 2; J=${2:-1}; G=${ONLY:-five seven six gaps}; export PYTHONDONTWRITEBYTECODE=1; unset PYTHONOPTIMIZE
sum=$(cd "$V" && cat */* run.sh | sha256sum | cut -c1-16); if [ -e SOURCES ]; then [ "$(cat SOURCES)" = "$sum" ] || { echo "NOT CLOSED: the folder was made with other programs"; exit 1; }; elif [ -n "$(ls -A .)" ]; then echo "NOT CLOSED: the folder is not empty"; exit 1; fi
echo "$sum" > SOURCES; ln -sfn "$V" v; : > parts
g() { case " $G " in *" $1 "*) return 0 ;; esac; return 1; }
# a part closes if its program ends with exit code 0 and the last line of its output begins with CLOSED (compilers: no output)
cat > one.sh <<'X'
n=$1; shift; [ -e $n.ok ] && exit 0; s=$(date +%s); "$@" > $n.log 2> $n.err; r=$?; case $n in compile_*) ;; *) tail -n 1 $n.log | grep -q '^CLOSED' || r="$r, no line CLOSED" ;; esac
[ "$r" = 0 ] && : > $n.ok; echo "$n exit $r, $(($(date +%s)-s)) s | $(tail -n 1 $n.log)" >> run.log
X
run() { sed 's/ *$//' > jobs; cut -d' ' -f1 jobs >> parts; xargs -r -P $J -L 1 sh one.sh < jobs; }
c() { echo "compile_$1 g++ -std=c++17 -w $3 -o $1 v/$2.cpp $4"; }; A='-O2 -frounding-math'; B='-O3 -frounding-math -ffp-contract=off'
{ c line five/line "$A"
  g seven && { c box seven/box "$A"; c seven_circ seven/seven_circ "$A"; }
  g six && { c sets six/sets -O3; c one_ratio six/one_ratio -O3; c curves six/curves "$B"; c curves_second six/curves_second "$B"; c special_ratios six/special_ratios "$B"; c blow_up six/blow_up "-O3 -fext-numeric-literals" -lquadmath; }
  g gaps && { c plane equal-gaps/plane "$B"; for p in near near_second near_high side_high vertical far test_solver test_far test_planted test_near; do c $p equal-gaps/$p -O2; done; }; } | run
# lists that other programs read; every program refuses a list that is not the expected one
g five && ./line 8 > line.txt 2> /dev/null; g seven && ./line 7 > line7.txt 2> /dev/null
{ g five && { echo "line2_five python3 v/five/line2.py 5 l5.txt"; echo "line2_four python3 v/five/line2.py 4 l4.txt"; echo "off_line python3 v/five/off_line.py line.txt"; for n in 21 22; do echo "circle$n python3 v/five/circle.py line.txt $n"; done; }
  g seven && { echo "symmetric python3 v/seven/symmetric.py"; echo "isolated python3 v/seven/isolated.py"; }
  g six && { echo "types_six python3 v/six/types_six.py"; echo "centres python3 v/six/centres.py"; }; } | run
# seven_types.py writes lists without a last line CLOSED; seven_join.py knows their sum
g seven && seq 0 11 | xargs -P $J -I{} sh -c '[ -s types{}.txt ] || { python3 v/seven/seven_types.py line7.txt {} 12 > t{}.tmp 2> types{}.err && mv t{}.tmp types{}.txt; }'
{ g five && { echo "off_line2 python3 v/five/off_line2.py line.txt"; echo "line_bruteforce python3 v/five/line_bruteforce.py"; }
  g seven && { echo "blow python3 v/seven/blow.py"; echo "lines python3 v/seven/lines.py"; echo "seven_join python3 v/seven/seven_join.py line7.txt $(seq -f types%g.txt -s ' ' 0 11)"; echo "test_places python3 v/seven/test_places.py"; }
  g six && { echo "sets ./sets"; for n in 0 1 2 3; do echo "two_ratios$n python3 v/six/two_ratios.py $n"; done; echo "types_second python3 v/six/types_second.py"; echo "test_types python3 v/six/test_types.py"; }; } | run
{ g seven && { echo "irrational python3 v/seven/irrational.py line7.txt"; echo "test_charts python3 v/seven/test_charts.py"; echo "seven_circ ./seven_circ"; for k in $(seq 0 31); do echo "box$k ./box v/seven/charts.txt $k"; done; }
  g six && { echo "curves_input python3 v/six/curves_input.py"; echo "sets_second python3 v/six/sets_second.py"; }; } | run
{ g gaps && { for k in 0 1 5 4 2 3; do echo "plane$k ./plane $k"; done; }
  g six && { for k in 4 0 2 13 14 1 19 12 22 18 16 6 20 15 5 7 21 17 10 8 9 11 3; do echo "curves$k ./curves $k"; done; for z in 3_2 2_2 2_1 3_0 3_1 0_2 2_0 0_0 0_1 1_1 1_0 1_2; do echo "blow_up$z ./blow_up $(echo $z | tr _ ' ')"; done; for k in 0 1 2 3 4 5 6 7; do echo "one_ratio$k ./one_ratio $k 8"; done; }
  g gaps && { echo "test_solver ./test_solver"; for k in 1 2 0; do echo "far$k ./far $k"; done; echo "side_high ./side_high"; echo "vertical ./vertical"; echo "vertical_second python3 v/equal-gaps/vertical_second.py"; echo "horizontal python3 v/equal-gaps/horizontal.py"; echo "test_far ./test_far"; echo "test_planted ./test_planted"; }; } | run
{ g six && { for n in 0 1 2 3; do echo "special_ratios$n ./special_ratios $n"; done; echo "test_arcs python3 v/six/test_arcs.py $(seq -s ' ' 0 22)"; for k in $(seq 1 22); do echo "curves_second$k ./curves_second $k"; done; for k in 0 4 7 13; do echo "curves_second_test$k ./curves_second $k test 1000000"; done; }
  g gaps && { echo "near ./near"; echo "near_second ./near_second"; echo "near_second_test ./near_second test 60"; echo "near_high ./near_high"; echo "near_high_second python3 v/equal-gaps/near_high_second.py"; echo "test_near ./test_near"; }; } | run
# this part needs 6 GB of memory and runs alone
g six && echo "curves_second0 ./curves_second 0" | run
e=0; n=0; for p in $(cat parts); do n=$((n+1)); [ -e $p.ok ] || { echo "open: $p"; e=1; }; done
[ $e = 0 ] || { echo "NOT CLOSED"; exit 1; }
[ "$G" = "five seven six gaps" ] && [ $n = 176 ] && { echo "CLOSED: line lemmas, $n parts"; exit 0; }
[ "$G" != "five seven six gaps" ] && { echo "CLOSED for the groups $G only, $n parts"; exit 0; }
echo "NOT CLOSED: $n parts"; exit 1

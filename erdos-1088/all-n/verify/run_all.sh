#!/bin/sh
# usage: sh run_all.sh [folder for results]      needs Python 3 with sympy and g++ with C++17; about 15 minutes of computing, 4 processes at a time
D=$(cd "$(dirname "$0")" && pwd); O=${1:-results}; mkdir -p "$O"; cd "$O" || exit 1; [ -z "$(ls -A .)" ] || { echo "the folder for results must be empty"; exit 1; }
c() { g++ -O2 -std=c++17 -frounding-math -o "$1" "$D/$2" || exit 1; }
c line five/line.cpp; c models five/models.cpp; c lin five/lin.cpp; c models_count five/models_count.cpp; c rec every-n/rec.cpp; c lattice examples/lattice.cpp; c box seven/box.cpp; c seven_circ seven/seven_circ.cpp
F="$D/five"; V="$D/seven"
./line 8 > line.txt 2>/dev/null & ./line 7 > line7.txt 2>/dev/null & python3 "$F/line2.py" 5 l5.txt > line2_five.log & python3 "$F/line2.py" 4 l4.txt > line2_four.log & ./models > models.out && ./lin > lin.out
python3 "$F/verify.py" "$F/cert.json" > verify.log; wait
python3 "$F/off_line.py" line.txt > off_line.log & python3 "$F/off_line2.py" line.txt > off_line2.log & python3 "$F/line_bruteforce.py" > line_bruteforce.log & ./models_count > models_count.log; wait
python3 "$D/every-n/every_n.py" ./rec > every_n.log & python3 "$D/examples/ring25.py" > ring25.log & { for n in 6 7 8 9; do ./lattice $n; done; } > lattice.log
{ python3 "$V/isolated.py" && ./seven_circ 153 16; } > seven_circ.log; wait
for n in 21 22; do python3 "$V/circle.py" line.txt $n > circle$n.log; done
{ python3 "$V/symmetric.py" > symmetric.log && python3 "$V/blow.py" > blow.log && { ./box 71 14; tail -n +2 charts.txt | while read f z r a b; do ./box 71 14 $f $z $r $a $b; done; } > box.log
  python3 "$V/test_places.py" > test_places.log; python3 "$V/lines.py" > lines.log; } &
for k in 0 1 2; do for i in 0 1 2 3; do python3 "$V/seven_types.py" line7.txt $((3*i+k)) 12 > part$((3*i+k)).txt; done & done; wait
python3 "$V/seven_join.py" line7.txt part*.txt > seven_join.log
e=0; for f in line2_five line2_four verify off_line off_line2 line_bruteforce models_count every_n ring25 seven_circ circle21 circle22 symmetric test_places lines seven_join; do tail -n 1 $f.log | grep -q '^CLOSED' || { echo "FAILED: $f"; e=1; }; done
[ "$(grep -c 'CLOSED: none' lattice.log)" = 4 ] || { echo "FAILED: lattice"; e=1; }
[ "$(grep -c 'open boxes 0 CLOSED$' box.log)" = 19 ] || { echo "FAILED: box"; e=1; }
[ $e = 0 ] && echo "ALL CLOSED" || exit 1

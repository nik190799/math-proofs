#!/bin/sh
# usage: sh run_all.sh [folder for results]      needs Python 3 with sympy and g++ with C++17; at most 4 processes at a time
# Ends with ALL CLOSED (exit code 0) only if every part closes; otherwise names the parts that failed and ends with exit code 1.
D=$(cd "$(dirname "$0")" && pwd); O=${1:-results}; mkdir -p "$O"; cd "$O" || exit 1; [ -z "$(ls -A .)" ] || { echo "the folder for results must be empty"; exit 1; }
export PYTHONDONTWRITEBYTECODE=1; F="$D/five"; V="$D/seven"; P=python3
c() { g++ -O2 -std=c++17 -frounding-math -o "$1" "$D/$2" || { echo "FAILED: compile $1"; exit 1; }; }
c line five/line.cpp; c models five/models.cpp; c models_count five/models_count.cpp; c rec every-n/rec.cpp; c lattice examples/lattice.cpp; c box seven/box.cpp; c seven_circ seven/seven_circ.cpp
r() { n=$1; shift; "$@" > "$n.log" 2> "$n.err" || echo "exit code not 0" >> "$n.log"; }      # run a part; its last line must begin with CLOSED

types() { for i in "$@"; do $P "$V/seven_types.py" line7.txt $i 12 > part$i.txt; done; }                # the types number i, i+12, i+24, ...

# the lists
./line 8 > line.txt 2>/dev/null & ./line 7 > line7.txt 2>/dev/null & ./models > models.out & r symmetric $P "$V/symmetric.py" & wait
# the other programs, in four rows
{ r line2_five $P "$F/line2.py" 5 l5.txt; r line2_four $P "$F/line2.py" 4 l4.txt; r line_bruteforce $P "$F/line_bruteforce.py"; r off_line2 $P "$F/off_line2.py" line.txt; r every_n $P "$D/every-n/every_n.py" ./rec; } &
{ r off_line $P "$F/off_line.py" line.txt; r lines $P "$V/lines.py"; r irrational $P "$V/irrational.py" line7.txt; r ring25 $P "$D/examples/ring25.py"; } &
{ r certificate $P "$F/certificate.py" "$F/cert.json"; r final_inequality $P "$F/final_inequality.py"; r models_count ./models_count; for n in 6 7 8 9; do r lattice$n ./lattice $n; done; r test_counts $P "$F/test_counts.py"; r test_halves $P "$F/test_halves.py"; types 0 1 2; } &
{ $P "$V/isolated.py" > isolated.log; r seven_circ ./seven_circ; $P "$V/blow.py" > blow.log; r test_charts $P "$V/test_charts.py"; for k in $(seq 0 24); do r box$k ./box "$V/charts.txt" $k; done; r test_places $P "$V/test_places.py"; types 3 4 5; } & wait
types 6 7 & types 8 9 & types 10 & types 11 & wait
r seven_join $P "$V/seven_join.py" line7.txt part*.txt

e=0; m=0
for f in line2_five line2_four line_bruteforce off_line off_line2 every_n ring25 certificate final_inequality models_count test_counts test_halves symmetric seven_circ test_charts test_places lines irrational seven_join \
         lattice6 lattice7 lattice8 lattice9 $(seq -f box%g 0 24); do
  m=$((m+1)); case $f in lattice*) g='CLOSED: none' ;; box*) g=' open boxes 0 CLOSED$' ;; *) g='^CLOSED' ;; esac
  tail -n 1 $f.log | grep -v 'NOT CLOSED' | grep -q "$g" || { echo "FAILED: $f"; e=1; }
done
[ $e = 0 ] && [ $m = 48 ] || exit 1
echo "ALL CLOSED"

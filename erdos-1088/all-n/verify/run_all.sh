#!/bin/sh
# usage: sh run_all.sh [folder for results]      needs Python 3 with sympy (for off_line2.py only) and g++ with C++17; about 5 minutes of computing, 4 processes at a time
D=$(cd "$(dirname "$0")" && pwd); O=${1:-results}; mkdir -p "$O"; cd "$O" || exit 1; rm -f *.log *.txt
c() { g++ -O2 -std=c++17 -frounding-math -o "$1" "$D/$2" || exit 1; }
c line five/line.cpp; c models five/models.cpp; c lin five/lin.cpp; c models_count five/models_count.cpp; c rec every-n/rec.cpp; c lattice examples/lattice.cpp
F="$D/five"
./line 8 > line.txt 2>/dev/null & python3 "$F/line2.py" 5 l5.txt > line2_five.log & python3 "$F/line2.py" 4 l4.txt > line2_four.log & ./models > models.out && ./lin > lin.out
python3 "$F/verify.py" "$F/cert_a.json" > verify.log; wait
python3 "$F/off_line.py" line.txt > off_line.log & python3 "$F/off_line2.py" line.txt > off_line2.log & python3 "$F/line_bruteforce.py" > line_bruteforce.log & ./models_count > models_count.log; wait
python3 "$D/every-n/every_n.py" ./rec > every_n.log & python3 "$D/examples/ring25.py" > ring25.log & { for n in 6 7 8 9; do ./lattice $n; done; } > lattice.log; wait
e=0; for f in line2_five line2_four verify off_line off_line2 line_bruteforce models_count every_n ring25; do tail -n 1 $f.log | grep -q '^CLOSED' || { echo "FAILED: $f"; e=1; }; done
[ "$(grep -c 'CLOSED: none' lattice.log)" = 4 ] || { echo "FAILED: lattice"; e=1; }
[ $e = 0 ] && echo "ALL CLOSED" || exit 1

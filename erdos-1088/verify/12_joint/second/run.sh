#!/bin/sh
# Second check (shares no code with first/): five on a line (sym5.py, exact), family A (famA_sym.py exact, famA_num.py 50 digits),
# {0,1,2,3} and {0,1,2,4} (near2.py exact intervals; cax7.cpp padded doubles, cells). usage: run.sh BIN_DIR
B=$1; set -e; H=$PWD; V=$(cd ../..; pwd)
g++ -O2 -o "$B/cax7" cax7.cpp
cp sym5.py famA_sym.py famA_num.py near2.py "$B/"; cd "$B"; export ALLPAR="$V/4_four_on_line/second/all_parameters.py"
python3 sym5.py S | tail -2
python3 famA_sym.py | tail -3
python3 famA_num.py set | tail -2
python3 famA_num.py special | grep -A1 "special t"
for L in 3 4; do python3 near2.py 400 $L 7 | tail -2; done
for L in 3 4; do for N in 240 500; do ./cax7 $L $N run - 2000 1e9 0 | grep RESULT; done; done
echo "RESULT second program done; expected: 4 (generic r and special r), 4 and 6 (t = sqrt5-2) in family A, near points <= 2 and <= 4, at most 9 and 8 further points"

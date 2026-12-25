#!/bin/sh
# The complete computation for Lemma 34. usage: sh lemma34.sh WORK   (WORK: an empty scratch directory; needs g++, Python with python-sat, SymPy, SciPy, and Singular on the PATH or named in SINGULAR)
# A pattern file is named p_WORD.i or by e (before) and q (after the exact filter); the letters of WORD are the classes of the points in the order in which they are added.
set -e
H=$(cd "$(dirname "$0")" && pwd); W=$1; mkdir -p "$W"; cp "$H"/*.py "$H"/ext.cpp "$W"; cd "$W"; p="python3 -u"
g++ -O2 -std=c++17 -w -o ext ext.cpp
echo "== five points"; $p lib5.py; $p bad5.py
chain() { echo "0 -" > p_$1.0; i=0; for c in $(echo $1 | cut -c2- | sed 's/./& /g'); do j=$((i+1)); ./ext bad5.txt p_$1.$i p_$1.$j $c; i=$j; [ -s p_$1.$i ] || break; done; }
echo "== sizes (2,1,1,1,1): must end with out 0"; chain 012340; [ ! -s p_012340.$i ]
echo "== sizes (3,2,2,1): must end with out 0"; chain 01230120; [ ! -s p_01230120.$i ]
echo "== sizes (2,2,2,2)"; chain 01230123; $p filt.py p_01230123.7 q2222 1000 20
echo "== sizes (3,3,1,1)"; ./ext bad5.txt p_01230120.5 z6 0; ./ext bad5.txt z6 z7 1; $p filt.py z7 q3311 1000 20
echo "== sizes (3,3,2)"; chain 01201; ./ext bad5.txt p_01201.4 e6 2; $p filt.py e6 q6 2000; ./ext bad5.txt q6 e7 0; $p filt.py e7 q7 2000; ./ext bad5.txt q7 e8 1; $p filt.py e8 q332 2000 20
$p compare.py "$H/data"

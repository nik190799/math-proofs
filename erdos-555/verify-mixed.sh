#!/bin/sh
# Full check of the theorem on hexagons and quadrilaterals. Needs nauty 2.8 (built, 64-bit setwords), g++, gcc, python >= 3.10.
#   NAUTY=/path/to/nauty JOBS=4 sh verify-mixed.sh          everything (about 2.5 core-hours)
#   NAUTY=/path/to/nauty JOBS=4 sh verify-mixed.sh quick    lemmas, planted examples, some random pairs (a few minutes)
# The list of graphs in data/ is checked by verify.sh.
set -e
cd "$(dirname "$0")"; : "${NAUTY:?set NAUTY to the nauty folder}"; JOBS=${JOBS:-4}; W=work-mixed; rm -rf $W; mkdir -p $W/log
g++ -std=c++17 -O3 -march=native -I"$NAUTY" -o $W/mixed code/mixed.cpp "$NAUTY/nauty.a"
G=data/graphs-43.txt
echo "1. lemmas on the lists, pair lists"
python3 code/five_sets.py; python3 code/pairs.py; python3 code/pairs_mixed.py
echo "2. planted examples"
printf '%s\n' "$G 6 3 43 300" "data/graphs-42.txt 6 2 42 300" "$G 6 0 41 100" "$G 4 0 0 40" | xargs -P "$JOBS" -L1 $W/mixed test
echo "3. pairs"
if [ "$1" = quick ]; then P=$JOBS; WANT=136; else P=80; WANT=12739; fi
i=0; while [ $i -lt $P ]; do
  # tag, pair list, cyc need amin, part parts
  if [ "$1" = quick ]; then A="50 1"; B="30 1"; C="6 1"; else A=""; B=""; C=""; fi
  echo q pairs-44.txt 4 0 0 $i $P $B; echo z pairs-44-44.txt 6 0 41 $i $P $C
  echo f pairs-44.txt 6 2 42 $i $P $A; echo m pairs-43-43.txt 6 3 43 $i $P $A
  i=$((i+1)); done | sort -s -k1,1r > $W/jobs
xargs -P "$JOBS" -L1 sh -c 't=$0; f=$1; shift; c=$1; n=$2; a=$3; i=$4; p=$5; shift 5; '$W'/mixed '$G' data/$f $c $n $a $i $p '$W'/log/$t$i "$@"' < $W/jobs
for t in q z f m; do grep -h DONE $W/log/$t* | tr '=' ' ' | awk -v t=$t '{p+=$3;q+=$5;h+=$7;b+=$9}END{print "   " t, "pairs",p,"placements",q,"splits found",h,"count mismatches",b}'; done
grep -h DONE $W/log/* | tr '=' ' ' | awk -v w=$WANT '{p+=$3;h+=$7;b+=$9}END{if(p==w&&h==0&&b==0)print "ALL CHECKS PASSED"; else {print "FAILED",p;exit 1}}'

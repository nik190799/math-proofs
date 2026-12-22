#!/bin/sh
# Full check of the theorem. Needs nauty 2.8 (built, 64-bit setwords), g++, gcc, python >= 3.10.
#   NAUTY=/path/to/nauty JOBS=4 sh verify.sh          everything (about 2.5 core-hours)
#   NAUTY=/path/to/nauty JOBS=4 sh verify.sh quick    lists, lemmas, and 100 random pairs of each kind (a few minutes)
set -e
cd "$(dirname "$0")"; : "${NAUTY:?set NAUTY to the nauty folder}"; JOBS=${JOBS:-4}; W=work; rm -rf $W; mkdir -p $W/log
g++ -O3 -march=native -I"$NAUTY" -o $W/lists code/lists.cpp "$NAUTY/nauty.a"
gcc -O2 -I"$NAUTY" -o $W/canon code/canon.c "$NAUTY/nauty.a"
g++ -O3 -march=native -I"$NAUTY" -o $W/check code/check.cpp "$NAUTY/nauty.a"
echo "1. lists of graphs without a 6-cycle on 19 points"
$W/lists 1 19 $W/out > $W/lists.log
$W/canon 19 < $W/out_19.txt | sort > $W/a; cat data/graphs-43.txt data/graphs-42.txt | $W/canon 19 | sort > $W/b
cmp $W/a $W/b && echo "   $(wc -l < $W/a | tr -d ' ') graphs, same as data/"
echo "2. lemmas on the lists, pair lists"
python3 code/five_sets.py; python3 code/pairs.py
echo "3. pairs"
if [ "$1" = quick ]; then P=$JOBS; EX="100 1"; WANT=200; else P=40; EX=""; WANT=12215; fi
i=0; while [ $i -lt $P ]; do echo pairs-main.txt 3 43 $i $P $W/log/m$i $EX; echo pairs-44.txt 2 42 $i $P $W/log/f$i $EX; i=$((i+1)); done |
  xargs -P "$JOBS" -L1 sh -c 'f=$0; '$W'/check data/graphs-43.txt data/$f "$@"'
grep -h DONE $W/log/* | tr '=' ' ' | awk -v w=$WANT '{p+=$3;q+=$5;h+=$7;b+=$9}END{print "   pairs",p,"placements",q,"splits found",h,"count mismatches",b; if(p==w&&h==0&&b==0)print "ALL CHECKS PASSED"; else {print "FAILED";exit 1}}'

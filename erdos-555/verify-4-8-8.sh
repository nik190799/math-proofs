#!/bin/sh
# Full check of R(C4, C8, C8) = 13. Needs nauty 2.8 (geng built), python >= 3.10 and python-sat.
#   NAUTY=/path/to/nauty JOBS=4 sh verify-4-8-8.sh      (about half a core-hour)
set -e
cd "$(dirname "$0")"; : "${NAUTY:?set NAUTY to the nauty folder}"; JOBS=${JOBS:-4}; W=work-4-8-8; rm -rf $W; mkdir -p $W
echo "1. colouring of 12 vertices"
python3 code/three_colours.py colouring
echo "2. C4-free graphs on 13 vertices"
i=0; while [ $i -lt 8 ]; do echo $i; i=$((i+1)); done | xargs -P "$JOBS" -I{} sh -c '"$NAUTY/geng" -qf 13 {}/8 | python3 code/three_colours.py maximal > '$W'/m{} 2> '$W'/n{}'
cat $W/n? | awk '{s+=$1}END{print "   C4-free graphs", s; if(s!=1116403)exit 1}'
cat $W/m? > $W/maximal.txt
python3 code/three_colours.py cover $W/maximal.txt
echo "3. the edges outside each cover"
i=0; while [ $i -lt 21 ]; do echo $i; i=$((i+1)); done | xargs -P "$JOBS" -I{} sh -c 'python3 code/three_colours.py split {} 21 > '$W'/s{}'
cat $W/s* | sort -n -k2 > $W/split.txt; cat $W/split.txt
if [ "$(grep -c 'no split' $W/split.txt)" = 21 ] && ! grep -q SPLITS $W/split.txt; then echo "ALL CHECKS PASSED"; else echo FAILED; exit 1; fi

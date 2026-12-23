#!/bin/sh
# Full check of R(C6, C6, C8) = 13 and R(C6, C8, C8) = 15.
# Needs the nauty 2.8 folder (configured, built), gcc, g++, python >= 3.10 and python-sat.
#   NAUTY=/path/to/nauty JOBS=4 sh verify-6-8.sh          everything (about 3 core-hours)
#   NAUTY=/path/to/nauty JOBS=4 sh verify-6-8.sh first    only R(C6, C6, C8) = 13 (about 20 core-minutes)
set -e
cd "$(dirname "$0")"; : "${NAUTY:?set NAUTY to the nauty folder}"; JOBS=${JOBS:-4}; W=work-6-8; rm -rf $W; mkdir -p $W/s
P="python3 code/three_colours_c6.py"
N=$NAUTY; gcc -O3 -w -I"$N" -o $W/geng -DWORDSIZE=32 -DMAXN=WORDSIZE -DPRUNE=no_hexagon "$N/geng.c" code/no_hexagon.c "$N/gtools.c" "$N/nauty.c" "$N/nautil.c" "$N/naugraph.c" "$N/schreier.c" "$N/naurng.c"
g++ -std=c++17 -O3 -o $W/max code/hexagon_maximal.cpp; g++ -std=c++17 -O3 -o $W/inside code/inside.cpp; g++ -std=c++17 -O3 -o $W/grow code/grow.cpp
upto() { i=0; while [ $i -lt "$1" ]; do echo $i; i=$((i+1)); done; }
fail() { echo "FAILED: $1"; exit 1; }

echo "1. colourings of 12 and 14 vertices"
$P colourings
echo "2. graphs without a 6-cycle on 13 vertices"
upto 16 | xargs -P "$JOBS" -I{} sh -c "$W/geng -q 13 {}/16 | $W/max same > $W/a{} 2> $W/na{}"
cat $W/na* | awk '{s+=$1}END{print "   graphs", s; exit s!=4102549}' || fail count
cat $W/a? $W/a?? > $W/max13; echo "   edge-maximal $(wc -l < $W/max13)"; [ "$(wc -l < $W/max13)" -eq 6324 ] || fail list
$W/inside $W/max13 data/covers-13-hexagon.txt > $W/left13; [ ! -s $W/left13 ] || fail covers
echo "3. the edges outside each of the 72 covers"
upto 72 | xargs -P "$JOBS" -I{} sh -c "$P split13 {} 72 > $W/s/a{}"
cat $W/s/a* | sort -n -k3 > $W/split13
[ "$(grep -c 'no split' $W/split13)" -eq 72 ] || fail split13
echo "R(C6, C6, C8) = 13: ALL CHECKS PASSED"
[ "$1" = first ] && exit 0

echo "4. edge-maximal graphs without a 6-cycle on 14 vertices"
$P degree $W/max13
upto 16 | xargs -P "$JOBS" -I{} sh -c "$W/geng -q 13 {}/16 | $W/max extend > $W/b{} 2> $W/nb{}"
cat $W/nb* | awk '{s+=$1}END{exit s!=4102549}' || fail count
cat $W/b? $W/b?? | "$NAUTY/shortg" -q > $W/max14; echo "   edge-maximal $(wc -l < $W/max14)"; [ "$(wc -l < $W/max14)" -eq 23638 ] || fail list14
$W/inside $W/max14 data/covers-14-hexagon.txt > $W/left14
$P hosts $W/left14
echo "5. the edges outside each of the 78 covers, and all splits for the two other graphs"
{ echo "unique 0"; echo "unique 1"; upto 78 | sed 's/^/split14 /; s/$/ 78/'; } | xargs -P "$JOBS" -I{} sh -c "$P {} > \"$W/s/b\$(echo {} | tr -d ' ')\""
cat $W/s/bsplit14* | sort -n -k3 > $W/split14; cat $W/s/bunique*
[ "$(grep -c 'no split' $W/split14)" -eq 78 ] || fail split14
[ "$(cat $W/s/bunique* | grep -c 'no other split')" -eq 2 ] || fail unique
echo "6. a 15th vertex"
$W/grow 0 < data/splits-14.txt; $W/grow 1 < data/splits-14.txt | tee $W/grow1
[ "$(grep -c 'safe colourings 0$' $W/grow1)" -eq 3 ] || fail grow
echo "R(C6, C8, C8) = 15: ALL CHECKS PASSED"

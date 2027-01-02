#!/bin/bash
# part.sh PART BIN WORK: one part of the bound for the nonspecial points. Last line: "RESULT closed" or "RESULT OPEN ...".
H=$(cd "$(dirname "$0")"; pwd); B=$2; W=$3; mkdir -p $W; cd $W; cp $H/*.txt .; G=33; export CQL=3000 LMX=300 CPF=caps.txt; unset LV BX LIVE FL2 HORI
case $1 in
spot) # two discs without relations |yz|=|ya|, |za|, d across l: 10, 6; one disc: 7, 4
 n=4; { BOTH=1 $B/spot 0 .02 5 4 10 .003 .02; BOTH=1 $B/spot .5 .01 5 4 6 .01 .01; $B/spot 0 .02 5 4 7 .003 .02; $B/spot .5 .01 5 4 4 .003 .01; } | grep ^SPOT > r.txt; cat r.txt; c=$(grep -c "closed boxes" r.txt);;
disc1) # discs about +-1: first pass; what is left lies in W; second pass inside W
 $B/disc 1 16 .0005 > r1.txt; grep ^GR r1.txt; awk '/HULL/{k++;if($3!=0||!($6<=.01||$5>=3.1316)||$9>.001){bad=1}}END{print "left: patches",k+0,bad?"OUTSIDE W":"inside W"}' r1.txt | tee r2.txt
 for b in "0 .01 0 .001 0 .1" "3.1315 3.14159265358979324 0 .001 0 .1"; do LV=1 BX="$b" $B/disc 1 16 .00005 0 | grep ^GR; done | tee r3.txt; n=8; c=$(( $(grep -c "^GR.*closed boxes" r1.txt) + $(grep -c "closed boxes" r3.txt) + $(grep -c "inside W" r2.txt) ));;
disc0) for x in "0 .0005" "1 .0005" "4 .0005" "2 .0002" "3 .0002"; do set -- $x; $B/disc 0 $G $2 $1 | grep ^GR; done > r.txt; for x in 2 3; do LV=1 BX=".4992 .5005 .9995 1 0 .01" $B/disc 0 $G .0002 $x | grep ^GR; done >> r.txt; $B/pl 16 .002 .00006 0 10 | grep ^PL >> r.txt; cat r.txt; n=8; c=$(grep -c "closed boxes" r.txt);;
mid) bash $H/mid.sh $B $G; exit;;
far) bash $H/far.sh $B $G; exit;;
mid28) export FARZ=0 W0=.2 TL=600; $B/kb 1 $4 $5 4 1 28 2e-4 | grep "^K chart" | tee r.txt; n=1; c=$(grep -c "goal 28 farz 0 closed boxes" r.txt);;
far28) export TL=600; i=0; for p in "0 1.3734008 .25" "0 4 .26" "0 .25 .2"; do $B/kf sweep 1 $i $4 $5 $p 28 1e-3 | grep "^KF"; i=$((i+1)); done | tee r.txt; n=3; c=$(grep -c "goal 28 closed boxes" r.txt);;
esac
# a crash leaves a result line out; a run without boxes counts as open
grep -q " boxes 0 " r*.txt && c=-1
[ "$c" = "$n" ] && echo "RESULT closed ($c of $n)" || echo "RESULT OPEN ($c of $n)"

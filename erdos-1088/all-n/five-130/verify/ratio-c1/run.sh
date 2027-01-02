#!/bin/bash
# run.sh OUTDIR [J]: all programs for the lines {0,+-c,+-1}, .9639 <= c < 1, from an empty folder. J processes (default 2). Resumable: units that are closed with the same sources and the same parameters are skipped.
# ONLY="S00 Kmid" runs only these units.
# Last line "CLOSED: ..." and exit code 0 if every unit is closed and the strips cover 0 < s <= .0361; otherwise exit code 1.
[ -n "$1" ] || { echo "usage: run.sh OUTDIR [J]"; exit 1; }
H=$(cd "$(dirname "$0")"; pwd); mkdir -p "$1"; O=$(cd "$1"; pwd); J=${2:-2}; B=$O/bin; mkdir -p $B $O/log; touch $O/results.txt
sh_(){ sha256sum | cut -c1-12; }; F="-O2 -march=x86-64-v3 -ffp-contract=off -w"
KS=$(cd $H; cat special.cpp *.h special.sh z.txt | sh_); KK=$(cd $H; cat k/* | sh_)
if [ "$(cat $B/keyS 2>/dev/null)" != $KS ]; then g++ $F -std=gnu++20 -I$H -DBSN=10240 $H/special.cpp -o $B/special -lquadmath || exit 1; echo $KS > $B/keyS; fi
if [ "$(cat $B/keyK 2>/dev/null)" != $KK ]; then for x in "disc disc" "pl pl" "spot spot" "sweep sw2" "far kf6" "kb kb" "kf kf"; do set -- $x; g++ $F -std=gnu++17 -I$H/k $H/k/$2.cpp -o $B/$1 -lquadmath || exit 1; done; echo $KK > $B/keyK; fi
# key of a unit: its sources and its line in units.txt
while read -r l; do set -- $l; k=$KK; [ $2 = special ] && k=$KS; echo "$1 $(echo "$k $l" | sh_)"; done < $H/units.txt > $O/keys.txt
one(){ u=$1; set -- $(grep "^$u " $H/units.txt); K=$(awk -v u=$u '$1==u{print $2}' $O/keys.txt); grep -q "^$u closed $K" $O/results.txt && return; L=$O/log/$u.log; st=OPEN
 if [ $2 = special ]; then bash $H/special.sh $B/special $3 $4 $5 $6 $L; t=$(tail -n 1 $L); n=$(grep -c "^DEAD" $L); [[ "$t" == "closed 1 open 0 time"* ]] && grep -q "^  FIXV: tasks .* stuck 0 " $L && st=closed; echo "$u $st $K $3 < s <= $4 CAP $5 places taken out $n ${t#*open ? }" >> $O/results.txt
 else w=$SECONDS; bash $H/k/part.sh $3 $B $O/work/$u $4 $5 > $L 2>&1; t=$(tail -n 1 $L); [[ "$t" == "RESULT closed"* ]] && st=closed; echo "$u $st $K $3 $4 $5 wall $((SECONDS-w))" >> $O/results.txt; rm -rf $O/work/$u; fi; gzip -f $L; }
export -f one; export H O B; awk -v o="$ONLY" 'BEGIN{n=split(o,a," ");for(i=1;i<=n;i++)w[a[i]]=1}!n||($1 in w){print $1}' $H/units.txt | xargs -P $J -I{} bash -c 'one {}'
python3 $H/check.py $H/units.txt $O/results.txt $O/keys.txt

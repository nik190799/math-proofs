#!/bin/bash
# open.sh WORKDIR: k/mid.sh, k/far.sh and k/part.sh with stand-ins for the programs. With correct stand-ins every part is closed;
# if one call crashes, ends with an empty list of boxes, reaches its time limit or is left out, the part must be open. Last line "OPEN TEST PASSED".
H=$(cd "$(dirname "$0")/.."; pwd); mkdir -p "$1"; O=$(cd "$1"; pwd); B=$O/fb; mkdir -p $B; bad=0
cat > $B/fake <<'EOF'
#!/bin/bash
p=$(basename "$0"); n=$(( $(cat $FAKE_C 2>/dev/null || echo 0) + 1 )); echo $n > $FAKE_C
m=ok; [ "$n" = "${FAKE_N:-0}" ] && m=$FAKE_MODE; [ $m = skip ] && exit 0
[ $m = crash ] && { [ $p = sweep ] && : > "${16}"; exit 1; }
nb=5; st=closed; [ $m = empty ] && nb=0; [ $m = time ] && st="OPEN(time)"
case $p in
sweep) : > "${16}"; [ -n "$OWN" ] && echo "OWN $OWN: 6 boxes, at most 6 points in the two discs"
  [ "${16}" = C7.5.out ] && [ -z "$REDO" ] && echo "0 .0001 0 .0001 0 .0001 b 34 B .5 .5001 .866 .8661" > "${16}"
  echo "KE stand-in: boxes $nb left 0 time 0.0 $st";;
far) echo "KF chart 1.$3 goal 33 $st boxes $nb left 0 time 0.0";;
disc) if [ $# -ge 4 ]; then echo "GR P $1 X0 0 ch $4 goal $2 $st boxes $nb left 0 time 0.0 |"; else # first pass about 1: chart 0 leaves boxes in W
  echo "GR P 1 X0 0 ch 0 goal $2 OPEN boxes $nb left 2 time 0.0 |"; echo "  HULL ch 0 p 0 0.0003 q 0 0.0004"; for c in 1 2 3 4 5; do echo "GR P 1 X0 0 ch $c goal $2 $st boxes $nb left 0 time 0.0 |"; done; fi;;
pl) echo "PL goal $1 $st boxes $nb left 0 time 0.0 |";;
spot) echo "SPOT x0 $1 goal $5 $st boxes $nb left 0 max 1 time 0.0 |";;
kb) echo "K chart 1 goal 28 farz 0 $st boxes $nb left 0 time 0.0";;
kf) echo "KF chart 1.$3 goal 28 $st boxes $nb left 0 time 0.0";;
esac
EOF
chmod +x $B/fake; for p in sweep far disc pl spot kb kf; do ln -sf fake $B/$p; done
run(){ rm -rf $O/w; FAKE_C=$O/count FAKE_N=$2 FAKE_MODE=$3 bash $H/k/part.sh $1 $B $O/w 0.01 0.011 2>/dev/null | tail -n 1; rm -f $O/count; }
export FAKE_C
for u in spot disc1 disc0 mid far mid28 far28; do
 r=$(run $u 0 ok); [[ "$r" == "RESULT closed"* ]] || { echo "$u: correct stand-ins not closed: $r"; bad=1; }
 N=$(FAKE_C=$O/count bash -c "rm -f $O/count; bash $H/k/part.sh $u $B $O/w 0.01 0.011 >/dev/null 2>&1; cat $O/count"); rm -f $O/count
 k=0; j=0; for i in 1 $(( (N+1)/2 )) $N; do for m in crash empty time skip; do r=$(run $u $i $m); j=$((j+1)); [[ "$r" == "RESULT OPEN"* ]] && k=$((k+1)) || { echo "$u: call $i of $N, $m: $r"; bad=1; }; done; done
 echo "$u: $N calls; damaged runs $j, open $k"
done
rm -rf $O/w $B; [ $bad = 0 ] && echo "OPEN TEST PASSED" || { echo "OPEN TEST FAILED"; exit 1; }

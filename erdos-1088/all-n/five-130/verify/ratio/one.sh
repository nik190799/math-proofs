# one.sh "unit" : runs one unit (called by run.sh; W = folder of the programs, O = output folder, H = version). Appends one line to O/results.txt and the log to O/log.txt
u=$1; set -- $u; k=$1; w=$(mktemp -d "$W/u.XXXX"); cd "$w"; t0=$(date +%s); st=open; r="env -i PATH=$PATH"
ch=$2; SD=; [ $k = G ] && SD=$6 && RT=$7; [ $k = W ] && SD=${11} && RT=${12}; case $RT in g) RT="-1 4 1";; 2/3) RT="-1 3 0";; 1/4) RT="-1 4 0";; esac
case $k in
E|G|V|W) python3 - "$ch" > e.txt <<'P'
import sys
n=sys.argv[1]
a={'Z0':((0,1),(1,0)),'Z1':((1,-1),(1,0)),'Zhp':((1,1),(2,0)),'Zhm':((1,-1),(2,0)),'Ztp':((1,1),(3,0)),'Ztm':((1,-1),(3,0))}[n]   # a c-multiple: A=factor*{0,+-c,+-1}; point p+q s
(p,q),(u,v)=a;print(n,'0 0 0',p,q,0,-p,-q,0,u,v,0,-u,-v,0)
P
run(){ if [ -n "$SD" ]; then $r "ROOT=$RT" "$@"; else $r "$@"; fi; }
C="DONE2=/dev/null NEAR=1 COLL=1 LO=0 DP=0 DPB=2 ML=0 XR=3 XR2=9 RR=8 BL=99999 RM=12 XR0=0 WS=1 V=1 S0=$3 S1=$4 CAP=$5 UTL=${UTL:-4000}"
 [ -n "$SD" ] && C="$C SIDE=$SD"
 if [ $k = E ] || [ $k = G ]; then run $C V1=2 PS=3 FREE=1 KT=9 FA=60 T0Z=.055 "$W/special" e.txt o.txt 1000000 $ch > log 2>&1
 else m=; [ $9 = d ] || m="MONB=$9 SN=$9"; run $C V0=$6 V1=$7 T0Z=$8 $m PS=0 FREE=1 KT=9 FIXV=1 NC=28 NN=2 NZ=4 RV=${10} DV=4 FA=3 V1Z=3 "$W/special" e.txt o.txt 1000000 $2 > log 2>&1; fi
 x=$(tail -n 1 log); [[ "$x" == "closed 1 open 0 "* ]] && [ "$(grep -c TIMELIMIT o.txt)" = 0 ] && st=closed; x="$x; $(grep -E 'FIXV: tasks| total ' log | tail -n 1 | tr -s ' ')";;
M) $r FARZ=0 W0=.2 TL=900 "$W/kb" $2 $3 $4 4 1 $5 2e-4 > log 2>&1; x=$(grep '^K chart' log | tail -n 1); [[ "$x" == *" closed boxes "* || "$x" == *" closed(places) boxes "* ]] && st=closed;;
F|L) n=0; f(){ $r TL=900 "$@" >> log 2>&1; tail -n 1 log | grep -q '^KF.* closed boxes ' && n=$((n+1)); }
 if [ $k = F ]; then f "$W/kf" sweep $2 0 $3 $4 0 1.3734008 .25 $5 1e-3; a=3
 else f "$W/kf" sweep $2 0 $3 $4 0 1.0461 .25 $5 1e-3; f "$W/kf" sweep $2 0 $3 $4 1.0489 1.3734008 .25 $5 1e-3; f "$W/kf" sweep $2 0 $3 $4 1.046 1.049 .25 $5 1e-3 .0099; f LIVE="1.046 1.049" "$W/kf" sweep $2 0 $3 $4 1.046 1.049 .01 $5 1e-3; a=6; fi
 f "$W/kf" sweep $2 1 $3 $4 0 4 .26 $5 1e-3; f "$W/kf" sweep $2 2 $3 $4 0 .25 .2 $5 1e-3; x="$n of $a charts"; [ $n = $a ] && st=closed;;
S1|S2|S3) $r W="$W" bash "$W/small.sh" $k > log 2>&1; x=$(tail -n 1 log); [[ "$x" == "ALL AS EXPECTED"* ]] && st=closed;;
esac
t=$(( $(date +%s)-t0 )); times > tm; cp=$(tail -n 1 tm | tr ' ' '\n' | awk -F'[ms]' '{s+=60*$1+$2}END{printf "%.0f",s}')
( flock 9; echo "$u | $st $H | cpu $cp wall $t | $x" >> "$O/results.txt"; { echo "== $u"; grep -v '^DEAD' log | tail -n 40 | cut -c1-240; } >> "$O/log.txt" ) 9>>"$O/results.txt"
rm -rf "$w"

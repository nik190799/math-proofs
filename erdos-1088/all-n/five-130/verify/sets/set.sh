#!/bin/bash
# set.sh OUTDIR SET: all steps for one set A (called by run.sh). Logs in OUTDIR/logs: N plane, E ends of curves, L polar charts, S T special curves and live places, M near/far model, NX exclusions, X elimination, Z last step
D=$(cd "$(dirname "$0")" && pwd)/src; B=$1/bin; O=$1/logs; s=$2; a=$(echo $s | sed 's/./& /g'); w=${s:4:1}; export PYTHONDONTWRITEBYTECODE=1
for v in $(env | sed -n 's/^\([A-Z0-9_]*\)=.*/\1/p'); do case $v in PATH|HOME|TMPDIR|LANG|PYTHONDONTWRITEBYTECODE|LD_LIBRARY_PATH) ;; *) unset $v 2>/dev/null;; esac; done   # the programs read switches from the environment: only those set below count
say(){ echo "$s: $1 $(date +%H:%M)" >> $O/progress.txt; }
export STRONG=$(python3 $D/near.py strong $a) CAPL=$(python3 $D/lines.py $a | grep CAPL= | cut -d= -f2)
# after a stop: cells of a square or sector without its own line in the log are removed (they will be found again)
clean(){ [ -f $1 ] && [ -f $1.cells ] && python3 - $1 $2 <<'P'
import sys
f,k=sys.argv[1],int(sys.argv[2]);t=open(f).read();t=t[:t.rfind('\n')+1];open(f,'w').write(t);ok={l.split()[k] for l in t.split('\n') if l}
c=[l for l in open(f+'.cells') if l.endswith('\n') and l.split()[0] in ok];open(f+'.cells','w').writelines(c)
P
}
clean $O/N.$s 1; clean $O/L.$s 0; [ -f $O/E.$s ] && sed -i '$!b;/time [0-9.]*$/!d' $O/E.$s
say start
$B/plane sweep $O/N.$s 16 1e9 $a > /dev/null; touch $O/N.$s.cells; say "plane done"
[ $s = 01234 ] && export LOWCONE=1
(unset STRONG; LINES=1 $B/charts cur 0 0 1e9 $O/E.$s $a > /dev/null); say "ends done"
# charts: first pass with coarse limits; sectors that stay open are run again with fine ones
DC=" $(cd $D; python3 -c "import near;from fractions import Fraction as F;A=[F(c) for c in '$s'];print(*[i for i in range(5) if near.disccap(A,A[i])])") "
M=$(python3 $D/weakcells.py $O/N.$s.cells $STRONG); far=$(python3 -c "print(1/(32.*$w))")
run(){ # SMIN near, SMIN far, SKIPZ near, SKIPZ far, THZ, THM, LMAX, DISC or FLAT
  for c in ${CH:-0 1 2 3 4 $M 5}; do (s1=0.25; export SMIN=$1 SKIPZ=$3 THZ=$5 THM=$6 LMAX=$7; [ $c = 5 ] && { s1=$far; SMIN=$2; SKIPZ=$4; }; case "$DC" in *" $c "*) export $8=1;; esac
    $B/charts sweep $c 0 $s1 1e9 $O/L.$s $a > /dev/null); done; }
if [ -f $O/L.$s.second ]; then :; elif [ $s = 01234 ]; then TH0=.004 CH=5 run 0 1e-7 0 1.3e-4 1e9 2e-4 100 DISC; run 2e-2 1e-3 .04 1e-3 .03 .013 0 DISC; else run 2e-2 1e-3 .04 1e-3 .03 .013 0 FLAT; fi
if grep -q ' open ' $O/L.$s && [ ! -f $O/L.$s.second ]; then grep -v ' open ' $O/L.$s > $O/L.$s.new; : > $O/L.$s.cells; mv $O/L.$s.new $O/L.$s; touch $O/L.$s.second; fi
[ -f $O/L.$s.second ] && run 1e-9 1e-4 1e9 1e-3 .02 2e-4 200 DISC
say "charts done"
tail -1 $O/T.$s 2>/dev/null | grep -q '^END$' || { SAVE=$O/T.$s R1=1 LMODE=1 $B/special 0.1 4 $a $O/N.$s.cells > $O/S.$s; rm -f $O/M.$s $O/NX.$s $O/X.$s $O/Z.$s; }; say "special curves done"
python3 $D/report.py model $O $s || { say "stopped: a step is open"; exit 0; }
tail -1 $O/NX.$s 2>/dev/null | grep -q '^END$' || python3 $D/given.py $O/M.$s $O/T.$s $O/NX.$s > /dev/null
if ! grep -q '^ELIM A' $O/X.$s 2>/dev/null; then [ -f $O/X.$s ] && { cat $O/X.$s > $O/X.$s.old; }; touch $O/X.$s.old; $B/elim $O/T.$s 129 $O/NX.$s $O/X.$s.old > $O/X.$s; rm -f $O/X.$s.old; fi; say "elimination done"
if [ $s = 01234 ] && grep -q '^LIVE' $O/X.$s && ! grep -q '^LATTICE' $O/Z.$s 2>/dev/null; then W=$1/tmp/lat
  python3 $D/lattice.py $O/X.$s $O/NX.$s $W > $O/Z.$s && $B/forbidden 5 < $W.el > $W.F 2>> $O/Z.$s && python3 $D/lattice.py $O/X.$s $O/NX.$s $W $W.F >> $O/Z.$s || { say "last step failed"; exit 0; }
  for g in 106 107 108; do $B/solve $W.opt $g >> $O/Z.$s; if tail -1 $O/Z.$s | grep -q 'not reachable'; then echo "LATTICE |S| <= 5 + 17 + $((g-1)) = $((g+21))" >> $O/Z.$s; break; fi; done; fi
say finished

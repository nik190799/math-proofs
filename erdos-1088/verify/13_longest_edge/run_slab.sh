#!/bin/sh
# run_slab.sh BIN CHART K PART PARTS OUT: one job of Claim C15.  Empty environment apart from the settings below.
# One computation with least width 3e-6.  OUT is written as OUT.part and renamed when the program has ended; a job whose OUT ends with DONE is skipped.
# A narrow box that is not closed within 20 seconds gets a last try with SEC4 seconds for each partition of the base distances (300 is also the value built in).
# Exit 0 iff OUT ends with DONE.
B=$1; c=$2; k=$3; p=$4; n=$5; out=$6
case $c in 4) X="ORDER=4-96u";; 1|2) X="PAIRF=7 MINCD=.0454";; *) echo "chart must be 4, 1 or 2"; exit 2;; esac
tail -n 1 "$out" 2>/dev/null | grep -q '^DONE' && exit 0
rm -f "$out"; R=; n1=$(cat "$out.part" 2>/dev/null | wc -l); n2=$(cat "$out.old" 2>/dev/null | wc -l)   # an interrupted job goes on where its longest list ends
[ "$n1" -gt "$n2" ] && mv "$out.part" "$out.old"; [ -s "$out.old" ] && R="RESUME=$out.old"
env -i $X $R WMIN=1e-4 SECS=.25 SEC2=.5 SEC3=.7 SEC4=300 MINW=3e-6 MAXO=8 NODES=100000000 "$B" $c $k $p $n "$out.part"
mv "$out.part" "$out" || exit 3
tail -n 1 "$out" | grep -q '^DONE' && rm -f "$out.old" || { echo "job $c/$k/$p: NOT_CLOSED or program failed"; exit 1; }

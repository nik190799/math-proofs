#!/bin/sh
# run_slab.sh BIN CHART K OUT: one slab of Claim C15 (target 13), as in Section 10.5.  BIN = compiled edge_search.cpp, CHART = 4, 1 or 2, K = 6..95.
# One set of rules (SMALL=1 CLUS=3 DCAP=5).  First computation: least width 1e-4.  If boxes are given up (list ends with NOT_CLOSED), the slab is computed
# again from the beginning with least width 6e-6.  The program gets an empty environment apart from the settings below; OUT is the list of the last
# computation, the list of a first computation that did not close is kept as OUT.try1.  Exit status 0 iff OUT ends with DONE.
B=$1; c=$2; k=$3; out=$4
case $c in 4) X="ORDER=6-96u";; 1|2) X="PAIRF=7 MINCD=.08";; *) echo "chart must be 4, 1 or 2"; exit 2;; esac
for t in 1 2; do
  if [ $t = 1 ]; then R="MINW=1e-4"; else R="MINW=6e-6"; fi
  rm -f "$out"
  env -i NOBAN=1 $X SMALL=1 CLUS=3 DCAP=5 $R SPOT=1 WMIN=1e-4 NODES=100000000 FURTHER=13 SECS=.5 MAXO=$((4*t)) "$B" $c $k 1 "$out"
  tail -n 1 "$out" | grep -q '^DONE' && { echo "slab $c/$k: DONE in computation $t"; exit 0; }
  tail -n 1 "$out" | grep -q '^NOT_CLOSED' || { echo "slab $c/$k: program failed"; exit 1; }
  cp "$out" "$out.try$t"
done
echo "slab $c/$k: NOT_CLOSED in both computations"; exit 1

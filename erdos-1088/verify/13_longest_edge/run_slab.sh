#!/bin/sh
# run_slab.sh BIN CHART K PART PARTS OUT POOL: one job of Claim C15 with the target 11.  Empty environment apart from the settings below.  VARIANT=1: BIN is edge_search_r.cpp (Lemma 63, boxes for one partition).
# OUT is written as OUT.part and renamed when the program has ended; a job whose OUT ends with DONE is skipped; an interrupted job goes on where its longest list ends.
# POOL: file of refuted vectors, read at the start; new ones are appended.  One file for each running process; merge the files with sort -u.  OUT.vlog: log of the questions to vectors/server.py.
# Rules: ORDER or PAIRF, MINCD, KLO, RHO, SM, DC, UR, TGT (and R15).  The other settings influence only the strength of the search.  Exit 0 iff OUT ends with DONE.
B=$1; c=$2; k=$3; p=$4; n=$5; out=$6; pool=$7; D=$(cd "$(dirname "$0")" && pwd)
case $c in 4) X="ORDER=2-96u";; 1|2) X="PAIRF=7 MINCD=.0217";; *) echo "chart must be 4, 1 or 2"; exit 2;; esac
T="SECS=.6 SEC2=3 SEC3=4"; [ -n "$VARIANT" ] && { T="R15=1 SECS=1 SEC2=2 SEC3=4"; [ "$c" = 4 ] && T="$T PSUB=12"; }
tail -n 1 "$out" 2>/dev/null | grep -q '^DONE' && exit 0
rm -f "$out"; R=; n1=$(cat "$out.part" 2>/dev/null | wc -l); n2=$(cat "$out.old" 2>/dev/null | wc -l)
[ "$n1" -gt "$n2" ] && mv "$out.part" "$out.old"; [ -s "$out.old" ] && R="RESUME=$out.old"
env -i PATH="$PATH" $X $R KLO=2 RHO=.02173913 SM=529.001 DC=6 UR=.0111 TGT=11 PL=0 OPT=200 ST2N=3000 OPTD=3 OPTS=10 VTL=8 VBUD=60000 WMIN=1e-4 $T SEC4=60 MINW=3e-6 MAXO=8 NODES=100000000 POOL="$pool" PBQ=40 FQ=.6 PBX=.0013 VSRV="$D/vectors/server.py" VLOG="$out.vlog" "$B" $c $k $p $n "$out.part"
mv "$out.part" "$out" || exit 3
tail -n 1 "$out" | grep -q '^DONE' && rm -f "$out.old" || { echo "job $c/$k/$p: NOT_CLOSED or program failed"; exit 1; }

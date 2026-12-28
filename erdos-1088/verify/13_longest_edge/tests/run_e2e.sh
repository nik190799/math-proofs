#!/bin/sh
# run_e2e.sh PROGRAM SEED BOXES [MODE] [NAME=VALUE ...]: runs a harness made by mk_e2e.sh with the constants of run_slab.sh.  MODE 0: random sets; 10: only sets with 4 or 5 points in one disc.
# SPT=1 positions in the patterns of Lemma 60; FILTER=1 only cells and types that carry a point of the set are kept, so that one wrong exclusion closes the box; WIDE=1 larger boxes;
# WRONGVEC=1 planted error: a refuted vector that the set fills.  Last line: "WRONGLY CLOSED 0" and "lost 0" wanted.
b=$1; s=$2; n=$3; m=${4:-0}; [ $# -gt 3 ] && shift 4 || shift 3
exec env KLO=2 RHO=.02173913 ORDER=2-96u SM=529.001 DC=6 UR=.0111 PL=0 OPT=200 ST2N=3000 OPTD=3 OPTS=10 FQ=.6 PBQ=40 WMIN=1e-4 SPT=1 FILTER=1 "$@" "$b" "$s" "$n" "$m"

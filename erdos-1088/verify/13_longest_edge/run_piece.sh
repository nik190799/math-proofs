#!/bin/sh
# run_piece.sh BIN r0 r1 alpha0 alpha1 psi0 psi1 > FILE: one box of chart 4 (integers, units 2^-20) for merge_pieces.py, with the settings of run_slab.sh.
# BIN is edge_search.cpp compiled with -DBOXES.  The box must be one that the halving process of the part reaches.
b=$1; shift
echo "$*" | env -i LIST=1 ORDER=4-96u WMIN=1e-4 SECS=.25 SEC2=.5 SEC3=.7 SEC4=300 MINW=3e-6 NODES=100000000 "$b" 4 1e9

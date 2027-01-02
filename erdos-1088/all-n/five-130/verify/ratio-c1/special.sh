#!/bin/bash
# special.sh BIN S0 S1 CAP SETTINGS LOG: one strip S0 < s <= S1 of the program for the special points
for x in ${5//,/ }; do [ "$x" = - ] || export "$x"; done
export DONE2=/dev/null NEAR=1 COLL=1 LO=0 V1=${V1:-1} DP=0 DPB=2 ML=0 XR=3 XR2=9 PS=0 RR=8 FREE=1 KT=9 FA=3 BL=99999 RM=12 NODISC=1 XR0=0 WS=1 T0Z=${T0Z:-.055} UTL=${UTL:-9000} FIXV=1 RING2=0 RING3=0 ZM=2 V=1 NC=28 NN=2 NZ=4 RV=2 DV=4 V1Z=3
export S0=$2 S1=$3 CAP=$4; exec "$1" "$(dirname "$0")/z.txt" /dev/null 100000 Z1 > "$6" 2>&1

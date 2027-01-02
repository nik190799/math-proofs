#!/bin/bash
# The tests of Section 11. usage: run_tests.sh WORKDIR (made by "run.sh DIR test"). True programs must show 0 errors, damaged ones at least 1. Last line: TESTS PASSED or TESTS FAILED.
D=$(cd "$(dirname "$0")" && pwd); W=$(cd "$1" && pwd); cd "$W" || exit 1; F="-std=gnu++17 -O3 -march=x86-64-v3 -ffp-contract=off -fno-math-errno -fno-trapping-math -w"; BAD=0
c() { g++ $F $3 "$D/$1" -o $2 -lquadmath || { echo "$1 does not compile"; exit 1; }; }
c arithmetic.cpp arithmetic; c charts_check.cpp charts_check; c golden_check.cpp golden_check; c golden_eval.cpp golden_eval; c ../src/line.cpp line_test -DTEST
# judge NAME 0|1 PATTERN OUTPUT: the sum of the numbers that follow the words of PATTERN must be 0 (true program) or positive (damaged program); there must be at least one such number
judge() { local n=0 k=0 x; for x in $(grep -oE "($3) [0-9]+" <<< "$4" | grep -oE '[0-9]+$'); do n=$((n+x)); k=$((k+1)); done
  if [ $k -gt 0 ] && { { [ $2 = 0 ] && [ $n = 0 ]; } || { [ $2 = 1 ] && [ $n -gt 0 ]; }; }; then echo "ok      $1: $([ $2 = 0 ] && echo no error || echo "damaged, $n errors found")"; else echo "FAILED  $1: $n errors"; BAD=1; fi; grep -E "^(COVER|COLOURS|ARITH|CHARTS|GOLDEN|CHECK|  FCHK:|COUNT)" <<< "$4" | sed 's/^ */        /'; }
judge "Lemmas 1 and 2" 0 missed "$(python3 "$D/cover.py" charts.txt units.txt)"
judge "Lemma 7" 0 wrong "$(python3 "$D/colours.py")"
judge "arithmetic" 0 bad "$(./arithmetic)"
judge "final count" 0 wrong "$(python3 "$D/count_test.py" "$W")"
P="missing|wrongly"
judge "Part A" 0 "$P" "$(EXACT=1 ./charts_check charts.txt 12 .0001 7)"; for s in 1 2 3; do judge "Part A, damaged version $s" 1 "$P" "$(SAB=$s ./charts_check charts.txt 4 .0001 7)"; done
judge "algebraic points" 0 "$P" "$(./golden_check charts.txt 9 .002 7)"; for s in 1 3; do judge "algebraic points, damaged version $s" 1 "$P" "$(SAB=$s ./golden_check charts.txt 9 .002 7)"; done
judge "algebraic points, values" 0 outside "$(./golden_eval charts.txt)"; for s in 1 2; do judge "algebraic points, values, damaged version $s" 1 outside "$(SABG=$s ./golden_eval charts.txt)"; done
# Part B. Options as for class N (class V for FIXV), one round
N="COLL=1 NEAR=1 V1=2 DPB=2 ML=1 XR=3 PS=3 FREE=1 KT=9 FA=60 BL=3000 RM=12 RR=0 DP=0"
V="COLL=1 NEAR=1 V1=2 DPB=0 ML=1 XR=3 PS=0 RR=0 RRZ=0 FREE=1 KT=9 FA=8 BL=3000 RM=3 NC=28 NN=2 NZ=4 RV=2 FIXV=12000 DP=0"
t() { echo "$1 $2 $3" > s.txt; shift 3; env "$@" ./line_test units.txt s.txt o.txt T; }
P="not covered|wrong|lost"
judge "pairs, M7.0- [1/128,1/64]" 0 "$P" "$(t M7.0- 0.0078125 0.015625 $N CHK=30)"
judge "pairs, I11.0- [1/8,3/16]" 0 "$P" "$(t I11.0- 0.125 0.1875 $N CHK=30)"
judge "pairs, M17.2- (0,1/8192]" 0 "$P" "$(t M17.2- 0 0.0001220703125 $N CHK=30)"
judge "pairs, far parts, I19.1+ [3/4,7/8]" 0 "$P" "$(t I19.1+ 0.75 0.875 $N CHK=40 LP0=1)"
judge "the count with far points, no fixed point, I19.1+ [3/4,7/8]" 0 lost "$(t I19.1+ 0.75 0.875 $N CHKF=48 LP0=1 CAP=70 RM=3 | grep "CHECK far parts")"
for s in "SAB=1 |yz| is not compared" "SAB=2 |yt| = |zu| is ignored" "SABF=1 wrong sign in Lemma 5" "SAB=12 one defect dropped" "SAB=10 caps 12 too small"; do judge "pairs, damaged: ${s#* }" 1 "$P" "$(t M7.0- 0.0078125 0.015625 $N CHK=20 ${s%% *})"; done
judge "pairs, damaged: far part compared with the distances at s = 0" 1 "$P" "$(t I19.1+ 0.75 0.875 $N CHK=40 LP0=1 SABW=1)"
t0() { t M0.0- 0.0009765625 0.001220703125 $V PS=1 SMP=3 CHK=1 CHKV=1 CAP=70 "$@" | grep "inside FIXV"; }
judge "FIXV, the count: cliques in N(v)" 0 lost "$(t0 SAB=0)"; judge "FIXV, damaged: the count inside FIXV allows 12 points too many" 1 lost "$(t0 SAB=13)"; judge "FIXV, damaged: caps 12 too small" 1 lost "$(t0 SAB=10 SMP=8)"
tf() { t "$@" | grep "CHECK far parts"; }
judge "FIXV, the count with far points on both sides of l, M0.0- [1/1024,5/4096]" 0 lost "$(tf M0.0- 0.0009765625 0.001220703125 $V PS=1 SMP=12 CHKF=32 CAP=70)"
judge "FIXV, the count with far points on both sides of l, I16.0- (0,1/4096]" 0 lost "$(tf I16.0- 0 0.000244140625 $V PS=1 SMP=8 CHKF=32 CAP=70)"
judge "FIXV, damaged: far parts taken out after the bound for a far point above l only" 1 lost "$(tf M0.0- 0.0009765625 0.001220703125 $V PS=1 SMP=12 CHKF=32 CAP=70 SAB=14)"
judge "FIXV, far points, damaged: the count inside FIXV allows 12 points too many" 1 lost "$(tf M0.0- 0.0009765625 0.001220703125 $V PS=1 SMP=4 CHKF=32 CAP=70 SAB=13)"
Q="no place|joined to v|wrong|too low"
judge "FIXV, partners of a point, M7.0- [1/128,1/64]" 0 "$Q" "$(t M7.0- 0.0078125 0.015625 $V FCHK=10)"
judge "FIXV, partners of a point, I16.0- (0,1/4096]" 0 "$Q" "$(t I16.0- 0 0.000244140625 $V FCHK=10 SEED=77)"
judge "FIXV, partners, damaged: the two sides of l exchanged for far points" 1 "$Q" "$(t I16.0- 0 0.000244140625 $V FCHK=6 SEED=77 SAB=15)"
for s in 1 2; do judge "FIXV, partners, damaged version $s" 1 "$Q" "$(t M7.0- 0.0078125 0.015625 $V FCHK=10 SAB=$s)"; done
[ $BAD = 0 ] && echo "TESTS PASSED" || { echo "TESTS FAILED"; exit 1; }

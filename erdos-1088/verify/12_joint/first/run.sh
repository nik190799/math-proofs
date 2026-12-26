#!/bin/sh
# Claims C2, C3, C6, C7, C8: exact lists of special parameters (ev*.py, pl.py, pts.py) and the joint bound (joint.cpp, 128-bit floats).
# usage: run.sh BIN_DIR PART, PART = lines | free | mirror | plane | curve. Work files go to BIN_DIR. Exit status 0 iff check.py confirms the stated maxima.
B=$1; P=$2; set -e
g++ -O2 -o "$B/joint" joint.cpp -lquadmath
cp ev.py ev2.py ev3.py ev4.py pl.py pts.py sm.py pstat.py check.py rigid_lines.in "$B/"; cd "$B"
k() { python3 -u $1 $2 > $2.ev.log 2>&1; ./joint 1e-14 < $2.in > $2.out; python3 sm.py $2.out; }
case $P in
lines) ./joint 1e-14 < rigid_lines.in > rigid.out; cat rigid.out; for x in S B; do k ev.py $x; done
       python3 -u ev3.py A > A.ev.log 2>&1; tail -n 2 A.ev.log; NOAXIS=1 ./joint 1e-14 < A.in > A_noaxis.out;;
free) for x in F0124:4:3 F0124:4:1 F0124:1:1 F0124:1:3 X0124:5 X0123:3 F0123:0:1 F0123:0:2 F0123:0:3; do k ev2.py $x; done;;
mirror) for x in Q1 Q2 Q3 Q4 Q5 AP T3 PI TW SX; do k ev.py $x; done; for x in M:a M:b N:a N:b; do k ev4.py $x; done;;
curve) k ev.py CE6; grep -E '^(S:0.166|S:0.134|S:0.202|G:0.15|G:0.18)' CE6.out;;   # Claim C14(ii) near t = 0
plane) python3 -u pl.py > pl.log 2>&1; python3 -u pts.py all 0 99999 > p.in 2> pts.log; ./joint 1e-14 < p.in > p.out; python3 pstat.py;;
esac
python3 check.py $P

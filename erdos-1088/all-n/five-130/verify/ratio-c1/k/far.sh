#!/bin/bash
# far.sh BIN GOAL (in the work folder): max(|x|,|h|) >= 4, infinity included
# every run of far must end with exit code 0 and a line KF with at least one box, without a time limit and with fewer than LM boxes left; otherwise the part is open
B=$1/far; G=$2; export TL=${TL:-900} LM=100000 CQL=3000; rm -f bad.txt a?.out b?.out
fr(){ o=$1; shift; "$B" "$@" > $o 2>&1; e=$?; grep -q "^KF .* \(closed\|OPEN\) boxes [1-9][0-9]* left [0-9]* time [0-9.]*$" $o && [ $e = 0 ] && awk -v m=$LM '/^KF/{split($0,u," left ");split(u[2],w," ");if(w[1]+0>=m)b=1}END{exit b}' $o || echo "bad run (exit $e): $*" | tee -a bad.txt; }
fr a0.out sweep 1 0 0 .01 .2 1.38 .25 $G .0005; fr a1.out sweep 1 1 0 .01 0 4 .25 $G .0005; fr a2.out sweep 1 2 0 .01 0 .25 .25 $G .0005
chk(){ awk -v n=$1 -v S=$2 -v a=$3 -v b=$4 -v q=$5 '/^  b /{k++; if($5>S||$7<a||$8>b||$11>q)bad++}/^KF/{split($0,u," left ");split(u[2],w," ");L=w[1];f++}END{if(k+0!=L+0||f!=1)bad++;print "pass 1 "n": boxes left",L+0,"listed",k+0,"outside the place",bad+0}' $1.out; }
{ chk a0 .002 .5217 .5255 .002; chk a1 .002 0 .001 .002; chk a2 .002 0 .0005 .002; } | tee p1.txt
export FL2=1
fr b1.out sweep 1 1 0 .002 0 .001 .002 $G .0001; fr b2.out sweep 1 2 0 .002 0 .0005 .002 $G .0001; fr b3.out sweep 1 0 0 .002 .5217 .5255 .002 $G .0001
HORI=1 fr b4.out sweep 1 3 0 .01 0 3.4 .25 $G .0005; HORI=1 fr b5.out sweep 1 4 0 .01 0 .2 .31 $G .0005; grep -h "^KF" b?.out > p2.txt
grep -h "^KF" a?.out; cat p2.txt; [ $(grep -c "outside the place 0" p1.txt) = 3 ] && [ $(grep -c "closed boxes" p2.txt) = 5 ] && [ ! -s bad.txt ] && echo "RESULT closed" || echo "RESULT OPEN"

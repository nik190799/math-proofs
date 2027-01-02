#!/bin/bash
# tests/run.sh OUTDIR [J]: tests of the program for the special points, of the middle part of Section 5 and of the repairs in k/, with J processes (default 1; about 11 minutes on one core). XP=1: partners of all crossings (default: of every 4th; 8 minutes more). Last line "TESTS PASSED" and exit code 0, or exit code 1.
[ -n "$1" ] || { echo "usage: tests/run.sh OUTDIR [J]"; exit 1; }
H=$(cd "$(dirname "$0")/.."; pwd); mkdir -p "$1"; O=$(cd "$1"; pwd); J=${2:-1}; bad=0; F="-DTEST -O2 -march=x86-64-v3 -ffp-contract=off -std=gnu++20 -w -DBSN=10240"; rm -f $O/*.log $O/dump*
g++ $F -I$H $H/special.cpp -o $O/t -lquadmath || exit 1
# damaged version: a crossing is stored before its differences (|ya|^2-|yb|^2)/s are computed
rm -rf $O/d $O/e; mkdir -p $O/d; cp -r $H/*.cpp $H/*.h $H/tests $O/d; sed -i 's/setft(t);setal(t);CRC\[h\]=t;/CRC[h]=t;/' $O/d/special.cpp; cmp -s $H/special.cpp $O/d/special.cpp && { echo "damage not applied"; exit 1; }
g++ $F -I$O/d $O/d/special.cpp -o $O/td -lquadmath || exit 1
# version for the second count: inside N(v) no triples {a,b,u} with a second fixed point u. They exclude sets of three places, which the graph that is written out does not show
mkdir -p $O/e; cp -r $H/*.cpp $H/*.h $H/tests $O/e; sed -i 's/EXON=true;EX2=false;D t4/EXON=false;EX2=false;D t4/' $O/e/fixv.h; cmp -s $H/fixv.h $O/e/fixv.h && { echo "version for the count not made"; exit 1; }
g++ $F -I$O/e $O/e/special.cpp -o $O/te -lquadmath || exit 1
# strips: a limit strip, b, c largest s.  jobs: x partners, d partners in the damaged version, f random points, c second count, w the couple of couple.py in the program
job(){ k=${1:0:1}; case ${1:1:1} in a) set -- 0 .000244140625 96 -;; b) set -- .00390625 .0078125 96 MONB=.11,SN=.11;; c) set -- .025 .0361 101 MONB=.11,SN=.11,V0=2;; esac; L=$O/$k${J1:1:1}.log
 case $k in x) XPAIR=${XP:-4} FCHK=1 bash $H/special.sh $O/t $* $L;; d) XPAIR=3 FCHK=1 bash $H/special.sh $O/td $* $L;; w) XPAIR=99999 XOFF=177 XWHY=1 FCHK=1 bash $H/special.sh $O/t $* $L;;
 f) FCHK=40 SEED=7 PSV=0 bash $H/special.sh $O/t $* $L;;
 c) DUMPV=$O/dump${J1:1:1} PV=17 SMP=100 UTL=60 bash $H/special.sh $O/te $* $L; python3 $H/tests/count.py $O/dump${J1:1:1} $H/z.txt > $L.1; [ ${J1:1:1} = c ] && python3 $H/tests/count.py $O/dumpc $H/z.txt 30 > $L.30;; esac; }
export -f job; export H O; printf '%s\n' wa xa da fa ca xc dc fc cc xb fb cb | xargs -P $J -I{} bash -c 'J1={}; job {}'
for x in a b c; do
 echo "strip $x"; grep "XPAIR:" $O/x$x.log | tee $O/r; grep -qE "crossings y [1-9].*partners for all s [1-9].*undecided 0, roots only by rounding [0-9]*, in no place 0, not joined 0" $O/r || { echo "FAILED partners"; bad=1; }
 grep "FCHK:" $O/f$x.log | tee $O/r; grep -q "no place 0, place not joined to v 0,.* wrong 0,.* bound too low 0" $O/r || { echo "FAILED random points"; bad=1; }
 tail -n 1 $O/c$x.log.1 | tee $O/r; grep -qE "COUNT: [1-9][0-9]* places v, wrong 0," $O/r || { echo "FAILED second count"; bad=1; }
done
python3 $H/tests/couple.py | tail -n 1 | tee $O/r; grep -q "wrong 0$" $O/r || bad=1
grep "crossings 177 and 152, same side" $O/wa.log | tee $O/r; grep -q "impossible {0,1,4} {0,2,4}$" $O/r || { echo "FAILED couple"; bad=1; }   # points of A are numbered 0,c,-c,1,-1
echo "damaged versions"; for x in a c; do grep "XPAIR:" $O/d$x.log | tee $O/r; grep -qE "not joined [1-9]" $O/r || { echo "damage not noticed"; bad=1; }; done
tail -n 1 $O/cc.log.30 | tee $O/r; grep -qE "wrong [1-9]" $O/r || { echo "lowered count not noticed"; bad=1; }
# Section 5, middle part (k/ke2.h)
g++ -O2 -march=x86-64-v3 -ffp-contract=off -std=gnu++17 -w $H/tests/near.cpp -o $O/near -lquadmath || exit 1
nr(){ $O/near 1 $1 -1 $H/k/caps.txt | tail -n 1 | tee $O/r; }; ng="partners [1-9][0-9]* missed 0 ; compatible couples [1-9][0-9]* wrongly separated 0 ; real sets [1-9].* bound below them 0$"
echo "middle part"; nr 4000; grep -q "$ng" $O/r || { echo "FAILED middle part"; bad=1; }
for k in 2 3; do SK=$k nr 800; grep -q "$ng" $O/r && { echo "damage $k not noticed"; bad=1; }; done
# Lemma 8 (spot) and Section 6 (pl): couples of two candidates with |ab| = s; Section 6 (disc): boxes left out; Section 5: the charts cover the plane; the scripts count a crash, an empty list of boxes, a time limit or a missing run as open
echo "repairs"; for t in f1 f3 f4 f6; do g++ -O2 -march=x86-64-v3 -ffp-contract=off -std=gnu++17 -w -I$H/k $H/tests/$t.cpp -o $O/$t -lquadmath || exit 1; $O/$t | tail -n 1 | tee $O/r; grep -qE " (excluded|separated|named places) 0$" $O/r || { echo "FAILED $t"; bad=1; }; done
python3 $H/tests/f5.py | tail -n 1 | tee $O/r; grep -q "all checks hold" $O/r || { echo "FAILED f5"; bad=1; }
python3 $H/tests/cover.py $H/k | tail -n 1 | tee $O/r; grep -q "uncovered 0, other faults 0$" $O/r || { echo "FAILED coverage"; bad=1; }
bash $H/tests/open.sh $O/open | tail -n 1 | tee $O/r; grep -q "^OPEN TEST PASSED$" $O/r || { echo "FAILED open parts"; bad=1; }
[ $bad = 0 ] && echo "TESTS PASSED" || { echo "TESTS FAILED"; exit 1; }

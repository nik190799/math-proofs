#!/bin/bash
# run_tests.sh WORK LOGS [J]: tests of the programs by brute force, and damaged versions, which must be caught. WORK: new folder on a local disk. LOGS: folder OUTDIR/logs of a finished run of run.sh (its live places are used).
# The sets that are finished in LOGS are used; tests that need {0,1,2,3,4} or a set with paid lines are left out if it is not there. Last line "TESTS PASSED" (exit 0) or "TESTS FAILED" (exit 1). J: number of tests at the same time (default 1). At least one of the sets 02346, 01245 must be finished.
D=$(cd "$(dirname "$0")" && pwd); S=$D/../src; mkdir -p "$1" || exit 1; W=$(cd "$1" && pwd); L=$(cd "$2" && pwd) || exit 1; bad=0; JT=${3:-1}; export PYTHONDONTWRITEBYTECODE=1
F="-O3 -ffp-contract=off -fno-fast-math -w -I $S -I $D"; grep -q avx2 /proc/cpuinfo && F="$F -march=x86-64-v3"; CXX=${CXX:-g++}
ALL="02458 01247 01236 01245 01235 02346 01234"; DONE=""; for s in $ALL; do grep -q '^ELIM A' $L/X.$s 2>/dev/null && DONE="$DONE $s"; done; echo "finished sets:$DONE"; [ -n "$DONE" ] || exit 1
sp(){ echo $1 | sed 's/./& /g'; }
# a test runs in the background, at most JT processes together; its line goes to a file of its own, and all lines are printed in order by flush
NT=0; rm -rf $W/res; mkdir -p $W/res; slot(){ while [ $(jobs -rp | wc -l) -ge $JT ]; do wait -n; done; }
flush(){ wait; cat $W/res/*.line 2>/dev/null; grep -qE '^(FAILED|NOT CAUGHT)' $W/res/*.line && bad=1; [ $(ls $W/res | grep -c line) = $NT ] || { echo "FAILED: a test has no result"; bad=1; }; }
start(){ slot; NT=$((NT+1)); R=$W/res/$(printf %03d $NT); }
pass(){ local n=$1; shift; start; ( if "$@" > $R.out 2>&1; then echo "ok: $n: $(tail -1 $R.out | cut -c1-330)"; else echo "FAILED: $n: $(tail -2 $R.out)"; fi > $R.line ) & }
fail(){ local n=$1; shift; start; ( "$@" > $R.out 2>&1; if [ $? = 1 ]; then echo "caught: $n"; else echo "NOT CAUGHT: $n"; fi > $R.line ) & }
bld(){ slot; $CXX $F $3 $2 -o $W/$1 || exit 1; }
# copy of the sources in which one piece of text is replaced (spaces do not matter)
dam(){ slot; rm -rf $W/$1; mkdir -p $W/$1; cp $S/*.h $S/*.cpp $D/*.cpp $D/*.h $W/$1/; python3 - $W/$1/$2 "$3" "$4" <<'P' || { echo "pattern not found: $1"; exit 1; }
import sys,re
f,a,b=sys.argv[1:];t=open(f).read();r=r'\s*'.join(re.escape(c) for c in re.sub(r'\s','',a))
if len(re.findall(r,t))<1:sys.exit(1)
open(f,'w').write(re.sub(r,lambda m:b,t,count=1))
P
}
# 1. places, classes, cells of curves (core.h, special.cpp)
bld places $D/places.cpp; for s in $ALL; do pass "places $s" $W/places 60 $(sp $s); done
d1(){ dam $1 $2 "$3" "$4"; $CXX -O2 -ffp-contract=off -w $W/$1/places.cpp -o $W/$1/t || exit 1; fail "places, $1" $W/$1/t 90 0 1 2 4 7; }
d1 one_place_in_20_lost core.h 'v.push_back(q);}}if(bw<0' 'static int zz=0;if(++zz%20)v.push_back(q);}}if(bw<0'
d1 distance_between_two_points_forgotten core.h 'if((bd&v)||(bl&t.m)||' 'if('
d1 mirror_images_forgotten core.h '&&hit(AXM))return false;' ')return true;'
d1 common_error_terms_kept special.cpp 'f(q.y.x);f(q.y.y);for(int i=0;i<NB;i++)f(q.d[i]);' ''
d1 rule_for_one_curve_used_for_two special.cpp 'if(ca<0||ca!=cb)return' 'if(false)return'
d1 circle_through_y_costs_18 core.h 'if(o==cs[a].i)in+=1;' 'if(o==cs[a].i)in+=2;'
# 2. charts with the limit (charts.h)
bld cost $D/cost.cpp; for s in $ALL; do pass "cost of paid curves $s" $W/cost 1 $(sp $s); done
dam circle_costs_18_charts charts.h 'if(o==cs[a].i)in+=1;' 'if(o==cs[a].i)in+=2;'; $CXX -O2 -ffp-contract=off -w $W/circle_costs_18_charts/cost.cpp -o $W/cost2 || exit 1; fail "cost, circle through y costs 18" $W/cost2 1 0 1 2 3 4
ch(){ local r=$(env YM=1e-7 SR=2 $1 chk $2 $3 $4 $5 $6 $7 | tail -1); echo "$r"; echo "$r" | grep -q " missing 0 .*incompatible 0$"; }; export -f ch
bld charts $S/charts.cpp; for s in $ALL; do for c in "5 0.0005 0.0039 0.002 10" "0 0 0.25 0.005 8" "2 0.02 0.25 0.01 8"; do pass "charts $s $c" ch $W/charts $c "$(sp $s)"; done; done
d2(){ dam $1 charts.h "$2" "$3"; $CXX $F $W/$1/charts.cpp -o $W/$1/t || exit 1; fail "charts, $1" ch $W/$1/t 5 0.0005 0.0039 0.001 12 "0 1 2 4 5"; }
d2 boxes_of_two_solutions_mixed 'if(wd[0]+wd[1]<wc[0]+wc[1])dirU[0]=dirU[1]=true;' 'dirU[0]=true;'
# 3. elimination: bases with 2 and 3 further points, real sets, paid circles, groups, splitting
bld base $D/base.cpp; bld base1 $D/base.cpp "-DDAMAGE=1"; bld real $D/real.cpp; bld real2 $D/real.cpp "-DDAMAGE=2 -DDAMAGEV=5"; bld real3 $D/real.cpp "-DDAMAGE=3 -DDAMAGEV=5"
for s in $DONE; do pass "base with 2 points $s" $W/base $L/T.$s 100 5 2; pass "base with 3 points $s" $W/base $L/T.$s 100 6 3; pass "real sets $s" $W/real $L/T.$s 100 7; done
any(){ for s in $DONE; do "$@" $s; [ $? = 1 ] && return 1; done; return 0; }; x1(){ $W/base1 $L/T.$1 1000 5 2; }; x2(){ $W/real2 $L/T.$1 40 7; }; x3(){ $W/real3 $L/T.$1 40 7; }
dam crossings elim.cpp 'if(SCV[s].t)exactEq(t,q);' 'exactEq(t,q);'; for x in base real; do $CXX $F $W/crossings/$x.cpp -o $W/${x}X || exit 1; done   # -I: the changed elim.cpp lies next to the test
x4(){ $W/baseX $L/T.$1 100 5 2; }; x5(){ $W/realX $L/T.$1 100 7; }; case "$DONE" in *0123*|*01245*|*02346*) fail "crossings on paid lines lost (places)" any x4; fail "crossings on paid lines lost (real sets)" any x5;; esac   # the other two sets have no paid line
fail "possibly equal distances used as different" any x1; fail "places removed too early" any x2; fail "one place in 5 lost" any x3
# 4. lemmas near l, orders of distances, far points
for s in $ALL; do pass "near l $s" python3 $D/near_test.py $s 1 20; done; fail "caps near l lowered by 1" python3 $D/near_test.py 01234 1 10 1
for s in $DONE; do pass "orders $s" python3 $D/order_test.py given $L/NX.$s $L/M.$s $L/T.$s 1 300; done; set -- $DONE; fail "orders, statements that are not claimed" env DAMAGE=1 python3 $D/order_test.py given $L/NX.$1 $L/M.$1 $L/T.$1 1 200
$CXX -O2 -w $D/far.cpp -lquadmath -o $W/far || exit 1
for s in $ALL; do c=$(cd $S; python3 -c "import cones;A=[int(x) for x in '$s'];c=cones.fams01234(A) if A==[0,1,2,3,4] else cones.total(A,127);print(c if type(c)==int else max(c['0']+c['60'],c['30']+c['90']))"); pass "far points $s" $W/far $s 40 $c; done
# 5. {0,1,2,3,4}: paid circles, groups, splitting, last step
s=01234; if [ -f $L/Z.$s ] && grep -q '^ELIM A' $L/X.$s; then
  bld paid $D/paid.cpp; bld paidW $D/paid.cpp "-DDAMAGE_W"; bld groups $D/groups.cpp; bld groups2 $D/groups.cpp "-DDAMAGE_P=2"; pass "paid circles" $W/paid $L/T.$s $L/NX.$s 300 5; fail "a place outside the cut pieces" $W/paidW $L/T.$s $L/NX.$s 40 5
  pass "groups on paid circles" $W/groups $L/T.$s $L/NX.$s 200 5; fail "bound for groups lowered by 2" $W/groups2 $L/T.$s $L/NX.$s 200 5
  bld elim $S/elim.cpp; bld elim2 $S/elim.cpp "-DDSPL=2"; sp1(){ TSPLIT=1 $1 $L/T.$s 129 $L/NX.$s $L/X.$s | grep -E 'SPLIT:|TSPLIT' | tail -1 > $R.sp; cat $R.sp; grep -q ', 0 lost' $R.sp; }   # the splits of the log are repeated: no point of a place may be lost
  pass "splitting" sp1 $W/elim; fail "one half of a split place lost" sp1 $W/elim2
  P=$L/../tmp/lat; [ -f $P.F ] && { pass "Lemma 22" python3 $D/order_test.py last $P.el $P.F 1 400; fail "Lemma 22, sets that are not claimed" env DAMAGE=1 python3 $D/order_test.py last $P.el $P.F 1 200; }
fi
pass "Lemma 21" python3 $D/lattice_test.py 1 60; fail "Lemma 21, one type forgotten" python3 $D/lattice_test.py 1 20 c2
bld solve $S/solve.cpp; pass "integer search" python3 $D/solve_test.py $W/solve $W 200
# 6. bookkeeping
flush
set -- $DONE; bash $D/bookkeeping.sh $W $L $1 || bad=1
[ $bad = 0 ] && { echo "TESTS PASSED"; exit 0; }; echo "TESTS FAILED"; exit 1

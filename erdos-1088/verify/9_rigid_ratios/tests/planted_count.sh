#!/bin/sh
# planted_count.sh WORK: errors planted in the final count of all_points.cpp; 20000 lists each. Exit status 0 iff the unchanged program is never too small and every error not marked (weak) is noticed.
# (weak): the use of a joint bound with three axis points is harmless; the three other marked errors are noticed in few lists or none.
W=$1; cd "$(dirname "$0")" || exit 1; T=$PWD/../third; bad=0
run(){ n=$1; shift; python3 count_source.py "$W/p.cpp" "$@" || { bad=1; return; }; g++ -O2 -march=native -frounding-math -w -I"$T" -DAP="\"$W/p.cpp\"" -o "$W/p" count_test.cpp || { bad=1; return; }
 o=$("$W/p" 1 20000 ${B:-4}); e=$?; echo "$n: $([ $e = 0 ] && echo 'no list too small' || echo NOTICED) | $o"
 case $n in unchanged) [ $e = 0 ] || bad=1;; *weak*) ;; *) [ $e = 0 ] && bad=1;; esac; }
run unchanged
run "JC: cuts of all pairs added (weak)" 'cut=max(cut,d); if=>cut+=d; if'
run "JC: used with 3 axis points (weak)" 'if(ax<=2)for(auto&jc:JC)=>for(auto&jc:JC)'
run "JC: bound one too small" 'JC.push_back({i,j,W});=>JC.push_back({i,j,W-1});'
run "JC: cut also if only one cluster chosen" 'if(wi&&wj&&d>0)=>if((wi||wj)&&d+1>0)'
run "JC: outer cut if one cluster is outside (weak)" 'if(oi&&oj)cutO=>if(oi||oj)cutO'
run "JC: inner cut if one cluster is inside (weak)" 'if(!oi&&!oj)cutI=>if(!oi||!oj)cutI'
run "JC: weight copy ignored (full weights)" 'int W=FW[i][j];=>int W=FW[i][j]-(v0[i].w>1);'
run "27(a): 3 instead of 4" 'atoi(getenv("WN")):4;=>atoi(getenv("WN")):3;'
run "27(d): 3 from 1.0138" 'int A=(tl_>=1.0239308&&!NOTHREE?3:4)=>int A=(tl_>=1.0138&&!NOTHREE?3:4)'
run "27(c): 4 far points" 'min(5,ot+a2-m-cutO)=>min(4,ot+a2-m-cutO)'
run "27(f) at p0,p3 instead of p1,p2" 'for(int k:{2,3})=>for(int k:{1,4})'
run "27(f) for all t" 'if(!nearE)return false; for(int k:{2,3})=>for(int k:{2,3})'
run "27(f) radius .6" '.1299)return true=>.6)return true'
run "27(b) for all t" 'if(int e=nearE?nearEnd(v[c]):0)=>if(int e=nearEnd(v[c]))'
run "27(b) radius .3" '.1299)return k==1?1:2;=>.3)return k==1?1:2;'
run "27(b) p0 and p3 share one point" 'return k==1?1:2;=>return 1;'
[ $bad = 0 ] && echo "RESULT as expected" || echo "RESULT NOT AS EXPECTED"; exit $bad

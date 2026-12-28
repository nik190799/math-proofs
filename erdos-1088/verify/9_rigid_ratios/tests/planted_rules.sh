#!/bin/sh
# planted_rules.sh WORK [SETS NEAR]: rules_test.cpp on true tame sets with the unchanged program and with planted errors. SETS (default sets.txt: 200 sets, a random choice from tame_sets.py) and
# NEAR (default near.txt: 120 sets with points near O, made like sets_near_centre.py). Exit status 0 iff nothing is wrong with the unchanged program and every planted error is noticed.
# Errors in the rules for the fourth point near O, for Lemma 27(f), for the radius .13 of Lemma 27(b) and for far points of the axis cannot be noticed by these sets.
cd "$(dirname "$0")" || exit 1; W=$1; S=${2:-sets.txt}; N=${3:-near.txt}; T=$PWD/../third; bad=0
r(){ n=$1; shift; python3 - "$T/all_points.cpp" "$W/q.cpp" "$@" <<'P' || { bad=1; return; }
import sys
f,o=sys.argv[1:3]; s=open(f).read()
for x in sys.argv[3:]:
    a,b=x.split('=>'); assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
open(o,'w').write(s)
P
 g++ -O2 -march=native -frounding-math -w -I"$T" -DAP="\"$W/q.cpp\"" -o "$W/q" rules_test.cpp || { bad=1; return; }; z=0
 for f in "$S" "$N"; do o=$("$W/q" "$f"); e=$?; [ $e = 0 ] || z=1; echo "$n | $o"; done
 if [ "$n" = unchanged ]; then [ $z = 0 ] || bad=1; else [ $z = 1 ] && echo "   noticed" || { echo "   NOT NOTICED"; bad=1; }; fi; }
r unchanged
r "joint bound of two clusters taken as 1" "int W=weight(u);=>int W=1;"
r "joint bound from the disc on the axis alone" "Q u; if(!hullq(v0[i],v0[j],u)||u.r>.1)continue;=>Q u=v0[i];"
r "at most 2 points near O" "int A=(tl_>=1.0239308&&!NOTHREE?3:4)+s+a2-cut=>int A=2+s+a2-cut" 'atoi(getenv("WN")):4;=>atoi(getenv("WN")):2;'
r "Lemma 27(b) without the condition t >= 1.0138" "if(int e=nearE?nearEnd(v[c]):0)=>if(int e=nearEnd(v[c]))"
r "Lemma 27(e) with weight 1 for all t" "int w=(TT[3]==3&&l>=.51&&h<=.535)?3:4;=>int w=1;"
[ $bad = 0 ] && echo "RESULT as expected" || echo "RESULT NOT AS EXPECTED"; exit $bad

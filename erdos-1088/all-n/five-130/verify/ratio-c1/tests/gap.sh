#!/bin/bash
# tests/gap.sh WORKDIR: recognition of identities in the programs sweep and far. Every comparison of two quantities at the sample points is recorded (largest difference at the points). Accepted ones must be below 1e-26, refused ones above 1e-20. Runs the units Kmid and Kfar (about 6 minutes).
H=$(cd "$(dirname "$0")/.."; pwd); mkdir -p "$1"; W=$(cd "$1"; pwd); rm -rf $W/*; mkdir -p $W/src; cp $H/k/* $W/src
python3 - $W/src <<'P' || exit 1
import sys,re
d=sys.argv[1]+'/'
t=open(d+'qs.h').read()
t+='''
static double gA=0,gR=1e9;static long gN[2];struct GP{~GP(){fprintf(stderr,"GAP accepted %ld max %.3g refused %ld min %.3g\\n",gN[0],gA,gN[1],gR);}};static GP gp_;
static inline void grec(double w){if(!(w==w))return;if(w<QT){gN[0]++;if(w>gA)gA=w;}else{gN[1]++;if(w<gR)gR=w;}}
static inline bool gq(int j,int n,double x){static double w=0;static bool nan=false;if(!j)w=0,nan=false;if(!(x==x))nan=true;if(x>w)w=x;if(j==n-1&&!nan)grec(w);return x<QT;}
'''
open(d+'qs.h','w').write(t)
t=open(d+'ke2.h').read()
t,n=re.subn(r'for\(int j=0;j<NS;j\+\+\)if\(!\(fabsq\(a\[j\*st\]-b\[j\*st\]\)<QT\)\)return false;return true;','bool r=true;for(int j=0;j<NS;j++)r&=gq(j,NS,fabsq(a[j*st]-b[j*st]));return r;',t);assert n==1
t,n=re.subn(r'&=(fabsq\([^;]*?\))<QT',r'&=gq(j,NS,\1)',t);assert n>=5,n
open(d+'ke2.h','w').write(t)
t=open(d+'kf6.h').read();a='for(int i=0;i<NS;i++)if(!(fabsq(a.S[i]-b.S[i])<QT))return false;return true;';assert t.count(a)==1
open(d+'kf6.h','w').write(t.replace(a,'bool r=true;for(int i=0;i<NS;i++)r&=gq(i,NS,fabsq(a.S[i]-b.S[i]));return r;'))
P
for x in "sweep sw2" "far kf6"; do set -- $x; g++ -O2 -march=x86-64-v3 -ffp-contract=off -w -std=gnu++17 -I$W/src $W/src/$2.cpp -o $W/$1 -lquadmath || exit 1; done
bad=0; for u in mid far; do bash $H/k/part.sh $u $W $W/w$u > $W/$u.log 2>&1; x=$(grep -rh '^GAP' $W/$u.log $W/w$u | awk '{n++;N+=$3;M+=$7;if($5+0>A)A=$5+0;if(R==""||$9+0<R)R=$9+0}END{printf "runs %d accepted %d max %.3g refused %d min %.3g %s",n,N,A,M,R,(n>3&&N>0&&A<1e-26&&R>1e-20)?"apart":"NOT apart"}'); echo "identities $u: $x, $(tail -n 1 $W/$u.log)"; [[ "$x" == *" apart" ]] && grep -q "^RESULT closed" $W/$u.log || bad=1; done
[ $bad = 0 ] && echo "GAP TEST PASSED" || { echo "GAP TEST FAILED"; exit 1; }

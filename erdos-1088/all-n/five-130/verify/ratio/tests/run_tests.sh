#!/bin/bash
# run_tests.sh [WORKDIR] : brute-force tests of the programs and of damaged versions. Every line ends with "ok" or "FAILED"; last line "TESTS: ..." and exit code 0 if all are ok. One process, about 14 minutes of processor time. env PART="E V K I C" : only these parts (E places and couples, V Lemma 10, K nonspecial points, I recognition of identities, C the count).
T=$(cd "$(dirname "$0")"; pwd); W=${1:-$(mktemp -d)}; mkdir -p $W; cd $W || exit 2; bad=0; n=0; G="g++ -O2 -march=x86-64-v3 -ffp-contract=off -std=gnu++17 -w -I$T/../src -I$T"
b(){ [ -x ./$1 ] || $G $T/${2:-$1}.cpp -o $1 -lquadmath || exit 2; }; [ -x ./special ] || $G -DBSN=10240 $T/../src/special.cpp -o special -lquadmath || exit 2
# for the strips that are one number (SIDE=0) the random points are taken at this number itself, computed with 113 bits
[ -x ./special0 ] || { mkdir -p s0; cp $T/../src/*.h $T/../src/special.cpp s0/; sed -i 's/QF sv=a>0?/QF sv=GS==0?(AC[2]?(sqrtq((QF)AC[1]*AC[1]-4*(QF)AC[0]*AC[2])-AC[1])\/(2*AC[2]):-(QF)AC[0]\/AC[1]):a>0?/' s0/check_e.h; grep -q 'GS==0' s0/check_e.h && $G -DBSN=10240 s0/special.cpp -I s0 -o special0 -lquadmath || exit 2; }
say(){ n=$((n+1)); [ "$2" = ok ] || bad=$((bad+1)); echo "$1 : $2"; }
# need TEXT EXPRESSION OUTPUT : the output must match; deny : it must not match (damaged versions, missing units)
need(){ if grep -Eq -- "$2" <<< "$3"; then say "$1" ok; else say "$1" FAILED; fi; echo "$3" | tail -n 2 | tr -s ' ' | cut -c1-420 | sed 's/^/     /'; }
deny(){ if [ -n "$3" ] && ! grep -Eq -- "$2" <<< "$3"; then say "$1" ok; else say "$1" FAILED; fi; echo "$3" | tail -n 2 | tr -s ' ' | cut -c1-420 | sed 's/^/     /'; }
ed(){ python3 - "$1" > $1.e <<'P'
import sys
n=sys.argv[1];(p,q),(u,v)={'Z0':((0,1),(1,0)),'Z1':((1,-1),(1,0)),'Zhp':((1,1),(2,0)),'Zhm':((1,-1),(2,0)),'Ztp':((1,1),(3,0)),'Ztm':((1,-1),(3,0))}[n];print(n,'0 0 0',p,q,0,-p,-q,0,u,v,0,-u,-v,0)
P
}
for h in Z0 Z1 Zhp Zhm Ztp Ztm; do ed $h; done
part(){ [[ " ${PART:-E V K I C} " == *" $1 "* ]]; }
if part E; then
echo "== special points, places and couples (Lemmas 1 to 7): random points of special curves, all partners, definition in 113 bits"
c(){ rm -f o; env ROOT="${RT:--1 4 1}" BL=99999 XR=9 V=0 RR=0 DP=0 WS=1 S0=$2 S1=$3 CHK=$4 $5 ${B:-./special} $1.e o 1000 $1 2>&1 | grep "CHECK\|SIGN" | tail -n 1; }
good='points [1-9][0-9]*, not covered 0, .*wrong 0; cliques [0-9]+ lost 0; .*extra-point couples [0-9]+ wrong 0'
while read h a b e; do need "E $h $a $b $e" "$good" "$(c $h $a $b 20 "$e")"; done <<'L'
Zhp .3 .31
Zhp .2360679 .251 SIDE=1
Zhp .22 .236068 SIDE=-1
Z1 .1 .11
Z0 .1 .11
Zhm .01 .02
Ztm .1 .12
Ztp 0 .0001 THR2=5e-3
Zhp 0 .0001 THR2=5e-3
L
for s in 1 2 3 4 5 7 8; do deny "E damaged $s is noticed" "$good" "$(c Ztp .1 .12 15 SAB=$s)"; done
B=./special0; need "G Zhp (sqrt(5)-1)/2, s=root" "$good" "$(c Zhp .2360679774 .2360679776 20 SIDE=0)"; RT="-1 3 0"; need "G Zhp 2/3, s=root" "$good" "$(c Zhp .33333333333 .33333333334 20 SIDE=0)"; RT="-1 4 0"; need "G Z0 1/4, s=root" "$good" "$(c Z0 .24999999999 .25000000001 20 SIDE=0)"; B=; RT="-1 3 0"; need "W Zhp 2/3, s>root" "$good" "$(c Zhp .33333333333 .3338 20 SIDE=1)"; RT="-1 4 0"; need "G Z0 1/4, s<root" "$good" "$(c Z0 .245 .25000000001 20 SIDE=-1)"; need "G Z0 1/4, s>root" "$good" "$(c Z0 .24999999999 .2523 20 SIDE=1)"; RT=
deny "G, damaged sign is noticed" "$good" "$(SABS=1 c Zhp .22 .236068 20 SIDE=-1)"
fi; if part V; then
echo "== special points, one step of Lemma 10: random place v, all partners and couples of partners, real sets"
v(){ rm -f o; env ROOT="-1 3 0" DONE2=/dev/null NEAR=1 COLL=1 LO=0 DP=0 DPB=2 ML=0 XR=3 XR2=9 RR=8 BL=99999 RM=12 XR0=0 WS=1 V=1 S0=$2 S1=$3 CAP=101 V0=2 V1=2 T0Z=.055 MONB=.11 SN=.11 PS=0 FREE=1 KT=9 FIXV=1 NC=28 NN=2 NZ=4 RV=2 DV=4 FA=3 V1Z=3 FCHK=$4 CHKV=1 FTL=${FTL:-10} SEED=3 $5 ./special $1.e o 100000 $1 2>&1 | grep FCHK | tail -n 2 | tr '\n' ' '; }
g2='lines with far partners [0-9]+, more than allowed 0; count test: graph cliques [0-9]+ lost 0, real sets [0-9]+ lost 0 .*with far points [0-9]+ lost 0 .*no place 0, place not joined to v 0, .*wrong 0,'
while read h a b e; do need "V $h $a $b" "$g2" "$(v $h $a $b 12 "${e:-V1=2}")"; done <<'L'
Z0 0 .00025
Z0 .015625 .031251
Zhp 0 .00025
Zhm .000244 .000977
Ztp .000976 .003907
Ztm 0 .00025
Zhp .33333333333 .3338 SIDE=1
Zhp .3329 .33333333334 SIDE=-1
Z1 .0319 .0461 V1=1.5
L
for s in SAB=1 SAB=2 SAB=6 SAB=21 SAB=22 SAB=23 SABF=1; do deny "V damaged $s is noticed" "$g2" "$(v Z0 0 .00025 12 $s)"; done
# the step for far parts must look at far points on both sides of l: SAB=24 looks at one side only
for h in Z0 Zhp; do deny "V $h, far parts on one side only is noticed" 'with far points [0-9]+ lost 0 ' "$(v $h 0 .00025 12 SAB=24)"; done
fi; if part K; then
echo "== nonspecial points, c >= .00465 (Section 7)"; b mid; b far
mm(){ env $5 ./mid $1 $2 $3 $4 .003 4 $6 $7 | tail -n 3 | tr '\n' ' '; }
ok0='boundG below the set: 0 of [1-9].*finalBound below .*: 0 of .*separated 0;.* missing 0 .*wrongly separated 0'
need "mid, c in (.1,.9)" "$ok0" "$(mm 0 3000 .1 .9 A=1 1)"; need "mid, c near 1/2" "$ok0" "$(mm 0 1500 .49 .51 A=1 2)"; need "mid, patterns" "$ok0" "$(mm 0 1500 .02 .9 PAT=1 3)"; need "mid, c near 1" "$ok0" "$(mm 1 1500 .032 .06 A=1 4)"
deny "mid damaged 1 is noticed" "$ok0" "$(mm 0 1500 .1 .9 A=1 1 1)"; deny "mid damaged 2 is noticed" "$ok0" "$(mm 0 1500 .1 .9 PAT=1 1 2)"; deny "mid, damaged count is noticed" "$ok0" "$(mm 0 1500 .1 .9 A=1 1 6)"
ok1='separated 0;.* missing 0 .*wrongly separated 0'
need "far, chart 1" "$ok1" "$(./far 0 2000 .05 .9 .002 4 1 0 0 1.37 .25 | tail -n 1)"; need "far, chart 2" "$ok1" "$(./far 1 2000 .05 .9 .002 4 1 0 0 4 .26 | tail -n 1)"; need "far, chart 3" "$ok1" "$(./far 2 2000 .05 .9 .002 4 1 0 0 .25 .2 | tail -n 1)"
deny "far damaged 1 is noticed" "$ok1" "$(./far 0 1500 .05 .9 .002 4 1 1 0 1.37 .25 | tail -n 1)"
echo "== nonspecial points, c <= .00471 (Section 9)"; for p in near0 far0 cluster0 cone1 cone2 patch pairs clique; do b $p; done
g3='missed 0 ; .*separated 0( ;.*below them 0)?$'
need near0 "$g3" "$(./near0 1 2500 | tail -n 1)"; need far0 "$g3" "$(./far0 1 1500 | tail -n 1)"; need cluster0 "$g3" "$(./cluster0 1 3000 | tail -n 1)"
g4='missed 0 ; .*wrongly separated 0 ; true couples as states of a third point [1-9][0-9]* \(by edges only [1-9][0-9]*\) separated 0$'
need cone1 "$g4" "$(./cone1 1 2500 | tail -n 1)"; need cone2 "$g4" "$(./cone2 1 2000 | tail -n 1)"
for p in cone1 cone2; do for d in 5 10; do deny "$p damaged $d is noticed" "$g4" "$(./$p 1 800 $d | tail -n 1)"; done; done
need patch1 'lost 0; true couples .* denied 0' "$(./patch 0 20000 .2 5 | tail -n 1)"; need patch2 'lost 0; true couples .* denied 0' "$(./patch 1 20000 .2 5 | tail -n 1)"
need "pairs (Lemma 15)" 'other 0$' "$(./pairs 3000000 | tail -n 1)"; need clique 'existing set denied 0, larger set claimed 0' "$(./clique 1 1000 | tail -n 1)"
deny "clique damaged is noticed" 'existing set denied 0,' "$(SAB=1 ./clique 1 500 | tail -n 1)"; deny "patch damaged is noticed" 'lost 0;' "$(./patch 0 20000 .01 .3 1 | tail -n 1)"
fi; if part I; then
echo "== recognition of identities in S2 and S3: for every comparison the largest difference at the four points; accepted ones must be below 1e-26, refused ones above 1e-20"
mkdir -p gap; cp $T/../src/*.h $T/../src/*.cpp gap/; python3 - gap <<'P'
import sys,re
for f in('ke.h','kt2.h','k0.h'):
    p=sys.argv[1]+'/'+f;t=open(p).read();a='static inline bool same(const QF*a,const QF*b,int st){';assert t.count(a)==1
    t=t.replace(a,'static double gA=0,gR=1e9,gW=0;static bool gNan=false;static long gN[2];struct GP{~GP(){fprintf(stderr,"GAP accepted %ld max %.3g refused %ld min %.3g\\n",gN[0],gA,gN[1],gR);}};static GP gp_;\nstatic inline bool gq(int j,double d){if(!j)gW=0,gNan=false;if(!(d==d))gNan=true;if(d>gW)gW=d;if(j==NS-1&&!gNan){if(gW<QT){gN[0]++;if(gW>gA)gA=gW;}else{gN[1]++;if(gW<gR)gR=gW;}}return d<QT;}\nstatic inline bool same(const QF*a,const QF*b,int st){for(int j=0;j<NS;j++)gq(j,fabsq(a[j*st]-b[j*st]));')
    t,n=re.subn(r'q&=fabsq\((.*?)\)<QT',r'q&=gq(j,fabsq(\1))',t);assert n>=2
    open(p,'w').write(t)
P
for p in k0sw sw ktsw2; do $G gap/$p.cpp -I gap -o gap/$p -lquadmath || exit 2; done; for p in vmp loc locp vm vm2; do ln -sf "$(command -v true)" gap/$p; done
for s in S2 S3; do mkdir -p gap/$s; (cd gap/$s; W=.. bash $T/../small.sh $s > log 2>&1); x=$(grep '^GAP' gap/$s/log gap/$s/out.txt -h | sort -u | awk '{a=$5+0;r=$9+0;n++;N+=$3;M+=$7;if(a>A)A=a;if(R==""||r<R)R=r}END{printf "runs %d accepted %d max %.3g refused %d min %.3g %s",n,N,A,M,R,(n>3&&A>0&&A<1e-26&&R>1e-20)?"apart":"NOT apart"}'); need "identities $s" '[0-9] apart$' "$x"; done
fi; if part C; then
echo "== the count"; python3 $T/../units.py > u; sed 's/$/ | closed X | /' u > r; need "all units closed" '^CLOSED: ' "$(python3 $T/../cover.py r u X)"
for k in 'G Zhp .2360679774' 'G Z0 .245' 'W Zhp .3329' 'E Zhp 0.296' 'M 0 0.30 ' 'V Ztm 0 ' 'S2' 'L 0'; do grep -v "^$k" r > r1; deny "without $k" '^CLOSED: ' "$(python3 $T/../cover.py r1 u X | tail -n 2)"; done
grep -v '^G Zhp .2360679774' u > u1; deny "list without the unit at (sqrt(5)-1)/2" '^CLOSED: ' "$(grep -v '^G Zhp .2360679774' r > r2; python3 $T/../cover.py r2 u1 X | tail -n 2)"
fi
echo "TESTS: $((n-bad)) of $n ok"; [ $bad = 0 ]

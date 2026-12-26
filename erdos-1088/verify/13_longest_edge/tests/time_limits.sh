#!/bin/bash
# time_limits.sh SOURCE OUT: replay.cpp with a clock that runs out after a chosen number of calls (every place of the program where time can be cut), and random node limits
python3 -I - "$1" "$2.cpp" <<'P'
import sys
t=open(sys.argv[1]).read(); a='static double now() { return clock() / (double)CLOCKS_PER_SEC; }'
assert t.count(a)==1; open(sys.argv[2],'w').write(t.replace(a,'long CALLS=0,CUT=1L<<60; static double now() { return ++CALLS > CUT ? 1e9 : 0; }'))
P
python3 -I - "$(dirname "$0")/replay.cpp" "$2_r.cpp" <<'P'
import sys
t=open(sys.argv[1]).read()
def r(a,b):
    global t; assert t.count(a)==1,a; t=t.replace(a,b)
r('if(now()>atof(av[2]))goto end;','if(clock()/1e6>atof(av[2]))goto end;'); r('int t=0;t<3','int t=1;t<3'); r('OWN=o;','OWN=o;CALLS=0;')
r('cl|=closed(b,m,lim);','CUT=8192;cl|=closed(b,m,1.);long N=min(CALLS,8192L);for(int z=0;z<60;z++){CALLS=0;CUT=max(1L,N-(long)(g()%(1+N/(1+z%6*3))));cl|=closed(b,m,1.);cuts++;}'); r('int bad=0,n=0;','int bad=0,n=0;long cuts=0;'); r('puts("");}','printf(" cuts %ld",cuts);puts("");}')
r('double lim=ac>2?pow(10,-(double)(g()%300)/100):.25;','')
open(sys.argv[2],'w').write(t)
P
g++ -fpermissive -O2 -march=native -w -DSRC="\"$2.cpp\"" -o "$2" "$2_r.cpp"

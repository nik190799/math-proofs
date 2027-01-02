# small.sh S1|S2|S3 : nonspecial points for 0<c<=.00471 (called by one.sh; W = folder of the programs). Last line "ALL AS EXPECTED" if every statement used in section 9 of the chapter came out.
p=$W; part=$1; exec 2>&1
case $1 in
S1) # near pairs, patches, states near (1/2,0)
 for m in "0 1" ".5 1" ".5 -1"; do set -- $m; echo "# stratum $1 side $2"; STRAT=$1 SGN=$2 KX=.1 $p/vmp 0 .25 .03 .003 .1; done; echo "# plain"; $p/vmp .56 100 .1 .002 .1; $p/vmp .04 .46 .05 .002 .1; $p/vmp .54 .57 .05 .002 .1
 echo "# four"; HM=.19 HX=5.5 $p/loc 0 .00471 12 4 .0005; HM=4 $p/loc 0 .00471 12 4 .0005; $p/loc 1 .00471 12 4 .01
 echo "# nine"; HM=0 $p/loc 0 .00471 12 9 .0005; $p/locp .001;;
S2) # |K0|<=12 and the near part, goal 36
 export CQL=30000; for a in "0 0 40 0 40 0 .00471" "1 0 1.53 0 .2 .0252 0" "2 0 10 0 .2 .0252 0" "3 0 .1 0 .2 .042 0"; do $p/k0sw $a 12 .07 .002; done
 export CQL=3000 LCAP=0 K0CAP=12 TL=3000; PI=3.1415926535898; G=36
 printf '0 0 0 .03\n0 0 .5 .045\n1 0 1 .03\n2 .5 .8660254037844386 .0499\n2 .5 0 .0499\n' > str.txt; printf '2 .5 .8660254037844386 .0499\n2 .5 0 .0499\n' > disc.txt
 $p/sw 0 0 0 0 0 0 4 0 4 .00471 $G .07 .004 4 .2 g0.txt str.txt; $p/sw 2 0 0 0 1 0 4.1 0 .05 .0301 $G .07 .0007 4 .2 g1.txt disc.txt; $p/sw 1 0 0 0 0 0 4.1 -20 20 .00471 $G .07 .0005 4 .2 g2.txt disc.txt
 $p/sw 2 0 0 .5 1 0 4.1 0 .05 .0451 $G .07 .0007 4 .2 g3.txt disc.txt; $p/sw 2 0 0 .5 -1 0 4.1 0 .05 .0451 $G .07 .0007 4 .2 g4.txt disc.txt; $p/sw 1 0 0 .5 0 0 4.1 -20 20 .00471 $G .07 .0005 4 .2 g5.txt disc.txt
 $p/sw 2 1 0 1 1 0 $PI 0 .05 .0301 $G .07 .0007 4 .2 g6.txt disc.txt; $p/sw 2 1 0 1 -1 0 $PI 0 .05 .0301 $G .07 .0007 4 .2 g7.txt disc.txt; $p/sw 1 1 0 1 0 0 $PI -20 20 .00471 $G .07 .0005 4 .2 g8.txt disc.txt
 sed 's/^/LEFTBOX /' g1.txt; printf 'P 3 .5 .8660254037844386 .05\nP 3 0 1 .001\n' > live.txt; LIVE=live.txt CQL=100000 REDO=g1.txt $p/sw 2 0 0 0 1 0 4.1 0 .05 .0301 $G .07 .0007 4 .2 g1b.txt disc.txt;;
S3) # far part, goal 36 (t=1/|y|, resp. 1/|h|, up to 1/4), and the cone V
 export CQL=3000 TL=3000; G=36; $p/ktsw2 1 0 1.2 0 .00471 .2501 $G .07 .00005; T0=.0039 STRIP=.01 $p/ktsw2 2 0 1.02 0 .00471 .2585 $G .07 .0007; T0=.0039 XSK=1 $p/ktsw2 1 1.2 1.5708 0 .00471 .2501 $G .07 .0007
 $p/ktsw2 1 1.2 1.5677 0 .00471 .0039 $G .07 .0005; STRIP=.01 $p/ktsw2 2 0 1.1 0 .00471 .0039 $G .07 .0015; $p/vm 18 .05 .002 0 .91; $p/vm2 18 .1 .003 .002;;
esac > out.txt
cat out.txt; python3 - $part <<'P'
import re,sys
k=sys.argv[1];t=open('out.txt').read();L=t.split('\n');bad=[]
def need(x,m):
    if not x:bad.append(m)
if k=='S1':
    need(len([l for l in L if l.startswith('VMP ')])==6,'six runs vmp');T={'D1 (1,2)(3,3)','D1 (1,2)(4,4)','D1 (2,1)(3,3)','D1 (2,1)(4,4)'}
    for l in L:
        m=re.match(r'  (D\S* \S+) x in \[(\S+),(\S+)\]',l)
        if m:need(m[1] in T or (m[1] in('D2 (0,1)(2,0)','D2 (0,2)(1,0)') and .997<=float(m[2]) and float(m[3])<=1.004),l)
    need(len(re.findall(r'  D\S* \S+ x in',t))==len(re.findall(r'^  D',t,re.M)),'format')
    need(len(re.findall(r'^LOC .* goal 4 .* left 0 closed$',t,re.M))==3,'patches of 4')
    n=t[t.index('# nine'):];b=re.findall(r'^left (\S+) (\S+) b',n,re.M);m=re.search(r'goal 9 boxes \d+ left (\d+) ',n);need(m and int(m[1])==len(b) and len(b)<=20,'goal 9')
    for x,y in b:need(any(abs(float(x)-q)<=.001 and abs(float(y)-q)<=.001 for q in(-.5,0,.5)),'left '+x)
    need(len(re.findall('same place without D: impossible',n))==3,'locp')
    pl=re.findall(r'^xi0 (\S+): .*\n  places:(.*)$',n,re.M);need(sorted(float(x) for x,_ in pl)==[-.5,0,.5],'locp places')
    for x,l in pl:
        q=re.findall(r'\((\S+?),(\S+?)\)',l);need(len(q)==len(l.split()) and len(q)>0 and all(float(u)!=float(x) for u,_ in q),'places '+x+l)   # no couple in the same interval with |nu-nu'|>=0.0251
if k=='S2':
    need(len(re.findall(r'^K0 .* left 0 .* closed$',t,re.M))==4,'K0');K=[l for l in L if l.startswith('KE ')];need(len(K)==10 and all(l.endswith(' closed') for i,l in enumerate(K) if i!=1) and 'OPEN(time)' not in t,'near');need(' REDO: ' in K[-1],'redo')
    B=[l for l in L if l.startswith('LEFTBOX')];need(len(B)==int(re.search(r' left (\d+) ',K[1])[1]),'left boxes')
    for l in B:
        x0,x1,h0,h1=map(float,l.split(' B ')[1].split());need(max(abs(x0),abs(x1))<=.0007 and abs(h0-1)<=.0007 and abs(h1-1)<=.0007,l)
if k=='S3':
    need(len(re.findall(r'^KT .* left 0 .* closed$',t,re.M))==5,'far');b=re.findall(r'^left lam (\S+) (\S+) c (\S+) (\S+) cand',t,re.M);m=re.search(r'^VM lam .* left (\d+) ',t,re.M);need(m and int(m[1])==len(b),'vm')
    for x in b:need(float(x[1])<=.002 and float(x[3])<=.002*1.0000001,'corner '+str(x))
    need(len(re.findall(r'^VM2 chart .* left 0 .* closed$',t,re.M))==2,'vm2')
print('ALL AS EXPECTED '+k if not bad else 'FAILED: '+'; '.join(bad))
P

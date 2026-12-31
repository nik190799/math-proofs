# One part of the package: python3 v/table/part.py NAME.  Works in the results folder; v is a link to the programs.
# The last line printed begins with CLOSED only if every program ended with exit code 0 and every number or list is the expected one.
import sys,os,re,subprocess,hashlib,random,tempfile,shutil
from itertools import combinations as Co
from math import gcd
V=os.path.join(os.getcwd(),'v'); W=os.getcwd()
def die(s): print("NOT CLOSED:",s); sys.exit(1)
def ck(c,s):
    if not c: die(s)
GOAL=506                                # Lemmas 26, 27, 29: |S| <= GOAL if a line contains 11 or more points of S; so Proposition 30 holds for |S| >= GOAL+1
SUMS={l.split()[0]:l.split()[1:] for l in open('v/table/lists.txt') if l.strip() and l[0]!='#'}
def text(name):                         # a list between two stages: number of lines and SHA-256 must be the expected ones
    ck(name in SUMS,"no expected sum for "+name)
    ck(os.path.exists(name),"missing list "+name)
    b=open(name,'rb').read(); n,h=SUMS[name]
    ck(b.count(b'\n')==int(n) and hashlib.sha256(b).hexdigest()==h,"list %s: %d lines, sha256 %s, expected %s lines, %s"%(name,b.count(b'\n'),hashlib.sha256(b).hexdigest(),n,h))
    return b.decode()
def put(name,lines):
    open(name,'w').write(''.join(l+'\n' for l in lines)); text(name); print("list",name,"lines",len(lines),"sha256 as expected")
def run(cmd,inp='',env=None,cwd=None):
    e=dict(os.environ); e.update(env or {}); r=subprocess.run(cmd,input=inp,capture_output=True,text=True,env=e,cwd=cwd)
    ck(r.returncode==0,"exit code %d of %s\n%s"%(r.returncode,cmd,(r.stdout+r.stderr)[-600:])); return r.stdout
def nrm(S):
    S=sorted(S); g=0
    for x in S: g=gcd(g,x-S[0])
    a=tuple((x-S[0])//g for x in S); b=tuple((S[-1]-x)//g for x in reversed(S)); return min(a,b)
def good(s):
    d=[abs(a-b) for a,b in Co(s,2)]; return len(set(d))==len(d)
def psets(name): return [tuple(map(int,l.split()[1:])) for l in text(name).splitlines()]
def famlist(name): return [[tuple(map(int,x.split(','))) for x in l.split()[1:]] for l in text(name).splitlines()]   # lines "1 u,w u,w ...": all u+wt
def inst(fams,W0):                      # all instances of the families that are integer sets of width <= W0 (every family contains (0,0),(1,0),(0,1))
    o=set()
    for S in fams:
        ck({(0,0),(1,0),(0,1)}<=set(S),"normal form")
        for a in range(-W0,W0+1):
            for b in range(-W0,W0+1):
                q={u*a+w*b for u,w in S}
                if len(q)==len(S) and max(q)-min(q)<=W0: o.add(nrm(q))
    return o
# ---------- classification of the 6-free sets on a line with N points ----------
CLS={}   # name: (N, pmin, pmax, from, to, EQ)
def pieces(tag,N,a,b,cuts,eq=0):
    for i in range(len(cuts)-1): CLS['cls%s_%d'%(tag,i)]=(N,a,b,cuts[i],cuts[i+1],eq)
C6=[0,93,95,97,99,335]
pieces('13a',13,7,11,[0,974]); pieces('13e',13,6,6,[0,335],1)
pieces('12a',12,7,11,[0,974]); pieces('12b',12,6,6,C6)
pieces('11a',11,7,10,[0,973]); pieces('11b',11,6,6,C6); pieces('11e',11,5,5,[0,1,2,3],1)
def p_cls(n):
    N,a,b,f,t,eq=CLS[n]; inp=text('line5.txt' if eq and N==11 else 'line6.txt')
    o=run(['./classify6',str(N),str(a),str(b),str(f),str(t)],inp,{'EQ':'1'} if eq else None)
    open(n+'.out','w').write(o); h=[l for l in o.splitlines() if l.startswith('N ')]; ck(len(h)==1,"no summary"); print(h[0])
    ck(all(l.startswith('FAMILY rank 2') for l in o.splitlines() if l.startswith('FAMILY')),"a type with more than one free ratio")
    cnt=int(h[0].split('sets')[1]); ck(sum(l[0]=='P' for l in o.splitlines())==cnt,"number of sets")
def merge(tags,N):
    P=set();F=[];fl=[]
    for tag in tags:
        ns=sorted((c[3],c[4],n) for n,c in CLS.items() if re.fullmatch('cls'+tag+r'_\d+',n)); at=0
        for f,t,n in ns:
            ck(f==at,"gap between the pieces"); at=t; fl.append(n+'.out'); o=open(n+'.out').read().splitlines()
            h=[l for l in o if l.startswith('N ')]; ck(len(h)==1 and h[0].split()[:2]==['N',str(N)],"summary of "+n); total=int(h[0].split()[3])
            p=[l for l in o if l[0]=='P']; ck(len(p)==int(h[0].split('sets')[1]),"damaged "+n); P.update(p)
        ck(at==total,"pieces do not cover all types: %d of %d"%(at,total))
    return P,fl
def p_lists(n):
    N=int(n[5:]); P,fl=merge({11:['11a','11b','11e'],12:['12a','12b'],13:['13a','13e']}[N],N); put('P%d.txt'%N,sorted(P))
    put('fam%d.txt'%N,run(['python3','v/table/canon.py']+fl,env={'NP':str(N)}).splitlines())
def signed(N): return run(['python3','v/table/signs.py','fam%d.txt'%N]).splitlines() if text('fam%d.txt'%N) else 0   # both signs of t, lines 2i and 2i+1
# ---------- second check: exhaustive search over integer sets, and random sets ----------
EX={'ex11':(6,11,10,64),'ex12':(6,12,11,64),'ex13':(6,13,12,64)}
def p_ex(n):
    q,N,a,b=EX[n]; L=set(psets('P%d.txt'%N)); f=famlist('fam%d.txt'%N)
    I=inst(f,b); S={nrm(tuple(map(int,l.split()[1:]))) for l in run(['./exhaustive',str(q),str(N),str(a),str(b),'p']).splitlines()}
    ap=tuple(range(N)); bad=[s for s in S if s not in L and s not in I and not(N==11 and s==ap)]; ck(not bad,"not in the list: %s"%bad[:3])
    mis=[s for s in L if s[-1]<=b and s not in S]; ck(not mis,"in the list but not found: %s"%mis[:3]); mi=[s for s in I if s not in S]; ck(not mi,"family instance not found: %s"%mi[:3])
    print("exhaustive search, %d-point sets of width <= %d: %d up to similarity, each in the list (%d of its %d sets have such a width, all found) or in a family (%d instances, all found)"%(N,b,len(S),sum(s[-1]<=b for s in L),len(L),len(I)))
SMP={'sample11':(11,2500),'sample12':(12,1200),'sample13':(13,600)}
def p_sample(n):
    N,cnt=SMP[n]; L=set(psets('P%d.txt'%N)); random.seed(1500+N); seen=set(); tries=0; w=0
    f=famlist('fam%d.txt'%N)
    while len(seen)<cnt:
        tries+=1; ck(tries<200000,"too few samples"); R=random.choice([14,16,18,20,24,28,36]); pts=list(range(R)); random.shuffle(pts)
        if random.random()<.5: k=random.choice([2,3,4]); pts.sort(key=lambda a:(a%k!=0 and random.random()<.8))
        if random.random()<.15: d=random.randint(1,5); c=random.randint(0,20); pts=[i*3 for i in range(6)]+[c+i*3 for i in range(6)]+pts
        S=[]
        for y in dict.fromkeys(pts):
            if not any(good(B+(y,)) for B in Co(S,5) if good(B)): S.append(y)
        if len(S)<N: continue
        S.sort()
        for P in ([S[:N],S[-N:]]+[random.sample(S,N) for _ in range(3)] if len(S)>N else [S]): seen.add(nrm(P))
    seen.discard(tuple(range(N)) if N==11 else None); I=inst(f,max(s[-1] for s in seen)); bad=[s for s in seen if s not in L and s not in I]; ck(not bad,"MISSING %s"%bad[:3])
    print("random %d-sets %d, in the list %d, others instances of a family"%(N,len(seen),sum(s in L for s in seen)))
# ---------- places ----------
def pl(lines):                           # -> [(common curves, isolated places, set)], and the summary
    o=run(['./places','1'],'\n'.join(lines)+'\n').splitlines(); s=[l for l in o if l.startswith('sets')]; ck(len(s)==1 and int(s[0].split()[1])==len(lines),"places did not treat all sets")
    return [(int(w[1]),int(w[3]),tuple(map(int,w[5:]))) for w in (l.split() for l in o) if w[0]=='curves' and w[4:5]==['P']],s[0]
def special(name,N):                     # integer sets at the exceptional t of the families, from exceptional.py
    fi=signed(N); open(name,'w').write('\n'.join(fi[::2])+'\n'); return run(['python3','v/table/exceptional.py',name]).splitlines()
def p_places13(n):
    r,s=pl(text('P13.txt').splitlines()); print(s); ck(max(b for a,b,P in r)==210 and all(a==0 for a,b,P in r),"places"); ck([P for a,b,P in r if b>42]==[tuple(range(13))],"sets with more than 42 places")
    e=special('sp13.in',13); r,s=pl(e); print("exceptional t:",len(e),s); ck(max([b for a,b,P in r])==210 and all(a==0 for a,b,P in r),"places at exceptional t"); print("a line with 13 points: at most 17+210 = 227 points")
def bound(r,N,lim,crit):
    m=0;ap=0
    for a,b,P in r:
        t=N+34*a+b
        if t>lim: ck(nrm(P) in crit,"%d + 34*%d + %d > %d: %s"%(N,a,b,lim,P)); ap+=1
        else: m=max(m,t)
    return m,ap
def critical(N): return {nrm(S) for S in psets('v/table/critical.txt') if len(S)==N}
def p_places1112(n):                     # 12 and 11 points: sets with N+34c+i > GOAL must be in critical.txt, and each set there must occur; {0,...,10} is treated in Lemma 29
    N=int(n[6:]); c=critical(N); ck(len(c)=={12:2,11:35}[N],"critical sets"); r,s=pl(text('P%d.txt'%N).splitlines()); print(s,"; largest N+34c+i without the critical sets:",bound(r,N,GOAL,c)[0]); hit={nrm(P) for a,b,P in r if N+34*a+b>GOAL}
    e=special('sp%d.in'%N,N); ap='P '+' '.join(map(str,range(11))); r,s=pl([l for l in e if l!=ap]); print("exceptional t:",len(e),s,"; largest N+34c+i without the critical sets:",bound(r,N,GOAL,c)[0]); hit|={nrm(P) for a,b,P in r if N+34*a+b>GOAL}
    ck(hit==c,"critical.txt"); print("critical sets with %d points: %d"%(N,len(c)))
F3=[(13,0,1)]+[(12,i,4) for i in range(4)]+[(11,i,16) for i in range(16)]
def p_fam(n):
    N,i,m=[f for f in F3 if n=='fam%d_%d'%f[:2]][0]; fi=signed(N); ck(len(fi)==2*len(text('fam%d.txt'%N).splitlines()),"both signs"); L=fi[i::m]; lim=210 if N==13 else GOAL-N
    d=tempfile.mkdtemp(dir=W); o=run([W+'/families','40','4',str(lim)],'\n'.join(L)+'\n',cwd=d).splitlines(); shutil.rmtree(d)
    q=[l for l in o if '=> places <=' in l]; ck(len(q)==len(L) and all(l.endswith(' closed') and int(l.split('places <=')[1].split()[0])<=lim for l in q),"family not closed"); print("families x signs %d, all closed, largest number of places %s, limit %d"%(len(q),o[-1].split()[1],lim))
NC=9
def p_crit(n):                           # the 37 critical sets, {0,...,11} among them
    i=int(n[8:]); C=text('v/table/critical.txt').splitlines(); ck(len(C)==37,"critical sets")
    for l in C[i::NC]:
        lim=GOAL-len(l.split()[1:]); sp='sp_%s.txt'%'_'.join(l.split()[1:]); run(['python3','v/table/special.py',l,sp]); o=run(['./arcs',str(lim),'14','1'],open(sp).read()); m=re.search(r'windows (\d+) max (\d+) open (\d+) ; second pass max (\d+)',o)
        ck(m and int(m[2])<=lim and int(m[4])<=lim,"arcs: "+o); q=run(['python3','v/table/compatible.py',sp,str(GOAL)]); b=int(q.split()[2]); ck(b<=GOAL,q); print(o.strip(),';',q.strip())
# ---------- {0,...,10} ----------
def p_s0b(n):
    o=run(['python3','v/table/outside2.py','11']); print(o); E=[eval(l.split(' ',1)[1]) for l in o.splitlines() if l[0]=='1' or re.match(r'\d \(',l)]
    ck('rank 0: 0 rank 1: []' in o and 'rank 2 flats 6528' in o,"rank 0, 1, 2"); ck(len(E)==11,"%d flats of rank 2"%len(E)); ck(sum(all(p==q for p,q in e) for e in E)==1,"the flat of the mirror image")
    ck(all(len({q for p,q in e})==len(e) for e in E),"Y is not determined")
def p_s0(n): o=run(['python3','v/table/outside3.py','11']); print(o); ck('rank 3 points 141097' in o and re.search(r'largest number of \(Y,M\) for one X 2\b',o),"rank 3")
HC=[(i,d,s) for i in range(6) for d in range(1,11) for s in (1,-1) if not(i==5 and s==-1)]; NW=22; LIM10=GOAL-11-26           # at most LIM10 points on the 110 circles and 19 lines
def apin():
    t=text('v/table/eleven.txt').splitlines(); ck(set(t[2:])=={'c %d %d'%(i,d) for i in range(11) for d in range(1,11)}|{'l %d'%c for c in range(1,20)} and t[:2]==['P '+' '.join(map(str,range(11))),'S'],"eleven.txt"); return '\n'.join(t)+'\n'
def p_w(n):                              # numbers i, i+NW, ... of the 110 quarter circles
    i=int(n[4:]); inp=apin(); out=[]
    for k in range(i,len(HC),NW): out.append(run(['./arcs',str(LIM10),'14','1',str(k),str(k+1)],inp,{'SHOW':'1'}))
    open(n+'.out','w').write(''.join(out)); L=''.join(out).splitlines(); c=[tuple(map(int,l.split()[1:4])) for l in L if l.startswith('circle')]; ck(sorted(c)==sorted(HC[i::NW]),"quarter circles")
    print("quarter circles",len(c),"windows",sum(int(l.split()[5]) for l in L if l.startswith('circle')),"open",sum(l.startswith('OPEN') for l in L))
def p_second(n):
    c=[];op=[]
    for i in range(NW):
        no=0
        for l in open('arcs%d.out'%i):
            if l.startswith('circle'): c.append(tuple(map(int,l.split()[1:4]))); no+=int(l.split()[7])
            if l.startswith('OPEN'): op.append(l.strip()); no-=1
        ck(no==0,"open windows lost in part arcs%d"%i)
    ck(len(c)==110 and set(c)==set(HC),"quarter circles: %d of 110"%len(set(c))); print("all 110 quarter circles; open windows after the first pass:",len(op))
    for p in range(2,6):                 # pass p: x in one of the windows op, y on the circles only in the arcs of op and their images. A window with at most LIM10 points is done; the next pass uses the others only.
        r=subprocess.run(['./arcs',str(LIM10),'14','1'],input=apin()+'\n'.join(op)+'\n',capture_output=True,text=True); o=r.stdout; m=re.search(r' open (\d+)',o); x=re.search(r'second pass max (\d+)\s*$',o); ck(m and x and int(m[1])==len(op),"pass %d: %s"%(p,o[-300:]))
        W=[l.split(' ; ')[0].split() for l in o.splitlines() if l.startswith('SECOND PASS')]; print("pass %d: windows %d, largest number of points %s, windows above the limit %d: %d"%(p,len(op),x[1],LIM10,len(W)),flush=True); ck(r.returncode==(2 if W else 0) and (int(x[1])>LIM10)==bool(W),"pass %d"%p)
        if not W: break
        new=[q for q in op if any(q.split()[1:4]==w[2:5] and abs(float(q.split()[4])-float(w[6]))<1e-6 for w in W)]; ck(len(W)==len(new)<len(op),"the same windows again"); op=new
    else: die("too many passes")
    print("points of S on the 110 circles and 19 lines: at most %d; |S| <= 11+26+%d = %d"%(LIM10,LIM10,GOAL))
# ---------- 6-free sets with 13 to 17 points and n = 7 (Lemmas 23 and 31) ----------
XM={14:767,15:99,16:10,17:1,18:0}
def p_xm(n):
    N=int(n[2:]); t='\n'.join(text('P13.txt').splitlines()+['F '+l for l in signed(13)[::2]])+'\n'; o=run(['./classify','6',str(N),'13','13'],t,{'XM':'1'}).splitlines(); print(o[0]); f=[l for l in o if l.startswith('FAMILY')]
    ck(int(o[0].split()[-1])==XM[N] and ' types 4129 ' in o[0],"number of sets"); p=[l for l in o if l[0]=='P']; ck(len(p)==XM[N],"list")
    open('L%d.txt'%N,'w').write(''.join(l+'\n' for l in p))
    if N==17: ck(p==['P '+' '.join(map(str,range(17)))],"17 points")
    if N>14: ck(not f,"families")
    else:                                # every family is {0..6} + {t,...,t+6}
        ck(f,"families")
        for l in f:
            S={tuple(map(int,t.split(','))) for t in re.findall(r'\(([-\d,]+)\)',l)}; ck(len(S)==14 and any(S=={(a[0]+k*d[0]+e*c[0],a[1]+k*d[1]+e*c[1]) for k in range(7) for e in (0,1)} for a in S for b in S if b!=a for d in [(b[0]-a[0],b[1]-a[1])] for g in S for c in [(g[0]-a[0],g[1]-a[1])]),"family of 14 points: "+l)
F77="F 0:0 1:0 2:0 3:0 4:0 5:0 6:0 0:1 1:1 2:1 3:1 4:1 5:1 6:1"
def p_listK7(n):                         # all 6-free sets with 11 to 17 points that contain a good 5-set
    f=[F77]+['F '+l for N in (13,12,11) for l in signed(N)[::2]]
    p=[l for N in (11,12,13) for l in text('P%d.txt'%N).splitlines()]+[l for N in (14,15,16,17) for l in open('L%d.txt'%N).read().splitlines()]; put('K7.txt',f+p)
# all 7-free sets with N points whose first p points (p maximal with s_1..s_p 6-free) are K; classify.cpp, and as a second program second_line.cpp with second_generic.py for the K that are integer sets
N7=14
def cut(name,i,m):                       # families and integer sets are dealt out like cards
    L=text(name).splitlines(); return L[i::m]
def p_n7(n):
    i=int(n[3:]); L=cut('K7.txt',i,N7); o=run(['./classify','7','22','11','17'],'\n'.join(L)+'\n'); h=o.splitlines()[0]; print(h); ck(' types %d '%len(L) in h,"types"); ck(' families 0 ' in h,"families"); ck(sum(l[0]=='P' for l in o.splitlines())==int(h.split()[-1]),"sets"); open(n+'.out','w').write(o)
def second(n,q,N,L):                     # sets found by the second program
    L=[l for l in L if l[0]=='P' and l!='P 0 1 2 3 4 5 6 7 8 9 10']; o=run(['./second_line',str(q),str(N)],'\n'.join(L)+'\n'); print(o.splitlines()[-1]); g=[l for l in o.splitlines() if l.startswith('GEN')]
    if g:
        x=run(['python3','v/table/second_generic.py',str(q),str(N)],'\n'.join(g)+'\n'); o2=run(['./second_line',str(q),str(N)],x); print("generic x: K",len(g),"special x",x.count('\n'),o2.splitlines()[-1]); o+=o2
    F={nrm(tuple(map(int,l.split()[1:]))) for l in o.splitlines() if l.startswith('FOUND')}; open(n+'.out','w').write(''.join('P '+' '.join(map(str,s))+'\n' for s in sorted(F))); print("sets",len(F))
def p_s7(n): second(n,7,22,cut('K7.txt',int(n[3:]),N7))
def p_lists22(n):
    P=set();Q=set();t=0
    for i in range(N7):
        o=open('n7_%d.out'%i).read().splitlines(); ck(len(o)==1+int(o[0].split()[-1]),"damaged n7_%d"%i); t+=int(o[0].split(' types ')[1].split()[0]); P.update(o[1:]); Q.update(open('s7_%d.out'%i).read().splitlines())
    ck(t==len(text('K7.txt').splitlines()),"types"); ck(P==Q,"the two programs find different sets: %d, %d"%(len(P),len(Q))); print("both programs find the same sets"); put('Q22.txt',sorted(P,key=lambda l:tuple(map(int,l.split()[1:]))))
    a=text('Q22.txt').splitlines()
    for N,c in ((23,176),(24,14),(25,1),(26,0)):
        o=run(['./classify','7',str(N),'22','22'],text('Q22.txt'),{'XM':'1'}).splitlines(); print(o[0]); ck(' families 0 ' in o[0] and int(o[0].split()[-1])==c==len(o)-1,"%d points"%N); a+=o[1:]
    ck(a[-1]=='P '+' '.join(map(str,range(25))),"25 points"); put('K8.txt',a)
def p_ex22(n):                           # exhaustive search, widths 21..34
    S={nrm(tuple(map(int,l.split()[1:]))) for l in run(['./exhaustive','7','22','21','34','p']).splitlines()}; L=set(psets('Q22.txt')); ck(S==L,"%d sets found, %d in the list"%(len(S),len(L))); print("exhaustive search over widths 21..34 finds exactly the",len(L),"sets of the list")
def p_places22(n):
    o=run(['./places_n','6'],text('Q22.txt')).splitlines(); print(o); ck(o==['sets 1520 max places 0 max common curves 0','curves 0 places 0 : 1520 sets'],"places"); print("a 7-free set with 22 points on a line lies on that line and has at most 25 points")
N8=6
def p_n8(n):
    i=int(n[3:]); L=cut('K8.txt',i,N8); o=run(['./classify','8','44','22','25'],'\n'.join(L)+'\n').splitlines(); print(o[0]); ck(len(o)==1 and ' types %d '%len(L) in o[0] and o[0].endswith(' families 0 sets 0'),"8-free sets with 44 points: "+o[0])
def p_s8(n): second(n,8,44,cut('K8.txt',int(n[3:]),N8)); ck(open(n+'.out').read()=='',"8-free sets with 44 points")
def p_table(n):
    o=run(['python3','v/table/table.py']); print(o.strip()); ck(o.splitlines()[-1]=="CLOSED: table","table")
def p_table2(n): o=run(['python3','v/table/table_second.py']); print(o.strip()); ck(o.splitlines()[-1]=="CLOSED: second table","second program")
# ---------- first lists ----------
def p_line(n): k=n[4:]; o=run(['./line',k]).splitlines(); put('line%s.txt'%k,o)
def p_line18(n):
    text('line6.txt'); o=run(['python3','v/table/line18.py','line6.txt','18']); print(o.strip()); ck(o.splitlines()[-1]=='CLOSED' and ' found 0 ' in o,"18 points"); o=run(['python3','v/table/line18.py','line6.txt','17','count']); print(o.strip()); ck(' found 0 ' not in o,"17 points: {0..16} must be found")
def main(n):
    for pat,f in TAB:
        if re.fullmatch(pat,n): f(n); print("CLOSED",n); return
    die("unknown part "+n)
TAB=[(r'cls1[123][abe]_\d+',p_cls),('lists1[123]',p_lists),(r'ex1\d',p_ex),(r'sample\d+',p_sample),('places13',p_places13),(r'places1[12]',p_places1112),(r'fam\d+_\d+',p_fam),(r'critical\d+',p_crit),
 ('outside2',p_s0b),('outside3',p_s0),(r'arcs\d+',p_w),('arcs_second',p_second),(r'xm\d+',p_xm),('listK7',p_listK7),(r'n7_\d+',p_n7),(r's7_\d+',p_s7),('lists22',p_lists22),('ex22',p_ex22),('places22',p_places22),(r'n8_\d+',p_n8),(r's8_\d+',p_s8),('table',p_table),('table_second',p_table2),('line[56]',p_line),('line18',p_line18)]
if __name__=='__main__': main(sys.argv[1])

# Test (not a proof) of the second search in certificate.cpp: its rule for three chosen points and a point of B, its rule for four chosen points, and its caps.
# certificate.cpp is compiled with an output of these decisions for random sets of names in 18 small boxes, some of them about shapes inside a regular n-gon,
# where many distances are equal.  Every named point is computed again in 40 digits from its two curves, and every refusal is compared with the geometry:
# a refused set must really have a four-point subset with six different distances, or more than 3 points on a line or 4 on a circle about a point of S.
# The same is done with four planted errors, which must be noticed.   usage: second_search_test.py WORKDIR
import math,sys,os,subprocess,random,itertools as it,mpmath as M
from mpmath import mp,mpf,mpc
mp.dps=40; W=os.path.abspath(sys.argv[1]); os.makedirs(W,exist_ok=True); SRC=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','first','')
if len(sys.argv)<3:
    bad={}
    for k in ('none','gap','cap','line','rep'):
        o=subprocess.run([sys.executable,os.path.abspath(__file__),W,k],capture_output=True,text=True).stdout; print(o,end='',flush=True); bad[k]=int(o.split()[-1])
    ok=bad['none']==0 and all(v>0 for k,v in bad.items() if k!='none'); print('RESULT','no wrong refusal; every planted error noticed' if ok else 'FAILED'); sys.exit(0 if ok else 1)
plant=sys.argv[2]
s=open(SRC+'certificate.cpp').read()
def rep(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:60]); s=s.replace(a,b)
# the cap test made callable from outside (same text)
rep('int lineOf(int a);\nvoid expand2','int lineOf(int a);\nstd::function<bool(int)> FULL; void setFull(){ FULL=[&](int q){ int lq=lineOf(q); if(lq>=0){int c=0; for(int u:CH2)c+=lineOf(u)==lq; if(c>=2)return true;} for(int i=0;i<4;i++){int g=own[q*4+i]; if(g<0)continue; int c=0; for(int u:CH2)c+=own[u*4+i]==g; if(c>=capC[i][g])return true;} return false;}; }\nvoid expand2')
rep('  auto full=[&](int q){ int lq=lineOf(q); if(lq>=0){int c=0; for(int u:CH2)c+=lineOf(u)==lq; if(c>=2)return true;} for(int i=0;i<4;i++){int g=own[q*4+i]; if(g<0)continue; int c=0; for(int u:CH2)c+=own[u*4+i]==g; if(c>=capC[i][g])return true;} return false;};','  auto full=[&](int q){return FULL(q);};')
rep('int b0=best; best=0; nod2=0; CH2.clear(); vector<int> R4=R; expand2(R4,0);','''setFull(); if(getenv("REF")){ mt19937 rr(atoi(getenv("REF"))); vector<int> F; for(int a:R)if(fine(a))F.push_back(a); I l=C.Lj.c[0][0]; for(int a:F){ I x=l*C.z[a].x.c[0][0],y=I(1)-l*C.z[a].y.c[0][0]; printf("N %d %d %d %d %d %d %d %.17g %.17g\\n",a,a/2,lineOf(a),own[a*4],own[a*4+1],own[a*4+2],own[a*4+3],.5*(y.lo()+y.h),.5*(x.lo()+x.h)); }
     if(getenv("TRI")){ ifstream f(getenv("TRI")); string k; int a,b,c,d; while(f>>k>>a>>b>>c){ if(k=="T")printf("T %d %d %d %d\\n",a,b,c,(int)T3(a,b,c)); else {f>>d; printf("Q %d %d %d %d %d\\n",a,b,c,d,(int)T4(a,b,c,d));} } exit(0); }
     int nt=0,nq=0; for(int r=0;r<20000;r++){ int a=F[rr()%F.size()],b=F[rr()%F.size()],c=F[rr()%F.size()],d=F[rr()%F.size()]; if(a==b||a==c||a==d||b==c||b==d||c==d)continue; bool x=T3(a,b,c); if(x||nt<400){ if(x||r<3000){printf("T %d %d %d %d\\n",a,b,c,(int)x); nt+=!x;} } bool y=T4(a,b,c,d); if(y||nq<400){ if(y||r<3000){printf("Q %d %d %d %d %d\\n",a,b,c,d,(int)y); nq+=!y;} } }
     for(int r=0;r<3000;r++){ CH2.clear(); int q=F[rr()%F.size()]; int k=1+rr()%7; vector<int> P; for(int u:F){bool sh=lineOf(u)>=0&&lineOf(u)==lineOf(q); for(int i=0;i<4;i++)for(int j=0;j<4;j++)sh|=own[q*4+i]>=0&&own[u*4+(r%2?i:j)]==own[q*4+i]; if(sh&&u!=q)P.push_back(u);} shuffle(P.begin(),P.end(),rr); for(int u:P)if((int)CH2.size()<k)CH2.push_back(u); printf("C %d %d",(int)FULL(q),q); for(int u:CH2)printf(" %d",u); puts(""); } exit(0);} int b0=best; best=0; nod2=0; CH2.clear(); vector<int> R4=R; expand2(R4,0);''')
rep('if(best>K&&!dbg){\n   for(int i=0;i<4;i++)for(int g=0','if(getenv("REF"))best=1000; if(best>K&&!dbg){\n   for(int i=0;i<4;i++)for(int g=0')
rep(' for(int i=0;i<nL;i++)for(int j=0;j<nT;j++){ D a=L0',' if(getenv("BOX")){ D q[4]; sscanf(getenv("BOX"),"%lf,%lf,%lf,%lf",q,q+1,q+2,q+3); disp(q[0],q[1],q[2],q[3]); return 0; }\n for(int i=0;i<nL;i++)for(int j=0;j<nT;j++){ D a=L0')
# planted errors: a radius counted about any centre; a circle cap too small; one point on a line through O; some equalities left out
P={'none':None,
 'gap':('for(int u:CH2)c+=own[u*4+i]==g; if(c>=capC[i][g])return true;} return false;}; }','for(int u:CH2)for(int m=0;m<4;m++)c+=own[u*4+m]==g; if(c>=capC[i][g])return true;} return false;}; }'),
 'cap':('if(j!=i&&gapOf[i][j]==g)capC[i][g]--','if(j!=i&&gapOf[i][j]==g)capC[i][g]-=2'),
 'line':('c+=lineOf(u)==lq; if(c>=2)return true;} for(int i=0;i<4;i++){int g=own[q*4+i]; if(g<0)continue; int c=0; for(int u:CH2)c+=own[u*4+i]==g; if(c>=capC[i][g])return true;} return false;}; }','c+=lineOf(u)==lq; if(c>=1)return true;} for(int i=0;i<4;i++){int g=own[q*4+i]; if(g<0)continue; int c=0; for(int u:CH2)c+=own[u*4+i]==g; if(c>=capC[i][g])return true;} return false;}; }'),
 'rep':('for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(poss(*x[i]','for(int i=0;i<6;i++)for(int j=0;j<i-1;j++)if(poss(*x[i]')}[plant]
if P: rep(*P)
open(W+'/u.cpp','w').write(s); os.system('cp %sfield.h %snames?.txt %s'%(SRC,SRC,W))
assert 0==os.system('cd %s; g++ -O1 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o u u.cpp'%W)
def names(f):
    t=iter(open(SRC+'names%d.txt'%f).read().split()); n=lambda:next(t); p=[(float(n()),float(n())) for _ in range(4)]; G=[(float(n()),float(n())) for _ in range(int(n()))]; return p,G
E=lambda x:M.expj(x)
random.seed(11); st=dict(boxes=0,own=0,ownbad=0,caps=0,capbad=0,capclosedOK=0,T3f=0,T3bad=0,T4f=0,T4bad=0,T3open_true=0,T3open=0,T4open_true=0,T4open=0)
for fam in (0,2,1):
    p,G=names(fam)
    for box in range(8):
        L=random.uniform(.5,3.0); t=random.uniform(.08,.9) if fam==0 else random.uniform(.05,.45); h=[1e-7,1e-7,1e-4,1e-3][box%4]
        if box>=4:   # shapes inside a regular n-gon: many true coincidences
            h=1e-7; n=random.choice([10,11,12,14,18]); c=random.choice([x for x in range(4,(n-1)//2+1) if fam!=1 or x%2==0]); q=random.randint(1,(c-1)//2) if fam!=1 else random.randint(1,c//2-1)
            if fam!=1 and 2*q==c: q-=1
            t=1-2*q/c if fam==0 else q/c; L=2*math.pi*c/n
            rig=any(abs(t-x)<1e-9 for x in ((1/3,) if fam==0 else (1/4,1/3)))
            if rig: continue
        r=subprocess.run([str(x) for x in ['./u',fam,'0',1,1,L-h,L+h,t-h,t+h,12,1,1,1]],cwd=W,env={**os.environ,'CH':'7','NOU':'1','NTT':'1','REF':str(box+1)},capture_output=True,text=True)
        o=[l.split() for l in r.stdout.split('\n') if l[:2] in('N ','T ','Q ','C ')]; 
        if not o: continue
        st['boxes']+=1; N={}
        def geo(L,t):
            L,t=mpf(L),mpf(t); return [E(L*(mpf(a)+mpf(b)*t)) for a,b in p],[2*M.sin(L*(mpf(a)+mpf(b)*t)/2) for a,b in G]
        # exact point of a name: from two circles (or line+circle), sign by matching at the centre
        def cands(q,own,ln):
            P,c=q; i=[k for k in range(4) if own[k]>=0]
            if ln<0: a,b=i[0],i[1]
            else:
                pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; u,v=pairs[ln]; a=i[0]; w=E((M.arg(P[u])+M.arg(P[v]))/2); s0=M.re(P[a]*M.conj(w)); f=s0*w; hh=c[own[a]]**2-abs(P[a]-f)**2; hh=M.sqrt(max(hh,0)); return [f+hh*w,f-hh*w]
            A,B=P[a],P[b]; r1,r2=c[own[a]],c[own[b]]; d=abs(A-B); x=(d*d+r1**2-r2**2)/2/d; y=M.sqrt(max(r1**2-x*x,0)); w=(B-A)/d; return [A+w*(x+1j*y),A+w*(x-1j*y)]
        shp=[(L,t)]+[(L+random.uniform(-.99,.99)*h,t+random.uniform(-.99,.99)*h) for _ in range(2)]; GE=[geo(*x) for x in shp]
        for l in o:
            if l[0]=='N':
                a=int(l[1]); ln=int(l[3]); own=[int(x) for x in l[4:8]]; z=mpc(l[8],l[9]); ca=cands(GE[0],own,ln); e=[abs(x-z) for x in ca]; k=0 if e[0]<e[1] else 1; st['own']+=1
                if e[k]>1e-9+ (0 if h<1e-5 else 0): st['ownbad']+=1; continue
                N[a]=[cands(q,own,ln)[k] for q in GE]+[ln,own]
        def six(Z): return [abs(x-y) for x,y in it.combinations(Z,2)]
        def gap(Z): d=sorted(six(Z)); return min(y-x for x,y in zip(d,d[1:]))
        for l in o:
            if l[0]=='N': continue
            ids=[int(x) for x in l[1:]]
            if l[0]=='T' and all(x in N for x in ids[:3]):
                bas=[[mpc(0)]+q[0] for q in GE]
                rp=[min(gap([N[x][m] for x in ids[:3]]+[b]) for b in bas[m]) if 0 else [gap([N[x][m] for x in ids[:3]]+[b]) for b in bas[m]] for m in range(3)]
                truly=[all(g<1e-13 for g in v) for v in rp]
                if ids[3]==0: st['T3f']+=1; st['T3bad']+=any(truly)   # closed although every 4-set repeats
                else: st['T3open']+=1; st['T3open_true']+=all(g<1e-6 for g in rp[0])
            if l[0]=='Q' and all(x in N for x in ids[:4]):
                g=[gap([N[x][m] for x in ids[:4]]) for m in range(3)]
                if ids[4]==0: st['T4f']+=1; st['T4bad']+=any(x<1e-13 for x in g)
                else: st['T4open']+=1; st['T4open_true']+=g[0]<1e-6
            if l[0]=='C' and all(x in N for x in ids[1:]):
                Z=[N[x][0] for x in ids[2:]]; q=N[ids[1]][0]; Pk,c=GE[0]; viol=False
                for i in range(4):      # circle about p_i through q: points of S on it, only if it is a circle of the name of q (that is all the program claims)
                    R=abs(q-Pk[i]); n=sum(abs(abs(w-Pk[i])-R)<1e-15 for w in Z+[q]+[Pk[j] for j in range(4) if j!=i]); viol|=n>4
                dirq=q/abs(q); viol|=sum(abs(M.im(w*M.conj(dirq)))<1e-15 for w in Z+[q]+Pk)>2
                st['caps']+=1; st['capbad']+=ids[0]==1 and not viol; st['capclosedOK']+=ids[0]==1 and viol
print(plant,'boxes',st['boxes'],'| names',st['own'],'wrong point',st['ownbad'],'| triples refused',st['T3f'],'wrongly',st['T3bad'],'| quadruples refused',st['T4f'],'wrongly',st['T4bad'],'| caps tested',st['caps'],'rightly refused',st['capclosedOK'],'wrongly',st['capbad'],'| all wrong',st['ownbad']+st['T3bad']+st['T4bad']+st['capbad'])

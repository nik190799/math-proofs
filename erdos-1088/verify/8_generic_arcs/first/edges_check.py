# Check of the statement (E') of Section 8.5.  usage: edges_check.py WORKDIR TABLES [chart numbers]; WORKDIR is a scratch folder, TABLES the folder with the
# order tables tab_0, tab_1, ... written by driver.py. About 3 minutes for all charts.
# (E'): on every edge and for every pair of circles the set where the discriminant, divided by its power of U or T, is positive is empty or one interval.
# A copy of certificate.cpp is changed so that, instead of the certificate, it does the following on every edge that has a table, in interval arithmetic
# with the function base() of the certificate. The edge is cut into pieces. On each piece the divided discriminant f is shown to be > 0 (code 1), or < 0 (-1),
# or to have a derivative > 0 (2) or < 0 (-2). The signs in order along the edge give an upper bound for the number of intervals of {f > 0}.
# A zero at which f only touches 0 splits {f > 0}, so it would be counted as two intervals.
# The power of U or T is taken from the interval run; the program compares it with the stored table and stops if one order differs or exceeds 8, see (O). At a corner U = T = 0 the coefficients below the leading one are 0 because
# the discriminant is divisible by the power of the other coordinate stored for the other edge; the program demands that the leading index is not larger than that power.
# If that happens at a point inside an edge with an odd (code 9) or an even (code 8) number of earlier coefficients, it is counted and reported as a problem.
# Charts 103 to 106: for the names of LOWER the sign of the divided discriminant is not decided at the corner U = T = 0. driver.py gives the certificate a table in which all orders
# of these names are 0, so that (E') is not needed for them; they are left out here (SKIPN).
import subprocess,sys,os,json,re,shutil
LOWER={103:[44,50,52,58],104:[44,50,52,58],105:[45,51,53,59],106:[45,51,53,59]}   # the same list as in driver.py
H=os.path.dirname(os.path.abspath(__file__))+'/'; W=os.path.abspath(sys.argv[1]); os.makedirs(W,exist_ok=True)
J=json.load(open(H+'charts.json')); s=open(H+'certificate.cpp').read()
s=s.replace(" auto ord=[&](const J<N,M>&x,const J<N,M>&y){int a=0;int m=el?N:M;"," return; auto ord=[&](const J<N,M>&x,const J<N,M>&y){int a=0;int m=el?N:M;",1)
s=s.replace('int CH=0,Q=1;','bool SKIP=false; int CH=0,Q=1;',1); s=s.replace('if(dh.c[0][0].h<0&&!nanI(dh.c[0][0])){continue;}','if(SKIP)continue; if(dh.c[0][0].h<0&&!nanI(dh.c[0][0])){continue;}',1); assert 'if(SKIP)' in s
i=s.index(' if(getenv("TAB")){ FILE*h'); 
s=s[:i]+r'''
 { FILE*h=fopen(getenv("TAB"),"rb"); if(!h){puts("NO TABLE");return 4;} auto rd=[&](void*p,size_t c){if(fread(p,1,c,h)!=c){puts("TABLE TOO SHORT");exit(4);}};
   for(Tab*t:{&TL,&TT}){ int n; rd(&n,4); if(n!=t->n){puts("TABLE OF ANOTHER SIZE");return 4;} if(!n)continue; vector<array<signed char,2>> d(t->v.disc.size()),m(t->v.num.size()); for(auto&x:d)rd(&x,2); for(auto&x:m)rd(&x,2); 
     for(size_t k=0;k<d.size();k++)if(d[k]!=t->v.disc[k]||d[k][0]>8||d[k][1]>8){printf("DISCRIMINANT ORDER OF NAME %zu DIFFERS OR EXCEEDS 8\n",k);return 4;}
     vector<char> rest(32+t->f.size()+t->t.size()); rd(rest.data(),rest.size()); } fclose(h); }
 { int n=nm.size(); 
 auto go=[&](Tab&t,Tab&o,bool el,D lo,D hi){ if(!t.n)return;
  struct P{D a,b;int s;}; vector<vector<P>> R(n); long ev=0; vector<int> bp;
  function<void(D,D,vector<int>,int)> rec2=[&](D a,D b,vector<int> S,int dep){ ev++; if(ev%50==0){fprintf(stderr,"ev %ld [%.8g,%.8g] el %d:",ev,a,b,(int)el);for(int k:S)fprintf(stderr," %d(%d,q%d)",k,t.v.disc[k][0]+t.v.disc[k][1],bp.empty()?-1:bp[k]);fprintf(stderr,"\n");}static Ev<2,2> dummy; vector<int> left;
    bool cor=o.n&&a<=0&&b>=0; /* a corner only if the other edge U=0 or T=0 belongs to the chart; otherwise the point is an ordinary one */ const int NQ=el?NT:NU; Val cv=t.v; curV=&cv; SKIP=true; static Ev<NU,NT> mid; D mm_=(a+b)/2; if(!cor){if(el)base(mid,I(0.),I(mm_)); else base(mid,I(mm_),I(0.));}
    if(cor&&bp.empty()){ static Ev<NU,NT> e; base(e,I(0.),I(0.)); bp.assign(n,0); for(int k:S){int S0=40+20*k; if(cv.disc[k][0]>NU||cv.disc[k][1]>NT)continue; auto&x=(cv.disc[k][0]||cv.disc[k][1])?e.sv[S0+2]:e.sv[S0+1]; int q=0; while(q<NQ&&!(el?(NT>=q&&!x.c[0][q].z()):(!x.c[q][0].z())))q++; if(q>0&&!(o.n&&q<=(el?o.v.disc[k][1]:o.v.disc[k][0])))q=99; /* lower coefficients are 0 only if the order on the other edge says so */ bp[k]=q;} }
    auto proc=[&](auto&e){ if(el)base(e,I(0.),I(a,b)); else base(e,I(a,b),I(0.)); for(int k:S){ if(cv.disc[k][0]>NU||cv.disc[k][1]>NT){left.push_back(k);continue;} int S0=40+20*k; auto&x=(cv.disc[k][0]||cv.disc[k][1])?e.sv[S0+2]:e.sv[S0+1]; int q=cor?bp[k]:0; if(q>=NQ){left.push_back(k);continue;} I c=el?x.c[0][q]:x.c[q][0],d=q?I(-1,1):(el?x.c[0][1]:x.c[1][0]);
       
      if(!cor){ auto&y=(cv.disc[k][0]||cv.disc[k][1])?mid.sv[S0+2]:mid.sv[S0+1]; I dl=I(a,b)-I(mm_); int H=4; auto cf=[&](auto&z,int j){return el?z.c[0][j]:z.c[j][0];}; I s1=cf(x,H),s2=I(H)*cf(x,H); for(int j=H-1;j>=0;j--)s1=s1*dl+cf(y,j); for(int j=H-1;j>=1;j--)s2=s2*dl+I(j)*cf(y,j); if(!s1.z())c=s1; if(!s2.z())d=s2; }
      if(c.lo()>0)R[k].push_back({a,b,(a<0&&q)?((q&1)?9:8):1}); else if(c.h<0)R[k].push_back({a,b,(a<0&&q)?((q&1)?9:8):-1}); else if(!d.z())R[k].push_back({a,b,d.lo()>0?2:-2}); else left.push_back(k);} };
    {static Ev<NU,NT> e;proc(e);} curV=0; SKIP=false;
    if(left.empty())return; if(b-a<(hi-lo)*2e-6||dep>40){for(int k:left)R[k].push_back({a,b,0});return;}
    D m=(a+b)/2; rec2(a,m,left,dep+1); rec2(m,b,left,dep+1); };
  set<int> SK; {stringstream z(getenv("SKIPN")?getenv("SKIPN"):""); int x; while(z>>x)SK.insert(x);} vector<int> S; for(int k=0;k<n;k++)if(!nm[k].rat&&!SK.count(k))S.push_back(k);
  int M=getenv("MM")?atoi(getenv("MM")):1; for(int q=0;q<M;q++)rec2(q?lo+(hi-lo)*q/M:lo,q==M-1?hi:lo+(hi-lo)*(q+1)/M,S,0);
  int mx=0,und=0,odd=0,multi=0,s9=0; D ulo=1e9,uhi=-1e9; string msg; set<pair<D,D>> US;
  for(int k:S){ auto&r=R[k]; sort(r.begin(),r.end(),[](const P&x,const P&y){return x.a<y.a;}); if((t.v.disc[k][0]&1)||(t.v.disc[k][1]&1))odd++;
    // sign sequence; a monotone piece (+-2) between pieces: at most one zero. components of {dh>0}: count maximal positive groups
    int comp=0,prev=0; bool u=false; for(auto&p:r){ if(p.s==0){u=true;US.insert({p.a,p.b});ulo=min(ulo,p.a);uhi=max(uhi,p.b);continue;} if(p.s>=8){s9++;continue;}
       if(p.s==1){if(prev==0||prev==-1||prev==9)comp++;prev=1;} else if(p.s==-1)prev=-1; else if(p.s==2){ if(prev!=2&&prev!=1){comp++;} else if(prev==1){} prev=2; } else { if(prev!=1&&prev!=2&&prev!=-2&&prev!=-1)comp++; if(prev!=-1)prev=-2; } }
    // conservative recount is done by listing names with comp>1
    if(u)und++; mx=max(mx,comp); if(comp>1){multi++; if(multi<=3){msg+=" name"+to_string(k)+":"; for(auto&p:r)if(1){char z[99];sprintf(z,"[%.5g,%.5g]%d",p.a,p.b,p.s);if(msg.size()<900)msg+=z;}}} }
  printf("%s edge [%g,%g]: names %zu odd %d; max comps %d (names>1: %d) undecided names %d",el?"U":"T",lo,hi,S.size(),odd,mx,multi,und); if(und){printf(" pieces");int c=0;for(auto&p:US)if(c++<6)printf(" [%.6g,%.6g]",p.first,p.second);printf(" (%zu)",US.size());} printf(" zeros at an inner corner %d evals %ld%s\n",s9,ev,msg.c_str());fflush(stdout); };
  go(TL,TT,true,TM0,TM1); go(TT,TL,false,L0,L1); return 0; }
}
'''
open(W+'/edges.cpp','w').write(s)
for f in range(3): shutil.copy(H+'names%d.txt'%f,W)
subprocess.check_call(('g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w '+'-DNT=12 -DNU=12').split()+[W+'/edges.cpp','-o',W+'/edges'])
nt=ne=nb=0
TAB=os.path.abspath(sys.argv[2])
for k in [int(x) for x in sys.argv[3:]] or [int(x) for x in sorted(json.load(open(H+'plan.json')),key=int)]:
    n_,f,te,sg,L,T,n,e=J[k]
    try: r=subprocess.run([str(x) for x in [W+'/edges',f,te,sg,1,L[0],L[1],T[0],T[1],10,1e-5,1,1]],cwd=W,env={**os.environ,**{a:str(v) for a,v in e.items()},'TAB':'%s/tab_%d'%(TAB,k),'SKIPN':' '.join(map(str,LOWER.get(k,[])))},stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True,timeout=600)
    except subprocess.TimeoutExpired: print(k,n_,'TIMEOUT',flush=True); nb+=1; continue
    out=[l for l in r.stdout.strip().split('\n') if l]; nt+=bool(out)
    ok=r.returncode==0
    for l in out:
        ne+=1; ok=ok and re.search(r'max comps [01] ',l) is not None and 'undecided names 0 zeros at an inner corner 0 ' in l
    nb+=not ok; print(k,n_,'OK' if ok else 'PROBLEM rc=%d'%r.returncode,'|',' | '.join(out) or 'no tables',flush=True)
print('TOTAL %d charts with tables, %d edges, PROBLEMS %d'%(nt,ne,nb)); sys.exit(1 if nb else 0)

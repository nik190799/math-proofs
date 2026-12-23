# Test, in addition to edges_check.py, of a consequence of (O) and (E') of Section 7.5: on each edge of a chart the stored order of vanishing is not larger than the order at any point of the edge.
# usage: components.py WORKDIR [chart numbers]; WORKDIR is the folder used by driver.py (it holds the final tables tab_k).
# A copy of certificate.cpp is changed so that, instead of the certificate, it does this on every edge that has a table: at 1500 equally spaced points
# of the edge it computes which names are real; the edge falls into runs on which this pattern is constant; at the middle of every run the interval
# orders are computed again (an interval order is an upper bound for the true order at that point) and compared with the stored table.
# Output per edge: number of runs, the largest number of separate runs on which one name is real, and the number of table entries above the local order.
# A run on which some names have undecided reality is reported as 'undecided run' and is compared as well.
# This is a test at finitely many points, in interval arithmetic; an interval order is only an upper bound for the true order. It is not a proof.
import subprocess,sys,os,json
W=os.path.abspath(sys.argv[1]); HERE=os.path.dirname(os.path.abspath(__file__)); J=json.load(open(os.path.join(HERE,'charts.json')))
s=open(os.path.join(HERE,'certificate.cpp')).read()
i=s.index(' if(getenv("DUMP")){ FILE*h'); s=s[:i]+r'''
 {int NN=2*nm.size(); auto go=[&](Tab&t,bool el,D lo,D hi){ if(!t.n)return; vector<vector<char>> P; vector<D> X; int M=1500; curV=&t.v; for(int q=0;q<M;q++){ D x=lo+(hi-lo)*(q+.5)/M; X.push_back(x); vector<char> v(NN); if(el){static Ev<NU,1> e; base(e,I(0.),I(x)); for(int a=0;a<NN;a++)v[a]=e.st[a];} else {static Ev<1,NT> e; base(e,I(x),I(0.)); for(int a=0;a<NN;a++)v[a]=e.st[a];} P.push_back(v);} curV=0;
  vector<D> pts; int maxr=0; for(int a=0;a<NN;a++){int c=0;for(int q=0;q<M;q++)if(P[q][a]==1&&(!q||P[q-1][a]!=1))c++; maxr=max(maxr,c);} int s0=0; for(int q=1;q<=M;q++)if(q==M||P[q]!=P[s0]){ bool w=false; for(char c:P[s0])w|=c==2; if(w){int u=0;for(char c:P[s0])u+=c==2;printf("[undecided run x %g..%g, names %d] ",X[s0],X[q-1],u);} pts.push_back(X[(s0+q-1)/2]); s0=q;}
  Tab n; long bad=0,badt=0,badd=0; for(D x:pts){ n.init(NN); if(el)record<NU,1>(n,0,x,1,0); else record<1,NT>(n,x,0,0,1); for(size_t k=0;k<n.f.size();k++)if(n.f[k]>=0&&t.f[k]>n.f[k])bad++; for(size_t k=0;k<n.t.size();k++)if(n.t[k]>=0&&t.t[k]>n.t[k])badt++; for(size_t k=0;k<nm.size();k++)for(int w=0;w<2;w++)badd+=n.v.disc[k][w]<t.v.disc[k][w]; }
  printf("%s edge: runs %zu, most runs of one name %d, table above local order: pair %ld third %ld disc %ld\n",el?"U":"T",pts.size(),maxr,bad,badt,badd);fflush(stdout); };
  go(TL,true,TM0,TM1); go(TT,false,L0,L1); return 0;} }
'''
s=s.replace('(getenv("FPRUN")?1:8)','1')
open(W+'/comp.cpp','w').write(s)
for f in range(3):
    if not os.path.exists('%s/names%d.txt'%(W,f)): subprocess.check_call(['cp',os.path.join(HERE,'names%d.txt'%f),W])
subprocess.check_call(['g++','-O2','-march=native','-ffp-contract=off','-frounding-math','-std=c++17','-w',W+'/comp.cpp','-o',W+'/comp'])
nb=0; nt=0
for k in [int(x) for x in sys.argv[2:]] or range(len(J)):
    n_,f,te,sg,L,T,n,e=J[k]; tab='%s/tab_%d'%(W,k)
    if os.path.getsize(tab)<=8: print(k,n_,'no tables'); continue
    r=subprocess.run([str(x) for x in ['timeout',300,W+'/comp',f,te,sg,1,L[0],L[1],T[0],T[1],10,1e-5,1,1]],cwd=W,env={**os.environ,**{a:str(v) for a,v in e.items()},'TAB':tab},capture_output=True,text=True)
    out=r.stdout.strip().split('\n'); nt+=1
    ok=r.returncode==0 and all(l.endswith('pair 0 third 0 disc 0') and 'most runs of one name 1,' in l or 'most runs of one name 0,' in l for l in out if 'edge' in l) and any('edge' in l for l in out)
    nb+=not ok; print(k,n_,'OK' if ok else 'PROBLEM rc=%d'%r.returncode,'|',' | '.join(out),flush=True)
print('TOTAL %d charts with tables, PROBLEMS %d'%(nt,nb)); sys.exit(1 if nb else 0)

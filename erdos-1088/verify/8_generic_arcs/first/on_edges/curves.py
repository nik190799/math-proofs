# The curve L(1-t) = 2pi/3 in (out) is the edge U = 0 of the charts 68 and 69, and it consists of admissible shapes.  This program runs the certificate on this edge itself (Claim C14(ii) in (out)):
# U = 0 fixed, no division by powers of U, the orders on the edge T = 0 taken from the stored tables.  For a pair of circles whose discriminant has positive stored order on U = 0 the discriminant is 0
# at U = 0: the two circles touch, there is one common point (h = 0 exactly), and its order on T = 0 is the minimum of the orders of the two
# names (the sum over the two signs of a difference is analytic in (U, T) and divisible by T^k; at U = 0 it is 2 or 4 times the difference).
# usage: curves.py BIN TABDIR  (BIN: scratch folder for the compiled program; TABDIR: the work folder of driver.py with tab_68, tab_69)
# The curves in (sym) are treated by 12_joint/first/ev_curves.py.  exit 0 iff both edges close at K = 9.
import json,sys,os,subprocess,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); UP=os.path.join(H,'..'); W=os.path.abspath(sys.argv[1]); TABS=os.path.abspath(sys.argv[2]); os.makedirs(W,exist_ok=True)
s=open(os.path.join(UP,'certificate.cpp')).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
rep('int EP[4]={0,0,0,0}','vector<char> ZD; int EP[4]={0,0,0,0}')
rep('   if(vd[0]>N||vd[1]>M){','   bool zd=!ZD.empty()&&ZD[k]; if(zd)vd={0,0};\n   if(vd[0]>N||vd[1]>M){')
rep('if(dh.c[0][0].h<0&&!nanI(dh.c[0][0])){continue;}','if(!zd&&dh.c[0][0].h<0&&!nanI(dh.c[0][0])){continue;}')
rep('bool nb=vn[0]<vD[0]||vn[1]<vD[1]||xa<0||xb<0;','if(zd)xa=xb=0; bool nb=vn[0]<vD[0]||vn[1]<vD[1]||xa<0||xb<0;')
rep('   if(odd||!(dh.c[0][0].lo()>0)){st=2;','   if(zd){hh=X(I(0));}\n   else if(odd||!(dh.c[0][0].lo()>0)){st=2;')
rep('   for(int b=0;b<2;b++){ X h=b?','   for(int b=0;b<(zd?1:2);b++){ X h=b?')
rep(' if(getenv("DUMP")){',r''' { ifstream z(getenv("ZDF")); int x; while(z>>x)ZD.push_back(x); assert((int)ZD.size()==m); int cnt=0; for(char c:ZD)cnt+=c;
   auto F=[&](int a,int b,int q)->signed char&{return TT.f[((size_t)min(a,b)*NN+max(a,b))*EQ+q];};
   // order for the pair (a,b), a<b, equality q; for the exchanged pair of signs the names keep their places because a/2 != b/2
   for(int a=0;a<NN;a++)for(int b=a+1;b<NN;b++)if(a/2!=b/2&&(ZD[a/2]||ZD[b/2])&&!(a&1&&ZD[a/2])&&!(b&1&&ZD[b/2]))for(int q=0;q<EQ;q++){ int v=99; for(int s=0;s<=ZD[a/2];s++)for(int t=0;t<=ZD[b/2];t++)v=min(v,(int)F(a+s,b+t,q)); F(a,b,q)=max(v,0);}
   for(int a=0;a<NN;a+=2)if(ZD[a/2])for(int q=0;q<32;q++)TT.t[a*32+q]=max(0,(int)min(TT.t[a*32+q],TT.t[(a+1)*32+q]));
   printf("zero discriminants %d\n",cnt); }
 if(getenv("DUMP")){''')
open(os.path.join(W,'slice.cpp'),'w').write(s)
subprocess.run(['cp',os.path.join(UP,'field.h'),W],check=True)
for f in range(3): subprocess.run(['cp',os.path.join(UP,'names%d.txt'%f),W],check=True)
subprocess.run('g++ -O2 -march=native -ffp-contract=off -frounding-math -std=c++17 -w -o slicecert slice.cpp',shell=True,cwd=W,check=True)
J=json.load(open(os.path.join(UP,'charts.json'))); bad=0
for k in (68,69):
    n,f,te,sg,L,T,_,e=J[k]; env={**os.environ,**{a:str(v) for a,v in e.items()},'NOU':'1','ALLBAD':'1'}
    b=open(os.path.join(TABS,'tab_%d'%k),'rb').read(); N=int(np.frombuffer(b[:4],np.int32)[0]); sz=0 if N==0 else 4+2*N+32+N*N*130+N*32-4
    b2=b[4+sz:]; assert np.frombuffer(b2[:4],np.int32)[0]==N and len(b2)==4+sz,(len(b2),sz,N)          # keep only the table of the edge T = 0
    open(os.path.join(W,'slice_%d'%k),'wb').write(np.int32(0).tobytes()+b2)
    open(os.path.join(W,'zd_%d'%k),'w').write(' '.join('1' if x>0 else '0' for x in np.frombuffer(b[4:4+N],np.int8)[0::2]))   # positive order of the discriminant on U = 0
    env['ZDF']=os.path.join(W,'zd_%d'%k); env['TAB']=os.path.join(W,'slice_%d'%k); K=7 if f==0 else 9
    r=subprocess.run([str(x) for x in ['./slicecert',f,te,sg,1,0,0,T[0],T[1],K,1e-5,1,1]],cwd=W,env=env,capture_output=True,text=True)
    o=[l for l in r.stdout.split('\n') if 'SUM fam' in l or l.startswith('zero')]; ok=r.returncode==0 and any('SUM fam' in l and l.strip().endswith('bad 0') for l in o)
    t2='CLOSED'
    bad+=not ok; print(k,'edge U=0, K =',K,t2 if ok else 'NOT CLOSED',' | '.join(o),r.stderr[-200:] if r.returncode else '',flush=True)
print('RESULT', 'both edges closed' if not bad else 'FAILED'); sys.exit(1 if bad else 0)

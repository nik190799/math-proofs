// three.cpp T0 MINW [T1]: Claim C12a (Lemma 27(d)), first program. Base O, p_k=e^{ikt}, k=0..3, t in [t0,60 deg]. Claim: no isosceles 5-set M containing O, M inside B(O,.2), with {p0..p3} u M satisfying the necessary conditions below.
// M = {O} u { s v_j }, v_j = template point j minus template point o (unit circumradius), rotated by phi.  g_i(m) = (1-|m-p_i|^2)/s = 2 v.u_i - s|v|^2 ; lambda = (1-c1^2)/s, c1^2 = 2-2cos t, so lambda*s = 2cos t - 1.
// far distances lie in (.8,1.2), |mm'|<.4 , c2,c3>1.6: so a 4-set {m,p0,p1,p3}, {m,p0,p2,p3} repeats iff two of its g's agree or one g = lambda; {m,m',p_i,p_j}: two of four g's agree or (|i-j|=1) one = lambda.
// Environment CH=2: the same for t near pi/6 (Lemma 27(e)), with c2 in place of c1: c1, c3 are outside (.8,1.2) and c1 > .4; lambda = (1-c2^2)/s may be negative.
#include "../../third/geometry.h"
D t0; int o_; struct Tm{D x,y;}; vector<Tm> T5; const char*nmT; long nb=0,nopen=0; bool PL1=getenv("PL1"),PL2=getenv("PL2"),SHOW=getenv("SHOW"),PL3=getenv("PL3"),PL4=getenv("PL4"); D MINW=1e-4; int CH=getenv("CH")?atoi(getenv("CH")):1; int NP;
D rho[5],al[5]; // polar, alpha in turns; error <1e-14
I pad(D x){return mkI(x-1e-14,x+1e-14);}
bool eq(I a,I b){return ov(a,b);}
// box: l=lambda, s, f=phi (turns), t. returns true if possible
bool poss(I l,bool linf,I s,I f,I t){ I tt=t*inv(PI2); I c=cos1(pt(CH)*tt); I kap=pt(2)*c-pt(1); if(PL3)kap=kap*pt(1.01); if(!linf){ if(!ov(l*s,kap))return false; } else if(CH==1?lo(pt(5)*s)>kap.h:lo(pt(5)*s)>max(kap.h,kap.m))return false; // linf: lambda>=5
 I g[5][4]; for(int j=0;j<NP;j++){ if(lo(s*pad(rho[j]))>=.2)return false; for(int i=0;i<4;i++) g[j][i]=pt(2)*pad(rho[j])*cos1(f+pad(al[j])-pt(i-1.5)*tt)-s*sqr(pad(rho[j])); }
 auto L=[&](I x){return !linf&&!PL2&&ov(x,l);};
 for(int j=0;j<NP;j++) for(int k:{1,2}){ I a=g[j][0],b=g[j][k],d=g[j][3]; if(!(eq(a,b)||eq(a,d)||eq(b,d)||L(a)||L(b)||L(d)))return false; }
 if(!PL1) for(int j=0;j<NP;j++)for(int q=0;q<j;q++)for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){ I x[4]={g[j][a],g[j][b],g[q][a],g[q][b]}; bool ok=false; for(int u=0;u<4&&!ok;u++){ for(int w=0;w<u;w++)if(eq(x[u],x[w]))ok=true; if(b==a+CH&&!PL4&&L(x[u]))ok=true; } if(!ok)return false; }
 return true; }
void test(const char*fn){ ifstream f(fn); string tag; D t,s; int np; map<string,array<int,2>> R; while(f>>tag>>t>>s>>np){ NP=np; for(int j=0;j<np;j++)f>>rho[j]>>al[j]; D lam=(2*cos(t)-1)/s; auto w=[&](D x,D e){return mkI(x-e,x+e);}; bool any=false; for(D e:{1e-7,1e-4}){ bool r=poss(w(lam,e),false,w(s,e*s),w(.3,e),w(t,e*1e-2)); if(e==1e-7)any=r; } R[tag][any]++; } for(auto&x:R)printf("%s: refused %d possible %d\n",x.first.c_str(),x.second[0],x.second[1]); }
struct Bx{D a[4],b[4]; bool inf;};
int main(int ac,char**av){ fesetround(FE_UPWARD); PI2={-6.283185307179586,6.283185307179587}; if(getenv("TEST")){test(getenv("TEST"));return 0;} t0=atof(av[1]); D t1=ac>3?atof(av[3]):1.04719755119660; MINW=atof(av[2]); D P=6.283185307179586; vector<pair<string,vector<Tm>>> TS; vector<Tm> S,Q,R; for(int k=0;k<4;k++)S.push_back({cos(P*k/4),sin(P*k/4)}); S.push_back({0,0}); for(int k=0;k<5;k++)Q.push_back({cos(P*k/5),sin(P*k/5)}); for(int k=0;k<4;k++)R.push_back(Q[k]); R.push_back({0,0}); TS={{"S5",S},{"P5",Q},{"P4",R}};
 long tot=0; for(auto&[nm,X]:TS)for(int o=0;o<5;o++){ if((nm=="S5"&&o>0&&o<4)||(nm=="P5"&&o>0))continue; NP=0; for(int j=0;j<5;j++)if(j!=o){ D x=X[j].x-X[o].x,y=X[j].y-X[o].y; rho[NP]=hypot(x,y); al[NP]=atan2(y,x)/P; NP++; }
  if(getenv("DROP"))NP-=atoi(getenv("DROP")); // control: fewer points
  vector<Bx> st; for(int z=0;z<2;z++){Bx b; b.inf=z; D A[4]={CH==1?0.:-5.,0,0,t0},C[4]={5,.35,1,t1}; for(int i=0;i<4;i++){b.a[i]=A[i];b.b[i]=C[i];} if(z)b.b[0]=0; st.push_back(b);} D W[4]={5,.35,1,t1-t0+1e-9}; W[3]=.35; long n=0,op=0; Bx fo{};
  while(!st.empty()){ Bx b=st.back(); st.pop_back(); n++; if(!poss(mkI(b.a[0],b.b[0]),b.inf,mkI(b.a[1],b.b[1]),mkI(b.a[2],b.b[2]),mkI(b.a[3],b.b[3])))continue; int k=0;D w=-1; D sc[4]={5,2.5,1./1.0,2.5}; for(int i=b.inf;i<4;i++){D x=(b.b[i]-b.a[i])/sc[i]; if(x>w){w=x;k=i;}} if(w<MINW){op++;if(op==1)fo=b; if(op>200)break; continue;} Bx c=b; D m=b.a[k]+(b.b[k]-b.a[k])/2; b.b[k]=m;c.a[k]=m; st.push_back(b);st.push_back(c); if(n>400000000)  {op=-1;break;} }
  printf("%s o=%d boxes %ld open %ld %s",nm.c_str(),o,n,op,op?"OPEN":"closed"); if(op)printf(" e.g. lambda %.4f%s s %.5f phi %.5f t %.5f",fo.a[0],fo.inf?"inf":"",fo.a[1],fo.a[2],fo.a[3]); puts(""); fflush(stdout); tot+=op; }
 puts(tot?"NOT CLOSED":"CLOSED"); }

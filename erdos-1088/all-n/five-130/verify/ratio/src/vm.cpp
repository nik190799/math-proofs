// vm GOAL w0 mw l0 l1 : cone V (near-vertical far points). K in V: only edges |ya|=|zb| and |yz|=d are possible; edges depend only on (x,N), N=|.|^2. States (x,N) (each <=2 points, +-h).
// y = state with the largest |x|, x>0; scale: x/x_y=:X in [-1,1], lam=1/x_y in [l0,l1], N'=(N_z-N_y)/x_y =: nu. L(z,b)=nu+lam b^2-2bX. y: X=1,nu=0. Boxes (lam,c).
// Candidates z: two edges, or |yz|=1-+c with edge (0,0). Goal: number of states <=GOAL.
#include "kk.h"
struct S{I X,nu,rho,kap,L[5];bool ex;int sr[4];int e,f,k;};static I LAM,C;   // ex: rho=(sr0+sr1*c)/(sr2+sr3*c) exactly
static vector<S> Z;static S Y;static D DSL=5e-4; // |yz|=d: | |x-x'|-d |<=DSL (d about 1,2)
static void fin(S&z){for(int b=0;b<5;b++){z.L[b]=z.nu+LAM*sq(AX[b])-I(2)*AX[b]*z.X;}}
static bool eqr(const S&a,const S&b){if(!a.ex||!b.ex)return false;const int*p=a.sr,*q=b.sr;return p[0]*q[2]==q[0]*p[2]&&p[0]*q[3]+p[1]*q[2]==q[0]*p[3]+q[1]*p[2]&&p[1]*q[3]==q[1]*p[3];}   // the quotients are the same function of c (whole numbers)
// real |x-x'| in [lo,hi]
static void dxr(const S&a,const S&b,D&lo,D&hi){I q;if(eqr(a,b))q=a.kap-b.kap;else{I d=a.X-b.X;D m=d.l>0?d.l:d.h<0?-d.h:0,M=max(fabs(d.l),fabs(d.h));lo=m/LAM.h*(1-1e-12);hi=LAM.l>0?M/LAM.l*(1+1e-12):1e300;if(LAM.l>0){I w=d*inv(LAM);D m2=w.l>0?w.l:w.h<0?-w.h:0;lo=max(lo,m2*(1-1e-12));hi=min(hi,max(fabs(w.l),fabs(w.h))*(1+1e-12));}return;}lo=q.l>0?q.l:q.h<0?-q.h:0;hi=max(fabs(q.l),fabs(q.h));}
static int dmask(D lo,D hi){int m=0;D c0=C.l,c1=C.h;auto in=[&](D a,D b){return lo<=b+1e-12&&hi>=a-1e-12;};if(in(0,c1))m|=1;if(in(0,2*c1))m|=4;if(in(1-DSL,1))m|=2;if(in(2-DSL,2))m|=8;if(in(1-c1-DSL,1-c0))m|=16;if(in(1+c0-DSL,1+c1))m|=32;return m;}
static u32 emask(const S&y,const S&z){u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(ov(y.L[a],z.L[b]))m|=1u<<(5*a+b);return m;}
static bool relD(u32 m,int dm,bool orb,const vector<int>&pre){CY=-1;for(int d=-1;d<6;d++){if(d>=0&&!(dm>>d&1))continue;u8 rem=d<0?255:255&~HD[d];NCH=0;u32 al=m;int id=0,an=0;for(int e:pre){rem&=~HE[e];al=drop(al,e);id+=e/5==e%5;an+=NEG[e/5]==e%5;CHO[NCH++]=e;}if(!rem||cover(rem,al,id,an))return true;}return false;}
static bool mirror(const S&a,const S&b){return ov(a.X,-b.X)&&ov(a.nu,b.nu);}
static bool comp(const S&y,const S&z,bool setx){D lo,hi;dxr(y,z,lo,hi);if(mirror(y,z))return true;
  // Lemma 15: two different points of K, same sign of h or after reflection, |x|>=.56, |x-x'|<=.045: impossible
  if(hi<=.045){D x=max(y.X.l,-y.X.h);if(x>0&&x*1/LAM.h>=.61&&LAM.h>0)return false;}
  if(setx){EPO++;XNUM=y.X;XDEN=LAM;}return relD(emask(y,z),dmask(lo,hi),false,{});}
static void cand(){Z.clear();EPO++;XNUM=I(1);XDEN=LAM;{S z=Y;z.X=I(-1);z.rho=I(-1);z.kap=I(0);z.sr[0]=-1;z.sr[1]=0;z.sr[2]=1;z.sr[3]=0;z.e=-1;z.f=-1;fin(z);Z.push_back(z);}
 for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;
   int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];S z;z.e=e;z.f=f;z.k=0;
   if(!p1&&p){ // F(lam(s+a)-2)=c q1(lam(r+b)-2X), |X|<=1
     I F=I(p)+I(q)*C;I l=F*(LAM*(AX[s]+AX[a])-I(2)),rr=C*I(q1)*(LAM*(AX[r]+AX[b])-I(-2,2));if(!ov(l,rr))continue;z.ex=false;z.X=I(-1,1);z.nu=Y.L[a]-LAM*sq(AX[b])+I(2)*AX[b]*z.X;z.k=1;fin(z);Z.push_back(z);continue;}
   if(!p1)z.rho=I((D)q/q1);else if(p==p1&&q==q1)z.rho=I(1);else if(p==-p1&&q==-q1)z.rho=I(-1);else{I G=I(p1)+I(q1)*C,F=I(p)+I(q)*C;z.rho=F*(p1>0?inv(G):-inv(-G));}
   if(p1)z.sr[0]=p,z.sr[1]=q,z.sr[2]=p1,z.sr[3]=q1;else z.sr[0]=q,z.sr[1]=0,z.sr[2]=q1,z.sr[3]=0;z.ex=true;
   z.kap=((AX[r]+AX[b])-z.rho*(AX[s]+AX[a]))*I(.5);z.X=z.rho+LAM*z.kap;if(z.X.l>1+1e-12||z.X.h<-1-1e-12)continue;z.nu=Y.L[a]-LAM*sq(AX[b])+I(2)*AX[b]*z.X;fin(z);z.L[r]=meet(z.L[r],Y.L[s]);z.L[b]=meet(z.L[b],Y.L[a]);
   D lo,hi;dxr(Y,z,lo,hi);if(hi<=.045&&1/LAM.h>=.61)continue;XNUM=I(1);if(!relD(emask(Y,z),dmask(lo,hi),false,{e,f}))continue;Z.push_back(z);}
 for(int d=0;d<2;d++){S z=Y;z.k=2;z.e=0;z.f=d;I dd=d?I(1)+C:I(1)-C;z.kap=-(dd-I(0,DSL));z.X=I(1)+LAM*z.kap;z.nu=I(0);fin(z);Z.push_back(z);}}
static vector<vector<char>> A;static long NO;static int cliq(vector<int> P,int need){ // true(1): clique of size need may exist
  if(need<=0)return 1;if((int)P.size()<need)return 0;if(++NO>200000)return 1;vector<vector<int>> cl;for(int i:P){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(A[i][j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}if((int)cl.size()<need)return 0;
  vector<int> o;vector<int> col;for(size_t k=0;k<cl.size();k++)for(int i:cl[k])o.push_back(i),col.push_back(k+1);while(o.size()){if(col.back()<need)return 0;int v=o.back();o.pop_back();col.pop_back();vector<int> Q;for(int i:o)if(A[v][i])Q.push_back(i);if(cliq(Q,need-1))return 1;}return 0;}
int main(int ac,char**v){setup(0);int GOALS=atoi(v[1]);D w0=atof(v[2]),mw=atof(v[3]),l0=atof(v[4]),l1=atof(v[5]);const D CM=.00471;long n=0,left=0;int mx=0;
 function<void(D,D,D,D)>rec=[&](D a,D b,D p,D q){D w1=(b-a),w2=(q-p)*10,w=max(w1,w2);if(w<=w0){n++;LAM=par(a,b,0);LAM.cut(a,b);C=par(p,q,1);C.cut(p,q);setc(C);Y.X=I(1);Y.nu=I(0);Y.rho=I(1);Y.kap=I(0);Y.ex=true;Y.sr[0]=Y.sr[2]=1;Y.sr[1]=Y.sr[3]=0;fin(Y);cand();int m=Z.size();A.assign(m,vector<char>(m,0));vector<char> tr(1);
   for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j)A[i][j]=comp(Z[i],Z[j],true);for(int i=0;i<m;i++)for(int j=0;j<i;j++)A[i][j]=A[j][i]=A[i][j]&&A[j][i];vector<int> P(m);iota(P.begin(),P.end(),0);NO=0;bool bad=cliq(P,GOALS);// y + GOALS others = GOALS+1 states
   if(getenv("SHOW")){int k=1;while(NO=0,cliq(P,k))k++;printf("box lam %g %g c %g %g: cand %d, states <= %d\n",a,b,p,q,m,k);if(atoi(getenv("SHOW"))>1)for(auto&z:Z)printf("  k%d e%d%d,%d%d X[%.4f,%.4f] nu[%.4f,%.4f]\n",z.k,z.e/5,z.e%5,z.f/5,z.f%5,z.X.l,z.X.h,z.nu.l,z.nu.h);}
   if(!bad)return;if(w<mw){left++;if(left<10)printf("left lam %g %g c %g %g cand %d\n",a,b,p,q,m);return;}}
  if(w1>=w){D m=(a+b)/2;rec(a,m,p,q);rec(m,b,p,q);}else{D m=(p+q)/2;rec(a,b,p,m);rec(a,b,m,q);}};
 rec(l0,l1,0,CM);printf("VM lam %g,%g goal %d: boxes %ld left %ld %s\n",l0,l1,GOALS,n,left,left?"OPEN":"closed");}

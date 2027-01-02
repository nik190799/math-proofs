// vm2 GOAL w0 mw U : corner lam->0, c->0 of vm.cpp, two charts: lam=u*l, c=u*g with (l,g)=(1,t) or (t,1), t in [0,1], u in [0,U]. All quantities = exact limit + u*(first order).
//  cone V (near-vertical far points). K in V: only edges |ya|=|zb| and |yz|=d are possible; edges depend only on (x,N), N=|.|^2. States (x,N) (each <=2 points, +-h).
// y = state with the largest |x|, x>0; scale: x/x_y=:X in [-1,1], lam=1/x_y in [l0,l1], N'=(N_z-N_y)/x_y =: nu. L(z,b)=nu+lam b^2-2bX. y: X=1,nu=0. Boxes (lam,c).
// Candidates z: two edges, or |yz|=1-+c with edge (0,0). Goal: number of states <=GOAL.
#include "kk.h"

static I UU,Lg,Gg,LAM,C;struct S{D r0,nu0;I X1,X,nu1;D L0[5];I L1[5];int e,f,k;};static vector<S> Z;static S Y;static const D DSL=5e-4;
static I aa(int i){return I(PP[i])+I(QQ[i])*C;}
static void fin(S&z){z.X=I(z.r0)+UU*z.X1;for(int b=0;b<5;b++){z.L0[b]=z.nu0-2*PP[b]*z.r0;z.L1[b]=z.nu1+Lg*sq(aa(b))-I(2)*(I(PP[b])*z.X1+I(QQ[b])*Gg*z.X);}}
// D_(c)+N_(c)*lam=0 possible? (x_y=1/lam), exact factor u taken out
static bool tri2(int e,int f,int g,D r0,const I&X1){NOTRI=false;triOK(e,f,g);if(e>f)swap(e,f);if(f>g)swap(f,g);if(e>f)swap(e,f);Tri&t=TRI[(e*25+f)*25+g];if(t.st==1)return true;
  // the abscissa is x=(r0+u X1)/lam: D_(c)(r0+u X1)+N_(c) lam
  I X=I(r0)+UU*X1;D c0=t.D_.c[0]*r0;if(c0!=0){I o(0),pw(1);for(int i=0;i<5;i++){o=o+pw*(I((D)t.D_.c[i])*X+I((D)t.N_.c[i])*LAM);pw=pw*C;}return z0(o);}
  I o=I((D)t.D_.c[0])*X1+I((D)t.N_.c[0])*Lg,pw=Gg;for(int i=1;i<5;i++){o=o+pw*(I((D)t.D_.c[i])*X+I((D)t.N_.c[i])*LAM);pw=pw*C;}return z0(o);}
static D T0;static I T1;static bool add2(int e){for(int i=0;i<NCH;i++)for(int j=0;j<i;j++)if(!tri2(CHO[i],CHO[j],e,T0,T1))return false;return true;}
static bool cover2(u8 rem,u32 al,int id,int an){if(!rem)return true;int k=__builtin_ctz(rem);for(int i=0;i<3;i++)for(int j=0;j<3;j++){int s=TT[k][i],r=TT[k][j],e=5*s+r;if(!(al>>e&1))continue;int i2=id+(s==r),a2=an+(NEG[s]==r);if(i2>1||a2>1)continue;u32 a=al;for(int t=0;t<5;t++)a&=~(1u<<(5*s+t)|1u<<(5*t+r));if(!add2(e))continue;CHO[NCH++]=e;bool ok=cover2(rem&~HE[e],a,i2,a2);NCH--;if(ok)return true;}return false;}
// possible D: |X1-X1'| = l*|x-x'|
static int dmask(const S&a,const S&b){if(a.r0!=b.r0)return 0;I d=a.X1-b.X1;int m=0;for(int sg=0;sg<2;sg++){I q=sg?-d:d;auto in=[&](const I&lo,const I&hi){return (q-Lg*hi).l<=1e-12&&(q-Lg*lo).h>=-1e-12;};if(in(I(0),C))m|=1;if(in(I(0),C*I(2)))m|=4;if(in(I(1-DSL),I(1)))m|=2;if(in(I(2-DSL),I(2)))m|=8;if(in(I(1-DSL)-C,I(1)-C))m|=16;if(in(I(1-DSL)+C,I(1)+C))m|=32;}return m;}
static u32 emask(const S&y,const S&z){u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(y.L0[a]==z.L0[b]&&ov(y.L1[a],z.L1[b]))m|=1u<<(5*a+b);return m;}
static bool relD(u32 m,int dm,const vector<int>&pre){CY=-1;for(int d=-1;d<6;d++){if(d>=0&&!(dm>>d&1))continue;u8 rem=d<0?255:255&~HD[d];NCH=0;u32 al=m;int id=0,an=0;for(int e:pre){rem&=~HE[e];al=drop(al,e);id+=e/5==e%5;an+=NEG[e/5]==e%5;CHO[NCH++]=e;}if(!rem||cover2(rem,al,id,an))return true;}return false;}
static bool mirror(const S&a,const S&b){return a.r0==-b.r0&&a.nu0==b.nu0&&ov(a.X1,-b.X1)&&ov(a.nu1,b.nu1);}
static bool nearP(const S&a,const S&b){if(a.r0!=b.r0||a.r0==0)return false;I d=a.X1-b.X1;return (d-Lg*I(.045)).h<=0&&(-d-Lg*I(.045)).h<=0;} // Lemma 15 (|x|>=.56)
static bool comp(const S&y,const S&z){if(mirror(y,z))return true;if(nearP(y,z))return false;T0=y.r0;T1=y.X1;return relD(emask(y,z),dmask(y,z),{});}
static void cand(){Z.clear();{S z=Y;z.r0=-1;z.X1=I(0);z.e=z.f=-1;fin(z);Z.push_back(z);}
 for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;
   int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];if(!p1&&p)continue; /* |X'|>1 for u<=.002: 2|F|>=1.9 > 2c(1+lam)*2 */
   S z;z.e=e;z.f=f;z.k=0;I r1(0),rho;if(!p1){z.r0=(D)q/q1;if(p)continue;rho=I(z.r0);}else{z.r0=(D)p/p1;I G=I(p1)+I(q1)*C;int nu=p1*q-p*q1;r1=nu?I((D)nu)*(p1*p1>0?inv(G*I(p1)):I(0)):I(0);rho=I(z.r0)+C*r1;}
   I kap=((aa(r)+aa(b))-rho*(aa(s)+aa(a)))*I(.5);z.X1=Gg*r1+Lg*kap;if(fabs(z.r0)>1)continue;if(z.r0==1&&z.X1.l>1e-12)continue;if(z.r0==-1&&z.X1.h<-1e-12)continue;
   z.X=I(z.r0)+UU*z.X1;z.nu0=-2*PP[a]+2*PP[b]*z.r0;z.nu1=I(-2*QQ[a])*Gg+Lg*(sq(aa(a))-sq(aa(b)))+I(2)*(I(PP[b])*z.X1+I(QQ[b])*Gg*z.X);fin(z);if(z.L0[r]!=Y.L0[s]||z.L0[b]!=Y.L0[a]){puts("L0");exit(1);}z.L1[r]=meet(z.L1[r],Y.L1[s]);z.L1[b]=meet(z.L1[b],Y.L1[a]);
   if(nearP(Y,z))continue;T0=1;T1=I(0);if(!relD(emask(Y,z),dmask(Y,z),{e,f}))continue;Z.push_back(z);}
 for(int d=0;d<2;d++){S z=Y;z.k=2;z.e=0;z.f=d;I dd=d?I(1)+C:I(1)-C;z.X1=-(Lg*(dd-I(0,DSL)));fin(z);Z.push_back(z);}}
static vector<vector<char>> A;static long NO;static int cliq(vector<int> P,int need){ // true(1): clique of size need may exist
  if(need<=0)return 1;if((int)P.size()<need)return 0;if(++NO>200000)return 1;vector<vector<int>> cl;for(int i:P){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(A[i][j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}if((int)cl.size()<need)return 0;
  vector<int> o;vector<int> col;for(size_t k=0;k<cl.size();k++)for(int i:cl[k])o.push_back(i),col.push_back(k+1);while(o.size()){if(col.back()<need)return 0;int v=o.back();o.pop_back();col.pop_back();vector<int> Q;for(int i:o)if(A[v][i])Q.push_back(i);if(cliq(Q,need-1))return 1;}return 0;}

int main(int ac,char**v){setup(0);int GOALS=atoi(v[1]);D w0=atof(v[2]),mw=atof(v[3]),U=atof(v[4]);for(int ch=0;ch<2;ch++){long n=0,left=0;int mx=0;
 function<void(D,D,D,D)>rec=[&](D a,D b,D p,D q){D w1=(b-a),w2=(q-p)*10,w=max(w1,w2);if(w<=w0){n++;I t=par(a,b,0);t.cut(a,b);UU=par(p,q,1);UU.cut(p,q);Lg=ch?t:I(1);Gg=ch?I(1):t;LAM=UU*Lg;C=UU*Gg;LAM.cut(0,LAM.h);C.cut(0,C.h);setc(C);Y.r0=1;Y.nu0=0;Y.X1=I(0);Y.nu1=I(0);fin(Y);cand();int m=Z.size();A.assign(m,vector<char>(m,0));
   for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j)A[i][j]=comp(Z[i],Z[j]);for(int i=0;i<m;i++)for(int j=0;j<i;j++)A[i][j]=A[j][i]=A[i][j]&&A[j][i];vector<int> P(m);iota(P.begin(),P.end(),0);NO=0;bool bad=cliq(P,GOALS);int k=1;while(NO=0,cliq(P,k))k++;
   if(getenv("SHOW")){printf("box %g %g u %g %g: cand %d, states <= %d\n",a,b,p,q,m,k);if(atoi(getenv("SHOW"))>1)for(auto&z:Z)printf("  k%d e%d%d,%d%d r0 %g X1[%.4f,%.4f] nu %g [%.4f,%.4f]\n",z.k,z.e/5,z.e%5,z.f/5,z.f%5,z.r0,z.X1.l,z.X1.h,z.nu0,z.nu1.l,z.nu1.h);}
   if(!bad){mx=max(mx,k);return;}if(w<mw){left++;if(left<10)printf("left t %g %g u %g %g cand %d states %d\n",a,b,p,q,m,k);return;}}
  if(w1>=w){D m=(a+b)/2;rec(a,m,p,q);rec(m,b,p,q);}else{D m=(p+q)/2;rec(a,b,p,m);rec(a,b,m,q);}};
 rec(0,1,0,U);printf("VM2 chart %d U %g goal %d: boxes %ld left %ld max states in closed boxes %d %s\n",ch,U,GOALS,n,left,mx,left?"OPEN":"closed");}}

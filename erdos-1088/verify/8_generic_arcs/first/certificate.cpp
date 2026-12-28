#include <unordered_map>
#include <functional>
// Certified upper bound for w over boxes (L,tau): L = angular span, t = te + sg*tau^ex.  
// Nodes: pairs of circles about two of the four points, with a branch.  Two nodes are joined unless the mirror rule (Lemma 21 of the text; block
// MIRROR RULE) shows that some 4-set {z,z',x,y}, x,y in {O,p1..p4}, has six different distances.  Points near O: Lemma 20 (4 points; block NINE RULE: 9).  Every closed box has clique number <= K.  I = interval (stored as -lo, hi, rounded upwards),
// J<N,M> = Taylor coefficients in the chart variables (U,T).  Charts (environment variable CH and others): see README.md, part 8.
// Compiled with -DFP the same formulas are evaluated in a finite field (field.h); this is used only to find orders of vanishing on edges.
#include <bits/stdc++.h>
#include <cfenv>
using namespace std; typedef double D;
#ifdef FP
#include "field.h"
#else
struct I{D n,h; I(D a=0):n(-a),h(a){} I(D l,D hh):n(-l),h(hh){} D lo()const{return -n;} bool z()const{return !(n<0)&&!(h<0);}};
static inline I operator+(I a,I b){I r;r.n=a.n+b.n;r.h=a.h+b.h;if(r.n!=r.n||r.h!=r.h)return I(-INFINITY,INFINITY);return r;}
static inline I operator-(I a){I r;r.n=a.h;r.h=a.n;return r;}
static inline I operator-(I a,I b){return a+(-b);}
static inline I operator*(I a,I b){I r; D p=a.n*b.n,q=a.h*b.h,s=(-a.n)*b.h,t=a.h*(-b.n); bool bd=p!=p||q!=q||s!=s||t!=t; r.h=max(max(p,q),max(s,t));
 p=(-a.n)*b.n;q=a.n*b.h;s=a.h*b.n;t=(-a.h)*b.h; bd=bd||p!=p||q!=q||s!=s||t!=t; r.n=max(max(p,q),max(s,t)); if(bd||r.n!=r.n||r.h!=r.h)return I(-INFINITY,INFINITY); return r;}
static inline I inv(I a){assert(!a.z()&&a.n==a.n&&a.h==a.h); I r; r.h=1/a.lo(); r.n=(-1)/a.h; return r;} // same sign: 1/[l,h]=[1/h,1/l]
static inline I isqrt(I a){if(a.n!=a.n||a.h!=a.h)return I(0,INFINITY); D l=max(a.lo(),0.),h=max(a.h,0.); D s=sqrt(l); s=max(0.,nextafter(s,0.)); return I(s,sqrt(h));}

#endif
int gapOf[4][4]; vector<char> forb; vector<signed char> own; // forb[node*32+centre*8+gap], own[node*4+centre]
#ifndef FP
static inline I clampI(I r){if(!(r.n<1e30)||!(r.h<1e30))return I(-INFINITY,INFINITY);return r;}
static inline bool nanI(I a){return a.n!=a.n||a.h!=a.h;}
static inline I cap(I a,I b){I r;r.n=min(a.n,b.n);r.h=min(a.h,b.h);if(-r.n>r.h)return a;return r;}
static inline I pad(D v,D e){I r;r.n=-v+e;r.h=v+e;return r;}
#endif
template<int N,int M> struct J{ I c[N+1][M+1];
 J(){} J(I v){c[0][0]=v;}
 J operator+(const J&b)const{J r;for(int i=0;i<=N;i++)for(int j=0;j<=M;j++)r.c[i][j]=c[i][j]+b.c[i][j];return r;}
 J operator-(const J&b)const{J r;for(int i=0;i<=N;i++)for(int j=0;j<=M;j++)r.c[i][j]=c[i][j]-b.c[i][j];return r;}
 J operator*(const J&b)const{J r;for(int i=0;i<=N;i++)for(int j=0;j<=M;j++){I s;for(int k=0;k<=i;k++)for(int l=0;l<=j;l++)s=s+c[k][l]*b.c[i-k][j-l];r.c[i][j]=clampI(s);}return r;}
 J sh(int a,int b)const{J r;for(int i=0;i<=N;i++)for(int j=0;j<=M;j++)r.c[i][j]=(i+a<=N&&j+b<=M)?c[i+a][j+b]:I(-INFINITY,INFINITY);return r;} // divide by L^a tau^b
};
template<int N,int M> J<N,M> up(const J<N,M>&x,int a,int b,I L,I T){ // multiply by L^a tau^b
 J<N,M> l(L),t(T),r=x; if(N>0)l.c[1][0]=I(1); if(M>0)t.c[0][1]=I(1); while(a-->0)r=r*l; while(b-->0)r=r*t; return r;}
template<int N,int M> J<N,M> compose(const J<N,M>&u,const vector<I>&g){ J<N,M> n=u; n.c[0][0]=I(0); J<N,M> r(g[N+M]); for(int k=N+M-1;k>=0;k--){r=r*n; r.c[0][0]=r.c[0][0]+g[k];} return r;}
template<int N,int M> J<N,M> jinv(const J<N,M>&u){ vector<I> g(N+M+1); I v=inv(u.c[0][0]),p=v; for(int k=0;k<=N+M;k++){g[k]=(k&1)?-p:p;p=p*v;} return compose(u,g);}
template<int N,int M> J<N,M> jsqrt(const J<N,M>&u){ vector<I> g(N+M+1); I s=isqrt(u.c[0][0]),v=inv(u.c[0][0]); g[0]=s; for(int k=1;k<=N+M;k++)g[k]=g[k-1]*v*(I(1.5-k)*inv(I(k))); return compose(u,g);}
// s1=sin x/x, c1=(1-cos x)/x ; Taylor coefficients g^(k)/k! on an interval |x|<=7
#ifdef FP
void sc(I x,int K,vector<I>&s,vector<I>&c){ assert(x.b==0); s.assign(K+1,I());c=s; vector<I> f(K+3); f[0]=I(1); for(int i=1;i<K+3;i++)f[i]=f[i-1]*inv(I(i));
 if(x.z()){ for(int k=0;k<=K;k++){ if(k%2==0)s[k]=(k/2)%2?-f[k+1]:f[k+1]; else c[k]=((k-1)/2)%2?-f[k+1]:f[k+1]; } return; }
 u6 A_[121],B_[241]; for(int i=0;i<121;i++)A_[i]=mm((i+(Pm-60))%Pm,GW[0].a); for(int i=0;i<241;i++)B_[i]=mm((i+(Pm-120))%Pm,GW[1].a); assert(GW[0].b==0&&GW[1].b==0&&x.b==0); auto lat=[&](int n1,int n2){u6 v=A_[n1+60]+B_[n2+120]; if(v>=Pm)v-=Pm; return v==x.a;}; /* table of the lattice values */
 bool ok=false; u6 E=1; for(int n1=-60;n1<=60&&!ok;n1++)for(int n2=-120;n2<=120&&!ok;n2++){ if(lat(n1,n2)){ok=true; u6 e1=n1<0?pw(GE[0],Pm-2):GE[0],e2=n2<0?pw(GE[1],Pm-2):GE[1]; E=mm(pw(e1,abs(n1)),pw(e2,abs(n2)));}} if(!ok){puts("ANGLE NOT IN LATTICE");exit(1);}
 u6 Ei=pw(E,Pm-2),h2=pw(2,Pm-2); I co=mk(mm((E+Ei)%Pm,h2)),si=mk(mm(mm((E+Pm-Ei)%Pm,h2),pw(IU,Pm-2))); I d[4]={si,co,-si,-co},ix=inv(x); // sin^(k)
 // x*s(x)=sin x, x*c(x)=1-cos x : coefficients at x0: x0*s_k + s_{k-1} = sin^(k)/k!
 I ps(0),pc_(0); for(int k=0;k<=K;k++){ I a=d[k%4]*f[k],b=-(d[(k+1)%4]*f[k]); if(k==0)b=b+I(1); s[k]=(a-ps)*ix; c[k]=(b-pc_)*ix; ps=s[k];pc_=c[k]; } }
#else
static D P0[64],P1[64];
void sc(I x,int K,vector<I>&s,vector<I>&c){ // long double sums (error < 1e-17*60), then padded by 1e-15 (tail n>=60 at |m|<=7 is < 1e-30)
 typedef long double LD; D m=0.5*(x.lo()+x.h),w=max(x.h-m,m-x.lo()); assert(fabs(m)<=7); s.assign(K+1,I());c=s; static LD fac[70]={0}; if(fac[0]==0){fac[0]=1;for(int i=1;i<70;i++)fac[i]=fac[i-1]*i;}
 static vector<array<LD,60>> cf; while((int)cf.size()<=K){int k=cf.size(); array<LD,60> a; a.fill(0); for(int n=k;n<60;n++)a[n]=fac[n]/(fac[k]*fac[n-k])/fac[n+1]; cf.push_back(a);}
 LD kf=1; for(int k=0;k<=K;k++){ if(k)kf*=k; LD S=0,C=0,pw=1; for(int n=k;n<60;n++){ LD t=cf[k][n]*pw; pw*=m; if(n%2==0)S+=((n/2)%2?-t:t); else C+=(((n-1)/2)%2?-t:t); if(n>24+k&&fabsl(pw)*cf[k][n]<1e-45L&&fabs(m)<4)break;}
  D e=(D)((1e-15L+(LD)w/(k+2))/kf*1.000001L); s[k]=pad((D)S,e+4e-16*fabs((D)S));c[k]=pad((D)C,e+4e-16*fabs((D)C));} }
#endif
struct Name{int li,lj;int i,g,j,h;int rat;D qa,qb;int two;vector<vector<pair<int,int>>> comp;};
D pa[4],pb[4]; vector<pair<D,D>> G; vector<Name> nm; 
D te,sg;int ex; // chart
int CH=0,Q=1; D LS=1; I LC0; D ES=.2,EU=.3; 
#ifndef NU
#define NU 8
#endif
#ifndef NT
#define NT 8
#endif
int EP[4]={0,0,0,0},NOU=0,LA=0; // charts: see README.md, part 8
template<class X> X mono(const X&x,int k){X r(I(1));while(k-->0)r=r*x;return r;}
template<int N,int M> struct Ev{ typedef J<N,M> X; struct C{X x,y;};
 I L,T; vector<int> st; vector<C> z; vector<array<X,4>> d; vector<X> V,LV; vector<array<X,4>> Ld; X r2[8]; X pc[4][4]; X one,Lj,L2; C p[4]; vector<X> sv; vector<char> sf; Ev*cen=0; I mS[4][4],mC[4][4],hC[4][4]; /* sine, cosine of the middle angle, cosine of half the difference */ I hL,hT; // centre evaluation for mean-value tightening
 void tg(X&x,int s){ if((int)sv.size()<=s){sv.resize(s+64);sf.resize(s+64,0);} if(cen){ if(s<(int)cen->sf.size()&&cen->sf[s]){X&y=cen->sv[s]; for(int i=N;i>=0;i--)for(int j=M;j>=0;j--)if(i<N&&j<M)x.c[i][j]=cap(x.c[i][j],clampI(y.c[i][j]+I(i+1)*hL*x.c[i+1][j]+I(j+1)*hT*x.c[i][j+1]));} } else {sv[s]=x;sf[s]=1;} }
 vector<X> dd; // node 2*k+b ; st 0 absent 1 ok 2 wild
};
// valuation table: for quantity q -> (a,b), computed on edges; keyed by running index
struct Val{ vector<array<signed char,2>> disc,num; array<signed char,2> D4[4][4]; bool set=false;};
Val*curV=0,*recV=0; int Ea=0,Eb=0;
template<int N,int M> void base(Ev<N,M>&e,I L,I T){ const I U0=L; typedef J<N,M> X; e.L=L;e.T=T; fill(e.sf.begin(),e.sf.end(),0); X uj(L);if(N>0)uj.c[1][0]=I(1); X tj(T); if(M>0)tj.c[0][1]=I(1); X t=(ex==2)?tj*tj:tj; X Lj=uj; X uq=Q==2?uj*uj:uj;
 if(CH==1)t=uj*uj*t; if(CH==2){Lj=uj*tj;t=uj*uj;} if(CH==3)Lj=X(LC0)+(Q==2?tj*tj:tj)*uj; if(CH==4){Lj=X(LC0)+X(I(LS))*uq; t=uj*tj; if(ex==2)t=t*t;}
 if(CH==9){Lj=X(LC0)+X(I(LS))*mono(uj,EP[0])*mono(tj,EP[1]); t=mono(uj,EP[2])*mono(tj,EP[3]); if(LA==1)Lj=Lj+X(LC0)*t; if(LA==3)Lj=Lj+X(LC0)*t*X(I(.5))*jinv(X(I(1))-t*X(I(.5))); if(LA==2)Lj=Lj+X(LC0)*t*jinv(X(I(1))-t); if(LA==6)Lj=Lj-X(LC0)*t*jinv(X(I(1))+t); if(LA==7){ static const D SX=getenv("SX")?atof(getenv("SX")):1; X xx=X(I(SX))*mono(uj,EP[0])*mono(tj,EP[1]); Lj=X(LC0)+xx; t=(X(I(2*LS))*mono(uj,EP[2])*mono(tj,EP[3])-X(I(4)*inv(I(3)))*xx)*jinv(Lj);} if(LA==5){ static const D SX=getenv("SX")?atof(getenv("SX")):1; X xx=X(I(SX))*mono(uj,EP[0])*mono(tj,EP[1]); Lj=X(LC0)+xx; t=X(I(2))*(X(I(2)*inv(I(5)))*xx-X(I(LS))*mono(uj,EP[2])*mono(tj,EP[3]))*jinv(Lj);} if(LA==8){ static const D UQ=getenv("UQ")?atof(getenv("UQ")):.25; Lj=X(LC0)-X(LC0*I(UQ))*t-X(I(LS))*mono(uj,EP[0])*mono(tj,EP[1]); } /* L=pi-(UQ pi)d-LS*U^a T^b, d=U^c T^e: blow-up of (x/d,d)=(UQ pi,0) */ if(LA==4){Lj=X(LC0)-mono(uj,EP[0])*mono(tj,EP[1]); t=X(I(-2))*(mono(uj,EP[0])*mono(tj,EP[1])*X(inv(I(3)))+X(I(LS))*mono(uj,EP[2])*mono(tj,EP[3]))*jinv(Lj);}} if(CH==5){t=uj*t;} if(CH==6){Lj=uj*tj;t=uj;}
 if(CH)L=Lj.c[0][0];
#ifdef FP
 setang(L,LC0,getenv("LCV")?3:(CH==9||CH==3||CH==4)?(getenv("PI")?2:1):0);
#endif
 
 X tt=J<N,M>(I(te))+J<N,M>(I(sg))*t; if(te==1./3||te==1./5||te==2./5){tt.c[0][0]=tt.c[0][0]+I(-1e-16,1e-16);} e.Lj=Lj;e.L2=Lj*Lj;e.one=X(I(1));
 auto pos=[&](D a,D b){return X(I(a))+X(I(b))*tt;};
 auto pnt=[&](X tau){ X th=Lj*tau; vector<I> s,c; sc(th.c[0][0],N+M,s,c); typename Ev<N,M>::C r; r.x=tau*compose(th,s); r.y=tau*compose(th,c); return r;};
 auto chord=[&](X tau){ X th=Lj*tau*X(I(.5)); vector<I> s,c; sc(th.c[0][0],N+M,s,c); return tau*compose(th,s);};
 for(int k=0;k<4;k++)e.p[k]=pnt(pos(pa[k],pb[k]));
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){auto q=pnt(X(I(.5))*(pos(pa[i],pb[i])+pos(pa[j],pb[j]))),h=pnt(X(I(.5))*(pos(pa[j]-pa[i],pb[j]-pb[i]))); I l=Lj.c[0][0]; e.mS[i][j]=l*q.x.c[0][0]; e.mC[i][j]=I(1)-l*q.y.c[0][0]; e.hC[i][j]=I(1)-l*h.y.c[0][0];}
 vector<X> r(G.size()); for(size_t k=0;k<G.size();k++){r[k]=chord(pos(G[k].first,G[k].second)); e.tg(r[k],k); e.r2[k]=r[k]*r[k]; e.tg(e.r2[k],10+k);}
 X D1[4][4]; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){D1[i][j]=chord(pos(pa[j]-pa[i],pb[j]-pb[i])); e.tg(D1[i][j],20+4*i+j); e.pc[i][j]=e.pc[j][i]=D1[i][j]*D1[i][j];}
 int n=nm.size(); e.st.assign(2*n,0); e.z.resize(2*n); e.d.resize(2*n); e.V.resize(2*n);e.LV.resize(2*n);e.Ld.resize(2*n);
 auto rot=[&](X tau){ auto q=pnt(tau); typename Ev<N,M>::C u; u.x=X(I(1))-Lj*q.y; u.y=Lj*q.x; return u;}; // e^{i L tau}
 for(int k=0;k<n;k++){ Name&w=nm[k]; auto &P=e.p[w.i];
  if(w.rat==2){ D ma=.5*(pa[w.li]+pa[w.lj]),mb=.5*(pb[w.li]+pb[w.lj]); auto q=pnt(pos(ma,mb)); auto u=rot(pos(ma,mb)); X sn=pnt(pos(pa[w.i]-ma,pb[w.i]-mb)).x*X(I(2)); e.z[2*k].x=X(I(2))*P.x-u.x*sn-q.x; e.z[2*k].y=X(I(2))*P.y-u.y*sn-q.y; e.st[2*k]=1; }
  else if(w.rat){ auto q=pnt(pos(w.qa,w.qb)); auto u=rot(pos(pa[w.i]+pa[w.j],pb[w.i]+pb[w.j])); X a=q.x-P.x,b=P.y-q.y; e.z[2*k].x=P.x+u.x*a-u.y*b; e.z[2*k].y=P.y+u.x*b+u.y*a; e.st[2*k]=1; }
  else { bool ln=w.li>=0; X DD=ln?X(I(1)):D1[w.i][w.j]; X r2=e.r2[w.g],s2=e.r2[w.h]; D ma=0,mb=0; X Nn; if(ln){ma=.5*(pa[w.li]+pa[w.lj]);mb=.5*(pb[w.li]+pb[w.lj]); Nn=X(I(-2))*pnt(pos(pa[w.i]-ma,pb[w.i]-mb)).x;} else Nn=e.pc[w.i][w.j]+r2-s2; int S0=40+20*k; e.tg(Nn,S0); X disc=X(I(4))*(ln?r2:e.pc[w.i][w.j]*r2)-Nn*Nn; 
   auto ord=[&](const X&f){array<signed char,2> v={0,0}; // on edge: first nonvanishing order
     if(Ea){int a=0;while(a<=N&&f.c[a][0].z())a++;v[0]=a;} else if(Eb){int b=0;while(b<=M&&f.c[0][b].z())b++;v[1]=b;} return v;};
   array<signed char,2> vd={0,0},vn={0,0},vD={0,0};
   if(recV){ vd=ord(disc);vn=ord(Nn);vD=ord(DD);
      auto mrg=[&](array<signed char,2>&a,array<signed char,2> v){ if(!recV->set)a=v; else {a[0]=min(a[0],v[0]);a[1]=min(a[1],v[1]);}};
      recV->disc.resize(n);recV->num.resize(n); mrg(recV->disc[k],vd);mrg(recV->num[k],vn);if(!ln)mrg(recV->D4[w.i][w.j],vD); else vD={0,0};}
   else if(curV){vd=curV->disc[k];vn=curV->num[k];vD=curV->D4[w.i][w.j]; if(ln)vD={0,0};}
   if(vd[0]>N||vd[1]>M){e.st[2*k]=e.st[2*k+1]=3;continue;}
   e.tg(disc,S0+1); X dh=disc.sh(vd[0],vd[1]); if(vd[0]||vd[1])e.tg(dh,S0+2); if(dh.c[0][0].h<0&&!nanI(dh.c[0][0])){continue;}
   bool odd=(vd[0]&1)||(vd[1]&1); int xa=vd[0]/2-vD[0],xb=vd[1]/2-vD[1]; bool nb=vn[0]<vD[0]||vn[1]<vD[1]||xa<0||xb<0;
   X Dh=DD.sh(vD[0],vD[1]); if(nb||Dh.c[0][0].z()){e.st[2*k]=e.st[2*k+1]=3;continue;}
   X iD=jinv(Dh)*X(I(.5)); X kk=Nn.sh(vD[0],vD[1])*iD; e.tg(kk,S0+3); X hh; int st=1;
   if(odd||!(dh.c[0][0].lo()>0)){st=2; I hv=isqrt(dh.c[0][0]); if(odd){ I u=((vd[0]&1)?U0:I(1))*((vd[1]&1)?T:I(1)); hv=hv*isqrt(u);} 
      for(int a=0;a<=N;a++)for(int b=0;b<=M;b++)hh.c[a][b]=I(-INFINITY,INFINITY); hh.c[0][0]=hv; }
   else {hh=jsqrt(dh); e.tg(hh,S0+4);} 
   if(st==1){hh=up(hh*iD,xa,xb,U0,T);} else {hh.c[0][0]=hh.c[0][0]*iD.c[0][0]; for(int q=0;q<xa;q++)hh.c[0][0]=hh.c[0][0]*U0; for(int q=0;q<xb;q++)hh.c[0][0]=hh.c[0][0]*T;}
   auto u=ln?rot(pos(ma,mb)):rot((pos(pa[w.i],pb[w.i])+pos(pa[w.j],pb[w.j]))*X(I(.5)));
   for(int b=0;b<2;b++){ X h=b?X(I(-1))*hh:hh; e.z[2*k+b].x=P.x+u.x*kk-u.y*h; e.z[2*k+b].y=P.y+u.y*kk+u.x*h; e.st[2*k+b]=st; if(st==1){e.tg(e.z[2*k+b].x,S0+5+b);e.tg(e.z[2*k+b].y,S0+7+b);} }
  }
  for(int b=0;b<2;b++)if(e.st[2*k+b]==1||e.st[2*k+b]==2){ int q=2*k+b; auto&z=e.z[q]; for(int m=0;m<4;m++){ if(m==w.i)e.d[q][m]=e.r2[w.g]; else if(m==w.j)e.d[q][m]=e.r2[w.h]; else {X a=z.x-e.p[m].x,c=z.y-e.p[m].y; e.d[q][m]=a*a+c*c; if(e.st[q]==1)e.tg(e.d[q][m],40+20*k+10+4*b+m);}} if(w.li>=0&&w.i!=w.li&&w.i!=w.lj)e.d[q][w.lj]=e.d[q][w.li]; e.V[q]=Lj*(z.x*z.x+z.y*z.y)-X(I(2))*z.y; e.LV[q]=e.one+Lj*e.V[q]; for(int m=0;m<4;m++)e.Ld[q][m]=e.L2*e.d[q][m]; }
 }
}

const int EQ=130; int K; int best; vector<vector<char>> adj;
void expand(vector<int>&R,int sz){ if(R.empty()){best=max(best,sz);return;}
 vector<vector<int>> cls; for(int a:R){size_t c=0;for(;c<cls.size();c++){bool ok=true;for(int v:cls[c])if(adj[a][v]){ok=false;break;} if(ok)break;} if(c==cls.size())cls.push_back({}); cls[c].push_back(a);}
 vector<int> ord,cc; for(size_t c=0;c<cls.size();c++)for(int v:cls[c]){ord.push_back(v);cc.push_back(c+1);}
 for(int k=ord.size()-1;k>=0;k--){ if(sz+cc[k]<=best)return; int v=ord[k]; vector<int> R2; for(int q=0;q<k;q++)if(adj[v][ord[q]])R2.push_back(ord[q]); expand(R2,sz+1); if(best>K)return;}}
// Second search, made only if the clique bound is above the target: the same graph, and of the chosen points also: every set of three of them and a point of B,
// and every set of four of them, repeats a distance; at most 2 on a line through O; at most 4 points of S on a circle about p_i. More than NOD2 nodes: failure.
std::function<bool(int,int,int)> T3; std::function<bool(int,int,int,int)> T4; vector<int> CH2; long nod2=0,NOD2=getenv("NOD2")?atol(getenv("NOD2")):3000; int capL[8],capC[4][8]; int lineOf(int a);
void expand2(vector<int>&R,int sz){ if(R.empty()){best=max(best,sz);return;} if(++nod2>NOD2){best=999;return;}
 vector<int> ord,cc; vector<vector<int>> cl; for(int v:R){size_t k=0;for(;k<cl.size();k++){bool ok=true;for(int u:cl[k])if(adj[v][u]){ok=false;break;}if(ok)break;} if(k==cl.size())cl.push_back({});cl[k].push_back(v);} for(size_t k=0;k<cl.size();k++)for(int v:cl[k]){ord.push_back(v);cc.push_back(k+1);}
 for(int k=ord.size()-1;k>=0;k--){ if(sz+cc[k]<=best)return; int v=ord[k]; int l=lineOf(v); CH2.push_back(v);
  // caps: line through O: at most 2 further points; circle (p_i,g): at most 4 points of S, those among the p_j included
  auto full=[&](int q){ int lq=lineOf(q); if(lq>=0){int c=0; for(int u:CH2)c+=lineOf(u)==lq; if(c>=2)return true;} for(int i=0;i<4;i++){int g=own[q*4+i]; if(g<0)continue; int c=0; for(int u:CH2)c+=own[u*4+i]==g; if(c>=capC[i][g])return true;} return false;};
  vector<int> R2; for(int q=0;q<k;q++){int w=ord[q]; if(!adj[v][w]||full(w))continue; bool ok=true; for(size_t x=0;x+1<CH2.size()&&ok;x++){ok=T3(CH2[x],v,w); for(size_t y=x+1;y+1<CH2.size()&&ok;y++)ok=T4(CH2[x],CH2[y],v,w);} if(ok)R2.push_back(w);}
  expand2(R2,sz+1); CH2.pop_back(); if(best>K)return;}}
// the 13 equalities of quad g for the pair (a,b); zz=|z-z'|^2, sd=L^2 zz
template<class E,class X> void quad(const E&e,int a,int b,int g,const X&zz,const X&sd,const X*(*L)[2]){
 static const int I0[6]={0,0,0,1,1,2},J0[6]={1,2,3,2,3,3};
 if(g<6){int i=I0[g],j=J0[g]; const X*a1=&e.d[a][i],*a2=&e.d[a][j],*b1=&e.d[b][i],*b2=&e.d[b][j],*c=&e.pc[i][j];
  const X* R[13][2]={{c,a1},{c,a2},{c,b1},{c,b2},{a1,b1},{a2,b2},{a1,b2},{a2,b1},{&zz,c},{&zz,a1},{&zz,a2},{&zz,b1},{&zz,b2}}; memcpy(L,R,sizeof R);}
 else {int i=g-6; const X*p=&e.Ld[a][i],*q=&e.Ld[b][i]; const X* R[13][2]={{&e.V[a],&e.V[b]},{&zz,&e.d[a][i]},{&zz,&e.d[b][i]},{&e.d[a][i],&e.d[b][i]},{&sd,&e.one},{p,&e.one},{q,&e.one},{&e.LV[a],&sd},{&e.LV[a],p},{&e.LV[a],q},{&e.LV[b],&sd},{&e.LV[b],p},{&e.LV[b],q}}; memcpy(L,R,sizeof R);} }
// valuation tables per edge: pair equalities, third circles, circle-identities; -1 = not sampled
struct Tab{ Val v; vector<signed char> f,t; vector<char> same; int n=0;
 void init(int NN){f.assign((size_t)NN*NN*EQ,-1);t.assign(NN*4*8,-1);v=Val();n=NN;} } TL,TT; vector<char> dropN,sameI;
template<int N,int M> void record(Tab&t,D L,D T,int el,int et){ static Ev<N,M> e; Ea=el;Eb=et; 
 t.v.set=t.v.disc.size()>0; recV=&t.v;curV=0; base(e,I(L),I(T)); recV=0; int NN=2*nm.size(); 
 // names must use the merged valuations: recompute
 curV=&t.v; base(e,I(L),I(T)); curV=0; Ea=Eb=0;
 auto ord=[&](const J<N,M>&x,const J<N,M>&y){int a=0;int m=el?N:M; for(;a<=m;a++){I c=el?x.c[a][0]-y.c[a][0]:x.c[0][a]-y.c[0][a]; if(!c.z())break;} return (signed char)a;};
 auto mg=[&](signed char&s,signed char v){if(s<0||v<s)s=v;};
 for(int a=0;a<NN;a++)if(e.st[a]==1&&!dropN[a]){ for(int k=0;k<4;k++)for(size_t g=0;g<G.size();g++)mg(t.t[a*32+k*8+g],ord(e.d[a][k],e.r2[g]));
  for(int b=a+1;b<NN;b++)if(e.st[b]==1&&!dropN[b]&&!sameI[a*NN+b]){ auto p=e.z[a].x-e.z[b].x,q=e.z[a].y-e.z[b].y; auto zz=p*p+q*q,sd=e.L2*zz; const J<N,M>*L[13][2];
   for(int g=0;g<10;g++){quad(e,a,b,g,zz,sd,L);for(int k=0;k<13;k++)mg(t.f[((size_t)a*NN+b)*EQ+g*13+k],ord(*L[k][0],*L[k][1]));}}}
}
bool newt=false,hord=true; map<pair<int,int>,long> SL; long nunit=0,nund=0;
template<class X> void nslope(const X&f){ // lower Newton polygon of f(U,T): slopes = pairs (dU,dT) of edges
 vector<pair<int,int>> p; for(int j=0;j<=10;j++)for(int i=0;i<=18;i++)if(!f.c[i][j].z()){p.push_back({i,j});break;}
 if(p.empty()){nund++;return;} // staircase: decreasing i with j
 size_t c=0; bool any=false; while(true){ int bi=-1; for(size_t q=c+1;q<p.size();q++)if(p[q].first<p[c].first){ if(bi<0||(p[c].first-p[q].first)*(p[bi].second-p[c].second)>=(p[c].first-p[bi].first)*(p[q].second-p[c].second))bi=q;} if(bi<0)break; int a=p[c].first-p[bi].first,b=p[bi].second-p[c].second,g=__gcd(a,b); SL[{a/g,b/g}]++; any=true; c=bi;} if(!any)nunit++; }
int lineOf(int a){Name&w=nm[a/2]; if(w.li<0)return -1; int i=w.li,j=w.lj; return i==0?j-1:i==1?j+1:5;}
long evals=0; bool dbg=false,AND=false; vector<char> PR; int trace=0; 

static inline D absl(I a){ if(a.z())return 0; return a.lo()>0?a.lo():-a.h; }  // lower bound of |a|
template<class E> bool mirror(const E&e,int a,int b,int m){ // may z_b be the mirror image of z_a in the line through the two points of m (bits 0..3: p_i, bit 4: O)?
 int i=__builtin_ctz(m),j=31-__builtin_clz(m); I l=e.Lj.c[0][0],nx,ny,c; if(j==4){nx=I(1)-l*e.p[i].y.c[0][0];ny=l*e.p[i].x.c[0][0];c=I(0);} else {nx=e.mS[i][j];ny=-e.mC[i][j];c=e.hC[i][j];}
 I x=l*e.z[a].x.c[0][0],y=l*e.z[a].y.c[0][0]-I(1),u=l*e.z[b].x.c[0][0],v=l*e.z[b].y.c[0][0]-I(1); I s=I(2)*(x*nx+y*ny-c); I dx=x-s*nx-u,dy=y-s*ny-v; return (dx.z()||nanI(dx))&&(dy.z()||nanI(dy));}
template<int N,int M> int clique(D L0,D L1,D T0,D T1,bool eL,bool eT){ evals++; static Ev<N,M> B,C; int n=nm.size(),NN=2*n;
 Val cv; cv.disc.assign(n,{0,0});cv.num=cv.disc; for(auto&r:cv.D4)for(auto&x:r)x={0,0};
 auto addv=[&](Val&s,int w){ for(int k=0;k<n;k++){cv.disc[k][w]=s.disc[k][w];cv.num[k][w]=s.num[k][w];} for(int i=0;i<4;i++)for(int j=0;j<4;j++)cv.D4[i][j][w]=s.D4[i][j][w];};
 if(eL)addv(TL.v,0); if(eT)addv(TT.v,1); 
 D lc=eL?0:0.5*(L0+L1),tc=eT?0:0.5*(T0+T1); I AL(L0,L1),AT(T0,T1),BL(eL?0:L0,L1),BT(eT?min(T0,0.):T0,eT?max(T1,0.):T1); curV=&cv; C.cen=0; base(C,I(lc),I(tc)); B.cen=&C; B.hL=BL-I(lc); B.hT=BT-I(tc); base(B,BL,BT); curV=0; I dL=AL-I(lc),dT=AT-I(tc),dLL=dL*dL,dLT=dL*dT,dTT=dT*dT; if(!(dLL.lo()>0))dLL=I(0,dLL.h); if(!(dTT.lo()>0))dTT=I(0,dTT.h);
 typedef J<N,M> X; auto poss=[&](const X&x,const X&y,const X&cx,const X&cy,int a,int b,bool wild){ 
   if(wild)return (x.c[0][0]-y.c[0][0]).z(); if(a<0)a=0;if(b<0)b=0; if(a>N||b>M)return true; I h=x.c[a][b]-y.c[a][b]; if(!h.z())return false; if(a+1>N||b+1>M)return true;
   I c=(cx.c[a][b]-cy.c[a][b])+dL*(x.c[a+1][b]-y.c[a+1][b])+dT*(x.c[a][b+1]-y.c[a][b+1]); if(!c.z())return false; if(a+2>N||b+2>M)return true;
   auto Q=[&](const X&u,const X&v,int i,int j){return u.c[a+i][b+j]-v.c[a+i][b+j];};
   if((eL||eT)&&hord){ int P=eL?2:min(N-a,3),QQ=eL?min(N-a,9):min(M-b,6); if(eL)P=min(M-b,2); I h;
     // outer variable = edge variable (Taylor from the edge), inner = the other one about the box centre
     I s0; for(int q=QQ;q>=0;q--){ I in; if(q==QQ)in=eL?Q(x,y,q,0):Q(x,y,0,q); else { in=eL?Q(x,y,q,P):Q(x,y,P,q); for(int p=P-1;p>=0;p--)in=in*(eL?dT:dL)+(eL?Q(cx,cy,q,p):Q(cx,cy,p,q)); } s0=s0*(eL?dL:dT)+in; }
     if(!s0.z())return false; }
   I e=Q(cx,cy,0,0)+dL*Q(cx,cy,1,0)+dT*Q(cx,cy,0,1)+dLL*Q(x,y,2,0)+dLT*Q(x,y,1,1)+dTT*Q(x,y,0,2); return e.z();};
 // strict facts: known chords are equal iff same gap; canonical-pair exclusions
 auto allow=[&](int a,int b,int g,int k)->int{ // 1 test, 0 impossible, 2 certainly true
   static const int I0[6]={0,0,0,1,1,2},J0[6]={1,2,3,2,3,3}; if(g>=6){ if(k==3){int i=g-6;int x=own[a*4+i],y=own[b*4+i]; if(x>=0&&y>=0)return x==y?2:0; if(x>=0&&forb[b*32+i*8+x])return 0; if(y>=0&&forb[a*32+i*8+y])return 0;} return 1;}
   if(k>=8)return 1; int i=I0[g],j=J0[g]; static const int S[8][2]={{4,0},{4,1},{4,2},{4,3},{0,2},{1,3},{0,3},{1,2}}; int id[5]={own[a*4+i],own[a*4+j],own[b*4+i],own[b*4+j],gapOf[i][j]}; int nd[4]={a,a,b,b},ct[4]={i,j,i,j};
   int x=S[k][0],y=S[k][1]; if(id[x]>=0&&id[y]>=0)return id[x]==id[y]?2:0; if(id[x]>=0&&y<4&&forb[nd[y]*32+ct[y]*8+id[x]])return 0; if(id[y]>=0&&x<4&&forb[nd[x]*32+ct[x]*8+id[y]])return 0; return 1;};
 vector<int> R; int uni=0; for(int a=0;a<NN;a++){ int s=B.st[a]; if(!s||dropN[a])continue; Name&w=nm[a/2]; 
   if(s==3){R.push_back(a);uni++;continue;} if(C.st[a]!=1)s=B.st[a]=2; bool ok=w.two; 
   if(!ok)for(auto&o:w.comp){bool all=true; for(auto&c:o){int id=a*32+c.first*8+c.second; if(forb[id]||!poss(B.d[a][c.first],B.r2[c.second],C.d[a][c.first],C.r2[c.second],eL?TL.t[id]:0,eT?TT.t[id]:0,s==2)){all=false;break;}} if(all){ok=true;break;}}
   if(ok)R.push_back(a);}
 vector<char> pres(NN,0); for(int a:R)pres[a]=1; if(!AND)adj.assign(NN,vector<char>(NN,0)); else {vector<int> R2; for(int a:R)if(PR[a])R2.push_back(a); R=R2; pres.assign(NN,0);for(int a:R)pres[a]=1;} PR=pres; long ne=0;
 for(size_t u=0;u<R.size();u++)for(size_t v=u+1;v<R.size();v++){ int a=R[u],b=R[v]; if(sameI[a*NN+b])continue; if(AND&&!adj[a][b])continue; bool ok=true; if(B.st[a]!=3&&B.st[b]!=3){ bool wild=B.st[a]==2||B.st[b]==2;
   auto p=B.z[a].x-B.z[b].x,q=B.z[a].y-B.z[b].y; X zz=p*p+q*q,sd=B.L2*zz,z2,s2; if(!wild){p=C.z[a].x-C.z[b].x;q=C.z[a].y-C.z[b].y;z2=p*p+q*q;s2=C.L2*z2;}
   const X*L[13][2],*LC[13][2]; size_t base0=((size_t)a*NN+b)*EQ;
   // MIRROR RULE. Let A be the set of points x of {O,p1..p4} with |xz|=|xz'|. No three of these points are collinear, so |A|<=2, and if A={x,x'} then z' is
   // the mirror image of z in the line xx'. Each 4-set {z,z',x,y} needs an equality of another kind or x in A or y in A (one set A for all ten 4-sets).
   static const int I0[6]={0,0,0,1,1,2},J0[6]={1,2,3,2,3,3}; int cert=0; for(int i=0;i<4;i++)if(own[a*4+i]>=0&&own[a*4+i]==own[b*4+i])cert|=1<<i;
   int ms[16],nms=0; for(int m=0;m<32;m++)if(__builtin_popcount(m)<=2&&(m&cert)==cert)ms[nms++]=m;
   for(int g=0;g<10&&ok;g++){ if(g<6&&(lineOf(a)==g||lineOf(b)==g))continue; quad(B,a,b,g,zz,sd,L); if(!wild)quad(C,a,b,g,z2,s2,LC); else memcpy(LC,L,sizeof L); bool r=false;
     int e1=g<6?4:0,e2=g<6?5:3,q1=g<6?I0[g]:4,q2=g<6?J0[g]:g-6;
     auto tst=[&](int k)->int{size_t id=base0+g*13+k; int al=allow(a,b,g,k); if(al!=1)return al; return poss(*L[k][0],*L[k][1],*LC[k][0],*LC[k][1],eL?TL.f[id]:0,eT?TT.f[id]:0,wild);};
     for(int k=0;k<13&&!r;k++)if(k!=e1&&k!=e2)r=tst(k); if(r)continue;
     int hit=(tst(e1)?1<<q1:0)|(tst(e2)?1<<q2:0),no=((1<<q1)|(1<<q2))&~hit; int c=0; for(int i=0;i<nms;i++)if((ms[i]&hit)&&!(ms[i]&no))ms[c++]=ms[i]; nms=c; ok=c>0; }
   if(ok){ ok=false; for(int i=0;i<nms&&!ok;i++)ok=__builtin_popcount(ms[i])<2||mirror(B,a,b,ms[i]); } }
   adj[a][b]=adj[b][a]=ok; ne+=ok; }
 best=0; int nw=0;for(int a:R)nw+=B.st[a]==2; vector<int> R1=R; if(dbg)K=1000; expand(R1,0);
 if(best>K&&!dbg){ // points of S in the disc of radius .05 about O: at most 4 besides O (hand, needs cos(L/2)>.05)
   I LL=B.Lj.c[0][0]; if(LL.h<3.04){ vector<int> R3; for(int a:R)if(!((B.st[a]==1||B.st[a]==2)&&B.LV[a].c[0][0].h<.0025))R3.push_back(a); if(R3.size()<R.size()){ int b0=best; best=0; int K0=K; K=K0-4; expand(R3,0); K=K0; best=min(b0,best+4); } } }
 if(best>K&&!dbg){ // NINE RULE: if the lines p_ip_j other than p1p4 have distance > .05 from O, at most 9 points of S other than O are within .05 of O
   bool far=true; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(j-i<3&&!(absl(B.hC[i][j])>.0501))far=false;
   if(far){ vector<int> R3; for(int a:R)if(!((B.st[a]==1||B.st[a]==2)&&B.LV[a].c[0][0].h<.0025))R3.push_back(a); if(R.size()>=R3.size()+10&&K>=9){ int b0=best; best=0; int K0=K; K=K0-9; expand(R3,0); K=K0; best=min(b0,best+9); } } }
 if(best>K&&!dbg){
   for(int i=0;i<4;i++)for(int g=0;g<8;g++){capC[i][g]=4; for(int j=0;j<4;j++)if(j!=i&&gapOf[i][j]==g)capC[i][g]--;}
   std::unordered_map<long long,char> m3; std::unordered_map<int,pair<X,X>> zc; std::unordered_map<int,pair<X,X>> sc;
   auto sq=[&](int a,int b){ if(a>b)swap(a,b); int id=a*NN+b; auto it=zc.find(id); if(it!=zc.end())return id; auto p=B.z[a].x-B.z[b].x,q=B.z[a].y-B.z[b].y; X z1=p*p+q*q,z2=z1; if(C.st[a]==1&&C.st[b]==1){p=C.z[a].x-C.z[b].x;q=C.z[a].y-C.z[b].y;z2=p*p+q*q;} zc[id]={z1,z2}; sc[id]={B.L2*z1,C.L2*z2}; return id;};
   auto rep=[&](const X*const*x,const X*const*y){ for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(poss(*x[i],*x[j],*y[i],*y[j],0,0,false))return true; return false;};
   auto fine=[&](int a){return B.st[a]==1&&C.st[a]==1;};
   T3=[&](int a,int b,int c){ if(!fine(a)||!fine(b)||!fine(c))return true; int t[3]={a,b,c}; sort(t,t+3); long long id=((long long)t[0]*NN+t[1])*NN+t[2]; auto it=m3.find(id); if(it!=m3.end())return (bool)it->second; int e[3]={sq(a,b),sq(a,c),sq(b,c)}; bool ok=true;
     for(int x=0;x<5&&ok;x++){ const X*u[6],*v[6]; for(int k=0;k<3;k++){ if(x<4){u[k]=&B.d[t[k]][x];v[k]=&C.d[t[k]][x];u[k+3]=&zc[e[k]].first;v[k+3]=&zc[e[k]].second;} else {u[k]=&B.LV[t[k]];v[k]=&C.LV[t[k]];u[k+3]=&sc[e[k]].first;v[k+3]=&sc[e[k]].second;} } ok=rep(u,v);} m3[id]=ok; return ok; };
   T4=[&](int a,int b,int c,int d){ if(!fine(a)||!fine(b)||!fine(c)||!fine(d))return true; int e[6]={sq(a,b),sq(a,c),sq(a,d),sq(b,c),sq(b,d),sq(c,d)}; const X*u[6],*v[6]; for(int k=0;k<6;k++){u[k]=&zc[e[k]].first;v[k]=&zc[e[k]].second;} return rep(u,v); };
   int b0=best; best=0; nod2=0; CH2.clear(); vector<int> R4=R; expand2(R4,0); 
   if(best>K){ I LL=B.Lj.c[0][0]; if(LL.h<3.04){ vector<int> R3; for(int a:R)if(!((B.st[a]==1||B.st[a]==2)&&B.LV[a].c[0][0].h<.0025))R3.push_back(a); if(R3.size()<R.size()){ int b1=best; best=0; int K0=K; K=K0-4; nod2=0; CH2.clear(); expand2(R3,0); K=K0; best=min(b1,best+4); } } }
   if(best>K&&K>=9){ bool far=true; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(j-i<3&&!(absl(B.hC[i][j])>.0501))far=false;
     if(far){ vector<int> R3; for(int a:R)if(!((B.st[a]==1||B.st[a]==2)&&B.LV[a].c[0][0].h<.0025))R3.push_back(a); if(R3.size()<R.size()){ int b1=best; best=0; int K0=K; K=K0-9; nod2=0; CH2.clear(); expand2(R3,0); K=K0; best=min(b1,best+9); } } }
   // SIX RULE (Lemma 20(c)): p2 is seen from p1 under 58 to 61.4 degrees, the arc is at least 176 degrees, p4 is seen from p3 under 55 to 63 degrees, and the lines
   // p_ip_j other than p1p4 have distance > .05 from O: then at most 6 points of S other than O are within .05 of O. hC = distance of the line p_ip_j from O.
   if(best>K&&K>=6){ bool far=true; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(j-i<3&&!(absl(B.hC[i][j])>.0501))far=false; I LL=B.Lj.c[0][0],h=B.hC[0][1],h3=B.hC[2][3];
     auto in=[&](I v,D a,D b){return v.lo()>=a&&v.h<=b;};
     if(far&&LL.lo()>=3.0718&&in(h,.85985,.87462)&&in(h3,.85265,.88701)){ vector<int> R3; for(int a:R)if(!((B.st[a]==1||B.st[a]==2)&&B.LV[a].c[0][0].h<.0025))R3.push_back(a); if(R3.size()<R.size()){ int b1=best; best=0; int K0=K; K=K0-6; nod2=0; CH2.clear(); expand2(R3,0); K=K0; best=min(b1,best+6); } } }
   if(best>K&&K>=9){ bool far=true; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(j-i<3&&!(absl(B.hC[i][j])>.0501))far=false;
     if(far){ vector<int> R3; for(int a:R)if(!((B.st[a]==1||B.st[a]==2)&&B.LV[a].c[0][0].h<.0025))R3.push_back(a); if(R3.size()<R.size()){ int b1=best; best=0; int K0=K; K=K0-9; nod2=0; CH2.clear(); expand2(R3,0); K=K0; best=min(b1,best+9); } } }
   best=min(best,b0); }
 if(dbg){printf("nodes %zu wild %d uni %d edges %ld clique %d\n",R.size(),nw,uni,ne,best);}
 return best; }
int worst=0; D LMX=3,LMN=0; long leaves=0; vector<array<D,5>> bad; D minw,TM0,TM1,LM; int NLo=4; 
D LN=.3,TN=.2; long nm_[5];
int disp2(D l0,D l1,D t0,D t1){ int c=999; AND=false; bool toL=TL.n&&l0<=0&&l1>=0,toT=TT.n&&t0<=0&&t1>=0;
 bool eL=TL.n&&l1<EU*LMX,eT=TT.n&&max(fabs(t0),fabs(t1))<ES;
 if(!toL&&!toT){c=clique<1,1>(l0,l1,t0,t1,0,0);if(c<=K)return c;AND=true;c=min(c,clique<2,2>(l0,l1,t0,t1,0,0));if(c<=K||(!eL&&!eT))return c;}
 if(!dbg&&max((l1-l0)/(LMX-LMN),(t1-t0)/(TM1-TM0))>.3)return 999;
 if(eL&&!toT){c=min(c,clique<NU,2>(l0,l1,t0,t1,1,0)); if(c<=K)return c; AND=true;}
 if(eT&&!toL){c=min(c,clique<2,NT>(l0,l1,t0,t1,0,1)); if(c<=K)return c; AND=true;}
 if(eL&&eT)c=min(c,newt?clique<18,10>(l0,l1,t0,t1,1,1):clique<NU,NT>(l0,l1,t0,t1,1,1)); return c;}
int disp(D l0,D l1,D t0,D t1){ if(CH)return disp2(l0,l1,t0,t1); bool tT=TT.n&&te>=0, eL=TL.n&&(l0<=0||l1<LN),eT=tT&&((t0<=0&&t1>=0)||max(fabs(t0),fabs(t1))<TN*(ex==2?1:.1)); int c=999; AND=false;
 // interior mode (box not touching an edge), then edge modes on the hull of box and edge; adjacency = AND of all modes
 bool toL=l0<=0,toT=tT&&t0<=0&&t1>=0;
 if(!toL&&!toT){c=clique<1,1>(l0,l1,t0,t1,0,0);if(c<=K||(!eL&&!eT))return c; AND=true;}
 if(max(l1-l0,(t1-t0)/(TM1-TM0)*3)>.4)return 999;
 if(eL&&!toT){c=min(c,clique<5,2>(l0,l1,t0,t1,1,0)); if(c<=K)return c; AND=true;} if(eT&&!toL){c=min(c,ex==2?clique<2,8>(l0,l1,t0,t1,0,1):clique<2,5>(l0,l1,t0,t1,0,1));if(c<=K)return c;AND=true;}
 if(eL&&eT){c=min(c,ex==2?clique<5,8>(l0,l1,t0,t1,1,1):clique<5,5>(l0,l1,t0,t1,1,1));} return c;}
// Strips left to other charts (environment EXC = number of the chart, set by driver.py only for the charts 6, 11, 14, 112). A box that lies certainly in the strip is not
// evaluated; it is printed with the bad boxes, and driver.py proves in rational arithmetic that it lies in the images of the charts that cover the strip.
// 6: |a/x| <= .0198, x = pi-L, a = L(1-t)/2-pi/3 (charts 109 to 111). 11: x/d within .0624 of the curve |p1p2| = 1 or |p1p3| = 1 (103 to 106).
// 14: |x| <= 4.09 d, d <= .1023 (112). 112: x/d within .0624 of the curve |p1p3| = 1 (107, 108).
// strip_curves (sym only, STRIPS=1): boxes near the curves L(1-t) = 2pi/3 and L(1+t) = 2pi/3, left to the charts 103 to 108 and 119 to 124.
bool strip_curves(D l0,D l1,D t0,D t1){ if((CH&&CH!=7)||ex!=1)return false; static const I P(M_PI,nextafter(M_PI,4)); static const D W=getenv("SW")?atof(getenv("SW")):.0624;
 D a=te+sg*t0,b=te+sg*t1; if(a>b)swap(a,b); a-=1e-15;b+=1e-15; I t(a,b),c=I(2)*P*inv(I(3)); auto near=[&](I q,D w){return l0>=q.h-w&&l1<=q.lo()+w;};
 if(a>0&&b<=.332&&(near(c*inv(I(1)+t),W*a)||near(c*inv(I(1)-t),W*a)))return true;
 return a>=.335&&b<1&&near(c*inv(I(1)+t),W*(1-b)); }
bool strip(D l0,D l1,D t0,D t1){ static const int E=getenv("EXC")?atoi(getenv("EXC")):0; static const I P(M_PI,nextafter(M_PI,4)); if(!E||t0<0)return false;
 if(E==6){ I x=I(l0,l1)*I(l0,l1),tt=I(t0,t1),r=P*tt*I(.5)-inv(I(3))-x*tt*I(.5); return r.h<=.0198&&r.lo()>=-.0198; }
 if(E==14){ I x=I(l0,l1)-P*inv(I(3)); return t1<=.1023&&x.h<=4.09*t0*.999999&&x.lo()>=-4.09*t0*.999999; }
 I d=I(t0,t1)*I(t0,t1); auto near=[&](I c){return l0>=c.h-.0624&&l1<=c.lo()+.0624;};
 if(E==112)return near(P*inv(I(6))*inv(I(1)-d*I(.5)));
 return E==11&&(near(LC0*inv(I(1)-d))||near(-(LC0*inv(I(1)+d)))); }
// strip_spots (sym only, STRIPS=1): boxes left to the charts that follow the unit-chord curves through a spot. a = L(1-t)/2-pi/3 (C1, |p1p2|=1) or L(1+t)/2-pi/3 (C2, |p1p3|=1).
// P1=(5pi/6,1/5) on C1: cone |a|<=CW|x|, 0<|x|<=X1 (charts 125 to 128); P2=(pi/2,1/3) on C2: the same with X2 (129 to 132); spot squares |x|,|d|<=.00099 (77 to 80, 88 to 91);
// corner (2pi/3,0): chart 11; chart 16 near x/d = pi/4: charts 135 to 137. left_out.py checks that these charts cover every box left out.
bool strip_spots(D l0,D l1,D t0,D t1){ static const I P(M_PI,nextafter(M_PI,4)); static const D CW=.29,X1=getenv("X1")?atof(getenv("X1")):.0099,X2=getenv("X2")?atof(getenv("X2")):.0063;
 auto small=[&](I r){return r.h<=CW&&r.lo()>=-CW;}; const I th=inv(I(3)),ff=inv(I(5));
 if(CH==9&&EP[0]==1&&EP[1]==0&&EP[2]==1&&EP[3]==1&&LA==0&&(te==1./3||te==1./5)&&l0>=0){ I d=I(sg)*I(l0,l1)*I(t0,t1),q=I(LS*sg)*I(t0,t1); // x=LS U, d=sg U T, d/x=q
   return te==1./3?small(I(2)*th+P*I(.25)*q+d*I(.5)):small(I(2)*ff-I(5)*P*inv(I(12))*q-d*I(.5)); }
 if(CH==9&&te==1&&LA==0&&EP[0]==1&&EP[1]==2&&getenv("PI")&&getenv("STRIPS")){ I c=I(l0,l1)-P*I(.25); return t0>=0&&t1<=.0099&&c.h<=.00099&&c.lo()>=-.00099; } // chart 16 near x/d=pi/4: charts 135 to 137
 I L,t; I U(l0,l1),T(t0,t1); if(CH==7){ L=U; t=(te==1./3?th:te==1./5?ff:I(te))+I(sg)*T; } else if(CH==9&&LA==2&&te==0){ t=T*T; L=LC0*inv(I(1)-t)+I(LS)*U*U*t; } else return false;
 static const bool only=getenv("STRIPS"); if(!only)return false;
 if(CH==7&&te==0){ I x=L-LC0; if(t1<=.1023&&t0>0&&x.h<=4.09*t0*.999999&&x.lo()>=-4.09*t0*.999999)return true; } // corner (2pi/3,0): x=dU, d=T^2 (chart 11 with 103 to 106)
 for(int c=1;c<3;c++){ I x=L-(c==1?I(5)*P*inv(I(6)):P*I(.5)),d=t-(c==1?ff:th); auto in=[&](I v,D w){return v.h<=w&&v.lo()>=-w;}; if(in(x,.00099)&&in(d,.00099))return true;
   if(x.z()||!in(x,c==1?X1:X2))continue; I a=(CH==9&&c==1)?I(LS*.5)*U*U*t*(I(1)-t):(c==1?x*I(2)*ff-I(5)*P*inv(I(12))*d-x*d*I(.5):x*I(2)*th+P*I(.25)*d+x*d*I(.5)); if(small(a*inv(x)))return true; }
 return false; }
static const bool STR=getenv("STRIPS")!=0; long nstrip=0; void rec(D l0,D l1,D t0,D t1,int dep){ if(STR&&(strip_curves(l0,l1,t0,t1)||strip_spots(l0,l1,t0,t1))){nstrip++;return;} if(strip(l0,l1,t0,t1)){bad.push_back({l0,l1,t0,t1,-1.});return;} int c=disp(l0,l1,t0,t1); if(c<=K){leaves++;worst=max(worst,c);return;}
 static const D RW=getenv("RW")?atof(getenv("RW")):0; if((l1-l0<minw&&t1-t0<minw)||(l1-l0<=RW*(LMX-LMN)&&t1-t0<=RW*(TM1-TM0))){bad.push_back({l0,l1,t0,t1,(D)c});if(bad.size()%50==1)fprintf(stderr,"bad %zu L[%.6f,%.6f] T[%.6f,%.6f] c%d evals %ld\n",bad.size(),l0,l1,t0,t1,c,evals);return;}
 bool sp=(CH?(l1-l0)/(LMX-LMN):(l1-l0)/3)>(t1-t0)/(TM1-TM0)*1.0; if(sp){D m=(l0+l1)/2;rec(l0,m,t0,t1,dep+1);rec(m,l1,t0,t1,dep+1);} 
 else {D m=(t0+t1)/2; if(t0<0&&t1>0&&TT.n&&t1-t0>2*minw){ // keep the edge line inside, not on a border
     rec(l0,l1,t0,t0/2,dep+1);rec(l0,l1,t0/2,t1/2,dep+1);rec(l0,l1,t1/2,t1,dep+1);return;} rec(l0,l1,t0,m,dep+1);rec(l0,l1,m,t1,dep+1);} }
int main(int ac,char**av){ fesetround(FE_UPWARD); // fam te sg ex  L0 L1 T0 T1 K minw nL nT [dbg]
 int fam=atoi(av[1]); te=atof(av[2]); if(string(av[2])=="1/3")te=1./3;if(string(av[2])=="1/5")te=1./5;if(string(av[2])=="2/5")te=2./5; sg=atof(av[3]);ex=atoi(av[4]); D L0=atof(av[5]),L1=atof(av[6]);TM0=atof(av[7]);TM1=atof(av[8]);K=atoi(av[9]);minw=atof(av[10]);int nL=atoi(av[11]),nT=atoi(av[12]); dbg=ac>13; newt=getenv("NEWT")!=0;
if(getenv("CH")){CH=atoi(getenv("CH"));} if(getenv("Q"))Q=atoi(getenv("Q")); if(getenv("EP")){assert(sscanf(getenv("EP"),"%d,%d,%d,%d",EP,EP+1,EP+2,EP+3)==4);} NOU=getenv("NOU")!=0; if(getenv("LS"))LS=atof(getenv("LS")); if(getenv("ES"))ES=atof(getenv("ES")); if(getenv("EU"))EU=atof(getenv("EU")); LC0=I(2.0943951023931953,2.0943951023931957); if((!CH||CH==7||CH==5)&&L1>3.1415)L1=nextafter(M_PI,4); LMX=L1;LMN=L0; LA=getenv("LA")?atoi(getenv("LA")):0; if(getenv("PI"))LC0=I(M_PI,nextafter(M_PI,4));
 if(getenv("LCV")){D q=atof(getenv("LCV"))*M_PI/360;LC0=I(nextafter(nextafter(q,0),0),nextafter(nextafter(q,9),9));} if(0&&L1>3.1415)L1=nextafter(M_PI,4);
 ifstream f("names"+to_string(fam)+".txt"); for(int k=0;k<4;k++)f>>pa[k]>>pb[k]; int m;f>>m;G.resize(m);for(auto&g:G)f>>g.first>>g.second; f>>m;nm.resize(m); for(auto&w:nm){int c;f>>w.i>>w.g>>w.j>>w.h>>w.rat>>w.qa>>w.qb>>w.two>>c; w.comp.resize(c);for(auto&o:w.comp){int q;f>>q;o.resize(q);for(auto&x:o)f>>x.first>>x.second;} f>>w.li>>w.lj;} assert(f);
 stable_sort(nm.begin(),nm.end(),[](const Name&a,const Name&b){return 2*a.two+a.rat>2*b.two+b.rat;});
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){int q=-1;for(size_t k=0;k<G.size();k++)if(fabs(pa[j]-pa[i]-G[k].first)<1e-12&&fabs(pb[j]-pb[i]-G[k].second)<1e-12)q=k; assert(q>=0);gapOf[i][j]=gapOf[j][i]=q;}
 forb.assign(64*m,0);own.assign(8*m,-1); { map<array<int,4>,int> ix; for(int k=0;k<m;k++){auto&w=nm[k];if(w.li<0){ix[{w.i,w.g,w.j,w.h}]=k;ix[{w.j,w.h,w.i,w.g}]=k;}}
  for(int k=0;k<m;k++){auto&w=nm[k]; for(int b=0;b<2;b++){own[(2*k+b)*4+w.i]=w.g;own[(2*k+b)*4+w.j]=w.h; for(int c=0;c<4;c++)if(c!=w.i&&c!=w.j)for(size_t g=0;g<G.size();g++){ 
     // z on (c,g): if g equals an own gap then z is on a bisector -> impossible. else if a pair in {w,(c,g)} precedes w -> not canonical
     bool bad=((int)g==w.g||(int)g==w.h); for(auto p:{make_pair(w.i,w.g),make_pair(w.j,w.h)}){auto it=ix.find({p.first,p.second,c,(int)g}); if(w.li<0&&it!=ix.end()&&it->second<k)bad=true;} if(w.li>=0){ for(int k2=0;k2<k;k2++){auto&v=nm[k2]; if(v.li==w.li&&v.lj==w.lj&&v.g==(int)g&&(v.i==c||v.j==c))bad=true;} } forb[(2*k+b)*32+c*8+g]=bad; }}}}
 int NN=2*m; dropN.assign(NN,0);sameI.assign(NN*NN,0);
 // identities at random interior points
 mt19937 rg(getenv("RSEED")?atoi(getenv("RSEED")):5); auto U=[&](D a,D b){return a+(b-a)*(rg()/4294967296.0);}; vector<int> seen(NN,0),un(NN,1); vector<int> s2(NN*NN,0),i2(NN*NN,1); vector<array<int,6>> bi(NN,{1,1,1,1,1,1});
 { D ste=te,ssg=sg;int sex=ex,sch=CH; CH=0; te=0;sg=1;ex=1; D tm=fam==0?1:.5; static Ev<0,0> e; for(int r=0;r<(getenv("FPRUN")?(getenv("IDCHK")?3:0):200);r++){ base(e,I(U(.05,3.1)),I(U(0.01*tm,.99*tm))); for(int a=0;a<NN;a++)if(e.st[a]==1){seen[a]++; un[a]&=e.V[a].c[0][0].z(); int g=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){bi[a][g]&=(e.d[a][i]-e.d[a][j]).c[0][0].z(); if(lineOf(a)==g)bi[a][g]=0; g++;}
    for(int b=a+1;b<NN;b++)if(e.st[b]==1){auto p=e.z[a].x-e.z[b].x,q=e.z[a].y-e.z[b].y; s2[a*NN+b]++; i2[a*NN+b]&=p.c[0][0].z()&&q.c[0][0].z();}}} te=ste;sg=ssg;ex=sex;CH=sch;}
 int nd=0,ns=0; for(int a=0;a<NN;a++){ if(seen[a]>=3){dropN[a]=un[a]; for(int g=0;g<6;g++)dropN[a]|=bi[a][g]; nd+=dropN[a];} for(int b=a+1;b<NN;b++)if(s2[a*NN+b]>=3&&i2[a*NN+b]){sameI[a*NN+b]=1;ns++;} }
 fprintf(stderr,"dropped %d identical pairs %d\n",nd,ns); assert(nd==0&&ns==0); // no name is dropped and no two names are identified: dropN and sameI are zero throughout
 if(getenv("IDS")){FILE*h=fopen(getenv("IDS"),"w"); for(int a=0;a<NN;a++)fputc(dropN[a]?'1':'0',h); fputc('\n',h); for(int a=0;a<NN;a++)for(int b=a+1;b<NN;b++)if(sameI[a*NN+b])fprintf(h,"%d,%d ",a,b); fputc('\n',h); fclose(h); if(getenv("IDCHK"))return 0;}
 if(CH){ if(!NOU&&CH!=3&&((L0<=0&&L1>=0)||getenv("FU"))){TL.init(NN);for(int r=0;r<(getenv("FPRUN")?1:8);r++)if(newt)record<18,1>(TL,0,U(.05,.3),1,0);else record<NU,1>(TL,0,newt?U(.05,.3):U(TM0+.02*(TM1-TM0),TM1),1,0);}
   if(!getenv("NTT")&&((TM0<=0&&TM1>=0)||getenv("FT"))){TT.init(NN);for(int r=0;r<(getenv("FPRUN")?1:8);r++)if(newt)record<1,10>(TT,U(.05,.3),0,0,1);else record<1,NT>(TT,(CH==1||CH==2)?U(.3,1.):L1<=.25?U(.3,.7):U(L0+.1*(L1-L0),L1),0,0,1);}
   for(Tab*q:{&TL,&TT})if(q->n){int h[12]={0};for(auto v:q->f)h[v+1]++;for(int i=0;i<12;i++)fprintf(stderr,"%d ",h[i]);fprintf(stderr,"disc val");for(auto&v:q->v.disc)fprintf(stderr," %d",v[0]+v[1]);fprintf(stderr,"\n");} }
 else if(L0<=0){TL.init(NN);for(int r=0;r<6;r++)record<5,1>(TL,0,U(TM0+.02*(TM1-TM0),TM1),1,0);}
 if(!CH&&TM0<=0&&TM1>=0&&te>=0&&ex>0&&string(av[2])!="0.0"){TT.init(NN);for(int r=0;r<8;r++){ if(ex==2)record<1,8>(TT,U(max(L0,.05),L1),0,0,1); else record<1,5>(TT,U(max(L0,.05),L1),0,0,1);} int h[12]={0};for(auto v:TT.f)h[v+1]++; for(int i=0;i<12;i++)fprintf(stderr,"%d ",h[i]);fprintf(stderr,"disc val");for(auto&v:TT.v.disc)fprintf(stderr," %d",v[1]);fprintf(stderr,"\n");}
 if(getenv("TAB")){ FILE*h=fopen(getenv("TAB"),"rb"); assert(h); size_t g=0,w=0; auto rd=[&](void*p,size_t c){g+=fread(p,1,c,h);w+=c;}; for(Tab*t:{&TL,&TT}){ int n; rd(&n,4); assert(n==t->n); if(!n)continue; rd(t->v.disc.data(),n); rd(t->v.num.data(),n); rd(t->v.D4,32); rd(t->f.data(),t->f.size()); rd(t->t.data(),t->t.size());} assert(g==w); fclose(h);}
 if(getenv("DUMP")){ FILE*h=fopen(getenv("DUMP"),"wb"); for(Tab*t:{&TL,&TT}){ int n=t->n; fwrite(&n,4,1,h); if(!n)continue; for(auto&x:t->v.disc)fwrite(&x,2,1,h); for(auto&x:t->v.num)fwrite(&x,2,1,h); fwrite(t->v.D4,2,16,h); fwrite(t->f.data(),1,t->f.size(),h); fwrite(t->t.data(),1,t->t.size(),h);} fclose(h); return 0; }
 if(getenv("REG")){ assert(sscanf(getenv("REG"),"%lf,%lf,%lf,%lf",&L0,&L1,&TM0,&TM1)==4); LMX=L1;LMN=L0; } // only this part of the chart, with the tables of the whole chart
 for(int i=0;i<nL;i++)for(int j=0;j<nT;j++){ D a=L0+(L1-L0)*i/nL,b=i==nL-1?L1:L0+(L1-L0)*(i+1)/nL,c=TM0+(TM1-TM0)*j/nT,d=j==nT-1?TM1:TM0+(TM1-TM0)*(j+1)/nT; if(dbg){disp(a,b,c,d);continue;}
   size_t b0=bad.size(); long e0=evals,l0=leaves; auto t0=clock(); rec(a,b,c,d,0); printf("cell L[%.4f,%.4f] T[%.4f,%.4f] evals %ld leaves %ld bad %zu %.1fs\n",a,b,c,d,evals-e0,leaves-l0,bad.size()-b0,(clock()-t0)/1e6);fflush(stdout);}
if(newt){printf("unit %ld undecided %ld slopes (T^b ~ U^a):",nunit,nund);for(auto&x:SL)printf(" %d/%d:%ld",x.first.first,x.first.second,x.second);puts("");} printf("left to strips %ld ",nstrip); printf("SUM fam %d te %s sg %g ex %d L[%g,%.17g] T[%g,%g] K %d worst %d leaves %ld evals %ld bad %zu\n",fam,av[2],sg,ex,L0,L1,TM0,TM1,K,worst,leaves,evals,bad.size());
 for(size_t i=0;i<bad.size()&&i<(getenv("ALLBAD")?bad.size():12);i++)printf(" bad L[%.17g,%.17g] T[%.17g,%.17g] c%g\n",bad[i][0],bad[i][1],bad[i][2],bad[i][3],bad[i][4]);}

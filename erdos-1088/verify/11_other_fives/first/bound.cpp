// Certified upper bound for #further points z of a tame S containing O and 5 concyclic points theta_i(t).
// double intervals, FE_UPWARD, lower end stored negated. g++ -O2 -frounding-math
#include <bits/stdc++.h>
#include <cfenv>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128; typedef long long ll;
struct I{double n,h;}; // [-n,h]
static inline I mk(double a,double b){return {-a,b};}
static inline I operator+(I a,I b){return {a.n+b.n,a.h+b.h};}
static inline I operator-(I a){return {a.h,a.n};}
static inline I operator-(I a,I b){return {a.n+b.h,a.h+b.n};}
static inline I operator*(I a,I b){double la=-a.n,lb=-b.n;
 double h=max(max(la*lb,la*b.h),max(a.h*lb,a.h*b.h));
 double n=max(max(a.n*lb,a.n*b.h),max((-a.h)*lb,(-a.h)*b.h)); return {n,h};}
static inline I sq(I a){double la=-a.n; if(la>=0) return {(-la)*la,a.h*a.h}; if(a.h<=0) return {(-a.h)*a.h,la*la}; return {0,max(a.n*a.n,a.h*a.h)};}
static inline bool z0(I a){return a.n>=0&&a.h>=0;}
static inline bool ov(I a,I b){return a.n+b.h>=0&&a.h+b.n>=0;}
static inline I inv(I a){ // 0 not in a
 volatile double x=-a.n,y=a.h; double h=1/x; double n=(-1)/y; return {n,h};}
static inline I half(I a){return {a.n/2,a.h/2};}
static inline I isqrt(I a){double lo=-a.n; double l=0; if(lo>0){ l=sqrt(lo); l=-nextafter(-l,1e300); l=l*(1-4e-16);} double h=sqrt(max(a.h,0.0)); return {-l,h};}
// sin(2 pi x), x interval in turns
static double PI2=6.283185307179586;
static I isin(I x){double lo=-x.n,hi=x.h; if(hi-lo>=0.5) return {1,1};
 double a=sin(PI2*lo),b=sin(PI2*hi); double l=min(a,b)-3e-15*(1+fabs(lo)+fabs(hi)),h=max(a,b)+3e-15*(1+fabs(lo)+fabs(hi));
 // extrema at 1/4+k, 3/4+k
 double e=1e-14; double k=ceil(lo-e-0.25); if(0.25+k<=hi+e) h=1; k=ceil(lo-e-0.75); if(0.75+k<=hi+e) l=-1;
 return {min(1.0,-l),min(1.0,h)};}
static I icos(I x){return isin({x.n-0.25,x.h+0.25});}
struct Fm{ll c[3];};
static bool operator<(const Fm&a,const Fm&b){return memcmp(a.c,b.c,24)<0;} static bool operator==(const Fm&a,const Fm&b){return !memcmp(a.c,b.c,24);}
ll L; int dim; I par[2];
static Fm red(Fm f){f.c[0]=((f.c[0]%L)+L)%L; return f;}
static Fm add(Fm a,Fm b,int s){for(int k=0;k<3;k++)a.c[k]+=s*b.c[k];return a;}
static Fm cano(Fm d){Fm a=red(d),n=red(add({{0,0,0}},d,-1)); return a<n?a:n;}
static I ev(Fm f){I r=mk((double)f.c[0],(double)f.c[0]); r=r*inv(mk((double)L,(double)L)); for(int k=0;k<dim;k++) r=r+mk((double)f.c[k+1],(double)f.c[k+1])*par[k]; return r;}
// ---------- item
struct Cv{int line; int a; Fm f; Fm raw;}; // raw: theta_j-theta_i in (0,1) on the open stratum (theta increasing)
 // line: f = m unreduced ; circle: centre a, f=d
Fm th[5]; vector<Cv> cv; vector<vector<int>> T; vector<vector<signed char>> onP; vector<vector<vector<signed char>>> conc; // -1 unknown
static ll mulm(ll a,ll b,ll p){return (u128)a*b%p;} static ll pw(ll a,u64 e,ll p){ll r=1;a%=p;while(e){if(e&1)r=mulm(r,a,p);a=mulm(a,a,p);e>>=1;}return r;}
static bool isp(ll n){for(ll q:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%q==0)return n==q;}ll d=n-1;int s=0;while(!(d&1))d>>=1,s++;
 for(ll a:{2,3,5,7,11,13,17,19,23,29,31,37}){ll x=pw(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(int i=1;i<s&&!ok;i++){x=mulm(x,x,n);if(x==n-1)ok=true;}if(!ok)return false;}return true;}
struct Pr{ll p,z;}; map<ll,vector<Pr>> PC;
static vector<Pr>& primes(ll M){auto&v=PC[M]; if(v.size())return v; ll ph=0;for(ll i=1;i<=M;i++)if(__gcd(i,M)==1)ph++; int need=(int)(8.8*ph/60.0)+1; 
 ll k=((1LL<<61)-2)/M; vector<ll> qf; ll m=M; for(ll q=2;q*q<=m;q++)if(m%q==0){qf.push_back(q);while(m%q==0)m/=q;} if(m>1)qf.push_back(m);
 while((int)v.size()<need){ll p=k*M+1;k--;if(!isp(p))continue; for(ll g=2;;g++){ll z=pw(g,(p-1)/M,p);bool ok=true;for(ll q:qf)if(pw(z,M/q,p)==1)ok=false;if(ok){v.push_back({p,z});break;}}}
 return v;}
ll KR; // Kronecker exponent for second parameter
static ll evm(Fm f,const Pr&P,ll q,ll qi){ll r=pw(P.z,((f.c[0]%L)+L)%L,P.p); ll e=f.c[1]+KR*f.c[2]; if(dim) r=mulm(r,e>=0?pw(q,e,P.p):pw(qi,-e,P.p),P.p); return r;}
static ll sb(ll a,ll b,ll p){a-=b;return a<0?a+p:a;}
ll W; long nconc=0;
// 0: no identity, 1: rank3 & concurrent on paraboloid, 2: rank<=2
static int concf(int i,int j,int k){int id[3]={i,j,k}; bool r2=true,on=true; ll ne=dim?12*W*(dim==2?KR+1:1)+2:1;
 for(auto&P:primes(L)){ ll p=P.p; for(ll e=0;e<ne;e++){ ll q=e+2; ll qi=dim?pw(q,p-2,p):1; ll M[3][4];
  for(int r=0;r<3;r++){Cv&c=cv[id[r]]; if(c.line){M[r][0]=0;M[r][1]=1;M[r][2]=sb(0,evm(c.f,P,q,qi),p);M[r][3]=0;}
   else{ll a=evm(th[c.a],P,q,qi),ai=evm(add({{0,0,0}},th[c.a],-1),P,q,qi),d=evm(c.f,P,q,qi),di=evm(add({{0,0,0}},c.f,-1),P,q,qi);
    M[r][0]=1;M[r][1]=sb(0,ai,p);M[r][2]=sb(0,a,p);M[r][3]=sb(sb(1,d,p),di,p);}}
  auto det=[&](int a,int b,int c){auto m2=[&](int r,int s,int x,int y){return sb(mulm(M[r][x],M[s][y],p),mulm(M[r][y],M[s][x],p),p);};
   ll v=mulm(M[0][a],m2(1,2,b,c),p); v=sb(v,mulm(M[0][b],m2(1,2,a,c),p),p); v=(v+mulm(M[0][c],m2(1,2,a,b),p))%p; return v;};
  ll D=det(0,1,2),U=det(3,1,2),Z=det(0,3,2),Zb=det(0,1,3);
  if(D||U||Z||Zb) r2=false; if(sb(mulm(U,D,p),mulm(Z,Zb,p),p)) on=false; if(!on&&!r2) return 0; }}
 nconc++; return r2?2:(on?1:0);}
static int cc(int i,int j,int k){int x[3]={i,j,k};sort(x,x+3); signed char&c=conc[x[0]][x[1]][x[2]]; if(c<0)c=concf(x[0],x[1],x[2]); return c;}
vector<vector<signed char>> tg;
static bool tang(int i,int j){ // identically tangent (double intersection point)?
 signed char&c=tg[min(i,j)][max(i,j)]; if(c>=0)return c; if(!cv[i].line&&cv[j].line)swap(i,j); ll ne=dim?12*W*(dim==2?KR+1:1)+2:1; Fm O0={{0,0,0}};
 for(auto&P:primes(L)){ll p=P.p; for(ll e=0;e<ne;e++){ll q=e+2,qi=dim?pw(q,p-2,p):1; auto two=[&](Fm f){return (evm(f,P,q,qi)+evm(add(O0,f,-1),P,q,qi))%p;}; ll v;
  if(cv[i].line){Fm t=add(add(th[cv[j].a],th[cv[j].a],1),cv[i].f,-1); v=sb(6+p,mulm(4,two(cv[j].f),p),p); v=(v%p+two(t))%p;}
  else{ll r1=sb(2,two(cv[i].f),p),r2=sb(2,two(cv[j].f),p),l=sb(2,two(add(th[cv[i].a],th[cv[j].a],-1)),p); ll x=sb((r1+l)%p,r2,p); v=sb(mulm(x,x,p),mulm(4,mulm(l,r1,p),p),p);}
  if(v){c=0;return false;}}} c=1;return true;}
static bool excl(int i,int j){ // distinct curves that never share a point other than O
 return i!=j && ((cv[i].line&&cv[j].line)||(!cv[i].line&&!cv[j].line&&cv[i].a==cv[j].a));}
vector<char> triActive;
static void setup(){cv.clear();T.clear(); map<pair<int,Fm>,int> ix; W=1; for(auto&t:th)for(int k=1;k<3;k++)W=max(W,4*llabs(t.c[k])); KR=dim==2?12*W+3:0;
 auto get=[&](int line,int a,Fm f){pair<int,Fm> key={line?-1:a,line?red(f):cano(f)}; auto it=ix.find(key); if(it!=ix.end())return it->second; int n=cv.size(); cv.push_back({line,a,line?f:cano(f),f}); ix[key]=n; return n;};
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int c=b+1;c<5;c++){ Fm rx=add(th[b],th[a],-1),ry=add(th[c],th[a],-1),rz=add(th[c],th[b],-1); Fm x=cano(rx),y=cano(ry),z=cano(rz); if(x==y||x==z||y==z)continue; x=rx;y=ry;z=rz;
  vector<int> v; int q[3]={a,b,c}; Fm d[3]={x,y,z}; for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)v.push_back(get(1,0,add(th[q[i]],th[q[j]],1)));
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)v.push_back(get(0,q[i],d[j])); sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end()); T.push_back(v);}
 int n=cv.size(); if(n>64){puts("too many curves");exit(1);} onP.assign(n,vector<signed char>(5,0));
 for(int i=0;i<n;i++)for(int p=0;p<5;p++){ if(cv[i].line) onP[i][p]=red(add(th[p],th[p],1))==red(cv[i].f); else onP[i][p]= !(cano(cv[i].f)==cano({{0,0,0}})) && cano(add(th[p],th[cv[i].a],-1))==cano(cv[i].f);}
 tg.assign(n,vector<signed char>(n,-1)); conc.assign(n,vector<vector<signed char>>(n,vector<signed char>(n,-1)));}
Fm lf[64];
static double midv(Fm f){double r=(double)f.c[0]/L; for(int k=0;k<dim;k++)r+=f.c[k+1]*(par[k].h-par[k].n)/2; return r;}
static I quarter(I a){return {a.n/4,a.h/4};}
static I lift(Fm&f,int sym){ // shift by integers so that the midpoint is in (-1/2,1/2] (sym) or [0,1)
 double m=midv(f); ll n=sym?(ll)llrint(m):(ll)floor(m); f.c[0]-=n*L; return ev(f);}
struct Nd{int i,j; int sing=0; bool tn=false; int typ=0,sg=0,pa=0; Fm g,u,v; int ci,cj; bool prop=false; bool hd=false; int id=0; I vx,vy,wx,wy; I dd[6]; I sc[6]; bool zr[6]; I x,y; I ox,oy; bool oth; bool sep; u64 on; I d[6]; };
I Px[6],Py[6],R[64],R2[64],Lx[64],Ly[64]; I PP[6][6];
static I sinpi(Fm f){ // |2 sin(pi f)| chord
 I a=ev(f); I s=isin(half(a)); s=s+s; if(-s.n>=0)return s; if(s.h<=0)return -s; return {0,max(s.n,s.h)};}
static void prep(){for(int p=0;p<5;p++){I a=ev(th[p]);Px[p]=icos(a);Py[p]=isin(a);}Px[5]=Py[5]=mk(0,0);
 for(size_t i=0;i<cv.size();i++){if(cv[i].line){I a=half(ev(cv[i].f));Lx[i]=icos(a);Ly[i]=isin(a);}else{R[i]=sinpi(cv[i].f); lf[i]=cv[i].raw;R2[i]=sq(R[i]);}}
 for(int a=0;a<6;a++)for(int b=0;b<6;b++)PP[a][b]= a==5||b==5?mk(1,1):sq(sinpi(add(th[a],th[b],-1)));}
static bool dj(I x,I y,I u,I v){return !ov(x,u)||!ov(y,v);}
// intersection; returns 0 none, 1 ok, -1 unresolved

// ---- dual intervals (dim 1): value and d/dt enclosures over the box; used only on a side [t0,t0+-w] of a special parameter
int SIDE=0; FILE*CL=nullptr; long nclaim=0;
struct D{I v,d,c2,c3,c4; I&c(int k){return (&v)[k];}}; // Taylor coefficients f^(k)/k! enclosed over the box (mode 0); mode 1 uses v,d only
static const I WI={1e300,1e300};
static D operator+(D a,D b){D r;for(int k=0;k<5;k++)r.c(k)=a.c(k)+b.c(k);return r;} static D operator-(D a,D b){D r;for(int k=0;k<5;k++)r.c(k)=a.c(k)-b.c(k);return r;}
static I sm(I x){ // keep huge/NaN enclosures harmless
 if(!(x.n<1e100)||!(x.h<1e100))return {1e100,1e100}; return x;}
static D operator*(D a,D b){D r;for(int k=0;k<5;k++){I s=mk(0,0);for(int j=0;j<=k;j++)s=s+a.c(j)*b.c(k-j);r.c(k)=sm(s);}return r;}
static D cst(double c){D r;for(int k=0;k<5;k++)r.c(k)=mk(0,0);r.v=mk(c,c);return r;}
static D sqd(D a){D r=a*a;r.v=sq(a.v);I t=a.v*a.d;r.d=t+t;I u=a.v*a.c2;r.c2=sm(sq(a.d)+(u+u));return r;}
static D dinv(D a){I i=inv(a.v);D r;r.v=i;for(int k=1;k<5;k++){I s=mk(0,0);for(int j=1;j<=k;j++)s=s+a.c(j)*r.c(k-j);r.c(k)=sm(-(s*i));}return r;}
static bool tsqrt(D a,D&r){ if(-a.v.n<=0)return false; I h=isqrt(a.v); if(-h.n<=0)return false; r.v=h; I i=half(inv(h)); for(int k=1;k<5;k++){I s=a.c(k);for(int j=1;j<k;j++)s=s-r.c(j)*r.c(k-j);r.c(k)=sm(s*i);} return true;}
static D shl(D a){D r;for(int k=0;k<3;k++)r.c(k)=a.c(k+2);r.c3=r.c4=mk(-1e100,1e100);return r;} // a/(t-t0)^2 when a(t0)=a'(t0)=0
static I IPI=mk(3.141592653589793,3.1415926535897936);
I SLF={-1,1}; double DIR=1,SQW=0,WD=0; extern int CM; static void mode(int m){ CM=m; if(m==0)SLF=mk(1,1); else SLF= DIR>0?mk(0,2*SQW):mk(-2*SQW,0);} // m=1: derivatives in sigma, t=t0+-sigma^2, sigma in [0,SQW]
static I slope(Fm f){return mk((double)f.c[1],(double)f.c[1])*SLF;}
static I qt(I a,int q){ // a/q, q power of 2
 return {a.n/q,a.h/q};}
// sin / cos of 2 pi f/q
static D dsin(Fm f,int q){I x=qt(ev(f),q); I s=qt(slope(f),q)*IPI; I w=s+s,S=isin(x),C=icos(x),w2=sq(w); I t=mk(1,1)*inv(mk(3,3)); return {S,w*C,-half(w2*S),-half(w2*w*C*t),half(half(sq(w2)*S*t))*mk(.5,.5)};}
static D dcos(Fm f,int q){I x=qt(ev(f),q); I s=qt(slope(f),q)*IPI; I w=s+s,S=icos(x),C=isin(x),w2=sq(w); I t=mk(1,1)*inv(mk(3,3)); return {S,-(w*C),-half(w2*S),half(w2*w*C*t),half(half(sq(w2)*S*t))*mk(.5,.5)};}
struct Nd; bool SING=false; D HS;
static bool dsqrt(D a,D&r){ if(SING){r=HS;return true;} return tsqrt(a,r);}
static int meet(int i,int j,Nd&A,Nd&B){ if(!cv[i].line&&cv[j].line) swap(i,j); I x1,y1,x2,y2; bool sep;
 if(cv[i].line){int a=cv[j].a; Fm f=th[a]; // angle a - m/2
  I al=ev(add(add(f,f,1),cv[i].f,-1)); al=half(al); I c=icos(al),s=isin(al); // disc = r^2 - sin^2
  I sa=s; if(sa.n>0&&sa.h>0) sa={0,max(sa.n,sa.h)}; else if(sa.h<=0) sa=-sa; I D=(R[j]-sa)*(R[j]+sa); if(D.h<0)return 0; I h=isqrt(D); sep=-h.n>0; if(!sep&&tang(i,j)){h=mk(0,0);A.tn=B.tn=true;} I r1=c+h,r2=c-h; x1=r1*Lx[i];y1=r1*Ly[i];x2=r2*Lx[i];y2=r2*Ly[i]; A.typ=B.typ=1;A.sg=1;B.sg=-1;}
 else{int a=cv[i].a,b=cv[j].a; bool neg=a>b; if(neg){swap(a,b);swap(i,j);} Fm g=add(th[b],th[a],-1); if(midv(g)>0.5){swap(a,b);swap(i,j);neg=!neg;g=add({{L,0,0}},g,-1);} I gi=ev(g); if(gi.n>0)gi.n=0; if(gi.h<=0)return 0;
  // g in [0,1/2] on the box; l=2 sin(pi g); (B-A)/l = i e((a+b)/2) with b=a+g
  I l=isin(half(gi)); l=l+l; I s=R[i]+R[j]; Fm d1=lf[i],d2=lf[j]; Fm u=add(d1,d2,-1),v=add(d1,d2,1); { Fm d3=add({{L,0,0}},d2,-1); Fm u2=add(d1,d3,-1); double q1=fabs(midv(u)),q2=fabs(midv(u2)); if(q2<q1){u=u2;v=add(d1,d3,1);} }
  bool prop=false; I uu=ev(u); I co=icos(quarter(ev(v))); co=co+co; I sn=isin(quarter(ev(u))); I d=co*(sn+sn); // r1-r2 = 4cos(pi v/2) sin(pi u/2)
  I e1=s-l,e2=l-d,e3=l+d; if(e1.h<0||e2.h<0||e3.h<0)return 0;
  I q; if((__int128)u.c[0]*g.c[1]==(__int128)u.c[1]*g.c[0]&&(__int128)u.c[0]*g.c[2]==(__int128)u.c[2]*g.c[0]&&(__int128)u.c[1]*g.c[2]==(__int128)u.c[2]*g.c[1]&&gi.h<0.1){ prop=true; // u=lam*g : sin(pi u/2)/sin(pi g)
    int k=g.c[0]?0:g.c[1]?1:2; I lam=mk(u.c[k],u.c[k])*inv(mk(g.c[k],g.c[k])); auto sinc=[&](I x){double m=max(fabs(x.n),fabs(x.h))*3.1415926535897936; double lo=-(m*m/6-1); lo-=1e-15; return mk(lo,1);}; 
    q=co*half(lam)*sinc(half(uu))*inv(sinc(gi)); }
  else{ if(-l.n<1e-9)return -1; q=d*inv(l);} 
  if(-q.n>1||q.h<-1)return 0; if(-q.n<-1)q.n=1; if(q.h>1)q.h=1;
  I xi=half(q*s+l); I D=(s-l)*(s+l)*((mk(1,1)-q)*(mk(1,1)+q)); if(D.h<0)return 0; I Y=half(isqrt(D)); sep=-Y.n>0; if(!sep&&tang(i,j)){Y=mk(0,0);A.tn=B.tn=true;}
  Fm mm=add(th[a],g,1); I am=half(ev(add(th[a],mm,1))); I nx=-isin(am),ny=icos(am); I bx=Px[a]+xi*nx,by=Py[a]+xi*ny; I ux=Y*ny,uy=Y*nx; x1=bx-ux;y1=by+uy;x2=bx+ux;y2=by-uy; A.typ=B.typ=2;A.sg=1;B.sg=-1; A.g=B.g=g;A.u=B.u=u;A.v=B.v=v;A.pa=B.pa=a;A.ci=B.ci=i;A.cj=B.cj=j;A.prop=B.prop=prop; if(neg){swap(x1,x2);swap(y1,y2);swap(A.sg,B.sg);} }
 A.i=B.i=i;A.j=B.j=j;A.x=B.ox=x1;A.y=B.oy=y1;B.x=A.ox=x2;B.y=A.oy=y2;A.sep=B.sep=sep;A.on=B.on=(1ULL<<i)|(1ULL<<j); return 1;}
static bool near(int k,I x,I y){ if(cv[k].line) return z0(x*Ly[k]-y*Lx[k]); int a=cv[k].a; return z0(sq(x-Px[a])+sq(y-Py[a])-R2[k]);}

static bool nodeE(Nd&z,D&x,D&y); D LASTQ; bool LASTQOK=false;
// Where a radicand D is ASSUMED to vanish at t0 (D(t0)=D'(t0)=0 in mode 0, D(t0)=0 in mode 1), the node is written to the claims
// file as a record "Q" (sing 2 resp. 1 = number of vanishing Taylor coefficients assumed); zeros.py proves each of them.
static void logQ(Nd&z);
static bool low(D g,int od);
struct AtT0{I sp;double w,q;AtT0(){sp=par[0];w=WD;q=SQW;double t=DIR>0?-sp.n:sp.h;par[0]=mk(t,t);WD=SQW=0;}~AtT0(){par[0]=sp;WD=w;SQW=q;}}; // evaluate at the end t0 only (value is t0 up to one ulp)
// radT0: 1 = the radicand of z plausibly vanishes to order od at t0 (then a claim is written, certified by zeros.py), 2 = it is certainly negative at t0, 0 = neither
static int radT0(Nd&z,int od){ bool so=SING; int cm=CM; I sl=SLF; SING=false; int r=0; {AtT0 g; mode(0); D a,b; nodeE(z,a,b); if(LASTQOK){ if(LASTQ.v.h<-1e-9)r=2; else if(low(LASTQ,od))r=1; }} SING=so; CM=cm; SLF=sl; return r;}
static bool nodeD(Nd&z,D&x,D&y,int m){ mode(0); SING=false; if(m==0){ if(nodeE(z,x,y))return true; if(!LASTQOK||!z0(LASTQ.d))return false; {D sv=LASTQ; if(radT0(z,2)!=1)return false; LASTQ=sv; LASTQOK=true;} D H; if(!tsqrt(shl(LASTQ),H))return false; {D dl=cst(0); dl.v=DIR>0?mk(0,WD):mk(-WD,0); dl.d=mk(1,1); HS=dl*H; if(DIR<0)HS=cst(0)-HS; HS.v=mk(0,WD)*H.v;} SING=true; bool o=nodeE(z,x,y); SING=false; z.sing=2; if(o)logQ(z); return o; }
 bool ok=nodeE(z,x,y); if(ok){mode(1);ok=nodeE(z,x,y);mode(0);return ok;}
 // square root of D with D(t0)=0 : D = sigma^2 * D'(xi)
 if(z.typ==2&&!LASTQOK)return false; I e=LASTQ.d; if(DIR<0)e=-e;
 if(-e.n<=0)return false; I r=isqrt(e); if(-r.n<=0)return false; if(radT0(z,1)!=1)return false; HS=cst(0);HS.v=mk(0,SQW)*r;HS.d=e*inv(r); SING=true; mode(1); ok=nodeE(z,x,y); SING=false; mode(0); z.sing=1; if(ok)logQ(z); return ok;}
static bool nodeE(Nd&z,D&x,D&y){ LASTQOK=false;
 if(z.typ==1){int i=cv[z.i].line?z.i:z.j,j=cv[z.i].line?z.j:z.i;int a=cv[j].a; Fm f=add(add(th[a],th[a],1),cv[i].f,-1); D c=dcos(f,2),s=dsin(f,2),r=dsin(lf[j],2); r=r+r; D h=cst(0); if(!z.tn){D q=(r-s)*(r+s); LASTQ=q;LASTQOK=true; if(!dsqrt(q,h))return false;} D ro=z.sg>0?c+h:c-h; x=ro*dcos(cv[i].f,2);y=ro*dsin(cv[i].f,2);return true;}
 int a=z.pa; D l=dsin(z.g,2),r1=dsin(lf[z.ci],2),r2=dsin(lf[z.cj],2); l=l+l;r1=r1+r1;r2=r2+r2; D s=r1+r2,co=dcos(z.v,4); co=co+co; D q;
 if(z.prop){ int k=z.g.c[0]?0:1; I lam=mk(z.u.c[k],z.u.c[k])*inv(mk(z.g.c[k],z.g.c[k])); // sinc(x), sinc' in [-|x|/3,0] for x>=0
  auto snc=[&](I t){double m=max(fabs(t.n),fabs(t.h))*3.1415926535897936; return D{mk(-(m*m/6-1)-1e-15,1),mk(-m/3-1e-15,m/3+1e-15),mk(-0.1666666666666667,-0.1666666666666666+m*m/20+1e-15),mk(-m/30-1e-15,m/30+1e-15),mk(0.0083333333333333-m*m/300,0.0083333333333334)};}; D A=snc(half(ev(z.u))),B=snc(ev(z.g)); I sa=half(slope(z.u))*IPI,sb=slope(z.g)*IPI; {I pa=sa,pb=sb;for(int k=1;k<5;k++){A.c(k)=A.c(k)*pa;B.c(k)=B.c(k)*pb;pa=pa*sa;pb=pb*sb;}}
  D iB=dinv(B); D L2=cst(0); L2.v=half(lam); q=co*L2*A*iB; }
 else{ if(-l.v.n<1e-9)return false; D sn=dsin(z.u,4); D d=co*(sn+sn); q=d*dinv(l); }
 D hf=cst(.5),on=cst(1); D xi=hf*(q*s+l),Y=cst(0); if(!z.tn){D DD=(s-l)*(s+l)*((on-q)*(on+q)); LASTQ=DD;LASTQOK=true; if(!dsqrt(DD,Y))return false; Y=hf*Y;}
 Fm am=add(add(th[a],th[a],1),z.g,1); D nx=cst(0)-dsin(am,2),ny=dcos(am,2); D bx=dcos(th[a],1)+xi*nx,by=dsin(th[a],1)+xi*ny; if(z.sg>0){x=bx-Y*ny;y=by+Y*nx;}else{x=bx+Y*ny;y=by-Y*nx;} return true;}
int CM=0; // current mode of duals passed to ordk
static int ordk(D&f){ if(!z0(f.v))return 0; int K=CM?1:4; for(int k=1;k<=K;k++)if(!z0(f.c(k)))return k; return -1;}
static bool low(D g,int od){for(int k=0;k<od;k++)if(!(fabs(g.c(k).n)<1e-6&&fabs(g.c(k).h)<1e-6))return false;return true;} // plausible zeros; certified later by the claims checker
static void pf(Fm f){fprintf(CL," %lld %lld",f.c[0],f.c[1]);}
static void pnode(Nd&z){ if(z.typ==1){int i=cv[z.i].line?z.i:z.j,j=cv[z.i].line?z.j:z.i; fprintf(CL,"1 %d %d",z.sg,z.tn?9:z.sing);pf(cv[i].f);pf(th[cv[j].a]);pf(lf[j]);} else{fprintf(CL,"2 %d %d",z.sg,z.tn?9:z.sing);pf(th[z.pa]);pf(z.g);pf(z.u);pf(z.v);pf(lf[z.ci]);pf(lf[z.cj]);}}
static void logQ(Nd&z){ if(CL){fprintf(CL,"Q ");pnode(z);fputc('\n',CL);} }
static D curveD(D x,D y,int k){D f; if(cv[k].line) f=x*dsin(cv[k].f,2)-y*dcos(cv[k].f,2); else {int a=cv[k].a; D r=dsin(lf[k],2); r=r+r; f=sqd(x-dcos(th[a],1))+sqd(y-dsin(th[a],1))-sqd(r);} return f;}
static bool offD(Nd&z,D&x,D&y,int k){ // true: z not on curve k for t != t0 (logs the claim f(t0)=0)
 D f; if(cv[k].line) f=x*dsin(cv[k].f,2)-y*dcos(cv[k].f,2); else {int a=cv[k].a; D r=dsin(lf[k],2); r=r+r; f=sqd(x-dcos(th[a],1))+sqd(y-dsin(th[a],1))-sqd(r);} 
 int od=ordk(f); if(od<0){ od=1; if(cv[k].line)return false; int a=cv[k].a; D r=dsin(lf[k],2),X=x-dcos(th[a],1),Y=y-dsin(th[a],1); r=r+r; if(!(z0(r.v)&&z0(X.v)&&z0(Y.v)))return false; if(ov(sq(X.d)+sq(Y.d),sq(r.d)))return false; od=12; }
 if(od>0&&od<10){ int m=CM,sg=z.sing; bool good; {AtT0 g; D X,Y; good=nodeD(z,X,Y,m); if(good){mode(m); good=low(curveD(X,Y,k),od);}} mode(m); z.sing=sg; if(!good)return false; }
 if(CL){nclaim++; fprintf(CL,"K %d %d ",CM,od); pnode(z);if(cv[k].line){fprintf(CL," L");pf(cv[k].f);}else{fprintf(CL," C");pf(th[cv[k].a]);pf(lf[k]);} fputc('\n',CL);} return true;}

static bool sepD(Nd z,int bz,Nd*w,int bw,int p){ // positions (branch bz of z) vs (branch bw of *w) or point p differ for all t!=t0 in the box; logs equality at t0
 if(!SIDE)return false; if(bz<0)z.sg=-z.sg; Nd u; if(w){u=*w;if(bw<0)u.sg=-u.sg;} z.sing=0;u.sing=0;
 for(int m=0;m<2;m++){ D x,y,X,Y; if(!nodeD(z,x,y,m)){continue;} if(w){if(!nodeD(u,X,Y,m))continue;}else{mode(m);X=dcos(th[p],1);Y=dsin(th[p],1);} D fx=x-X,fy=y-Y; CM=m; int ox=ordk(fx),oy=ordk(fy); mode(0);
  if(ox==0||oy==0)return true; if(ox<0&&oy<0)continue; int co=0,od=ox; if(ox<0||(oy>0&&oy<ox)){co=1;od=oy;}
  { bool good=false; AtT0 g; D a1,b1,a2,b2; Nd zz=z,uu=u; if(nodeD(zz,a1,b1,m)&&(!w||nodeD(uu,a2,b2,m))){ if(!w){mode(m);a2=dcos(th[p],1);b2=dsin(th[p],1);mode(0);} good=low(co?b1-b2:a1-a2,od); if(!good&&(co?ox:oy)>0){co=!co;od=co?oy:ox;good=low(co?b1-b2:a1-a2,od);} } if(!good)continue; } if(CL){nclaim++;fprintf(CL,"V %d %d %d ",m,od,co);pnode(z);fprintf(CL," | ");if(w)pnode(u);else pf(th[p]);fputc('\n',CL);} return true;}
 mode(0);return false;}
static bool wide(Nd&z){return z.x.n+z.x.h>0.7||z.y.n+z.y.h>0.7;}
static bool isPt(Nd&z){for(int p=0;p<5;p++)if(onP[z.i][p]&&onP[z.j][p]&&(z.tn||dj(z.ox,z.oy,Px[p],Py[p])||sepD(z,-1,nullptr,1,p)))return true; return false;}
static bool thru(Nd&z,int k){ if(z.on>>k&1)return true; if(excl(z.i,k)||excl(z.j,k))return false; int c=cc(z.i,z.j,k); if(c==2)return true; if(c==1&&z.tn)return true; if(c==1&&!near(k,z.ox,z.oy))return true; if(c==1&&SIDE){Nd o=z;o.sg=-o.sg;o.sing=0; D x,y; for(int m=0;m<2;m++)if(nodeD(o,x,y,m)){mode(m);bool r=offD(o,x,y,k);mode(0);if(r)return true;}mode(0);} return false;}
static bool keep(Nd&z){ D dx,dy; int md=0; bool hd=SIDE&&nodeD(z,dx,dy,0); if(SIDE&&!hd){hd=nodeD(z,dx,dy,1);md=1;
  if(!hd){ D t1,t2; mode(0); SING=false; nodeE(z,t1,t2); if(LASTQOK){ I e=LASTQ.d; if(DIR<0)e=-e; int k=0; if(e.h<0)k=3; else if(LASTQ.c2.h<0)k=4; int r0=k?radT0(z,k==3?1:2):0; if(k==3&&r0==2){mode(0);return false;} /* D(t0)<0 and D moves down: D<0 on the side, no claim */ if(k&&r0==1){ if(CL){z.sing=k;nclaim++;fprintf(CL,"S ");pnode(z);fputc('\n',CL);} return false;} } } } mode(md); for(auto&t:T){ bool ok=false; for(int k:t)if(z.on>>k&1){ok=true;break;} if(ok)continue;
  for(int k:t){ if(excl(z.i,k)||excl(z.j,k))continue; if(near(k,z.x,z.y)&&!(hd&&offD(z,dx,dy,k))){ok=true;break;}} if(!ok){if(SIDE)mode(0);return false;}} if(SIDE)mode(0); return true;}
static bool same(Nd&a,Nd&b){ // certified equal on the box
 if(dj(a.x,a.y,b.x,b.y))return false; return thru(a,b.i)&&thru(a,b.j)&&(b.tn||dj(a.x,a.y,b.ox,b.oy)||sepD(a,1,&b,-1,0));}
long clqn; 
static bool clq(vector<bitset<256>>&G,bitset<256> P,int need){ // exists clique of size need
 if(need<=0)return true; if((int)P.count()<need)return false; vector<int> od,co; bitset<256> U=P; int c=0; while(U.any()){c++;bitset<256> Q=U; for(int v=Q._Find_first();v<256;v=Q._Find_next(v)){Q&=~G[v];Q[v]=0;U[v]=0;od.push_back(v);co.push_back(c);} }
 if(c<need)return false; if(++clqn>200000)return true; for(int k=od.size()-1;k>=0;k--){if(co[k]<need)return false; int v=od[k]; if(clq(G,P&G[v],need-1))return true; P[v]=0;} return false;}
int TARGET=8 /* third argument; cover.py gives it */, KCAP=10; int lastn,lastfree,lastq; vector<Nd> LN; int bestT1=0;
static bool collect(int t1,u64 freeC,vector<Nd>&V){ V.clear(); for(int i:T[t1]){ if(freeC>>i&1)continue; vector<Nd> best; bool have=false;
  for(auto&t:T){ if(binary_search(t.begin(),t.end(),i))continue; vector<Nd> C; bool ok=true; for(int j:t){ if(excl(i,j))continue; Nd A,B; int r=meet(i,j,A,B); if(r==0)continue; if(r<0){ok=false;break;} 
     for(Nd*z:{&A,&B}){ if(wide(*z)){ok=false;break;} if(isPt(*z))continue; if(!keep(*z))continue; C.push_back(*z);} if(!ok)break;}
   if(!ok)continue; if(!have||C.size()<best.size()){best=C;have=true;} if(best.empty())break;}
  if(!have)return false; for(auto&z:best)V.push_back(z);} return true;}
static int bound(bool full){ // returns upper bound on |S\P| (<=TARGET proven) or TARGET+1/9999
 prep(); if(T.empty())return 9999; u64 fr=~0ULL; for(auto&t:T){u64 m=0;for(int k:t)m|=1ULL<<k;fr&=m;} int fb=0; for(size_t i=0;i<cv.size();i++)if(fr>>i&1){int c=0;for(int p=0;p<5;p++)c+=onP[i][p]; fb+=max(0,cv[i].line?3-1-c:KCAP-c);} lastfree=fb;
 vector<Nd> V,U; bool have=false; int nt=T.size();
 for(int q=0;q<nt;q++){int t1=(bestT1+q)%nt; vector<Nd> X; if(!collect(t1,fr,X))continue; if(!have||X.size()<U.size()){U=X;have=true;bestT1=t1;} if(!full&&have&&(int)U.size()+fb<=TARGET)break; if(!full&&q>=3&&have)break;}
 if(!have)return 9999; if(U.size()>600)return 9998; bestT1%=nt;
 for(auto&z:U){bool d=false;for(auto&w:V)if(same(w,z)||same(z,w)){d=true;break;} if(!d)V.push_back(z);} lastn=V.size(); LN=V; lastq=V.size();
 if(!full&&(int)V.size()+fb<=TARGET)return V.size()+fb; if(V.size()>250)return 9997;
 int n=V.size(); for(auto&z:V)for(int p=0;p<6;p++)z.d[p]=sq(z.x-Px[p])+sq(z.y-Py[p]);
 vector<bitset<256>> G(n); D pd[6][6]; bool pz[6][6]; I ps[6][6];
 struct Ch{bool hd=false; D x,y,d[6];}; vector<Ch> chA[2][2]; D pdA[2][2][6][6]; 
 if(SIDE){ for(int P=0;P<2;P++){ AtT0*g=P?new AtT0():nullptr; for(int m=0;m<2;m++){ chA[P][m].resize(n); mode(m); for(int a=0;a<6;a++)for(int b=0;b<6;b++){ if(a==b)continue; if(a==5||b==5){pdA[P][m][a][b]=cst(1);continue;} D l=dsin(add(th[a],th[b],-1),2);l=l+l;pdA[P][m][a][b]=sqd(l);}
   for(int a=0;a<n;a++){Nd&z=V[a];Ch&c=chA[P][m][a];{Nd zc=z; c.hd=nodeD(zc,c.x,c.y,m); if(P==0)z.sing=zc.sing;};mode(m); if(!c.hd)continue; for(int p=0;p<6;p++){D X=c.x,Y=c.y; if(p<5){X=X-dcos(th[p],1);Y=Y-dsin(th[p],1);} c.d[p]=sqd(X)+sqd(Y);}}}
 delete g; }
  mode(0); if(CL)for(int a=0;a<n;a++){fprintf(CL,"N ");pnode(V[a]);fputc('\n',CL);} }
 long exc=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){I e=sq(V[a].x-V[b].x)+sq(V[a].y-V[b].y); I*x=V[a].d,*y=V[b].d; bool ok=true;
  for(int p=0;p<6&&ok;p++)for(int q=p+1;q<6;q++){I v[6]={x[p],x[q],y[p],y[q],PP[p][q],e}; bool f=false; for(int s=0;s<6&&!f;s++)for(int t=s+1;t<6;t++)if(ov(v[s],v[t])){f=true;break;} if(!f){ok=false;break;}
   if(SIDE&&((chA[0][0][a].hd&&chA[0][0][b].hd)||(chA[0][1][a].hd&&chA[0][1][b].hd))){ f=false; int ct=0,cl[15]; bool ex[6][6]; for(auto&r:ex)for(bool&e:r)e=false;
     for(int m=0;m<2;m++){ Ch&A=chA[0][m][a],&B=chA[0][m][b]; if(!A.hd||!B.hd)continue; CM=m; Ch&A0=chA[1][m][a],&B0=chA[1][m][b]; bool h0=A0.hd&&B0.hd; D F0[6]; if(h0){D t[6]={A0.d[p],A0.d[q],B0.d[p],B0.d[q],pdA[1][m][p][q],sqd(A0.x-B0.x)+sqd(A0.y-B0.y)};for(int k=0;k<6;k++)F0[k]=t[k];} D F[6]={A.d[p],A.d[q],B.d[p],B.d[q],pdA[0][m][p][q],sqd(A.x-B.x)+sqd(A.y-B.y)};
       for(int s=0;s<6;s++)for(int t=s+1;t<6;t++)if(!ex[s][t]){ if(!ov(v[s],v[t])){ex[s][t]=true;continue;} D g=F[s]-F[t]; int od=ordk(g); if(od==0)ex[s][t]=true; else if(od>0&&h0&&low(F0[s]-F0[t],od)){ex[s][t]=true;cl[ct++]=(m*10+od)*100+s*6+t;} } CM=0; }
     for(int s=0;s<6;s++)for(int t=s+1;t<6;t++)if(!ex[s][t])f=true;
     if(!f){ok=false;exc++; if(CL){fprintf(CL,"E %d %d %d %d",a,b,p,q);for(int k=0;k<ct;k++)fprintf(CL," %d",cl[k]);fputc('\n',CL);} break;} } }
  if(ok)G[a][b]=G[b][a]=1;}
 bitset<256> P; for(int a=0;a<n;a++)P[a]=1; clqn=0;
  if(full){int w=0; while(clq(G,P,w+1))w++; lastq=w; return w+fb;}
 return clq(G,P,TARGET+1-fb)?TARGET+1:TARGET;}
int main(int ac,char**av){fesetround(FE_UPWARD); double minw=ac>1?atof(av[1]):1e-7; string nm; int ls=ac>2?atoi(av[2]):0; double lo=0,hi=1; if(ac>3)TARGET=atoi(av[3]); long mb=ac>4?atol(av[4]):2000000000L; double GMIN=ac>5?atof(av[5]):0;
 // input: name dim L th(5 x (dim+1)) [lo hi numerators/den for dim1 param: nlo nhi dn]
 while(cin>>nm>>dim>>L){for(auto&t:th){t={{0,0,0}};for(int k=0;k<=dim;k++)cin>>t.c[k];} double a=0,b=0; if(dim==1){ll x,y,d;cin>>x>>y>>d;fesetround(FE_DOWNWARD);a=(double)x/d;fesetround(FE_UPWARD);b=(double)y/d;}
  setup(); bestT1=0; clock_t c0=clock();
  if(dim==0){int r=bound(true); printf("%s bound %d nodes %d clique %d free %d triples %zu\n",nm.c_str(),r,lastn,lastq,lastfree,T.size());fflush(stdout);continue;}
  if(getenv("FULL")){par[0]=mk(a,b);SIDE=getenv("NOSIDE")?0:1;DIR=nm[nm.find('|')-1]=='-'?-1:1;WD=(b-a)*(1+1e-9);SQW=sqrt((b-a)*(1+1e-9)); if(getenv("CLAIMS")){if(!CL)CL=fopen(getenv("CLAIMS"),"w");fprintf(CL,"T %s %lld\n",nm.c_str(),L);}int r=bound(true);printf("%s full %d nodes %d free %d cut %d\n",nm.c_str(),r,lastn,lastfree,clqn>200000);fflush(stdout);continue;} struct Bx{double l[2],h[2];int d;}; vector<Bx> st; if(dim==1)st.push_back({{a,0},{b,0},0}); else st.push_back({{0,0},{.5,.5},0}); long nb=0,ok=0; int mx=0,md=0,fmx=0; vector<Bx> bad; map<int,long> hist;
  while(st.size()){Bx x=st.back();st.pop_back();nb++;md=max(md,x.d); if(nb>mb){bad.push_back(x);while(st.size()){bad.push_back(st.back());st.pop_back();}break;} if(dim==2&&x.l[0]>=x.h[1])continue; for(int k=0;k<dim;k++)par[k]=mk(x.l[k],x.h[k]);
   if(GMIN>0){ // skip boxes where some open half circle surely holds all five (max gap>1/2)
   }
   int r=bound(false); fmx=max(fmx,lastfree); if(r<=TARGET){ok++;mx=max(mx,r);continue;}
   double w0=x.h[0]-x.l[0],w1=x.h[1]-x.l[1]; if(max(w0,w1)<minw){bad.push_back(x);hist[r]++;continue;}
   int k=w1>w0; double m=(x.l[k]+x.h[k])/2; Bx y=x,z=x; y.h[k]=m;z.l[k]=m;y.d++;z.d++;st.push_back(z);st.push_back(y);}
  printf("%s boxes %ld closed %ld unresolved %zu maxcount %d free %d depth %d curves %zu triples %zu conc %ld time %.1f\n",nm.c_str(),nb,ok,bad.size(),mx,fmx,md,cv.size(),T.size(),nconc,(double)(clock()-c0)/CLOCKS_PER_SEC);
  // merge bad
  if(dim==1){for(size_t i=0;i<bad.size();){size_t j=i;while(j+1<bad.size()&&bad[j+1].l[0]<=bad[j].h[0]*(1+1e-12)&&bad[j+1].l[0]>=bad[j].h[0]*(1-1e-12))j++; printf("  bad [%.12g,%.12g] of [%g,%g]\n",bad[i].l[0],bad[j].h[0],a,b); i=j+1;}}
  else for(size_t i=0;i<bad.size()&&i<(size_t)ls;i++)printf("  bad2 %.10g %.10g %.3g\n",bad[i].l[0],bad[i].l[1],bad[i].h[0]-bad[i].l[0]);
  if(hist.size()){printf("  codes");for(auto&h:hist)printf(" %d:%ld",h.first,h.second);puts("");} fflush(stdout);
 }}

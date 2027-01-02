// Outward rounded affine arithmetic, two noise symbols. value = c + g0 e0 + g1 e1 + r e', |e|<=1, and value in [l,h].
// ROUNDING: IEEE double, round to nearest: every + - * / sqrt has relative error <= u = 1.111e-16 (no underflow: numbers below 1e-290 are not produced except exact 0; DN/UP add 1e-300).
// Each routine performs at most 8 roundings on a path from input to output; RE = 1e-15 > 8u (1+u)^8 times the sum of absolute values of the terms is added to r. (Terms in comments.)
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef double D; static const D RE=1e-15;
static inline D dn(D x){return x-fabs(x)*RE-1e-300;} static inline D up(D x){return x+fabs(x)*RE+1e-300;}
struct I{ D c,g[2],r,l,h; I(D a=0):c(a),g{0,0},r(0),l(a),h(a){}
 void fin(){D w=(fabs(g[0])+fabs(g[1])+r)*(1+RE);D m=fabs(c)*RE+1e-300;l=c-w-m;h=c+w+m;l=l-fabs(l)*RE;h=h+fabs(h)*RE;}
 void cut(D a,D b){if(a>l)l=a;if(b<h)h=b;if(l>h)swap(l,h);} };   // l>h can only occur if no ratio of the box gives a real value; swapped to keep an ordered range
static inline bool pos(const I&a){return a.l>0;} static inline bool neg(const I&a){return a.h<0;} static inline bool z0(const I&a){return a.l<=0&&a.h>=0;}
static inline I operator-(const I&a){I o=a;o.c=-a.c;o.g[0]=-a.g[0];o.g[1]=-a.g[1];o.l=-a.h;o.h=-a.l;return o;}
static inline I operator+(const I&a,const I&b){if(a.l==0&&a.h==0)return b;if(b.l==0&&b.h==0)return a;I o;o.c=a.c+b.c;o.g[0]=a.g[0]+b.g[0];o.g[1]=a.g[1]+b.g[1];
 o.r=a.r+b.r+RE*(fabs(a.c)+fabs(b.c)+fabs(a.g[0])+fabs(b.g[0])+fabs(a.g[1])+fabs(b.g[1])+a.r+b.r);o.fin();o.cut(dn(a.l+b.l),up(a.h+b.h));return o;}
static inline I operator-(const I&a,const I&b){return a+(-b);}
static inline bool isz(const I&a){return a.l==0&&a.h==0;}      // exactly 0
static inline I operator*(const I&a,const I&b){ if(isz(a)||isz(b))return I(0);I o;o.c=a.c*b.c;D wa=fabs(a.g[0])+fabs(a.g[1]),wb=fabs(b.g[0])+fabs(b.g[1]);for(int i=0;i<2;i++)o.g[i]=a.c*b.g[i]+b.c*a.g[i];
 D x=fabs(a.c)*b.r+fabs(b.c)*a.r+(wa+a.r)*(wb+b.r);o.r=x+2*RE*(fabs(o.c)+fabs(a.c)*wb+fabs(b.c)*wa+x);o.fin();
 D p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;o.cut(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));return o;}
static inline I sq(const I&a){ if(isz(a))return I(0);I o;D w=fabs(a.g[0])+fabs(a.g[1]),t=w+a.r;o.c=a.c*a.c+t*t/2;for(int i=0;i<2;i++)o.g[i]=2*a.c*a.g[i];D x=2*fabs(a.c)*a.r+t*t/2;o.r=x+3*RE*(o.c+2*fabs(a.c)*w+x);o.fin();
 D p=a.l*a.l,q=a.h*a.h;o.cut((a.l<=0&&a.h>=0)?0:dn(min(p,q)),up(max(p,q)));return o;}
static inline I lin(const I&a,D al,D be,D de,D lo,D hi){ I o;o.c=al*a.c+be;for(int i=0;i<2;i++)o.g[i]=al*a.g[i];o.r=fabs(al)*a.r+de;o.r+=3*RE*(fabs(al*a.c)+fabs(be)+fabs(al)*(fabs(a.g[0])+fabs(a.g[1]))+o.r);o.fin();o.cut(lo,hi);return o;}
static inline I inv(const I&a){ // 0 not in a. 1/x - al x on [L,H], al=-1/(LH): largest 1/L+1/H at the ends, least 2/sqrt(LH); al is a rounded number: the function has slope error <= 1e-15|al| H, covered by 8 RE top
 D lo=dn(1/a.h),hi=up(1/a.l);D s=a.l>0?1:-1,L=a.l>0?a.l:-a.h,H=a.l>0?a.h:-a.l;D al=-1/(L*H),top=1/L+1/H,bot=2/sqrt(L*H);if(bot>top)bot=top;return lin(a,al,s*(top+bot)/2,(top-bot)/2+8*RE*top,lo,hi);}
static inline I sqr(const I&a){ // root of a number known to be >=0. sqrt(x)-al x, al=1/(sl+sh): ends sl sh/(sl+sh), largest (sl+sh)/4
 D L=a.l<=0?0:a.l,H=a.h<=0?0:a.h;if(H==0)return I(0);D sl=sqrt(L),sh=sqrt(H),lo=L==0?0:dn(sl),hi=up(sh),al=1/(sl+sh),bot=sl*sh/(sl+sh),top=(sl+sh)/4;if(top<bot)top=bot;return lin(a,al,(top+bot)/2,(top-bot)/2+8*RE*sh,lo,hi);}
static inline bool ov(const I&a,const I&b){ if(a.l>b.h||b.l>a.h)return false;D d=fabs(a.c-b.c),w=fabs(a.g[0]-b.g[0])+fabs(a.g[1]-b.g[1])+a.r+b.r;
 return d<=w+4*RE*(fabs(a.c)+fabs(b.c)+fabs(a.g[0])+fabs(b.g[0])+fabs(a.g[1])+fabs(b.g[1])+a.r+b.r)+1e-300;}
// polynomial in s,r with exact integer coefficients
typedef long long L; 
#ifndef ND_
#define ND_ 6
#endif
static const int ND=ND_,RD=ND_-1;      // degrees < RD in the reduced polynomials (corner.cpp sets ND_ to 10)
struct Po{ int n=0,m=0; L c[ND][ND]={}; bool zero()const{return n==0;} };   // n,m: numbers of rows and columns used
static void trim(Po&a){int n=0,m=0;for(int i=0;i<ND;i++)for(int j=0;j<ND;j++)if(a.c[i][j])n=max(n,i+1),m=max(m,j+1);a.n=n;a.m=m;}
static L ck(__int128 x){if(x>((__int128)1<<52)||x<-((__int128)1<<52)){puts("COEFFICIENT TOO LARGE");exit(1);}return (L)x;}      // so every coefficient is an exact double
static Po lc(L x,const Po&a,L y,const Po&b){Po o;for(int i=0;i<ND;i++)for(int j=0;j<ND;j++)o.c[i][j]=ck((__int128)x*a.c[i][j]+(__int128)y*b.c[i][j]);trim(o);return o;}
static Po operator+(const Po&a,const Po&b){return lc(1,a,1,b);} static Po operator-(const Po&a,const Po&b){return lc(1,a,-1,b);} static Po operator*(L x,const Po&a){return lc(x,a,0,a);}
static Po operator*(const Po&a,const Po&b){Po o;for(int i=0;i<a.n;i++)for(int j=0;j<a.m;j++)if(a.c[i][j])for(int k=0;k<b.n;k++)for(int l=0;l<b.m;l++)if(b.c[k][l]){if(i+k>=ND||j+l>=ND){puts("DEGREE");exit(1);}o.c[i+k][j+l]=ck((__int128)a.c[i][j]*b.c[k][l]+o.c[i+k][j+l]);}trim(o);return o;}
static Po cst(L x){Po o;o.c[0][0]=x;trim(o);return o;}
// BLOW-UP AT A GOLDEN POINT (s0,0), s0 a root of the integer polynomial A(s)=g2 s^2+g1 s+g0 (irreducible). Every polynomial is written exactly as sum A^i r^j (c0+c1 s).
// charts: CH=1: r=e, A=e*u, |u|<=1. CH=2: A=e, r=e*u; CH=3: A=-e, r=e*u, 0<u<=1. 0<e<=E0. Then P = e^k u^b * G(s,u,e), k=min(i+j), (b: power of r, charts 2 and 3 only), no power of e divides G.
// F and Red: exponent b belongs to e, exponent a to u (chart 1: a=0). G is not identically 0 at e=0, because c0+c1 s0 != 0 for s0 irrational.
static L g2=1,g1=1,g0=-1;static int CH=1;static D s0G=0;static int SABG=0;
struct Red{ signed char n=0,m=0,a=0,b=0; D c[RD][RD]; signed char nt=0;struct T_{signed char i,j,e;D c0,c1;} t[18]; };
static Red reduce(const Po&p){Red o;memset(o.c,0,sizeof o.c);if(p.zero())return o;int a=99,b=99;for(int i=0;i<p.n;i++)for(int j=0;j<p.m;j++)if(p.c[i][j])a=min(a,i),b=min(b,j);
 for(int i=a;i<p.n;i++)for(int j=b;j<p.m;j++)if(p.c[i][j]){if(i-a>=RD||j-b>=RD){puts("DEGREE");exit(1);}o.c[i-a][j-b]=(D)p.c[i][j];}o.n=p.n-a;o.m=p.m-b;
 int k=99;for(int j=b;j<p.m;j++){__int128 q[ND];for(int i=0;i<ND;i++)q[i]=(__int128)p.c[i][j]*256;   // 256=4^4 >= g2^(number of divisions in total: 2+2)
  for(int lv=0;;lv++){__int128 qt[ND]={};for(int i=ND-1;i>=2;i--){if(q[i]%g2){puts("DIVISION");exit(1);}__int128 f=q[i]/g2;qt[i-2]=f;q[i]=0;q[i-1]-=f*g1;q[i-2]-=f*g0;}
   if(q[0]||q[1]){if(q[0]>((__int128)1<<52)||q[0]<-((__int128)1<<52)||q[1]>((__int128)1<<52)||q[1]<-((__int128)1<<52)||o.nt>=18){puts("EXPANSION");exit(1);}Red::T_&t=o.t[o.nt++];t.i=lv;t.j=j-b;t.c0=(D)(L)q[0]/256;t.c1=(D)(L)q[1]/256;k=min(k,lv+j-b);}
   bool z=true;for(int i=0;i<ND;i++){q[i]=qt[i];if(q[i])z=false;}if(z)break;}}
 for(int x=0;x<o.nt;x++)o.t[x].e=o.t[x].i+o.t[x].j-k;o.b=b+k;o.a=CH==1?0:b;return o;}
struct Box{ D s0,s1,r0,r1; I S[64],R[64]; I s,UP[RD+1],EP[2*RD+1];   // S: powers of u (charts 2,3), R: powers of e
 void set(D a,D b,D c,D d){r0=c;r1=d;I u;u.c=(a+b)/2;u.g[0]=(b-a)/2;u.l=a;u.h=b;UP[0]=EP[0]=I(1);for(int i=1;i<=RD;i++)UP[i]=i==2?sq(u):UP[i-1]*u;I e;e.c=(c+d)/2;e.g[1]=(d-c)/2;e.l=c;e.h=d;for(int i=1;i<=2*RD;i++)EP[i]=i==2?sq(e):EP[i-1]*e;
  D w=d*(SABG==2?1e-9:.5)+1e-15;s=I();s.c=s0G;s.r=w;s.fin();   // |A'(s)|>=2.2 near s0 and |A|<=e: |s-s0|<=e/2
  pw(c,d,1,R);if(CH==1){s0=s1=1;for(int i=0;i<64;i++)S[i]=I(1);}else{s0=a;s1=b;pw(a,b,0,S);}}
 static void pw(D a,D b,int k,I*S){I x;x.c=(a+b)/2;x.g[k]=(b-a)/2;x.l=a;x.h=b;S[0]=I(1);S[2]=x;S[1]=sqr(x);for(int i=3;i<64;i++)S[i]=S[i-2]*x;}};
static inline I ev(const Red&p,const Box&B){I o(0);for(int x=0;x<p.nt;x++){const Red::T_&t=p.t[x];I q=t.c1==0?I(t.c0):I(t.c0)+I(t.c1)*B.s;if(CH==1){if(t.i)q=q*B.UP[t.i];}else{if(t.j)q=q*B.UP[t.j];if(CH==3&&(t.i&1)&&SABG!=1)q=-q;}if(t.e)q=q*B.EP[t.e];o=o+q;}return o;}
struct F{ I v; int a=0,b=0; };                    // s^(a/2) r^(b/2) v
static inline F mulF(const F&x,const F&y){return {x.v*y.v,x.a+y.a,x.b+y.b};}
static inline I liftF(const F&x,int a,int b,const Box&B){ I v=x.v;int i=x.a-a,j=x.b-b;if(i>=64||j>=64){puts("POWER");exit(1);}if(i)v=v*B.S[i];if(j)v=v*B.R[j];return v;}
static inline F addF(const F&x,const F&y,int sg,const Box&B){if(y.v.l==0&&y.v.h==0)return x;if(x.v.l==0&&x.v.h==0)return {sg>0?y.v:-y.v,y.a,y.b};int a=min(x.a,y.a),b=min(x.b,y.b);I p=liftF(x,a,b,B),q=liftF(y,a,b,B);return {sg>0?p+q:p-q,a,b};}
static inline bool ovF(const F&x,const F&y,const Box&B){ if(x.v.l==0&&x.v.h==0)return z0(y.v);if(y.v.l==0&&y.v.h==0)return z0(x.v);if(x.a==y.a&&x.b==y.b)return ov(x.v,y.v);int a=min(x.a,y.a),b=min(x.b,y.b);return ov(liftF(x,a,b,B),liftF(y,a,b,B));}

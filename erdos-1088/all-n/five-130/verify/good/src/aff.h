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
struct Red{ signed char n=0,m=0,a=0,b=0; D c[RD][RD]; };      // s^a r^b * (polynomial not divisible by s or r); n=0: identically zero
static Red reduce(const Po&p){Red o;memset(o.c,0,sizeof o.c);if(p.zero())return o;int a=99,b=99;for(int i=0;i<p.n;i++)for(int j=0;j<p.m;j++)if(p.c[i][j])a=min(a,i),b=min(b,j);
 for(int i=a;i<p.n;i++)for(int j=b;j<p.m;j++)if(p.c[i][j]){if(i-a>=RD||j-b>=RD){puts("DEGREE");exit(1);}o.c[i-a][j-b]=(D)p.c[i][j];}o.a=a;o.b=b;o.n=p.n-a;o.m=p.m-b;return o;}
struct Box{ D s0,s1,r0,r1; D MS[RD][RD],MR[RD][RD],as[RD],ar[RD]; I S[64],R[64];       // S[k]=s^(k/2)
 void set(D a,D b,D c,D d){s0=a;s1=b;r0=c;r1=d;one(a,b,MS,as);one(c,d,MR,ar);pw(a,b,0,S);pw(c,d,1,R);}
 static void one(D a,D b,D M[RD][RD],D*A){D B[RD][RD]={};for(int i=0;i<RD;i++)for(int j=0;j<=i;j++)B[i][j]=(j==0||j==i)?1:B[i-1][j-1]+B[i-1][j];D c=(a+b)/2,h=(b-a)/2;A[0]=1;for(int i=1;i<RD;i++)A[i]=A[i-1]*b;   // c,h exact (dyadic ends)
  D pc[RD]={1},ph[RD]={1};for(int i=1;i<RD;i++)pc[i]=pc[i-1]*c,ph[i]=ph[i-1]*h;for(int i=0;i<RD;i++)for(int j=0;j<RD;j++)M[i][j]=j<=i?B[i][j]*pc[i-j]*ph[j]:0;}
 static void pw(D a,D b,int k,I*S){I x;x.c=(a+b)/2;x.g[k]=(b-a)/2;x.l=a;x.h=b;S[0]=I(1);S[2]=x;S[1]=sqr(x);for(int i=3;i<64;i++)S[i]=S[i-2]*x;}};
static inline I ev(const Red&p,const Box&B){ // Taylor form at the centre. Path length: at most 15 (M entries, two of them) + 2 products + 16 additions < 50 roundings, 50u=5.6e-15; margin 1e-14 * sum |c| s1^i r1^j (the M row sums are <= s1^i since s0>=0)
 if(p.n==1&&p.m==1)return I(p.c[0][0]);
 D T[RD][RD],W[RD][RD],A=0;for(int i=0;i<p.n;i++){for(int l=0;l<p.m;l++){D x=0;for(int j=l;j<p.m;j++)x+=p.c[i][j]*B.MR[j][l];W[i][l]=x;}D q=0;for(int j=0;j<p.m;j++)q+=fabs(p.c[i][j])*B.ar[j];A+=q*B.as[i];}
 D r=0;for(int k=0;k<p.n;k++)for(int l=0;l<p.m;l++){D x=0;for(int i=k;i<p.n;i++)x+=B.MS[i][k]*W[i][l];T[k][l]=x;if(k+l>=2&&!(k==2&&l==0)&&!(k==0&&l==2))r+=fabs(x);}
 I o;D q0=p.n>2?T[2][0]:0,q1=p.m>2?T[0][2]:0;o.c=T[0][0]+q0/2+q1/2;o.g[0]=p.n>1?T[1][0]:0;o.g[1]=p.m>1?T[0][1]:0;o.r=r+fabs(q0)/2+fabs(q1)/2+1e-14*A;o.fin();return o;}
struct F{ I v; int a=0,b=0; };                    // s^(a/2) r^(b/2) v
static inline F mulF(const F&x,const F&y){return {x.v*y.v,x.a+y.a,x.b+y.b};}
static inline I liftF(const F&x,int a,int b,const Box&B){ I v=x.v;int i=x.a-a,j=x.b-b;if(i>=64||j>=64){puts("POWER");exit(1);}if(i)v=v*B.S[i];if(j)v=v*B.R[j];return v;}
static inline F addF(const F&x,const F&y,int sg,const Box&B){if(y.v.l==0&&y.v.h==0)return x;if(x.v.l==0&&x.v.h==0)return {sg>0?y.v:-y.v,y.a,y.b};int a=min(x.a,y.a),b=min(x.b,y.b);I p=liftF(x,a,b,B),q=liftF(y,a,b,B);return {sg>0?p+q:p-q,a,b};}
static inline bool ovF(const F&x,const F&y,const Box&B){ if(x.v.l==0&&x.v.h==0)return z0(y.v);if(y.v.l==0&&y.v.h==0)return z0(x.v);if(x.a==y.a&&x.b==y.b)return ov(x.v,y.v);int a=min(x.a,y.a),b=min(x.b,y.b);return ov(liftF(x,a,b,B),liftF(y,a,b,B));}

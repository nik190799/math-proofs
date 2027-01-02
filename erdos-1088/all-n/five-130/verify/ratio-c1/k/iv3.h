// interval arithmetic with three noise symbols
#include <bits/stdc++.h>
using namespace std;

static const double RE=2e-15; // relative margin per operation: at least 9 roundings of 1.1e-16 each
struct I{ double c,g[3],r,l,h; // value = c + sum g_i e_i + r e', and in [l,h]
  I(double a=0):c(a),g{0,0,0},r(0),l(a),h(a){}
  I(double a,double b):c((a+b)/2),g{0,0,0},r((b-a)/2*(1+RE)),l(a),h(b){}
  void fin(){double w=fabs(g[0])+fabs(g[1])+fabs(g[2])+r;w*=1+RE;l=c-w-fabs(c)*RE;h=c+w+fabs(c)*RE;}
  void cut(double a,double b){if(a>l)l=a;if(b<h)h=b;} };
static inline bool isz(const I&a){return a.l==0&&a.h==0;}
static inline double dn(double x){return x-fabs(x)*RE-1e-300;} static inline double up(double x){return x+fabs(x)*RE+1e-300;}
static inline double wg(const I&a){return fabs(a.g[0])+fabs(a.g[1])+fabs(a.g[2]);}
static inline I operator+(const I&a,const I&b){I o;if(isz(a))return b;if(isz(b))return a;o.c=a.c+b.c;for(int i=0;i<3;i++)o.g[i]=a.g[i]+b.g[i];o.r=a.r+b.r;o.r+=RE*(fabs(a.c)+fabs(b.c)+wg(a)+wg(b)+o.r);o.fin();o.cut(dn(a.l+b.l),up(a.h+b.h));return o;}
static inline I operator-(const I&a){I o=a;o.c=-a.c;for(int i=0;i<3;i++)o.g[i]=-a.g[i];o.l=-a.h;o.h=-a.l;return o;}
static inline I operator-(const I&a,const I&b){return a+(-b);}
static inline bool isc(const I&a){return a.l==a.h&&a.c==a.l&&a.r==0&&a.g[0]==0&&a.g[1]==0&&a.g[2]==0;}
static inline I operator*(const I&a,const I&b){ if(isc(a)&&a.c==0)return I(0); if(isc(b)&&b.c==0)return I(0);
  I o;o.c=a.c*b.c;double wa=0,wb=0;for(int i=0;i<3;i++){o.g[i]=a.c*b.g[i]+b.c*a.g[i];wa+=fabs(a.g[i]);wb+=fabs(b.g[i]);}
  o.r=fabs(a.c)*b.r+fabs(b.c)*a.r+(wa+a.r)*(wb+b.r);o.r+=4*RE*(fabs(o.c)+fabs(a.c)*wb+fabs(b.c)*wa+o.r);o.fin();
  double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;o.cut(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));return o;}
static inline I sq(const I&a){ I o;o.c=a.c*a.c;double w=0;for(int i=0;i<3;i++){o.g[i]=2*a.c*a.g[i];w+=fabs(a.g[i]);} if(isc(a)){I z(o.c);if(o.c!=0){z.r=RE*o.c;z.l=dn(o.c);z.h=up(o.c);}return z;}
  double t=w+a.r; o.c+=t*t/2;o.r=2*fabs(a.c)*a.r+t*t/2;o.r+=3*RE*(o.c+2*fabs(a.c)*w+o.r);o.fin(); double p=a.l*a.l,q=a.h*a.h;o.cut((a.l<=0&&a.h>=0)?0:dn(min(p,q)),up(max(p,q)));return o;}
static inline I lin(const I&a,double al,double be,double de,double lo,double hi){ // al*a+be +- de
  I o;o.c=al*a.c+be;for(int i=0;i<3;i++)o.g[i]=al*a.g[i];o.r=fabs(al)*a.r+de+3*RE*(fabs(al*a.c)+fabs(be)+fabs(al)*(fabs(a.g[0])+fabs(a.g[1])+fabs(a.g[2])));o.fin();o.cut(lo,hi);return o;}
static inline I inv(const I&a){ double lo=dn(1/a.h),hi=up(1/a.l); if(isc(a))return I(lo,hi); // Chebyshev, sign definite
  double s=a.l>0?1:-1,L=a.l>0?a.l:-a.h,H=a.l>0?a.h:-a.l; double al=-1/(L*H); double top=1/L+1/H, bot=2/sqrt(L*H); // f - al*x between bot and top
  double be=(top+bot)/2,de=(top-bot)/2*(1+1e-12)+4*RE*top; return lin(a,al,s*be,de,lo,hi);}
static inline bool z0(const I&a){return a.l<=0&&a.h>=0;}
static inline I sqr(const I&a){ double L=a.l<=0?0:a.l,H=a.h<=0?0:a.h,lo=L==0?0:dn(sqrt(L)),hi=up(sqrt(H)); if(H==0)return I(0); if(isc(a))return I(lo,hi);
  double sl=sqrt(L),sh=sqrt(H),al=1/(sl+sh); // f-al*x : at ends sl*sh/(sl+sh), max at x=1/(4al^2): 1/(4al)
  double bot=sl*sh/(sl+sh),top=(sl+sh)/4; if(top<bot)top=bot; return lin(a,al,(top+bot)/2,(top-bot)/2*(1+1e-12)+4*RE*sh,lo,hi);}
static inline bool ov(const I&a,const I&b){ if(a.l>b.h||b.l>a.h)return false; double d=fabs(a.c-b.c),w=fabs(a.g[0]-b.g[0])+fabs(a.g[1]-b.g[1])+fabs(a.g[2]-b.g[2])+a.r+b.r; return d<=w*(1+RE)+4*RE*(fabs(a.c)+fabs(b.c));}
static inline I meet(const I&a,const I&b){ I o=(a.h-a.l<=b.h-b.l)?a:b; o.cut(max(a.l,b.l),min(a.h,b.h)); if(o.l>o.h)o.h=o.l; return o;}
static inline I par(double lo,double hi,int i){I o;o.c=(lo+hi)/2;o.g[i]=(hi-lo)/2*(1+RE);o.r=RE*fabs(o.c);o.fin();return o;}

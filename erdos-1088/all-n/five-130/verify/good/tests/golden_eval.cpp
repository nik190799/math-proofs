// direct test of the blow-up evaluation (src/golden/aff.h): true value of the polynomial (128 bit) / (e^b u^a) lies in ev(...)
#include "../src/golden/plane.h"
#include <quadmath.h>
typedef __float128 R;
int main(int c,char**v){auto A=atlas(v[1]);if(getenv("SABG"))SABG=atoi(getenv("SABG"));mt19937 rg(3);long n=0,bad=0;const char*gn[]={"M7.0+","M25.0+","I0.0+","I8.1-","I13.0-","I14.0+","I16.1-","I24.1+","I26.1-"};int gk[]={0,0,1,2,2,2,0,2,2};
 for(int q=0;q<9;q++)for(CH=1;CH<=3;CH++){int k=gk[q];if(k==0)g2=1,g1=1,g0=-1;else if(k==1)g2=4,g1=2,g0=-1;else g2=4,g1=-2,g0=-1;s0G=(-g1+sqrt((D)(g1*g1-4*g2*g0)))/(2*g2);Sys X;for(auto&x:A)if(x.nm==gn[q])X=x;X.build();
  for(int it=0;it<40;it++){auto U=[&]{return rg()/4294967296.0;};const D E0=1/1024.;D e=E0*pow(10,-3*U()),u=CH==1?2*U()-1:max(1e-3,U());D a=max(CH==1?-1.:0.,u-.02),b=min(1.,u+.02);X.B.set(a,b,it%2?0:e/2,it%2?E0:e);
   R r=CH==1?(R)e:(R)e*u,Av=CH==1?(R)e*u:CH==2?(R)e:-(R)e,s=(-(R)g1+sqrtq((R)(g1*g1)-4*(R)g2*((R)g0-Av)))/(2*(R)g2);
   auto chk=[&](const Po&p){Red t=reduce(p);R x=0;for(int i=0;i<p.n;i++)for(int j=0;j<p.m;j++)if(p.c[i][j])x+=(R)p.c[i][j]*powq(s,i)*powq(r,j);x/=powq(e,t.b)*powq(u,t.a);I y=ev(t,X.B);n++;R z=1e-13Q*(1+fabsq(x));if(x<y.l-z||x>y.h+z){if(bad++<3)printf("BAD %s CH%d e %g u %g value %.12g in [%.12g,%.12g]\n",gn[q],CH,e,u,(D)x,y.l,y.h);}};
   for(int z=0;z<20;z++){auto&p=X.pl[rg()%X.pl.size()];auto&w=X.pl[rg()%X.pl.size()];chk(p.pW);chk(p.pX);chk(p.pDD[rg()%5]);int a1=rg()%5,b1=rg()%5;chk(p.pDD[a1]*w.pW-w.pDD[b1]*p.pW);chk(X.d2[rg()%X.nd]-X.d2[rg()%X.nd]);chk(p.pDD[a1]-X.d2[rg()%X.nd]*p.pW);}}}
 printf("GOLDEN POLYNOMIALS: values %ld, outside %ld\n",n,bad);}

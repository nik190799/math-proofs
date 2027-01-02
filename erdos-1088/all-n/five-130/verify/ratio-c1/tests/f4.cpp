// f4.cpp (Section 6 (3), program pl): real couples a, b of candidates of one side with |ab| = s must never be separated by dist.
// y = (sX, h), z = (sX', h'), W = (|z|^2-|y|^2)/s, 0 < s <= min(6e-5, .006|y|^2); |z|^2 within 40 % of |y|^2. Points in 113 bits.
#include <quadmath.h>
#define main pl_main
#include "pl.cpp"
#undef main
int main(){mt19937_64 g(13);uniform_real_distribution<double>u(0,1);setup(1);long n=0,bad=0;typedef __float128 F;
 for(int k=0;k<200000;k++){D h=.1*u(g)+1e-4,X=10*u(g);F P=(F)h*h;D s=min(6e-5,.006*(D)P*u(g));if(s<=0)continue;P+=(F)s*s*X*X;
  F xa=s*(F)(10*u(g)),ha=h*(F)(.8+.35*u(g)),t=2*M_PI*u(g),xb=xa+(F)s*cosq(t),hb=ha+(F)s*sinq(t);
  F Pa=xa*xa+ha*ha,Pb=xb*xb+hb*hb;if(fabsq(Pa/P-1)>.4||fabsq(Pb/P-1)>.4||xb<0||xb>10*s)continue;
  box(X,X,h,h,6e-5);Q a,b;a.sd=b.sd=0;a.R=b.R=16;a.x=I((D)(xa/s));a.w=I((D)((Pa-P)/s));b.x=I((D)(xb/s));b.w=I((D)((Pb-P)/s));
  n++;if(!dist(a,b)){bad++;if(bad<4)printf("  separated: h %.4g X %.4g s %.4g a (%.5g,%.5g) b (%.5g,%.5g)\n",h,X,s,(D)xa,(D)ha,(D)xb,(D)hb);}}
 printf("F4: couples %ld wrongly separated %ld\n",n,bad);return bad?1:0;}

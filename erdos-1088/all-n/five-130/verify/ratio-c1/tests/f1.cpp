// f1.cpp (Lemma 8, program spot): real couples a, b of candidates of one side with |ab| = s must never be excluded by canD.
// Points in 113 bits, the range of U is [0, s(1+1e-9)], so that the rounding of the input does not matter. y = (x0+U tau, h), z = (x0+U X, h_z), U P = |z|^2-|y|^2, s = U (chart 0). The heights h_a, h_b are chosen in [h-2RD, h+2RD], as for a disc of radius RD that contains y.
#include <quadmath.h>
#define main spot_main
#include "spot.cpp"
#undef main
int main(){mt19937_64 g(11);uniform_real_distribution<double>u(0,1);setup(1);long n=0,bad=0;
 for(int k=0;k<200000;k++){x0_=k%2?0.:.5;RD=x0_==0?.02:.01;D h=.1+u(g)*(k%3?1.:20.),s=.0005+u(g)*.0095,tau=(2*u(g)-1)*2;
  typedef __float128 F;F xa=x0_+(2*u(g)-1)*RD*.9,ha=h+(2*u(g)-1)*2*RD,t=2*M_PI*u(g),xb=xa+(F)s*cosq(t),hb=ha+(F)s*sinq(t);if(fabs((D)(xb-x0_))>RD*.95||hb<=0)continue;
  D q=1/(2*h);boxS(0,1,tau,tau,q,q,s*(1+1e-9));F xy=x0_+(F)s*tau,Qy=xy*xy+(F)h*h;S a,b;a.X=I((D)((xa-x0_)/s));a.P=I((D)((xa*xa+ha*ha-Qy)/s));b.X=I((D)((xb-x0_)/s));b.P=I((D)((xb*xb+hb*hb-Qy)/s));
  n++;if(!canD(a,b)){bad++;if(bad<4)printf("  excluded: x0 %g h %.4g s %.4g a (%.5g,%.5g) b (%.5g,%.5g)\n",x0_,h,s,(D)xa,(D)ha,(D)xb,(D)hb);}}
 printf("F1: couples %ld wrongly excluded %ld\n",n,bad);return bad?1:0;}

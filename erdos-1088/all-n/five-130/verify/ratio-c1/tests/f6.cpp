// f6.cpp (Section 6, program disc): couples of two candidates a, b with |ab| = s and known heights; canD must not exclude them.
// Charts with v > 0: x = P + v X, |y-P|^2 = v kap, s = v sg, heights in units of rho = sqrt(v kap).
#define NOMAIN
#include "disc.cpp"
int main(){mt19937_64 g(23);uniform_real_distribution<double>u(0,1);setup(1);long n=0,bad=0,far_=0,ref=0;
 for(long k=0;k<1000000;k++){D v=pow(10,-4*u(g)),kap=pow(10,-1.5*u(g)),sg=pow(10,-3*u(g)),rho=sqrt(v*kap),s=v*sg;if(s>.01)continue;PT_=k%2;
  D xa=v*(2*u(g)-1),ha=rho*(.3+u(g)),t=2*M_PI*u(g),xb=xa+s*cos(t),hb=ha+s*sin(t);if(hb<=0)continue;n++;
  const D e=1e-9;V_=I(v*(1-e),v*(1+e));SV_=sqr(V_);KAP_=I(kap*(1-e),kap*(1+e));SG_=I(sg*(1-e),sg*(1+e));D q=v/kap;VK_=I(q*(1-3*e),q*(1+3*e));
  auto mk=[&](D x,D h){S z;D X=x/v,r=h/rho;z.X=I(X-e,X+e);z.hr=I(r*(1-e),r*(1+e));z.hh=true;z.sd=0;D H=h/sqrt(v),K=H*H+v*X*X;z.H=I(H*(1-e),H*(1+e));z.DK=I(K*(1-e)-kap*(1+e),K*(1+e)-kap*(1-e));return z;};
  S a=mk(xa,ha),b=mk(xb,hb);if(!canD(a,b)||!canD(b,a))bad++;
  S c=mk(xb,ha+1.5*s*(u(g)<.5?-1:1));if(ha>1.5*s){far_++;ref+=!canD(a,c);}}   // a couple with |h_a-h_b| = 1.5 s must be refused
 printf("F6: couples %ld, too far apart %ld refused %ld, couples with |ab| = s excluded %ld\n",n,far_,ref,bad);return bad||ref<far_||n<100000?1:0;}

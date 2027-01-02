// affine and monomial intervals against 113-bit arithmetic
#include "../src/aff.h"
#include "../src/mono.h"
#include <quadmath.h>
typedef __float128 T;
int main(){mt19937_64 g(9);auto U=[&]{return (g()>>11)*0x1p-53;};long bad=0,n=0,b2=0,n2=0,b3=0,b4=0;
 for(int it=0;it<600000;it++){D e0=2*U()-1,e1=2*U()-1;if(g()%4==0)e0=e0>0?1:-1;if(g()%4==0)e1=e1>0?1:-1;
  auto mk=[&](T&v){I x;x.c=(2*U()-1)*pow(10,3*U()-2);x.g[0]=(2*U()-1)*pow(10,-6*U());x.g[1]=(2*U()-1)*pow(10,-6*U());x.fin();v=(T)x.c+(T)x.g[0]*e0+(T)x.g[1]*e1;return x;};
  T a,b,c;I x=mk(a),y=mk(b),z=mk(c);I o=x;T v=a;for(int k=0;k<5;k++){int op=g()%6;const I&q=k%2?y:z;T w=k%2?b:c;if(op==0)o=o+q,v+=w;else if(op==1)o=o-q,v-=w;else if(op==2)o=o*q,v*=w;else if(op==3)o=sq(o),v*=v;else if(op==4){if(!z0(o))o=inv(o),v=1/v;}else if(o.l>0)o=sqr(o),v=sqrtq(v);
   if(fabsq(v)>1e100Q||fabsq(v)<1e-100Q)break;n++;T af=v-(T)o.c-(T)o.g[0]*e0-(T)o.g[1]*e1;if(!(v>=o.l&&v<=o.h&&fabsq(af)<=o.r*(1+1e-15Q)+fabsq((T)o.c)*1e-30Q))if(bad++<9)printf("AFF k %d op %d v %.20Lg [%.20g,%.20g] af %.10Lg r %.10g c %.17g g %g %g\n",k,op,(long double)v,o.l,o.h,(long double)af,o.r,o.c,o.g[0],o.g[1]);}
  // ov must not deny equality
  {I p=x*y+z;T pv=a*b+c;I q=x*(y+z*inv(x+I(200)))+I(0);(void)q;I p2=z+y*x;if(!ov(p,p2))if(b3++<5)puts("OV");}
  // monomial intervals
  MX0=MS0=pow(2,-4-(int)(g()%16));T s=(T)MX0*(g()%3?powq(10,-8*(T)U()):(T)1);struct V{MI m;T v;};auto mm=[&]{D k[5]={0,.5,1,2,3};V r;D l=(2*U()-1)*pow(10,2*U()-1),h=(2*U()-1)*pow(10,2*U()-1);r.m.l={l,k[g()%5]};r.m.h={h,k[g()%5]};T L_=l*powq(s,r.m.l.k),H=h*powq(s,r.m.h.k);if(L_>H){swap(r.m.l,r.m.h);swap(L_,H);}r.v=g()%3?L_+(H-L_)*(T)U():g()%2?H:L_;if(r.v<L_)r.v=L_;if(r.v>H)r.v=H;return r;};
  V A_=mm(),B_=mm(),C_=mm();V o2=A_;for(int k=0;k<4;k++){const V&q=k%2?B_:C_;int op=g()%4;if(op==0)o2={o2.m+q.m,o2.v+q.v};else if(op==1)o2={o2.m*q.m,o2.v*q.v};else if(op==2)o2={msq(o2.m),o2.v*o2.v};else o2={-o2.m,-o2.v};n2++;T L_=o2.m.l.c==0?(T)0:(T)o2.m.l.c*powq(s,o2.m.l.k),H=o2.m.h.c==0?(T)0:(T)o2.m.h.c*powq(s,o2.m.h.k);if(!(L_-1e-28Q*(fabsq(L_)+fabsq(H)+fabsq(o2.v))<=o2.v&&o2.v<=H+1e-28Q*(fabsq(H)+fabsq(L_)+fabsq(o2.v))))if(b2++<4)printf("MI op %d s %g v %.20Lg [%.20Lg,%.20Lg]\n",op,(D)s,(long double)o2.v,(long double)L_,(long double)H);
     MI pt;if(ovMI(o2.m,q.m)==false&&fabsq(o2.v-q.v)==0){if(b3++<5)printf("OVMI v %.20Lg [%.17g s^%g, %.17g s^%g] vs [%.17g s^%g, %.17g s^%g] s %g\n",(long double)q.v,o2.m.l.c,o2.m.l.k,o2.m.h.c,o2.m.h.k,q.m.l.c,q.m.l.k,q.m.h.c,q.m.h.k,(D)s);}if(mless(o2.m.h,q.m.l)&&!(H<(T)q.m.l.c*powq(s,q.m.l.k)))if(b4++<4)printf("ORD %g s^%g < %g s^%g at s=%g MX0 %g\n",o2.m.h.c,o2.m.h.k,q.m.l.c,q.m.l.k,(D)s,MX0);}
  {D p[5];for(int i=0;i<5;i++)p[i]=(int)(g()%21)-10;if(g()%2)p[0]=0;MI q=polyMI(p,5);T v=0;for(int i=4;i>=0;i--)v=v*s+p[i];T L_=q.l.c==0?(T)0:q.l.c*powq(s,q.l.k),H=q.h.c==0?(T)0:q.h.c*powq(s,q.h.k);if(!(L_-1e-28Q*fabsq(L_)<=v&&v<=H+1e-28Q*fabsq(H)))b2++;}
 }
 printf("ARITHMETIC: affine ops %ld bad %ld; monomial ops %ld bad %ld; ov bad %ld order bad %ld\n",n,bad,n2,b2,b3,b4);}

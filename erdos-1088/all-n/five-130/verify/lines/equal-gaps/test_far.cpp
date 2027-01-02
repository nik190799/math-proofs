// Test of far_solver.h and of the case distinction for far pairs: real allowed pairs and triples from sampler.h.
#include "far_solver.h"
#include "sampler.h"
using namespace smp;
int main(int ac,char**av){init();(void)ac;(void)av;const int NS=1500;mt19937 g(7);uniform_real_distribution<double>W(0,1);long np=0,bad=0,nt=0,bt=0,cV=0,vV=0,cH=0,vH=0,cD=0,cO=0,nM=0,vM=0,near=0,tV=0,tH=0,tD=0;
 auto node=[&](P2 z,double w){FN n;D r=hypotl(z.x-2.5L,z.y),t=atan2l(z.y,z.x-2.5L);D a=W(g)*w,b=W(g)*w;n.s1=min(1/r*(1+a)+1e-13,1/11.9);n.s0=g()%5==0?0:1/r*(1-b)-1e-13;n.t0=max(0.,t-W(g)*w-1e-13);n.t1=min(M_PI,(double)t+W(g)*w+1e-13);ffin(n);U y=0;for(int m=1;m<10;m++)if(eq(z.x*2,m))y|=1ULL<<(29+m);n.t=y;return n;};
 auto chk=[&](P2 p,vector<P2>Q){double w=pow(10,-1-3*W(g));vector<P2>F;for(auto&q:Q)if(hypotl(q.x-2.5L,q.y)>=12&&eq(0,0)){bool V=q.y>19.3;D r=hypotl(q.x-2.5L,q.y);if(r>=17.5||V||fabsl(q.x-2.5L)<.01)F.push_back(q);}else near++;
  FN a=node(p,w);vector<FN>N;for(auto&q:F)N.push_back(node(q,w));auto th=[&](P2 z){return atan2l(z.y,z.x-2.5L)*180/M_PIl;};
  for(size_t i=0;i<F.size();i++){np++;if(!fsolv({&a,&N[i]},20000)){bad++;if(bad<4)printf("FAR PAIR REFUSED (%.6Lf %.6Lf)(%.6Lf %.6Lf)\n",p.x,p.y,F[i].x,F[i].y);}
   R A=th(p),B=th(F[i]);bool v1=A>=50&&A<=130,v2=B>=50&&B<=130,h1=A<16.6,h2=B<16.6;if(v1&&v2){cV++;if(p.x<-2.5001||p.x>7.5001||F[i].x<-2.5001||F[i].x>7.5001)vV++;}else if(h1&&h2){cH++;R e=sqrtl(d2(p,F[i])),f=sqrtl(d2(p,{F[i].x,-F[i].y}));if(!eq(e,roundl(e))||!eq(f,roundl(f))||f>5.5)vH++;}else if(A>16&&A<50&&B>16&&B<50)cD++;else cO++;
    auto mid=[&](P2 z,R t){return t>=50&&t<=130&&(hypotl(z.x-2.5L,z.y)>=17.5||fabsl(z.x-2.5L)<.002);};auto side=[&](P2 z,R t){return (t<50||t>130)&&hypotl(z.x-2.5L,z.y)>=17.5;};nM++;if((mid(p,A)&&side(F[i],B))||(side(p,A)&&mid(F[i],B)))vM++;}
  for(size_t i=0;i<F.size();i++)for(size_t j=0;j<i;j++)if(nt<20000&&ok({F[i],F[j]})&&ok({p,F[i],F[j]})){nt++;R A=th(p);(A>=50&&A<=130?tV:A<16.6?tH:tD)++;if(!fsolv({&a,&N[i],&N[j]},20000))bt++;}};
 for(int s=0;s<NS;s++){int m=s%4;P2 p;if(m==0)p={(R)((g()%59)/6.0L-2.5L+0),(R)(20+W(g)*60)};else if(m==1)p={(R)(1+g()%9)/2,(R)(20+W(g)*100)};else if(m==2)p={(R)(20+W(g)*40),(R)(1+g()%10)/2};else p={(R)(2.5+(20+W(g)*30)*cos(.1+W(g)*1.4)),0},p.y=(R)(18+W(g)*20);chk(p,partners(p));}
 // diagonal pairs: |p-i|=|q-j|, |pq|=k, |pq'|=|p-l| or |q-l| : solve for the angle of p
 for(int s=0;s<NS;s++){R r=17.5+W(g)*W(g)*200;int i=g()%6,j=g()%6,k=1+g()%5,l=g()%12,side=g()&1;auto f=[&](R t,P2&p,P2&q){p={2.5L+r*cosl(t),r*sinl(t)};vector<P2>o;meet2({false,(R)j,0,d2(p,{(R)i,0})},{false,p.x,p.y,(R)k*k},o);if(o.size()<2)return (R)NAN;q=o[side];return sqrtl(d2(p,{q.x,-q.y}))-sqrtl(l<6?d2(p,{(R)l,0}):d2(q,{(R)l-6,0}));};
  P2 p,q;R lo=.28;R fl=f(lo,p,q);for(R t=.3;t<.87;t+=.02){R ft=f(t,p,q);if(fl*ft<0){R a=lo,b=t,fa=fl;for(int it=0;it<70;it++){R m=(a+b)/2,fm=f(m,p,q);if(fa*fm<=0)b=m;else a=m,fa=fm;}f(a,p,q);if(q.y>0&&ok({p,q}))chk(p,partners(p));}lo=t;fl=ft;}}
 printf("real far pairs %ld refused %ld; triples %ld refused %ld (vertical %ld, horizontal %ld, other %ld)\n",np,bad,nt,bt,tV,tH,tD);printf("vertical pairs %ld, x outside [-2.5,7.5]: %ld; horizontal %ld, not (|pq|,|pq'| integers<=5): %ld; diagonal %ld; other %ld\n",cV,vV,cH,vH,cD,cO);
 printf("pairs %ld, one below 50 (or above 130) degrees and one between: %ld\n",nM,vM);
 bool f=!vM&&!bad&&!bt&&!vV&&!vH&&np>5000&&nt>3000&&cV>5000;puts(f?"CLOSED: tests":"NOT CLOSED: tests");return !f;}

// Test of far_solver.h with planted equalities. First part: random far p,q (all angles) that satisfy two of the equalities of the solver; impose() must accept them, with random boxes around the points.
// Second part: real allowed pairs |p|=|q|=r, |pq|=1, |pq'|=3 (and their images under x -> 5-x) for random r.
#include "far_solver.h"
#include "sampler.h"
using namespace smp;
int main(int ac,char**av){init();(void)ac;(void)av;const int NS=300000;mt19937 g(11);uniform_real_distribution<double>W(0,1);long n1[6]={},b1=0,tot=0;
 for(int s=0;s<NS;s++){D r=17.5+W(g)*W(g)*300,t=W(g)*M_PI;if(s%3==0)t=W(g)*.3;if(s%3==1)t=.35+W(g)*.35;P2 p={2.5L+r*cosl(t),r*sinl(t)};if(s%3==0&&s%2)p.y=.2+W(g)*4;
  if(hypotl(p.x-2.5L,p.y)<17.5)continue;
  auto cv=[&](int ty,int&A,int&B,Cv2&c){int i=g()%6,j=g()%6,k=1+g()%5;int e=g()&1;P2 z{p.x,e?-p.y:p.y};if(ty==0){A=10+i;B=16+j;c={false,(R)j,0,d2(p,{(R)i,0})};}if(ty==1){A=k;B=100+e;c={false,z.x,z.y,(R)k*k};}if(ty==2){A=10+i;B=100+e;c={false,z.x,z.y,d2(z,{(R)i,0})};}if(ty==3){A=16+i;B=100+e;c={true,2*(z.x-i),2*z.y,sq(z.x)+sq(z.y)-(R)i*i};}};
  int a=g()%4,b=g()%4,A1,B1,A2,B2;Cv2 c1,c2;cv(a,A1,B1,c1);cv(b,A2,B2,c2);if(A1==A2&&B1==B2)continue;vector<P2>o;meet2(c1,c2,o);for(auto&q:o){if(q.y<1e-3||q.y>5000||fabsl(q.x)>5000||hypotl(q.x-2.5L,q.y)<17.5||fabsl(q.x-p.x)+fabsl(q.y-p.y)<1e-4)continue;
   double w=pow(10,-1-4*W(g));auto node=[&](P2 z){FN n;D r=hypotl(z.x-2.5L,z.y),t=atan2l(z.y,z.x-2.5L);n.s1=min(1/r*(1+W(g)*w)+1e-13,1/17.4);n.s0=g()%5==0?0:1/r*(1-W(g)*w)-1e-13;n.t0=max(0.,t-W(g)*w-1e-13);n.t1=min(M_PI,(double)t+W(g)*w+1e-13);ffin(n);n.t=0;n.A=0;return n;};FN x=node(p),y=node(q);
   FSolver S;S.lim=0;S.init({&x,&y});FSt st;/* initial state rebuilt */ S.start(st);tot++;n1[a]++;n1[b]++;if(!S.impose(st,A1,B1)||(S.stat(st,A2,B2)!=1&&!S.impose(st,A2,B2))){bool same=B1==B2; b1++;if(b1<5)printf("REFUSED %d=%d %d=%d p(%.5Lf,%.5Lf) q(%.5Lf,%.5Lf) w %g\n",A1,B1,A2,B2,p.x,p.y,q.x,q.y,w);}}}
 printf("planted far configurations %ld (equalities: |p-i|=|q-j| %ld, |pq|=k %ld, |pq|=|p-i| %ld, |pq|=|q-i| %ld): refused %ld\n",tot,n1[0],n1[1],n1[2],n1[3],b1);
 long hn=0,hr=0,hb=0;for(int t=0;t<20000;t++){R r=20.2L+powl(10,W(g)*3),a=asinl(.5L/r),b=asinl(1.5L/r);P2 z[2]={{r*cosl(a+b),r*sinl(a+b)},{r*cosl(b-a),r*sinl(b-a)}};if(t%2)for(auto&q:z)q.x=5-q.x;if(t<300&&ok({z[0],z[1]}))hr++;
  vector<FN>v;for(auto&q:z){D X=(D)q.x-2.5,Y=q.y,rr=hypot(X,Y),th=atan2(Y,X),w=pow(10,-1-4*W(g));FN n;n.s1=min(1/17.5,1/(rr*(1-w*.3*W(g)))+1e-14);n.s0=t%5==0?0:1/(rr*(1+w*W(g)))-1e-14;n.t0=max(0.,th-w*W(g)-1e-12);n.t1=min(M_PI,th+w*W(g)+1e-12);ffin(n);n.t=0;v.push_back(n);}
  hn++;if(!fsolv({&v[0],&v[1]}))hb++;}
 printf("pairs with |pq|=1, |pq'|=3: %ld, of the first 300 allowed %ld, refused %ld\n",hn,hr,hb);if(hr<300)hb++;
 bool f=!b1&&!hb&&tot>100000&&hn>10000;for(int a=0;a<4;a++)f&=n1[a]>10000;puts(f?"CLOSED: tests":"NOT CLOSED: tests");return !f;}

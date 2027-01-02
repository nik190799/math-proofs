// f3.cpp (Section 6, program disc, chart G2: |y-P| <= s in units of s): a box of this chart may be left out only if it lies in a named place:
// P = 0: in D (|x| <= s/100); P = 1: in the discs of radius 0.01s about 1 and c (Lemma 13 of L5R, used in the text).
#define NOMAIN
#include "disc.cpp"
int main(){mt19937_64 g(17);uniform_real_distribution<double>u(0,1);setup(1);long n=0,bad=0;const D w=1e-3;
 for(int k=0;k<100000;k++){PT_=k%2;D r=u(g),t=M_PI*u(g)*(PT_?1:.5),p=r*cos(t),q=r*sin(t);if(PT_&&u(g)<.5)p-=1;if(p<(PT_?-1:0)||p+w>1||q+w>1)continue;
  n++;if(box(1,p,p+w,q,q+w,0,.01))continue;D m=max(fabs(p),fabs(p+w)),m1=max(fabs(p+1),fabs(p+w+1)),qq=q+w;
  bool named=PT_==0?m<=.01:(hypot(m,qq)<=.01||hypot(m1,qq)<=.01);if(!named&&hypot(min(fabs(p),fabs(p+w)),q)<=1){bad++;if(bad<4)printf("  left out: P %d tau %.4g eta %.4g\n",PT_,p,q);}}
 printf("F3: boxes %ld left out outside the named places %ld\n",n,bad);return bad?1:0;}

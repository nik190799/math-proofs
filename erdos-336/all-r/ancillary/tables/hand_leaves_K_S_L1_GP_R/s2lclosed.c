/* S2L closed-form bounds (as in the proof of Theorem S2L) vs T+n-r, r in [26,RMAX], all n, s.
   Uses the case selection of the hand proof for r>=192 and best-of-all for r<192. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){ int R1=atoi(argv[1]); long fails=0,failhand=0;
 int R0=argc>2?atoi(argv[2]):26; for(int r=R0;r<=R1;r+=(argc>3?atoi(argv[3]):1)){ double T=(double)(r*(r+4)/3);
  for(int n=(r+5)/2;n<=r;n++){ if(2*n<=r+3) continue; int m=r-n; if(m>n-4) continue; double tgt=T+n-r;
   for(int s=(n%2?1:2); s<=n-2; s+=2){ double g=(n-s)/2.0;
     double A=(n-1)*(m+3.0)+g*(n-g)+n/2.0+3.5;
     double B= s>=3 ? (r*r/2.0+3.5*r)/s+(s+1)*(r/2.0+1)+r/2.0+(s-1)*(r-1.0)+2.5 : 1e18;
     double B1= s==1 ? 1.5*g*r-2*g*g+2.5*g+r+5.25 : 1e18;
     double B2= s==2 ? n*r/2.0-3.0*n*n/8+3.0*n/8+3*r+13.75 : 1e18;
     double best=fmin(fmin(A,B),fmin(B1,B2));
     if(best>tgt){ fails++; if(fails<5) printf("best-of fail r=%d n=%d s=%d\n",r,n,s); }
     if(r>=192){ double s0=sqrt(26.0*r/3+14.0/3); double v = (s>=s0)?A: s==1?B1: s==2?B2: B;
       if(v>tgt){ failhand++; if(failhand<5) printf("hand-selection fail r=%d n=%d s=%d v=%.1f tgt=%.1f\n",r,n,s,v,tgt);} }
   } } }
 printf("closed forms r=26..%d: best-of fails %ld; hand case selection (r>=192) fails %ld\n",R1,fails,failhand); }

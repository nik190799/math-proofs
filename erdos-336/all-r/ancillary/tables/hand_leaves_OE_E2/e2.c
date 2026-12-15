#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "k2fun.h"
int main(int argc,char**argv){ int NMAX=atoi(argv[1]); long bad=0,tot=0,badhand=0;
 for(int n=20;n<=NMAX;n+=2){ int N=n/2;
  for(int u=1;u<N;u++){ int g=N,v=u; while(v){int t=g%v;g=v;v=t;} if(g!=1) continue;
    int a = u<N-u? u: N-u;
    int excl = (a==1) || (N%2==1 && a==(N-1)/2);
    int K=K2(n,2*u); tot++;
    /* hand bound */
    int H;
    if(3*a<=N) H=(N+a-1)/a + 2*a - 2; else { int d=N-2*a; H=2*((a+d-1)/d)+2*d-1; }
    if(!excl){ if(3*K>n+5){bad++; printf("E2 FAIL n=%d u=%d K=%d\n",n,u,K);} 
               if(K>H) printf("HAND<EXACT?? n=%d u=%d\n",n,u);
               if(N>=14 && 3*H>n+5){badhand++; if(badhand<20) printf("handbound fails n=%d a=%d H=%d\n",n,a,H);} }
    else if(3*K<=n+5 && n>=30) printf("excluded but passes n=%d u=%d K=%d\n",n,u,K);
  }}
 printf("tot %ld E2fail %ld handfail(N>=14) %ld\n",tot,bad,badhand); }

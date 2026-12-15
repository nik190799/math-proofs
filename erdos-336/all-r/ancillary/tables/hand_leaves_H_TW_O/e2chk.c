/* e2chk.c: Lemma E2 beyond its scripted range n <= 600. For even n, unit theta = 1, gcd-2 label
   e = j with a short relation q*j = s (mod n), q^2+s^2 < 64 (others: GP2 box, K <= 9.32+0.204n <= (n+5)/3 for n >= 60).
   Test: x copies of 1 and y copies of j with x+y = floor((n+5)/3) cover Z/n, trying the small side <= 14.
   Expected exceptions: j = +-2, and for n = 2 mod 4 also j = +-(n/2 - 1). usage: e2chk n0 n1 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int dif[1<<20]; int n;
int covers(long long c,int x,int y){ if(x+1>=n) return 1; memset(dif,0,sizeof(int)*(n+1));
  for(int k=0;k<=y;k++){ long long s=(k*c)%n; long long e=s+x; if(e<n){dif[s]++;dif[e+1]--;} else {dif[s]++;dif[n]--;dif[0]++;dif[e-n+1]--;} }
  int run=0; for(int i=0;i<n;i++){ run+=dif[i]; if(run<=0) return 0;} return 1; }
int main(int argc,char**argv){ int n0=atoi(argv[1]),n1=atoi(argv[2]); long long tested=0,fails=0,exc=0;
  for(n=n0;n<=n1;n+=2){ if(n%2) n++; int N=n/2, K=(n+5)/3;
    for(int j=2;j<n;j+=2){ if(gcd(j,n)!=2) continue; int sh=0;
      for(int q=1;q<=7&&!sh;q++){ long long v=((long long)q*j)%n; long long s=v<=n/2?v:n-v; if(q*q+s*s<64) sh=1; }
      if(!sh) continue;
      int isexc = (j==2||j==n-2|| (n%4==2 && (j==N-1||j==N+1)));
      tested++; int ok=0; for(int t=0;t<=14&&!ok;t++){ if(covers(j,t,K-t)||covers(j,K-t,t)) ok=1; }
      if(!ok){ if(isexc) exc++; else { fails++; if(fails<10) printf("FAIL n=%d j=%d\n",n,j);} } else if(isexc) printf("exception covered?? n=%d j=%d\n",n,j);
    } }
  printf("even n in [%d,%d]: short-related gcd-2 j tested %lld, non-exception failures %lld, exceptions not covered %lld\n",n0,n1,tested,fails,exc); return 0; }

/* propr.c: Prop R (strA) for the coset relations with n odd (3|n or 5|n), all n in a range:
   c in {e + jN : e in {1,-1,2,-2,1/2,-1/2}, N = n/g, g in {3,5}, 1<=j<g}. Tests whether x copies of 1 and y copies of c
   (x+y = K = floor((n+5)/3)) cover Z/n, trying only x <= 12 or y <= 12 (structured covers, see report).
   Prints the worst (largest) needed small side and any failure. usage: propr n0 n1 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int dif[1<<22];
int n;
int covers(long long c,int x,int y){ /* intervals [k c, k c + x] k=0..y */
  if(x+1>=n) return 1; memset(dif,0,sizeof(int)*(n+1));
  for(int k=0;k<=y;k++){ long long s=(k*c)%n; long long e=s+x; if(e<n){dif[s]++;dif[e+1]--;} else {dif[s]++;dif[n]--;dif[0]++;dif[e-n+1]--;} }
  int run=0; for(int i=0;i<n;i++){ run+=dif[i]; if(run<=0) return 0;} return 1;
}
long long inv(long long a,long long m){ long long g=m,x=0,x1=1,a1=a%m; if(a1<0)a1+=m; long long b=a1; long long t; long long u=1,v=0; long long mm=m; 
  /* ext euclid */ long long r0=a1,r1=m,s0=1,s1=0; while(r1){ long long q=r0/r1; t=r0-q*r1;r0=r1;r1=t; t=s0-q*s1;s0=s1;s1=t;} if(r0!=1) return -1; s0%=m; if(s0<0)s0+=m; return s0; }
int main(int argc,char**argv){
  int n0=atoi(argv[1]), n1=atoi(argv[2]); long long tested=0, fails=0; int worst=0;
  for(n=n0;n<=n1;n++){ if(n%2==0) continue; for(int g=3;g<=5;g+=2){ if(n%g) continue; int N=n/g; int K=(n+5)/3; long long h=inv(2,n);
    long long es[6]={1,n-1,2,n-2,h,n-h};
    for(int ei=0;ei<6;ei++) for(int j=1;j<g;j++){ long long c=(es[ei]+(long long)j*N)%n; if(inv(c,n)<0) continue; if(c==1||c==n-1||c==2||c==n-2||c==h||c==n-h) continue; tested++;
      int ok=0, need=0; for(int s=0;s<=12&&!ok;s++){ if(s<=K && covers(c,s,K-s)){ok=1;need=s;} else if(s<=K && covers(c,K-s,s)){ok=1;need=s;} }
      if(!ok){ fails++; if(fails<=10) printf("FAIL n=%d g=%d c=%lld (e=%d j=%d) K=%d\n",n,g,c,ei,j,K);} else if(need>worst) worst=need; } } }
  printf("n in [%d,%d]: tested %lld coset pairs, fails %lld, largest small side used %d\n",n0,n1,tested,fails,worst); return 0; }

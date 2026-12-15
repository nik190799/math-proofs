/* GP2 lattice box. For every n<=NMAX and c (gamma = c*alpha), Gauss-reduce
   Lambda={(i,j): i + j c = 0 mod n}; if lambda1^2>=64, check box K <= 9.314+0.20413 n, and (n<=NCOV) that the
   box {0..I}x{0..J} covers Z/n. Also report max K/(n) slack. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static ll dot(ll a,ll b,ll c,ll d){return a*c+b*d;}
int main(int argc,char**argv){ int NMAX=atoi(argv[1]), NCOV=atoi(argv[2]);
  long cases=0,longc=0,kfail=0,covfail=0,n4fail=0; double worst=-1e9; int wn=0,wc=0;
  char *seen=malloc(NMAX+1);
  for(int n=2;n<=NMAX;n++) for(int c=0;c<n;c++){
    ll u0=n,u1=0,v0=-c,v1=1; /* Gauss reduction */
    for(;;){ if(dot(u0,u1,u0,u1)>dot(v0,v1,v0,v1)){ll t0=u0,t1=u1;u0=v0;u1=v1;v0=t0;v1=t1;}
      ll uu=dot(u0,u1,u0,u1); ll uv=dot(u0,u1,v0,v1);
      /* m = nearest integer to uv/uu */
      ll m = (uv>=0)? (2*uv+uu)/(2*uu) : -((-2*uv+uu)/(2*uu));
      if(m==0) break; v0-=m*u0; v1-=m*u1; if(dot(v0,v1,v0,v1)>=uu) { if(m==0) break; }
      if(dot(v0,v1,v0,v1)>=uu){ /* check reduced */ ll uv2=dot(u0,u1,v0,v1); if(2*llabs(uv2)<=uu) break; } }
    cases++;
    ll l1=dot(u0,u1,u0,u1); if(l1<64) continue; longc++;
    ll I=llabs(u0)+llabs(v0)-1, J=llabs(u1)+llabs(v1)-1, K=I+J;
    double bd=9.314+0.20413*n; if(K>bd){kfail++; if(kfail<5) printf("K bound fail n=%d c=%d K=%lld bd=%.3f\n",n,c,K,bd);}
    if(K - (n/4.0+3) > worst){worst=K-(n/4.0+3);wn=n;wc=c;}
    if(n>=138 && K>n/4.0+3) n4fail++;
    if(n<=NCOV){ memset(seen,0,n); int cnt=0; for(ll i=0;i<=I;i++) for(ll j=0;j<=J;j++){ int x=(int)((i+j*(ll)c)%n); if(!seen[x]){seen[x]=1;cnt++;} } if(cnt<n){covfail++; if(covfail<5) printf("cover fail n=%d c=%d\n",n,c);} }
  }
  printf("n<=%d: pairs %ld, with lambda1^2>=64: %ld; K>9.314+0.20413n: %ld; box not covering (n<=%d): %ld; K>n/4+3 with n>=138: %ld; max K-(n/4+3) = %.3f at n=%d c=%d\n",NMAX,cases,longc,kfail,NCOV,covfail,n4fail,worst,wn,wc);
}

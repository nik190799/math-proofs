#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// independent: K(n,c) = min_y [ y + maxgap({0,c,..,yc}) - 1 ], gaps measured cyclically
int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static char occ[5000]; static int gl[5001];
int K(int n,int c){
  int g=gcd(c,n), P=n/g; memset(occ,0,n); memset(gl,0,sizeof(int)*(n+1));
  occ[0]=1; gl[n]=1; int mg=n; int best=n-1; // y=0: a=n-1
  for(int y=1;y<P;y++){ int p=(int)((long)y*c%n); occ[p]=1;
    int L=p; do{L=(L-1+n)%n;}while(!occ[L]); int R=p; do{R=(R+1)%n;}while(!occ[R]);
    int gap=(R-L+n)%n; if(gap==0) gap=n; gl[gap]--; gl[(p-L+n)%n]++; gl[(R-p+n)%n]++;
    while(gl[mg]==0) mg--; int v=y+mg-1; if(v<best) best=v; }
  return best; }
int eq(long a,long b,int n){return ((a-b)%n+n)%n==0;}
int main(int argc,char**argv){int rlo=atoi(argv[1]),rhi=atoi(argv[2]);
  long cnt[16]={0}; const char*nm[]={"U:c=+-3","U:3c=+-1","G2:3c=+-2","3|n coset 3c=+-3","3|n gcd3","3|n gcd n/3","TWISTED","OTHER"};
  for(int r=rlo;r<=rhi;r++){ long T=(long)r*(r+4)/3;
    for(int n=r-3;n<=r;n++){ if(n%2||!(2*n>r+3&&3*n>2*r-6)) continue; int N=n/2; long tgt=T+n-r;
      for(int c=2;c<=n-2;c++){ int g=gcd(c,n);
        if(g!=1 && g!=2 && !(g==3) && !(g==n/3) ) { /* gcd in [4,n/4] or N: other leaves */ if(c==N) continue; if(g>=4 && g<=n/4) continue; }
        int core=0; if(g==1&&(eq(c,N+1,n)||eq(c,N-1,n))) core=1; if(g==2&&(c==2||c==n-2)) core=1; if(N%2&&g==2&&(eq(c,N+1,n)||eq(c,N-1,n))) core=1; if(c==N) core=1;
        if(core) continue;
        int k=K(n,c); long C=(long)k*(r+1)+((long)(k+1)*r+n-1)/n; if(C<=tgt) continue;
        int t=7;
        if(g==1&&(eq(c,3,n)||eq(c,-3,n))) t=0; else if(g==1&&(eq(3L*c,1,n)||eq(3L*c,-1,n))) t=1;
        else if(g==2&&(eq(3L*c,2,n)||eq(3L*c,-2,n))) t=2;
        else if(n%3==0&&g==1&&(eq(3L*c,3,n)||eq(3L*c,-3,n))) t=3;
        else if(n%3==0&&g==3) t=4; else if(n%3==0&&g==n/3) t=5;
        else if(eq(c,3+N,n)||eq(c,-3+N,n)||eq(3L*c,1+N,n)||eq(3L*c,-1+N,n)||eq(3L*c,2+N,n)||eq(3L*c,-2+N,n)) t=6;
        cnt[t]++; if(t>=4 && (t!=4&&t!=5)) printf("r=%d n=%d m=%d c=%d g=%d K=%d exc=%ld type=%s\n",r,n,r-n,c,g,k,C-tgt,nm[t]);
        if((t==3||t==4||t==5)&& r-n>1) printf("EXTRA with m>=2: r=%d n=%d c=%d %s\n",r,n,c,nm[t]);
      }}}
  for(int t=0;t<8;t++) printf("%s: %ld\n",nm[t],cnt[t]);
}

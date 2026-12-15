#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
static int *nx,*pv; static char *seen;
int Kex(int n,int c){ int g=gcd(c,n), L=n/g;
  for(int i=0;i<L;i++){nx[i]=(i+1)%L;pv[i]=(i-1+L)%L;}
  int maxgap=g; int best=(L-1)+g-1;
  for(int j=L-1;j>=1;j--){ long p=((long)j*c)%n; int id=p/g; int a=pv[id], b=nx[id]; nx[a]=b; pv[b]=a;
    int gap=((b-a+L)%L)*g; if(gap==0) gap=n; if(gap>maxgap) maxgap=gap; int k=(j-1)+maxgap-1; if(k<best) best=k; }
  return best;}
int covers(int n,int c,int x,int y){ memset(seen,0,n); int cnt=0;
  for(int j=0;j<=y;j++)for(int i=0;i<=x;i++){ long v=((long)i+(long)j*c)%n; if(!seen[v]){seen[v]=1;cnt++;}} return cnt==n;}
long inv(long a,long n){ long t=0,nt=1,r=n,nr=a%n; while(nr){long q=r/nr,tmp=t-q*nt;t=nt;nt=tmp;tmp=r-q*nr;r=nr;nr=tmp;} return (t%n+n)%n;}
long TGT(long r,long m){ return (r*(r+4))/3 - m; }
long Cc(long K,long r,long n){ return K*(r+1) + ((K+1)*r + n-1)/n; }
int main(int argc,char**argv){ int N0=atoi(argv[1]),N1=atoi(argv[2]);
  nx=malloc(4*(N1+2));pv=malloc(4*(N1+2));seen=malloc(N1+2);
  long viol=0,cov=0,uni=0; int lastfail[10]={0}; long cases=0;
  for(int n=N0;n<=N1;n++) for(int c=1;c<=9;c++){
    if((n+c)%3) continue; int A=(n+c)/3; if(gcd(A,n)!=1) continue; if(2*A>=n) continue;
    cases++;
    long h1=((2L*A-c-1)%n+n)%n; long cp=(h1*inv(A,n))%n;
    int K=Kex(n,cp); double bd;
    if(c%3) bd=(double)n/(c+3)+3*c+2.5; else if(c==3) bd=n/6.0+6.5; else if(c==6) bd=n/9.0+20.5; else bd=n/12.0+29.5;
    if(c==1) bd=ceil(n/4.0)+2; if(c==2) bd=n/5.0+6.2;
    if(K>bd+1e-9){viol++; printf("VIOL n=%d c=%d K=%d bd=%.2f\n",n,c,K,bd);}
    if(n>=144 && K>n/4.0+5.5){uni++; printf("UNI n=%d c=%d K=%d\n",n,c,K);}
    if(n<=4000){
      if(c==1){ int J=(n-4+3)/4; if(!covers(n,cp,3,J)){cov++;printf("COV1 n=%d\n",n);} }
      if(c==2){ int J=(n+7+4)/5; if(!covers(n,cp,4,J)){cov++;printf("COV2 n=%d\n",n);} if(4+J>n/5.0+6.2+1e-9) printf("C2BND n=%d K=%d\n",n,4+J);}
      if(c==3){ int k=n/3; int y=(k+2+1)/2; if(!covers(n,cp,5,y)){cov++;printf("COV3 n=%d\n",n);} if(5+y>n/6.0+6.5+1e-9) printf("C3BND n=%d K=%d\n",n,5+y);}
    }
    for(int m=0;m<=3;m++){ long r=n+m; if(Cc(K,r,n)>TGT(r,m)) if(n>lastfail[c]) lastfail[c]=n; }
  }
  printf("DONE %d..%d cases=%ld viol=%ld covfail=%ld univiol=%ld\n",N0,N1,cases,viol,cov,uni);
  for(int c=1;c<=9;c++) printf("c=%d last count-fail n=%d\n",c,lastfail[c]);
}

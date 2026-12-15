// independent relation list for 3|n, m<=1: alpha=1 (unit), gamma any with gcd in {1,2,3,n/3}; failing = crude count > T+n-r
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int g_(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static char mark[20000];
int Kpair(int n,int g){ g%=n; memset(mark,0,n); int best=n-1; mark[0]=1;
  for(int y=1;y<=n;y++){ int p=(int)((long)y*g%n); if(mark[p]) break; mark[p]=1;
    int mg=0,last=-1,first=-1; for(int i=0;i<n;i++) if(mark[i]){ if(last>=0&&i-last>mg)mg=i-last; if(first<0)first=i; last=i;}
    int wrap=first+n-last; if(wrap>mg)mg=wrap; int K=y+mg-1; if(K<best)best=K; } return best; }
static int md(long a,int n){a%=n; if(a<0)a+=n; return (int)a;}
int main(int argc,char**argv){ int rlo=atoi(argv[1]),rhi=atoi(argv[2]); long cnt[16]={0}; const char*nm[]={"core","coset","u-g3 +-3","u-g3 +-3/2","u-g3 coset","u-g2 core","UNTYPED","gcdn/3"};
 for(int r=rlo;r<=rhi;r++) for(int m=0;m<=1;m++){ int n=r-m; if(n%3) continue; int N=n/3,Np=n/2; long T=(long)r*(r+4)/3,TGT=T+n-r;
  for(int c=2;c<n-1;c++){ int g=g_(c,n); if(!(g==1||g==2||g==3||g==N)) continue; if(g==2 && n%2) continue;
   int K=Kpair(n,c); long C=(long)K*(r+1)+((long)(K+1)*r+n-1)/n; if(C<=TGT) continue;
   int t=6;
   if(g==N) t=7;
   else if(g==1){ if(n%2 && (c==2||c==n-2||md(2L*c,n)==1||md(2L*c,n)==n-1)) t=0;
     else if(n%2==0 && n%4==0 && (c==1+Np||c==n-1-Np)) t=0;
     else if(md(c-1,N)==0||md(c+1,N)==0) t=1; }
   else if(g==3){ if(c==3||c==n-3) t=2; else if(n%2 && (md(2L*c,n)==3||md(2L*c,n)==n-3)) t=3; else if(md(c-1,N)==0||md(c+1,N)==0) t=4; }
   else if(g==2){ if(c==2||c==n-2) t=5; else if(Np%2 && (c==Np+1||c==n-Np-1)) t=5; }
   cnt[t]++; if(t==6 && cnt[6]<10) printf("UNTYPED r=%d m=%d n=%d c=%d gcd=%d K=%d\n",r,m,n,c,g,K); }}
 for(int t=0;t<8;t++) printf("%s %ld\n",nm[t],cnt[t]); }

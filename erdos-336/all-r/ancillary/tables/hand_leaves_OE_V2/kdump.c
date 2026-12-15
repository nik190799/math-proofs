#include <stdio.h>
#include <stdlib.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
static int nx[100],pv[100];
int Kex(int n,int c){ int g=gcd(c,n), L=n/g;
  for(int i=0;i<L;i++){nx[i]=(i+1)%L;pv[i]=(i-1+L)%L;}
  int maxgap=g; int best=(L-1)+g-1;
  for(int j=L-1;j>=1;j--){ long p=((long)j*c)%n; int id=p/g; int a=pv[id], b=nx[id]; nx[a]=b; pv[b]=a;
    int gap=((b-a+L)%L)*g; if(gap==0) gap=n; if(gap>maxgap) maxgap=gap; int k=(j-1)+maxgap-1; if(k<best) best=k; }
  return best;}
int main(){for(int n=4;n<36;n++)for(int c=1;c<n;c++)printf("%d %d %d\n",n,c,Kex(n,c));}

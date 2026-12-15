#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int nx[400],pv[400],pos[400]; static char inb[400];
int kexact(int n,int c){ int g=n,a=c; while(a){int t=g%a;g=a;a=t;} int ord=n/g; if(ord==1) return -1;
  for(int p=0;p<n;p++) inb[p]=0; for(int j=0;j<ord;j++){pos[j]=(int)((ll)j*c%n); inb[pos[j]]=1;}
  int first=-1,prev=-1; for(int p=0;p<n;p++) if(inb[p]){ if(first<0) first=p; else {nx[prev]=p;pv[p]=prev;} prev=p; }
  nx[prev]=first; pv[first]=prev; int maxgap=g, best=ord-1+maxgap-1;
  for(int y=ord-1;y>=1;y--){ int p=pos[y]; int a1=pv[p],b1=nx[p]; nx[a1]=b1; pv[b1]=a1; int gap=(b1-a1+n)%n; if(gap==0) gap=n; if(gap>maxgap) maxgap=gap; int K=(y-1)+maxgap-1; if(K<best) best=K; }
  return best; }
int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
ll TGT(ll r,ll m){ return (r*(r+4))/3 - m; }
ll CC(ll K,ll r,ll n){ return K*(r+1) + ((K+1)*r + n-1)/n; }
int main(){ int fails=0,tot=0; for(int n=55;n<=150;n++) for(int c=1;c<=9;c++){ if((n+c)%3) continue; int A=(n+c)/3; if(2*A>=n||gcd(A,n)!=1) continue;
   int h1=2*A-c-1; /* K(n, h1/A) = K over generators A,h1 */ int ai=0; for(int t=1;t<n;t++) if((ll)A*t%n==1) ai=t; int cc=(int)((ll)h1*ai%n);
   int K=kexact(n,cc); tot++; for(int m=0;m<=3;m++){ ll r=n+m; if(TGT(r,m)<CC(K,r,n)){fails++; printf("fail n=%d c=%d m=%d K=%d\n",n,c,m,K);} } }
 printf("V2 helper exact-K pairs n in [55,150]: %d, count failures %d\n",tot,fails); }

/* Independent re-implementation : exact two-label cover K(n,c) and crude count.
   K(n,c) = min over x,y>=0 of x+y such that {i + k c mod n : 0<=i<=x, 0<=k<=y} = Z/n.
   For fixed y, minimal x = (max cyclic gap of S_y={k c mod n: 0<=k<=y}) - 1.
   Computed by reverse deletion on a sorted circular linked list (O(n) per c).
   Crude count: C = K(r+1) + ceil((K+1) r / n); target T + n - r, T = floor(r(r+4)/3).
   Usage: k2 rlo rhi  -> prints failures "r n m c K C target" ; also mode brute check. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int nxt[20000], prv[20000], ord[20000], pos[20000];
int K2(int n, int c){
  /* points kc for k=0..P-1 distinct, P = n/gcd */
  int g=n, a=c%n; { int u=n,v=a; while(v){int t=u%v;u=v;v=t;} g=u; }
  int P=n/g; static char in[20000];
  memset(in,0,n);
  for(int k=0;k<P;k++){ ord[k]=(int)((long)k*a%n); in[ord[k]]=1; }
  /* sorted list of points */
  int first=-1,last=-1;
  for(int p=0;p<n;p++) if(in[p]){ if(first<0) first=p; else { nxt[last]=p; prv[p]=last; } last=p; }
  nxt[last]=first; prv[first]=last;
  int maxgap = (P==1)? n : g; /* all gaps equal g when full coset */
  int best = (P-1) + maxgap - 1; /* y=P-1; larger y adds nothing */
  for(int y=P-1;y>=1;y--){ /* delete point ord[y], get S_{y-1} */
    int p=ord[y]; int L=prv[p], R=nxt[p];
    int gap = (R - L + n)%n; if(gap==0) gap=n;
    nxt[L]=R; prv[R]=L;
    if(gap>maxgap) maxgap=gap;
    int v=(y-1)+maxgap-1; if(v<best) best=v;
  }
  return best;
}
int brute(int n,int c){
  static char cov[2000];
  for(int K=0;;K++) for(int y=0;y<=K;y++){ int x=K-y; memset(cov,0,n); int cnt=0;
    for(int k=0;k<=y;k++) for(int i=0;i<=x;i++){ int z=(int)(((long)i+(long)k*c)%n); if(!cov[z]){cov[z]=1;cnt++;} }
    if(cnt==n) return K; }
}
int main(int argc,char**argv){
  if(argc>1 && !strcmp(argv[1],"brute")){ int bad=0,tot=0;
    for(int n=2;n<=atoi(argv[2]);n++) for(int c=0;c<n;c++){ tot++; if(K2(n,c)!=brute(n,c)){bad++; printf("MISMATCH n=%d c=%d %d %d\n",n,c,K2(n,c),brute(n,c));}}
    printf("brute: %d pairs, %d mismatches\n",tot,bad); return 0; }
  int rlo=atoi(argv[1]), rhi=atoi(argv[2]);
  static int KK[1300][1300];
  for(int n=2;n<=rhi;n++) for(int c=0;c<n;c++) KK[n][c]=K2(n,c);
  for(int r=rlo;r<=rhi;r++){
    long T=(long)r*(r+4)/3;
    for(int n=1;n<=r;n++){
      if(!(2*n>r+3 && 3*n>2*r-6)) continue;
      long tgt=T+n-r;
      for(int c=2;c<=n-2;c++){
        long K=KK[n][c];
        long C=K*(r+1) + ((K+1)*r + n-1)/n;
        if(C>tgt) printf("%d %d %d %d %ld %ld %ld\n",r,n,r-n,c,K,C,tgt);
      }
    }
  }
  return 0;
}

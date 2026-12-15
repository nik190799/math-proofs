/* exact K(n,c) = min x+y s.t. {i + j c : 0<=i<=x, 0<=j<=y} = Z/n, all c, by reverse deletion of points jc.
   For fixed y, least x = (max cyclic gap of {jc: j<=y}) - 1 (gap = distance to next point).            */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int *nx,*pv,*pos;
int kexact(int n,int c){
  /* order of c: points jc for j=0..ord-1 distinct; y >= ord-1 useless */
  int g=n,a=c; while(a){int t=g%a;g=a;a=t;} int ord=n/g;
  if(ord==1) return -1;
  if(g>1){ /* points only in gZ/n: cover needs x>=... handle generally anyway */ }
  /* full set of points: j=0..ord-1 -> positions jc mod n; build sorted cyclic list over positions in gZ */
  char *in=calloc(n,1); for(int j=0;j<ord;j++){pos[j]=(int)((long)j*c%n); in[pos[j]]=1;}
  int first=-1,prev=-1; for(int p=0;p<n;p++) if(in[p]){ if(first<0) first=p; else {nx[prev]=p;pv[p]=prev;} prev=p; }
  nx[prev]=first; pv[first]=prev;
  int maxgap=g; /* all gaps = g */
  int best=ord-1+maxgap-1;
  for(int y=ord-1;y>=1;y--){ int p=pos[y]; int a1=pv[p],b1=nx[p]; nx[a1]=b1; pv[b1]=a1;
     int gap=(b1-a1+n)%n; if(gap==0) gap=n; if(gap>maxgap) maxgap=gap;
     int K=(y-1)+maxgap-1; if(K<best) best=K; }
  free(in); return best;
}
int main(int argc,char**argv){ int N1=atoi(argv[1]); nx=malloc(sizeof(int)*(N1+1));pv=malloc(sizeof(int)*(N1+1));pos=malloc(sizeof(int)*(N1+1));
  for(int n=5;n<=N1;n++){ for(int c=0;c<n;c++){ printf("%d %d %d\n",n,c,kexact(n,c)); } }
}

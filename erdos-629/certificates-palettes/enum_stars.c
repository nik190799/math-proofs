/* enum_stars.c -- enumeration of right-tail systems B for a star (A,B).
   Input (stdin): u s nA ; nA triples ; for k=1..u-1: need_k ; cover(0/1) ; nF ; nF forced-first triple indices (or nF=0)
   Enumerates all s-subsets B of the C(u,3) triples (lex order of triple indices) such that
     - (cover) A u B covers {0..u-1}
     - for every k with need_k>0: bad_k(A,B) = #{k-sets Z : Z misses some A-tail and contains some B-tail} >= need_k
   If nF>0: B must contain one of the forced triples as its element (we enumerate B = {f} u (s-1 others, any index != f)),
   used for symmetry reduction (forced = orbit reps of triples under a subgroup of Aut(A)); duplicates possible.
   Pruning (valid, static): for each k, cur_k + (sum of the m largest |C_b & X_k| among candidate indices) < need_k -> prune.
   Output: one line per surviving B (triple indices), then "COUNT n".                                                     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXT 220
#define MAXW 16
int u,s,nA,A[12][3],need[13],cover,nF,F[MAXT];
int T[MAXT][3],nT,tm[MAXT];
int KS[13],nK; int nw[13];
uint64_t C[13][MAXT][MAXW]; int gain[13][MAXT];
int sufTop[13][MAXT+1][8]; /* sum of the m largest gains among indices >= j (static) */
long long cnt=0; int full;
int ch[8];
static int pc(uint64_t*a,int w){int c=0;for(int i=0;i<w;i++)c+=__builtin_popcountll(a[i]);return c;}
void rec(int start,int kk,uint64_t cur[13][MAXW],int cov,int depth,int skip){
  if(kk==0){
    if(cover && cov!=full) return;
    for(int q=0;q<nK;q++){int k=KS[q]; if(pc(cur[k],nw[k])<need[k]) return;}
    cnt++; for(int i=0;i<depth;i++) printf("%d ",ch[i]); printf("\n"); return;
  }
  if(cover && __builtin_popcount(full&~cov)>3*kk) return;
  for(int q=0;q<nK;q++){int k=KS[q]; if(start>nT) return;
    if(pc(cur[k],nw[k])+sufTop[k][start][kk]<need[k]) return;}
  for(int j=start;j<nT;j++){
    if(j==skip) continue;
    uint64_t nx[13][MAXW];
    for(int q=0;q<nK;q++){int k=KS[q]; for(int i=0;i<nw[k];i++) nx[k][i]=cur[k][i]|C[k][j][i];}
    ch[depth]=j; rec(j+1,kk-1,nx,cov|tm[j],depth+1,skip);
  }
}
int main(){
  if(scanf("%d %d %d",&u,&s,&nA)!=3) return 1;
  for(int i=0;i<nA;i++) scanf("%d %d %d",&A[i][0],&A[i][1],&A[i][2]);
  for(int k=1;k<u;k++) scanf("%d",&need[k]);
  scanf("%d %d",&cover,&nF); for(int i=0;i<nF;i++) scanf("%d",&F[i]);
  full=(1<<u)-1; nT=0;
  for(int a=0;a<u;a++)for(int b=a+1;b<u;b++)for(int c=b+1;c<u;c++){T[nT][0]=a;T[nT][1]=b;T[nT][2]=c;tm[nT]=(1<<a)|(1<<b)|(1<<c);nT++;}
  int covA=0; for(int i=0;i<nA;i++) covA|=(1<<A[i][0])|(1<<A[i][1])|(1<<A[i][2]);
  nK=0; for(int k=1;k<u;k++) if(need[k]>0) KS[nK++]=k;
  for(int q=0;q<nK;q++){int k=KS[q];
    /* list X_k: k-subsets of U missing some A-tail, indexed compactly */
    int idx=0; memset(C[k],0,sizeof(C[k]));
    for(int Z=0;Z<=full;Z++){ if(__builtin_popcount(Z)!=k) continue;
      int miss=0; for(int i=0;i<nA;i++){int am=(1<<A[i][0])|(1<<A[i][1])|(1<<A[i][2]); if(!(Z&am)) miss=1;}
      if(!miss) continue;
      for(int j=0;j<nT;j++) if((Z&tm[j])==tm[j]) C[k][j][idx>>6]|=1ULL<<(idx&63);
      idx++; }
    nw[k]=(idx+63)/64; if(nw[k]>MAXW){fprintf(stderr,"MAXW\n");return 2;}
    for(int j=0;j<nT;j++) gain[k][j]=pc(C[k][j],nw[k]);
    for(int j=0;j<=nT;j++){ int top[8]={0};
      for(int i=j;i<nT;i++){int g=gain[k][i]; for(int m=0;m<8;m++){ if(g>top[m]){int t=top[m];top[m]=g;g=t;} }}
      sufTop[k][j][0]=0; for(int m=1;m<8;m++) sufTop[k][j][m]=sufTop[k][j][m-1]+top[m-1]; }
  }
  uint64_t cur[13][MAXW]; memset(cur,0,sizeof(cur));
  if(nF==0) rec(0,s,cur,covA,0,-1);
  else for(int f=0;f<nF;f++){ int j=F[f];
      /* B = {j} u (s-1) others; static bound uses all indices (sufTop from 0) -- valid since we restart at 0 */
      uint64_t nx[13][MAXW]; memset(nx,0,sizeof(nx));
      for(int q=0;q<nK;q++){int k=KS[q]; for(int i=0;i<nw[k];i++) nx[k][i]=C[k][j][i];}
      ch[0]=j; rec(0,s-1,nx,covA|tm[j],1,j); }
  printf("COUNT %lld\n",cnt); return 0;
}

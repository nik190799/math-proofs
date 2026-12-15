/* FIN certificate: for each profile line ("d:b ..."), find a multiset of generators with an r-run of top <= T-1.
   Family searched exactly (bitset subset sums): F + k*g_n, n with b_n = 1, F = a*g_p + c*g_q (p,q other differences,
   a,c >= 0, k >= 0). Returns the least top in this family (an upper bound for mintop). If no top <= T-1 is found,
   fallback: general branch-and-bound over all multisets on D (node limit). Every reported witness is re-verified
   by building the Minkowski sum of the generator sets {b_d, b_d+d} from scratch.
   Usage: cert r infile outfile [exmarg fblim]: with exmarg, profiles whose family margin <= exmarg get a full
   branch-and-bound over all multisets on D (strictly below the family best; 'exact' if it finished within fblim nodes).
   Usage: cert r infile outfile   (outfile lines: margin top n:k p:a q:c | profile) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { uint64_t w[3]; } BS; /* bits 0..191 */
static int r, T;
static inline BS shl(BS a,int s){ BS o; o.w[2]=(a.w[2]<<s)|(s?a.w[1]>>(64-s):0); o.w[1]=(a.w[1]<<s)|(s?a.w[0]>>(64-s):0); o.w[0]=a.w[0]<<s; return o; }
static inline BS shr(BS a,int s){ BS o; o.w[0]=(a.w[0]>>s)|(s?a.w[1]<<(64-s):0); o.w[1]=(a.w[1]>>s)|(s?a.w[2]<<(64-s):0); o.w[2]=a.w[2]>>s; return o; }
static inline BS bor(BS a,BS b){ BS o; for(int i=0;i<3;i++) o.w[i]=a.w[i]|b.w[i]; return o; }
static inline BS band(BS a,BS b){ BS o; for(int i=0;i<3;i++) o.w[i]=a.w[i]&b.w[i]; return o; }
static inline int lowbit(BS a){ for(int i=0;i<3;i++) if(a.w[i]) return 64*i+__builtin_ctzll(a.w[i]); return -1; }
/* least u such that [u-r+1,u] subset of S, or -1 */
static int leastrun(BS S){ BS A=S; int len=1;
  while(2*len<=r){ A=band(A,shr(A,len)); len*=2; }  /* A: starts of runs of length len */
  if(len<r) A=band(A,shr(A,r-len)); /* runs of length r: start x with [x,x+len) and [x+r-len, x+r) */
  int x=lowbit(A); return x<0?-1:x+r-1; }
static int resmask_ok(BS S,int n){ uint32_t m=0; for(int i=0;i<3;i++){ uint64_t w=S.w[i]; while(w){ int t=64*i+__builtin_ctzll(w); m|=1u<<(t%n); w&=w-1; } } return m==((1u<<n)-1); }
static int D[40], B[40], nd;
/* independent verification: Minkowski sum from scratch */
static int verify(int *cnt,int top){ static unsigned char L[2][1024]; int cur=0; memset(L,0,sizeof L); L[0][0]=1;
  for(int i=0;i<nd;i++) for(int c=0;c<cnt[i];c++){ int nx=cur^1; memset(L[nx],0,1024);
      for(int t=0;t+B[i]+D[i]<1024;t++) if(L[cur][t]){ L[nx][t+B[i]]=1; L[nx][t+B[i]+D[i]]=1; } cur=nx; }
  if(top>=1024||top-r+1<0) return 0; for(int t=top-r+1;t<=top;t++) if(!L[cur][t]) return 0; return 1; }
static int best, bw[3], bc[3], fbcnt[40]; static long long fbnodes, FBLIM=20000000; static int fbcut, EXMARG=-1, STOP=100000; static int fbused;
static void fallback(int i,int base,BS S,int *cnt){
  if(++fbnodes>FBLIM){ fbcut=1; return; }
  if(base+r-1>=best) return;
  int u=leastrun(S); if(u>=0 && base+u<best){ best=base+u; memcpy(fbcnt,cnt,sizeof(int)*nd); fbused=1; }
  if(i>=nd) return;
  fallback(i+1,base,S,cnt);
  BS X=S; int c=0; while(base+(c+1)*B[i]+r-1<best){ c++; X=bor(X,shl(X,D[i])); cnt[i]=c; fallback(i+1,base+c*B[i],X,cnt); } cnt[i]=0; }
int main(int argc,char**argv){
  if(argc>4){ EXMARG=atoi(argv[4]); FBLIM=atoll(argv[5]); }
  if(argc>6) STOP=atoi(argv[6]); /* family search stops once margin >= STOP is reached (then margin is only a lower bound) */
  r=atoi(argv[1]); T=r*(r+4)/3; FILE *fi=fopen(argv[2],"r"), *fo=fopen(argv[3],"w"); char line[512];
  long long N=0, hist[400]={0}, fails=0, fbcount=0, verr=0; int minm=1000;
  BS one={{1,0,0}};
  while(fgets(line,sizeof line,fi)){
    line[strcspn(line,"\n")]=0; nd=0; char *p=line; int d,bb,nc;
    while(sscanf(p,"%d:%d%n",&d,&bb,&nc)==2){ D[nd]=d; B[nd]=bb; nd++; p+=nc; }
    N++; best=T; bw[0]=-1; fbused=0;
    for(int ni=0;ni<nd;ni++) if(B[ni]==1){ int n=D[ni];
      for(int pi=-1;pi<nd;pi++){ if(pi==ni) continue;
        for(int qi=-1; qi<nd; qi++){ if(qi==ni) continue; if(qi>=0 && qi<=pi) continue; if(pi<0 && qi>=0) break;
          /* F = a copies of g_p (a>=1 if p used) + c copies of g_q (c>=1 if q used) */
          BS Sp=one; int bp=(pi>=0)?B[pi]:0;
          for(int a=(pi>=0?1:0);T-1-best<STOP;a++){ if(pi>=0) Sp=bor(Sp,shl(Sp,D[pi]));
            int baseA=a*bp; if(baseA+r-1>=best) break;
            BS Sq=Sp;
            for(int c=(qi>=0?1:0);T-1-best<STOP;c++){ if(qi>=0) Sq=bor(Sq,shl(Sq,D[qi]));
              int baseF=baseA+(qi>=0?c*B[qi]:0); if(baseF+r-1>=best) break;
              if(resmask_ok(Sq,n)){ BS S=Sq;
                for(int k=0; baseF+k+r-1<best && T-1-best<STOP; k++){ int u=leastrun(S); if(u>=0 && baseF+k+u<best){ best=baseF+k+u; bw[0]=ni; bc[0]=k; bw[1]=pi; bc[1]=a; bw[2]=qi; bc[2]=c; }
                  S=bor(S,shl(S,n)); } }
              if(qi<0) break; }
            if(pi<0) break; } } } }
    int cnt[40]; memset(cnt,0,sizeof cnt);
    fbcut=0; if(bw[0]>=0 && T-1-best<=EXMARG){ /* exact mode: general B&B below the family best */ fbnodes=0; int z[40]={0}; fallback(0,0,one,z); if(fbused){ bw[0]=-2; memcpy(cnt,fbcnt,sizeof(int)*nd);} }
    if(bw[0]==-1){ /* fallback */ fbcount++; fbnodes=0; int z[40]={0}; fallback(0,0,one,z); if(fbused) memcpy(cnt,fbcnt,sizeof(int)*nd); }
    else if(bw[0]>=0){ cnt[bw[0]]+=bc[0]; if(bw[1]>=0) cnt[bw[1]]+=bc[1]; if(bw[2]>=0) cnt[bw[2]]+=bc[2]; }
    if(best>=T){ fails++; fprintf(fo,"FAIL | %s\n",line); continue; }
    if(!verify(cnt,best)){ verr++; fprintf(fo,"VERIFYERR %d | %s\n",best,line); continue; }
    int m=T-1-best; hist[m]++; if(m<minm) minm=m;
    fprintf(fo,"%d %d%s%s%s",m,best,(m>=STOP)?" lb":"",bw[0]==-2?" EX+":"",(EXMARG>=0&&m<=EXMARG)?(fbcut?" cut":" exact"):""); for(int i=0;i<nd;i++) if(cnt[i]) fprintf(fo," %d:%d",D[i],cnt[i]); fprintf(fo," | %s\n",line);
  }
  printf("r=%d T-1=%d profiles=%lld fallback=%lld fails=%lld verifyerr=%lld minmargin=%d\nhist:",r,T-1,N,fbcount,fails,verr,minm);
  for(int i=0;i<400;i++) if(hist[i]) printf(" %d:%lld",i,hist[i]); printf("\n");
}

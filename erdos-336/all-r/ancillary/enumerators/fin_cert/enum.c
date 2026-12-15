/* FIN enumerator: minimal connected case-L profiles. Usage: enum r K J j outfile inc  (inc=1: d = 1..r, inc=0: d = r..1)
   DFS over d = r, r-1, ..., 1. Nodes at depth K numbered in DFS order; job j keeps those with index%J==j. */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "graph.h"
static int b[40], K, J, Jj, ORD[40], POS[40], INC; static long long cnt=0, nodes=0, kidx=0; static FILE *fo;
static int loB(int d,int i){ /* least allowed bottom for undecided d given decided d' > d (those with index < i) */
  int r=R, lo = (2*d > r+3) ? 1 : 2;
  for(int p=1;p<=r;p++) if(p!=d && b[p] && gcd(p,d)==1 && b[p]+p+d<=r+2){ int need=r+3-p-d; if(need>lo) lo=need; }
  return lo; }
static int inP(const int *t,int x,int y){ int d=y-x; return d>=1 && d<=R && t[d] && x>=t[d] && y<=R+1; }
/* components of graph of profile t: label comp[1..r] */
static void comps(const int *t,int *comp){ for(int i=1;i<=R;i++) uf[i]=i; int r=R;
  for(int d=1;d<=r;d++) if(t[d]) for(int x=t[d];x+d<=r;x++) uf[fnd(x)]=fnd(x+d);
  for(int d=1;d<=r;d++) if(t[d]>=2){ int s1=t[d]-1,s2=s1+d; if(s2<=r && inP(t,s1,r+1) && inP(t,s2,r+1)) uf[fnd(s1)]=fnd(s2); }
  for(int i=1;i<=r;i++) comp[i]=fnd(i); }
/* minimality necessary test with bridge strengthening: for each decided present d with bottom v,
   candidate edges = edges of the optimistic profile whose witness uses pair (v,v+d). If all candidates have
   endpoints in one component of P_raised (P = decided only, d raised), no completion can be minimal. */
static int OPT[40];
static int minimal_pess(int i /* decided: POS[d] < i */){
  int t[40], comp[40], r=R; for(int d=1;d<=R;d++) t[d]=(POS[d]<i)?b[d]:0;
  for(int d=1; d<=R; d++) if(t[d]){ int v=t[d]; t[d]=(v==R+1-d)?0:v+1; comps(t,comp); t[d]=v;
    const int *o=(i<R)?OPT:b; int ok=1; /* ok = all candidates inside components */
    if(v+d<=r && comp[v]!=comp[v+d]) ok=0;
    if(ok && v>=2 && v-1+d<=r && inP(o,v-1,r+1) && inP(o,v-1+d,r+1) && comp[v-1]!=comp[v-1+d]) ok=0;
    if(ok && v+d==r+1) for(int s=1;s<=r && ok;s++) if(s!=v){ int s1=s<v?s:v, s2=s<v?v:s;
        if(inP(o,s,r+1) && inP(o,s1+1,s2+1) && comp[s]!=comp[v]) ok=0; }
    if(ok) return 0; }
  return 1; }
static void rec(int i){
  int r=R, d=(i<r)?ORD[i]:0; nodes++;
  if(i==K){ long long k=kidx++; if(k%J!=Jj) return; }
  if(i==r){ if(conn_fast(b) && minimal_pess(r)){ cnt++; int f=1; for(int e=1;e<=r;e++) if(b[e]){ fprintf(fo,f?"%d:%d":" %d:%d",e,b[e]); f=0;} fputc('\n',fo);} return; }
  /* optimistic */
  int t[40]; for(int e=1;e<=r;e++) t[e]=b[e];
  for(int e=1;e<=r;e++) if(POS[e]>=i){ int lo=loB(e,i); t[e]=(lo<=r+1-e)?lo:0; }
  /* note loB for undecided uses only decided (b[e']=0 for undecided) */
  if(!conn_fast(t)) return;
  for(int e=1;e<=r;e++) OPT[e]=t[e];
  if(!minimal_pess(i)) return;
  int lo=loB(d,i);
  b[d]=0; rec(i+1);
  for(int v=lo; v<=r+1-d; v++){ b[d]=v; rec(i+1); }
  b[d]=0;
}
int main(int argc,char**argv){
  R=atoi(argv[1]); INC=atoi(argv[6]); for(int i=0;i<R;i++){ORD[i]=INC?i+1:R-i; POS[ORD[i]]=i;} K=atoi(argv[2]); J=atoi(argv[3]); Jj=atoi(argv[4]); fo=fopen(argv[5],"w");
  clock_t c0=clock(); rec(0); fclose(fo);
  fprintf(stderr,"r=%d K=%d job %d/%d minimal=%lld nodes=%lld depthK=%lld time=%.1fs\n",R,K,Jj,J,cnt,nodes,kidx,(double)(clock()-c0)/CLOCKS_PER_SEC);
}

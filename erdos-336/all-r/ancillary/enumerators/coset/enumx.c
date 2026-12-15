/* enumx (from enumerators/small/enumc.c, 64-bit, r <= 60): kill-pair restricted, coset-pair filter.
   usage: enumx r n killfile > out   (killfile: pairkill output; a line with labels {p,q} forbids p,q together,
   a line with one label forbids it). Outputs every minimal connected case-L (d1 = n) profile with b_n = 1, support
   avoiding the killed singles/pairs, and containing a coset pair (alpha unit mod n, gamma = +-alpha + kN, k = 1,2).
   Original header: enumc: minimal connected case-L profiles with d1 = n and support in an allowed set.
   Logic of enumerators/fin_cert/enum.c (increasing order d = 1..r, optimistic connectivity, bridge minimality prune),
   plus: b_n = 1 forced, b_d >= 2 for d < n, b_d = 0 for d outside ALLOW.
   usage: enumc r n mode [theta] > out
     mode 0: all differences allowed (d1 = n family)
     mode 1: core classes for theta (n odd: +-th, +-2th; n even: +-th, +-(th+N), +-2th)  (mod n)
     mode 2: mode 1 classes plus residue N = n/2 (n even)  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "graph.h"
static int b[80], ORD[80], POS[80], ALLOW[80], NN; static long long cnt=0, nodes=0;
static int loB(int d){ int r=R, lo=(2*d>r+3)?1:2; if(d<NN) lo=lo<2?2:lo;
  for(int p=1;p<=r;p++) if(p!=d && b[p] && gcd(p,d)==1 && b[p]+p+d<=r+2){ int need=r+3-p-d; if(need>lo) lo=need; }
  return lo; }
static int inP(const int *t,int x,int y){int d=y-x; return d>=1&&d<=R&&t[d]&&x>=t[d]&&y<=R+1;}
static void comps(const int *t,int *comp){ for(int i=1;i<=R;i++) uf[i]=i; int r=R;
  for(int d=1;d<=r;d++) if(t[d]) for(int x=t[d];x+d<=r;x++) uf[fnd(x)]=fnd(x+d);
  for(int d=1;d<=r;d++) if(t[d]>=2){ int s1=t[d]-1,s2=s1+d; if(s2<=r && inP(t,s1,r+1) && inP(t,s2,r+1)) uf[fnd(s1)]=fnd(s2); }
  for(int i=1;i<=r;i++) comp[i]=fnd(i); }
static int OPT[80]; static int KP[80][80]; static long long nocoset=0;
static int md(int a,int n);
static int gcdI(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int cos_pair(int x,int y){ int n=NN,N=n/3; if(x==n||y==n) return 0; int a=x%n,c=y%n; if(gcdI(a,n)!=1) return 0;
  for(int k=1;k<=2;k++){ if(c==md(a+k*N,n)||c==md(-a+k*N,n)) return 1; } return 0; }
static int compat_with(const int*t,int e){ if(e==NN) return 1; for(int d=1;d<=R;d++) if(t[d]&&d!=NN&&d!=e&&KP[d][e]) return 0; return 1; }
static int has_coset(const int*t){ for(int x=1;x<=R;x++) if(t[x]) for(int y=1;y<=R;y++) if(t[y]&&y!=x&&cos_pair(x,y)) return 1; return 0; }
static int minimal_pess(int i){
  int t[80], comp[80], r=R; for(int d=1;d<=R;d++) t[d]=(POS[d]<i)?b[d]:0;
  for(int d=1; d<=R; d++) if(t[d]){ int v=t[d]; t[d]=(v==R+1-d)?0:v+1; comps(t,comp); t[d]=v;
    const int *o=(i<R)?OPT:b; int ok=1;
    if(v+d<=r && comp[v]!=comp[v+d]) ok=0;
    if(ok && v>=2 && v-1+d<=r && inP(o,v-1,r+1) && inP(o,v-1+d,r+1) && comp[v-1]!=comp[v-1+d]) ok=0;
    if(ok && v+d==r+1) for(int s=1;s<=r && ok;s++) if(s!=v){ int s1=s<v?s:v, s2=s<v?v:s;
        if(inP(o,s,r+1) && inP(o,s1+1,s2+1) && comp[s]!=comp[v]) ok=0; }
    if(ok) return 0; }
  return 1; }
/* final exact minimality (literal): raising any one bottom (or deleting at top) disconnects */
static int minimal_exact(void){ for(int e=1;e<=R;e++) if(b[e]){ int o=b[e]; b[e]=(o==R+1-e)?0:o+1; int c=conn_slow(b); b[e]=o; if(c) return 0; } return 1; }
static int caseL_exact(void){ int r=R; for(int d=1;d<=r;d++) if(b[d]==1 && !(2*d>r+3)) return 0;
  for(int p=1;p<=r;p++) if(b[p]) for(int q=p+1;q<=r;q++) if(b[q]&&gcd(p,q)==1){int m=b[p]>b[q]?b[p]:b[q]; if(m+p+q<=r+2) return 0;}
  int d1=0; for(int d=1;d<=r;d++) if(b[d]==1){d1=d;break;} return d1==NN; }
static long long bad=0;
static void rec(int i){
  int r=R, d=(i<r)?ORD[i]:0; nodes++;
  if(i==r){ if(conn_fast(b) && minimal_pess(r)){ if(!has_coset(b)){nocoset++;return;} if(!conn_slow(b)||!minimal_exact()||!caseL_exact()){bad++;return;} cnt++; int f=1; for(int e=1;e<=r;e++) if(b[e]){ printf(f?"%d:%d":" %d:%d",e,b[e]); f=0;} putchar('\n');} return; }
  int t[80]; for(int e=1;e<=r;e++) t[e]=b[e];
  int fx[80]; for(int e=1;e<=r;e++) fx[e]=(POS[e]<i)?b[e]:0;
  for(int e=1;e<=r;e++) if(POS[e]>=i){ if(!ALLOW[e]||!compat_with(fx,e)){t[e]=0;continue;} int lo=loB(e); if(e==NN){ if(lo>1) return; t[e]=1; } else t[e]=(lo<=r+1-e)?lo:0; }
  if(!conn_fast(t)) return;
  if(!has_coset(t)) return;
  for(int e=1;e<=r;e++) OPT[e]=t[e];
  if(!minimal_pess(i)) return;
  int lo=loB(d);
  if(d==NN){ if(lo<=1){ b[d]=1; rec(i+1);} b[d]=0; return; }
  b[d]=0; rec(i+1);
  if(ALLOW[d] && compat_with(b,d)) for(int v=lo; v<=r+1-d; v++){ b[d]=v; rec(i+1); }
  b[d]=0;
}
static int md(int a,int n){a%=n;if(a<0)a+=n;return a;}
int main(int argc,char**argv){
  R=atoi(argv[1]); NN=atoi(argv[2]); int mode=0, th=0;
  for(int i=0;i<R;i++){ORD[i]=i+1; POS[i+1]=i;}
  for(int d=1;d<=R;d++) ALLOW[d]=1;
  { FILE*f=fopen(argv[3],"r"); char line[4096]; while(fgets(line,sizeof line,f)){ char*bar=strchr(line,'|'); if(!bar) continue;
      int L[8],nl=0; char*p=bar+1; int d,v,off; while(sscanf(p," %d:%d%n",&d,&v,&off)==2){ if(d!=NN) L[nl++]=d; p+=off; }
      if(nl==1) ALLOW[L[0]]=0; else if(nl==2){ KP[L[0]][L[1]]=KP[L[1]][L[0]]=1; } } fclose(f); }
  clock_t c0=clock(); rec(0);
  fprintf(stderr,"r=%d n=%d mode=%d th=%d minimal=%lld nodes=%lld bad=%lld nocoset_leaves=%lld time=%.2fs\n",R,NN,mode,th,cnt,nodes,bad,nocoset,(double)(clock()-c0)/CLOCKS_PER_SEC);
}

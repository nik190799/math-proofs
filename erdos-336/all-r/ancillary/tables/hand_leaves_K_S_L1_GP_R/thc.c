/* Theorem C (1-bad <=> H connected) and Prefix Lemma, from the definitions.
   Exhaustive over all (r+1)! profiles for given r. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int r; int b[40]; /* b[d]=0 absent */
static int P(int i,int j){ if(i<1||j>r+1||i>=j) return 0; int d=j-i; return b[d] && i>=b[d]; }
static int insucc(int h,int s){ if(s==h+1) return h<r; if(s>=1&&s<=h) return P(s,h+1); return 0; }
static unsigned core(unsigned L){ /* vertices bits 1..r */
  int ch=1; while(ch){ ch=0; for(int v=1;v<=r;v++) if(L>>v&1){ int out=0,in=0;
     for(int w=1;w<=r;w++) if(L>>w&1){ if(insucc(v,w)) out=1; if(insucc(w,v)) in=1; }
     if(!out||!in){ L&=~(1u<<v); ch=1; } } } return L; }
int par[40]; int fnd(int x){ while(par[x]!=x) x=par[x]=par[par[x]]; return x; }
static int onebad(void){
  unsigned all=0; for(int v=1;v<=r;v++) all|=1u<<v;
  unsigned L0=core(all); if(!(L0>>1&1)) return 0;
  for(int v=0;v<=r+1;v++) par[v]=v;
  for(int h=1;h<=r;h++) if(L0>>h&1) for(int s1=1;s1<=r;s1++) if((L0>>s1&1)&&insucc(h,s1)) for(int s2=s1+1;s2<=r;s2++) if((L0>>s2&1)&&insucc(h,s2)){
     int e[3]={s1+1,s2+1,h+2}; int ok=1;
     for(int a=0;a<3&&ok;a++) for(int c=0;c<3&&ok;c++){ int u=e[a],v=e[c]; if(u<v&&v<=r+1&&!P(u,v)) ok=0; }
     if(ok) par[fnd(s1)]=fnd(s2); }
  unsigned C1=0; for(int v=1;v<=r;v++) if((L0>>v&1)&&fnd(v)==fnd(1)) C1|=1u<<v;
  return (core(C1)>>1)&1;
}
int adj[40][40];
static int hconn(void){
  memset(adj,0,sizeof adj);
  for(int x=1;x<=r;x++) for(int y=x+1;y<=r;y++){ if(P(x,y)) adj[x][y]=adj[y][x]=1;
     if(P(x,r+1)&&P(y,r+1)&&P(x+1,y+1)) adj[x][y]=adj[y][x]=1; }
  int seen[40]={0},st[40],sp=0; seen[1]=1; st[sp++]=1; int c=1;
  while(sp){int x=st[--sp]; for(int y=1;y<=r;y++) if(adj[x][y]&&!seen[y]){seen[y]=1;c++;st[sp++]=y;}}
  return c==r;
}
long nprof=0,nbad=0,nconn=0,disC=0,prefFail=0,qFail=0,tcount=0;
static void check(void){
  nprof++; int ob=onebad(), hc=hconn(); /* hconn fills adj */
  if(ob) nbad++; if(hc) nconn++;
  if(ob!=hc){ disC++; if(disC<5){printf("THM C disagreement r=%d ob=%d hc=%d:",r,ob,hc); for(int d=1;d<=r;d++) printf(" %d",b[d]); printf("\n");} }
  /* Prefix lemma */
  for(int d=1;d<=r;d++) if(b[d]){
    int l=0,lo=99; for(int x=1;x+d<=r;x++) if(adj[x][x+d]){ l++; if(x+d<lo) lo=x+d; }
    int tau=b[d]+d; int t=l-(r+1-tau);
    int interval = (l==0) || (lo==r-l+1);
    int hel = (b[d]>=2) && b[r+2-b[d]] && b[r+2-tau];
    int extra_ok = (t==0) || (adj[b[d]-1][tau-1]);
    if(!interval || t<0 || t>1 || (t==1)!=hel || !extra_ok){ prefFail++; if(prefFail<5){printf("PREFIX fail d=%d l=%d t=%d hel=%d:",d,l,t,hel); for(int e=1;e<=r;e++) printf(" %d",b[e]); printf("\n");} }
    if(t==1) tcount++;
  }
  /* quotient: for each n with b_n=1, Q connected <=> H connected */
  for(int n=2;n<=r;n++) if(b[n]==1){
    int q[40]; for(int i=0;i<n;i++) q[i]=i;
    #define QF(x) ({int _x=(x); while(q[_x]!=_x) _x=q[_x]; _x;})
    for(int d=1;d<=r;d++) if(b[d] && d%n){ int l=0; for(int x=1;x+d<=r;x++) if(adj[x][x+d]) l++;
       for(int y=0;y<l;y++){ int a=QF(y%n), c=QF((y+d)%n); q[a]=c; } }
    int comp=0; for(int i=0;i<n;i++) if(QF(i)==i) comp++;
    if((comp==1)!=hc){ qFail++; }
  }
}
static void rec(int d){ if(d>r){check();return;} for(int v=0;v<=r+1-d;v++){ b[d]=v; rec(d+1);} }
int main(int argc,char**argv){ r=atoi(argv[1]); if(argc>2){ long N=atol(argv[2]); srand(atoi(argv[3])); for(long k=0;k<N;k++){ int pa=rand()%4; for(int d=1;d<=r;d++){ int mx=r+1-d; b[d]= (rand()%(2+pa)==0)?0: 1+ (rand()%3==0? rand()%mx : (rand()%(1+mx/ (1+rand()%4))) ); if(b[d]>mx) b[d]=mx;} check(); } } else rec(1);
  printf("r=%d profiles=%ld onebad=%ld Hconn=%ld ThmC_disagree=%ld prefix_fail=%ld (t=1 cases %ld) quotient_fail=%ld\n",r,nprof,nbad,nconn,disC,prefFail,tcount,qFail); }

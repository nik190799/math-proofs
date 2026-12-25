/* One-sided link recursion with a demand on the overlaps (rows of length M <= 6), integers only; Lemma 13 of ../note.md.
   ovrec n G t1 .. tK  (denominator 10^12, K <= KM); lines "q T" on stdin.  Prints q, T and K upper bounds (scale 2^30) for the
   probability that one of q M-sets on n colours lies in E, if the sum of C(d,2) over the degrees d of the colours is at least T. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#ifndef M
#define M 5
#endif
#ifndef KM
#define KM 16
#endif
#define ONE (1u<<30)
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned char u8;
typedef struct{u32 v[KM];} __attribute__((aligned(32))) V;
static u32 tu[KM],ou[KM]; static V none[M+1][64]; static int G;
static u64*keys; static V*vals; static size_t cap=1<<16,cnt=0;
static void*xa(size_t n){void*p=aligned_alloc(64,(n+63)&~(size_t)63);if(!p){fprintf(stderr,"memory\n");exit(3);}return p;}
static inline size_t slot(u64 k){size_t h=(k*0x9E3779B97F4A7C15ull)>>24;h&=cap-1;while(keys[h]&&keys[h]!=k)h=(h+1)&(cap-1);return h;}
static void grow(void){u64*ok=keys;V*ov=vals;size_t oc=cap;cap*=2;keys=xa(cap*8);memset(keys,0,cap*8);vals=xa(cap*sizeof(V));
  for(size_t i=0;i<oc;i++)if(ok[i]){size_t h=slot(ok[i]);keys[h]=ok[i];vals[h]=ov[i];}free(ok);free(ov);}
static inline u32 dn(u32 a,u32 b){return (u64)a*b>>30;}
static inline u32 upm(u32 a,u32 b){return ((u64)a*b+ONE-1)>>30;}
/* least and greatest sum of C(d,2) for S places on r colours with degrees <= g */
static inline int tmin(int S,int r){int a=S/r,b=S%r;return r*(a*(a-1)/2)+b*a;}
static inline int tmax(int S,int g){int a=S/g,b=S%g;return a*(g*(g-1)/2)+b*(b-1)/2;}
/* c[i]: rows with i+1 open colours; r: colours left; g: cap on the multiplicity (g = G: none); tau: demand on the sum of C(d,2). 0 if no link realises the state */
static int eval(const u8*c,int r,int g,int tau,V*out){
  int S=0,R=0;for(int i=0;i<M;i++){S+=(i+1)*c[i];R+=c[i];}
  if(!S){if(tau>0)return 0;memset(out,0,sizeof(V));return 1;}
  if(g<G&&S>g*r)return 0;
  if(tau>0&&tau>tmax(S,g<G&&g<R?g:R))return 0;
  if(tau<0||r<=0||tau<=tmin(S,r))tau=0;
  V pr;for(int i=0;i<KM;i++){u32 x=ONE;for(int j=0;j<M;j++)x=dn(x,none[j+1][c[j]].v[i]);pr.v[i]=ONE-x;}
  if((S<=r&&!tau)||r<=0){*out=pr;return 1;}
  u64 key=1;for(int i=0;i<M;i++)key=key<<6|c[i];key=key<<6|r;key=key<<3|g;key=key<<9|tau;
  size_t h=slot(key);if(keys[h]){*out=vals[h];return 1;}
  V res;memset(&res,0,sizeof res);int some=0;
  int jm=(S+r-1)/r;if(jm<2)jm=2;if(jm>G)jm=G;
  int T[1<<M];for(int s=0;s<1<<M;s++){T[s]=0;for(int i=0;i<M;i++)if(s>>i&1)T[s]+=c[i]*(i+1);}
  for(int j=jm;j<=g;j++){
    if(j<G&&tau>tmax(S,j))continue;
    int f=j<G?S-(j-1)*r:0;if(f<0)f=0;
    if(j<G&&tau){int y=2*tau-S*(j-2);if(y>0){y=(y+j-1)/j;if(y>f)f=y;}}            /* at least f colours have multiplicity j */
    V mx[1<<M];memset(mx,0,sizeof mx);           /* mx[s]: patterns meeting at most T[s]/f rows of the types in s; s = 0: all */
    int p[M],left[M+1],i=0,rr=j<G?r-1:r;left[0]=j;p[0]=-1;
    while(i>=0){
      p[i]++;if(p[i]>c[i]||p[i]>left[i]){i--;continue;}
      left[i+1]=left[i]-p[i];
      if(i<M-1){i++;p[i]=-1;continue;}
      if(left[M])continue;
      u8 e[M],o[M];int te=0,to=0;
      if(tau){int w=0,d=j<G?j-1:R-1;for(int q=1;q<M;q++)w+=q*p[q];te=tau-j*(j-1)/2-(j<G?0:j*(R-j));to=te-w*d;if(te<0)te=0;if(to<0)to=0;}
      for(int q=0;q<M;q++){int a=c[q]-p[q];o[q]=a;e[q]=a+(q<M-1?p[q+1]:0);}
      V A,B;
      if(!eval(o,rr,j,to,&B))continue;
      if(p[0])for(int q=0;q<KM;q++)A.v[q]=ONE;else if(!eval(e,rr,j,te,&A))continue;
      some=1;V s;for(int q=0;q<KM;q++)s.v[q]=((u64)tu[q]*A.v[q]+(u64)ou[q]*B.v[q]+ONE-1)>>30;
      int pm[1<<M];pm[0]=0;
      for(int d=0;d<(f?1<<M:1);d++){if(d){int b=__builtin_ctz(d);pm[d]=pm[d&(d-1)]+p[b];if((u64)pm[d]*f>(u64)T[d])continue;}
        for(int q=0;q<KM;q++)mx[d].v[q]=s.v[q]>mx[d].v[q]?s.v[q]:mx[d].v[q];}
    }
    if(f)for(int d=1;d<1<<M;d++)for(int q=0;q<KM;q++)mx[0].v[q]=mx[d].v[q]<mx[0].v[q]?mx[d].v[q]:mx[0].v[q];
    for(int q=0;q<KM;q++)res.v[q]=mx[0].v[q]>res.v[q]?mx[0].v[q]:res.v[q];
  }
  if(!some)res=pr;
  for(int q=0;q<KM;q++)res.v[q]=res.v[q]<pr.v[q]?res.v[q]:pr.v[q];
  if(cnt*3>cap*2)grow();
  h=slot(key);keys[h]=key;vals[h]=res;cnt++;*out=res;return 1;}
int main(int ac,char**av){
  int k=ac-3;if(k<1||k>KM)return 2;
  int n=atoi(av[1]);G=atoi(av[2]);u64 D=1000000000000ull;
  if(n<M||n>63||G<2||G>7)return 2;
  for(int i=0;i<KM;i++){u64 t=strtoull(av[3+(i<k?i:0)],0,10);if(t==0||t>=D)return 2;
    tu[i]=((unsigned __int128)t*ONE+D-1)/D;ou[i]=((unsigned __int128)(D-t)*ONE+D-1)/D;
    u32 p=ONE;for(int j=1;j<=M;j++){p=upm(p,tu[i]);u32 q=ONE;for(int y=0;y<64;y++){none[j][y].v[i]=q;q=dn(q,ONE-p);}}}
  keys=xa(cap*8);memset(keys,0,cap*8);vals=xa(cap*sizeof(V));
  int q,T;while(scanf("%d %d",&q,&T)==2){if(q<1||q>30||T<0||T>511)return 2;u8 c[M]={0};c[M-1]=q;V o;if(!eval(c,n,G,T,&o))memset(&o,0,sizeof o);
    printf("%d %d",q,T);for(int i=0;i<k;i++)printf(" %u",o.v[i]);printf("\n");fflush(stdout);fprintf(stderr,"q %d T %d states %zu\n",q,T,cnt);}
  return 0;}

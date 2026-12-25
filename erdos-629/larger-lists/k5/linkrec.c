/* Two-sided link recursion, integers only (Section 5 of ../note.md).
   linkrec n G t1 .. tK [denominator 10^12], K <= 16, t_i + t_(K+1-i) = 10^12; pairs "l r" on stdin.
   l = 0 or r = 0: that side needs no witness.  Prints for each pair K upper bounds (scale 2^30) for Pr[B_c | t_i] over all links with l left, r right 4-sets on n labels. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define K 16
#define ONE (1u<<30)
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned char u8;
typedef struct{u32 v[K];} __attribute__((aligned(64))) V;
static u32 tu[K],ou[K]; static V none[2][5][64]; static int G;
static u64 *keys; static V *vals; static size_t cap=1<<20,cnt=0;
static void*xa(size_t n){void*p=aligned_alloc(64,(n+63)&~(size_t)63);if(!p){fprintf(stderr,"memory\n");exit(3);}return p;}
static inline size_t slot(u64 k){size_t h=(k*0x9E3779B97F4A7C15ull)>>24;h&=cap-1;while(keys[h]&&keys[h]!=k)h=(h+1)&(cap-1);return h;}
static void grow(void){u64*ok=keys;V*ov=vals;size_t oc=cap;cap*=2;keys=xa(cap*8);memset(keys,0,cap*8);vals=xa(cap*sizeof(V));
  for(size_t i=0;i<oc;i++)if(ok[i]){size_t h=slot(ok[i]);keys[h]=ok[i];vals[h]=ov[i];}free(ok);free(ov);}
static inline u32 dn(u32 a,u32 b){return (u64)a*b>>30;}
static inline u32 upm(u32 a,u32 b){return ((u64)a*b+ONE-1)>>30;}
static inline void rev(V*x){for(int i=0;i<K/2;i++){u32 a=x->v[i];x->v[i]=x->v[K-1-i];x->v[K-1-i]=a;}}
/* c[0..3]: left rows with 1..4 open labels, c[4..7]: right rows; nl,nr: side still needs a witness;
   r: labels left; g: cap on the multiplicity (g = G: none).  returns 0 if the state is impossible */
static int eval(const u8*c0,int nl,int nr,int r,int g,V*out){
  u8 c[8];memcpy(c,c0,8);
  if(!nl)memset(c,0,4);if(!nr)memset(c+4,0,4);
  int SL=c[0]+2*c[1]+3*c[2]+4*c[3],SR=c[4]+2*c[5]+3*c[6]+4*c[7],S=SL+SR;
  if((nl&&!SL)||(nr&&!SR)){memset(out,0,sizeof(V));return 1;}
  if(!nl&&!nr){for(int i=0;i<K;i++)out->v[i]=ONE;return 1;}
  if(g<G&&S>g*r)return 0;
  int sw=memcmp(c+4,c,4)>0;                      /* reverse the order of the times */
  if(sw){u8 d[4];memcpy(d,c,4);memcpy(c,c+4,4);memcpy(c+4,d,4);int x=nl;nl=nr;nr=x;x=SL;SL=SR;SR=x;}
  V pr;                                          /* full splitting */
  {const V*a=&none[0][1][c[0]],*b=&none[0][2][c[1]],*e=&none[0][3][c[2]],*f=&none[0][4][c[3]];
   const V*A=&none[1][1][c[4]],*B=&none[1][2][c[5]],*E=&none[1][3][c[6]],*F=&none[1][4][c[7]];
   for(int i=0;i<K;i++){u32 x=nl?ONE-dn(dn(a->v[i],b->v[i]),dn(e->v[i],f->v[i])):ONE,y=nr?ONE-dn(dn(A->v[i],B->v[i]),dn(E->v[i],F->v[i])):ONE;pr.v[i]=upm(x,y);}}
  if(S<=r||r<=0){if(sw)rev(&pr);*out=pr;return 1;}
  u64 key=0;for(int i=0;i<8;i++)key=key<<6|c[i];key=key<<1|nl;key=key<<1|nr;key=key<<6|r;key=key<<3|g;
  size_t h=slot(key);if(keys[h]){*out=vals[h];if(sw)rev(out);return 1;}
  V res;memset(&res,0,sizeof res);
  int jm=(S+r-1)/r;if(jm<2)jm=2;if(jm>G)jm=G;
  int t[9];t[8]=SL;for(int i=0;i<8;i++)t[i]=c[i]*(i%4+1);
  for(int j=jm;j<=g;j++){
    int f=j<G?S-(j-1)*r:0;if(f<0)f=0;            /* at least f labels have multiplicity j */
    V mx[19];memset(mx,0,sizeof mx);
    int p[8],left[9],i=0,rr=j<G?r-1:r;left[0]=j;p[0]=-1;
    while(i>=0){
      p[i]++;if(p[i]>c[i]||p[i]>left[i]){i--;continue;}
      left[i+1]=left[i]-p[i];
      if(i<7){i++;p[i]=-1;continue;}
      if(left[8])continue;
      u8 e[8],o[8];
      for(int q=0;q<4;q++){int a=c[q]-p[q],b=c[4+q]-p[4+q];
        e[q]=a+(q<3?p[q+1]:0);e[4+q]=b;o[q]=a;o[4+q]=b+(q<3?p[5+q]:0);}
      V A,B;
      if(!eval(e,nl&&!p[0],nr,rr,j,&A)||!eval(o,nl,nr&&!p[4],rr,j,&B))continue;
      V s;for(int q=0;q<K;q++)s.v[q]=((u64)tu[q]*A.v[q]+(u64)ou[q]*B.v[q]+ONE-1)>>30;
      for(int q=0;q<K;q++)mx[18].v[q]=s.v[q]>mx[18].v[q]?s.v[q]:mx[18].v[q];
      if(f){int m8=p[0]+p[1]+p[2]+p[3];for(int d=0;d<9;d++){int m=d<8?p[d]:m8;
        if(m*f<=t[d])for(int q=0;q<K;q++)mx[2*d].v[q]=s.v[q]>mx[2*d].v[q]?s.v[q]:mx[2*d].v[q];
        if((j-m)*f<=S-t[d])for(int q=0;q<K;q++)mx[2*d+1].v[q]=s.v[q]>mx[2*d+1].v[q]?s.v[q]:mx[2*d+1].v[q];}}
    }
    if(f)for(int d=0;d<18;d++)for(int q=0;q<K;q++)mx[18].v[q]=mx[d].v[q]<mx[18].v[q]?mx[d].v[q]:mx[18].v[q];
    for(int q=0;q<K;q++)res.v[q]=mx[18].v[q]>res.v[q]?mx[18].v[q]:res.v[q];
  }
  for(int q=0;q<K;q++)res.v[q]=res.v[q]<pr.v[q]?res.v[q]:pr.v[q];
  if(cnt*3>cap*2)grow();
  h=slot(key);keys[h]=key;vals[h]=res;cnt++;*out=res;if(sw)rev(out);return 1;}
int main(int ac,char**av){
  if(ac<4||ac>3+K)return 2;
  int n=atoi(av[1]),k=ac-3,pos[K];G=atoi(av[2]);u64 D=1000000000000ull,t[K];
  if(n<4||n>63||G<2||G>7)return 2;
  for(int i=0;i<K;i++)t[i]=D/2;
  for(int i=0;i<k;i++){pos[i]=i<k/2?i:(k%2&&i==k/2)?7:K-k+i;t[pos[i]]=strtoull(av[3+i],0,10);}
  for(int i=0;i<K;i++)if(t[i]==0||t[i]>=D||t[i]+t[K-1-i]!=D)return 2;
  for(int i=0;i<K;i++){tu[i]=((unsigned __int128)t[i]*ONE+D-1)/D;ou[i]=((unsigned __int128)(D-t[i])*ONE+D-1)/D;}
  for(int s=0;s<2;s++)for(int i=0;i<K;i++){u32 x=s?ou[i]:tu[i],p=ONE;for(int j=1;j<5;j++){p=upm(p,x);u32 q=ONE;for(int y=0;y<64;y++){none[s][j][y].v[i]=q;q=dn(q,ONE-p);}}}
  keys=xa(cap*8);memset(keys,0,cap*8);vals=xa(cap*sizeof(V));
  int l,r;while(scanf("%d %d",&l,&r)==2){if(l<0||r<0||l+r<1||l>63||r>63)return 2;u8 c[8]={0,0,0,l,0,0,0,r};V o;
    if(!eval(c,l>0,r>0,n,G,&o))return 4;
    printf("%d %d",l,r);for(int i=0;i<k;i++)printf(" %u",o.v[pos[i]]);printf("\n");fflush(stdout);fprintf(stderr,"%d %d states %zu\n",l,r,cnt);}
  return 0;}

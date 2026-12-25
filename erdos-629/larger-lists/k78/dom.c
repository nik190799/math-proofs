/* One-sided recursion (Section 7 of ../note.md) for rows of length M, table over a domain of states (Lemma 11).
   dom NMIN NMAX G Q B t1 .. tK  (denominator 10^12, K <= KM): for n = NMIN..NMAX, q = 0..Q prints  n q and K upper bounds (scale 2^30)
   for the probability that one of q M-sets on n colours lies in E, where each colour is in E independently with probability t_i.
   Integers only, rounded up.  State: c[i] rows with i+1 open colours, at most r open colours, cap g on the degrees (g = G: none).
   Domain: sum c[i] <= Q and sum c[i] 2^(M-1-i) <= B.  A state outside loses its shortest rows until it is inside; by Harris
   Pr[none of the rows] >= Pr[none of the rest] * prod (1 - t^length) over the rows taken away.
   Step (iv) with the sets D that are intervals of row lengths.  States are ranked lexicographically and treated in the order of S. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#ifndef M
#define M 7
#endif
#ifndef KM
#define KM 16
#endif
#define ONE (1u<<30)
#ifdef ALLD
#define ND ((1<<M)-1)
#else
#define ND (M*(M+1)/2)
#endif
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned char u8;
typedef struct{u32 v[KM];} __attribute__((aligned(64))) V;
static u32 tu[KM],ou[KM],om[M][KM]; static V none[M+1][64]; static int G,Q,B; static u32 NS;
static void*xa(size_t n){void*p=aligned_alloc(64,(n+63)&~(size_t)63);if(!p){fprintf(stderr,"memory\n");exit(3);}return p;}
static inline u32 dn(u32 a,u32 b){return (u64)a*b>>30;}
static inline u32 upm(u32 a,u32 b){return ((u64)a*b+ONE-1)>>30;}
typedef struct{int j,so,ro;int8_t p[M],e[M];u8 s[ND];}Pat;      /* p: rows met of each length; e: change of c if the colour is in E; so: places of the rows met */
static Pat*pat[8];static int np[8];static int DD[ND];                 /* sets of row lengths, as bit masks */
static void mkpat(int j){int c=0;pat[j]=xa(sizeof(Pat)*4000);int p[M],tot=1;for(int i=0;i<M;i++)tot*=j+1;
  for(int x=0;x<tot;x++){int y=x,s=0;for(int i=0;i<M;i++){p[i]=y%(j+1);y/=j+1;s+=p[i];}if(s!=j)continue;
    Pat*P=&pat[j][c++];P->j=j;P->so=0;for(int i=0;i<M;i++){P->p[i]=p[i];P->so+=p[i]*(i+1);P->e[i]=(i<M-1?p[i+1]:0)-p[i];}
    for(int d=0;d<ND;d++){int z=0;for(int i=0;i<M;i++)if(DD[d]>>i&1)z+=p[i];P->s[d]=z;}}
  np[j]=c;}
/* cnt[i][q][b]: number of (c_i..c_{M-1}) with sum <= q, weight <= b;  off[i][q][b][c] = sum over c' < c of cnt[i+1][q-c'][b-c'w_i] */
static u32*cnt[M+1],*off[M]; static int W[M];
#define CN(i,q,b) cnt[i][(q)*(B+1)+(b)]
#define OF(i,q,b,c) off[i][((q)*(B+1)+(b))*(Q+2)+(c)]
static inline u32 rank(const int*c){int q=Q,b=B;u32 x=0;for(int i=0;i<M-1;i++){x+=OF(i,q,b,c[i]);q-=c[i];b-=c[i]*W[i];}return x+c[M-1];}
/* index of the domain state below c; the lengths of the rows taken away go to rem */
static inline u32 inside(int*c,int*rem,int*nr){int q=0,b=0;*nr=0;for(int i=0;i<M;i++){q+=c[i];b+=c[i]*W[i];}
  for(int i=0;(q>Q||b>B);){if(!c[i]){i++;continue;}c[i]--;q--;b-=W[i];rem[(*nr)++]=i;}
  return rank(c);}
static inline void get(V*o,const V*tab,u32 x,int g,const int*rem,int nr){
  const V*a=tab+(size_t)x*(G-1)+(g-2);if(!nr){*o=*a;return;}
  u32 z[KM];for(int i=0;i<KM;i++)z[i]=ONE-a->v[i];
  for(int k=0;k<nr;k++)for(int i=0;i<KM;i++)z[i]=dn(z[i],om[rem[k]][i]);
  for(int i=0;i<KM;i++)o->v[i]=ONE-z[i];}
static inline int okk(int S,int R,int L,int r,int g){if(!S)return 1;if(L>r)return 0;int h=g<G&&g<R?g:R;return S<=h*r;}
int main(int ac,char**av){
  int k=ac-6;if(k<1||k>KM)return 2;
  int N0=atoi(av[1]),N=atoi(av[2]);G=atoi(av[3]);Q=atoi(av[4]);B=atoi(av[5]);u64 DE=1000000000000ull;
  if(N0<M||N<N0||N>200||G<2||G>7||Q<1||Q>60||B<Q||B>2000)return 2;
  for(int i=0;i<KM;i++){u64 t=strtoull(av[6+(i<k?i:0)],0,10);if(t==0||t>=DE)return 2;
    tu[i]=((unsigned __int128)t*ONE+DE-1)/DE;ou[i]=((unsigned __int128)(DE-t)*ONE+DE-1)/DE;
    u32 p=ONE;for(int j=1;j<=M;j++){p=upm(p,tu[i]);om[j-1][i]=ONE-p;u32 q=ONE;for(int y=0;y<64;y++){none[j][y].v[i]=q;q=dn(q,ONE-p);}}}
  
#ifdef ALLD
  for(int d=0;d<ND;d++)DD[d]=d+1;
#else
  {int d=0;for(int a=0;a<M;a++)for(int b=a;b<M;b++)DD[d++]=(2<<b)-(1<<a);}
#endif
  for(int j=2;j<=G;j++)mkpat(j);
  size_t pl=(size_t)(Q+1)*(B+1);
  for(int i=0;i<=M;i++){cnt[i]=xa(pl*4);if(i<M){W[i]=1<<(M-1-i);off[i]=xa(pl*(Q+2)*4);}}
  for(size_t a=0;a<pl;a++)cnt[M][a]=1;
  for(int i=M-1;i>=0;i--)for(int q=0;q<=Q;q++)for(int b=0;b<=B;b++){u64 s=0;int c=0;
    for(;c<=q&&c*W[i]<=b;c++){OF(i,q,b,c)=s;s+=CN(i+1,q-c,b-c*W[i]);}
    if(s>4000000000u)return 4;for(int e=c;e<=Q+1;e++)OF(i,q,b,e)=s;CN(i,q,b)=s;}
  NS=CN(0,Q,B);u8*CC=xa((size_t)NS*M);int16_t*Su=xa((size_t)NS*2);int c[M];
  int mS=Q*M;u32*at=xa((mS+2)*4),*ord=xa((size_t)NS*4);memset(at,0,(mS+2)*4);
  {memset(c,0,sizeof c);for(u32 x=0;x<NS;x++){if(rank(c)!=x)return 5;int S=0;for(int i=0;i<M;i++){CC[(size_t)x*M+i]=c[i];S+=c[i]*(i+1);}Su[x]=S;at[S+1]++;
     /* next in lexicographic order */
     int q=0,b=0;for(int i=0;i<M;i++){q+=c[i];b+=c[i]*W[i];}
     int i=M-1;while(i>=0){if(q+1<=Q&&b+W[i]<=B){c[i]++;break;}q-=c[i];b-=c[i]*W[i];c[i]=0;i--;}
     if(i<0&&x+1!=NS)return 5;}}
  for(int s=0;s<=mS;s++)at[s+1]+=at[s];
  {u32*z=xa((mS+2)*4);memcpy(z,at,(mS+2)*4);for(u32 x=0;x<NS;x++)ord[z[Su[x]]++]=x;free(z);}
  size_t sz=(size_t)NS*(G-1)*sizeof(V);V*old=xa(sz),*cur=xa(sz);fprintf(stderr,"states %u, %.2f GB\n",NS,2*sz/1e9);
  #pragma omp parallel for schedule(static)
  for(u32 x=0;x<NS;x++){memset(old+(size_t)x*(G-1),0,(G-1)*sizeof(V));memset(cur+(size_t)x*(G-1),0,(G-1)*sizeof(V));}
  for(int r=1;r<=N;r++){
   for(int S=0;S<=mS;S++){u32 lo=at[S],hi=at[S+1];           /* a new state with the same r has a smaller S */
    #pragma omp parallel for schedule(dynamic,256) if(hi-lo>512)
    for(u32 xi=lo;xi<hi;xi++){u32 x=ord[xi];
      V*o=cur+(size_t)x*(G-1);const u8*c=CC+(size_t)x*M;int L=0,R=0;for(int i=0;i<M;i++){R+=c[i];if(c[i])L=i+1;}
      if(!S||L>r){memset(o,0,(G-1)*sizeof(V));continue;}
      V pr;for(int i=0;i<KM;i++)pr.v[i]=ONE;for(int j=0;j<M;j++)if(c[j])for(int i=0;i<KM;i++)pr.v[i]=dn(pr.v[i],none[j+1][c[j]].v[i]);
      for(int i=0;i<KM;i++)pr.v[i]=ONE-pr.v[i];
      if(S<=r){for(int g=0;g<G-1;g++)o[g]=pr;continue;}
      int jm=(S+r-1)/r;if(jm<2)jm=2;if(jm>G)jm=G;
      V res;memset(&res,0,sizeof res);for(int g=2;g<jm;g++)o[g-2]=res;
      int T[ND];for(int d=0;d<ND;d++){T[d]=0;for(int i=0;i<M;i++)if(DD[d]>>i&1)T[d]+=c[i]*(i+1);}
      for(int j=jm;j<=G;j++){
        int f=j<G?S-(j-1)*r:0,rr=j<G?r-1:r;if(f<0)f=0;const V*from=j<G?old:cur;
        int act[ND],lim[ND],na=0;if(f)for(int d=0;d<ND;d++)if(T[d]/f<j){act[na]=d;lim[na++]=T[d]/f;}   /* the other sets exclude no pattern */
        V mx[ND],all;memset(&all,0,sizeof all);memset(mx,0,na*sizeof(V));
        for(int a=0;a<np[j];a++){const Pat*p=&pat[j][a];
          int bad=0;for(int i=0;i<M;i++)bad|=p->p[i]>c[i];if(bad)continue;
          int co[M],ce[M],Lo=0,Le=0,ro[96],re[96],no,ne;for(int i=0;i<M;i++){co[i]=c[i]-p->p[i];ce[i]=c[i]+p->e[i];if(co[i])Lo=i+1;if(ce[i])Le=i+1;}
          if(!okk(S-p->so,R-j,Lo,rr,j))continue;
          int one=p->p[0]>0;if(!one&&!okk(S-j,R,Le,rr,j))continue;
          V A,Bv,w;u32 xo=inside(co,ro,&no);get(&Bv,from,xo,j,ro,no);
          if(!one){u32 xe=inside(ce,re,&ne);get(&A,from,xe,j,re,ne);for(int i=0;i<KM;i++)w.v[i]=((u64)tu[i]*A.v[i]+(u64)ou[i]*Bv.v[i]+ONE-1)>>30;}
          else for(int i=0;i<KM;i++)w.v[i]=((u64)tu[i]*ONE+(u64)ou[i]*Bv.v[i]+ONE-1)>>30;
          for(int i=0;i<KM;i++)all.v[i]=w.v[i]>all.v[i]?w.v[i]:all.v[i];
          for(int d=0;d<na;d++)if(p->s[act[d]]<=lim[d])for(int i=0;i<KM;i++)mx[d].v[i]=w.v[i]>mx[d].v[i]?w.v[i]:mx[d].v[i];
        }
        for(int d=0;d<na;d++)for(int i=0;i<KM;i++)all.v[i]=mx[d].v[i]<all.v[i]?mx[d].v[i]:all.v[i];
        for(int i=0;i<KM;i++)res.v[i]=all.v[i]>res.v[i]?all.v[i]:res.v[i];
        for(int i=0;i<KM;i++)o[j-2].v[i]=res.v[i]<pr.v[i]?res.v[i]:pr.v[i];
      }}}
    if(r>=N0)for(int q=0;q<=Q;q++){int c[M]={0};c[M-1]=q;V*o=cur+(size_t)rank(c)*(G-1)+(G-2);
      printf("%d %d",r,q);for(int i=0;i<k;i++)printf(" %u",okk(q*M,q,M,r,G)?o->v[i]:ONE);printf("\n");}
    fflush(stdout);fprintf(stderr,"colours %d\n",r);V*z=old;old=cur;cur=z;}
  return 0;}

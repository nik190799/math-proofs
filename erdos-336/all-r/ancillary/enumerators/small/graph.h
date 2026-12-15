/* FIN graph code: profile b[1..r], 0 = absent. H(P) on [1,r]. */
#include <stdint.h>
static int R;
static inline uint32_t rng(int lo,int hi){ if(hi<lo) return 0; return ((hi>=31?0xffffffffu:((1u<<(hi+1))-1u)) & ~((1u<<lo)-1u)); }
/* fast connectivity: pair edges by shifts + derived top-edge extras */
static int conn_fast(const int *b){
  int r=R; uint32_t full=rng(1,r), M[40]; int ds[40], nd=0; int ex1[40],ex2[40],ne=0;
  for(int d=1;d<=r;d++) if(b[d]){ int lo=b[d],hi=r-d; if(lo<=hi){M[nd]=rng(lo,hi);ds[nd++]=d;}
    if(b[d]>=2){ int s1=b[d]-1,s2=s1+d; if(s2<=r){ int d1=r+1-s1,d2=r+1-s2;
        if(d1<=r && d2>=1 && b[d1] && b[d1]<=s1 && b[d2] && b[d2]<=s2){ex1[ne]=s1;ex2[ne++]=s2;} } } }
  uint32_t S=2u;
  for(;;){ uint32_t T=S;
    for(int k=0;k<nd;k++){ uint32_t m=M[k]; T|=((S&m)<<ds[k])|((S>>ds[k])&m); }
    for(int k=0;k<ne;k++) if((T>>ex1[k]|T>>ex2[k])&1u) T|=(1u<<ex1[k])|(1u<<ex2[k]);
    if(T==S) break; S=T; }
  return S==full;
}
/* slow connectivity straight from the definition (union-find) */
static int pairP(const int *b,int x,int y){ int d=y-x; if(d<1||d>R||!b[d]) return 0; return x>=b[d] && y<=R+1; }
static int uf[64]; static int fnd(int x){ while(uf[x]!=x) x=uf[x]=uf[uf[x]]; return x; }
static int conn_slow(const int *b){
  int r=R; for(int i=1;i<=r;i++) uf[i]=i;
  for(int x=1;x<=r;x++) for(int y=x+1;y<=r;y++){
    int e = pairP(b,x,y) || (pairP(b,x,r+1)&&pairP(b,y,r+1)&&pairP(b,x+1,y+1));
    if(e) uf[fnd(x)]=fnd(y); }
  for(int i=2;i<=r;i++) if(fnd(i)!=fnd(1)) return 0; return 1;
}
static int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }

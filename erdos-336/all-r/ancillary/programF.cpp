// emit a checkable certificate for TS1(r).  usage: programF r > cert_r.txt
// Lines:  "N b_1 .. b_d"      : prefix (0 = difference absent); even with b_e = 1 for all e > d the profile is not 1-bad.
//         "R b_1 .. b_d | k_1 .. k_d" : the multiset with k_e copies of {b_e, b_e+e} has an r-run with top <= T-1.
//         "X b_1 .. b_r"      : full profile that is run-free and 1-bad (TS1 fails there; only r <= 5).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 M; typedef uint64_t u64;
static int r,T,K; static M FULL;
static bool P[40][40]; static unsigned succm[40];
static void build(const vector<int>& b){ memset(P,0,sizeof P); for(int d=1;d<=r;d++) if(b[d]>0) for(int i=b[d];i<=r+1-d;i++) P[i][i+d]=1;
  for(int h=1;h<=r;h++){ unsigned S=0; if(h<r) S|=1u<<(h+1); for(int s=1;s<=h;s++) if(P[s][h+1]) S|=1u<<s; succm[h]=S; } }
static unsigned prune(unsigned Lam){ bool ch=true; while(ch){ ch=false;
  for(int h=1;h<=r;h++) if(Lam>>h&1){ if(!(succm[h]&Lam)){Lam&=~(1u<<h);ch=true;} }
  for(int h=1;h<=r;h++) if(Lam>>h&1){ bool any=false; for(int g=1;g<=r;g++) if((Lam>>g&1)&&(succm[g]>>h&1)){any=true;break;} if(!any){Lam&=~(1u<<h);ch=true;} } }
  return Lam; }
static int par[40]; static int fnd(int x){ while(par[x]!=x){par[x]=par[par[x]];x=par[x];} return x; }
static bool bad(const vector<int>& b){ build(b); unsigned Lam=prune(((1u<<(r+1))-1)&~1u); if(!(Lam>>1&1)) return false;
  for(int h=1;h<=r;h++)par[h]=h;
  for(int h=1;h<=r;h++) if(Lam>>h&1){ unsigned S=succm[h]&Lam; for(int s1=1;s1<=r;s1++) if(S>>s1&1) for(int s2=s1+1;s2<=r;s2++) if(S>>s2&1){
     int t[3]={s1+1,s2+1,h+2}; bool ok=true; for(int a=0;a<3;a++)for(int c=a+1;c<3;c++){int i=t[a],j=t[c]; if(i>j)swap(i,j); if(i!=j&&j<=r+1&&!P[i][j])ok=false;}
     if(ok) par[fnd(s1)]=fnd(s2);} }
  unsigned C=0; for(int h=1;h<=r;h++) if((Lam>>h&1)&&fnd(h)==fnd(1)) C|=1u<<h; C=prune(C); return C>>1&1; }
static const size_t CAP=1u<<24; static M* tab; static uint32_t* stamp; static uint32_t cur=0;
static inline int ins(M m){ u64 h=((u64)m*0x9E3779B97F4A7C15ULL) ^ ((u64)(m>>64)*0xC2B2AE3D27D4EB4FULL); size_t i=(h>>20)&(CAP-1);
  while(stamp[i]==cur){ if(tab[i]==m) return 0; i=(i+1)&(CAP-1);} tab[i]=m; stamp[i]=cur; return 1;}
static inline bool hasrun(M m){ M w=m; int have=1; while(have<r){ int t=min(have,r-have); w&=(w>>t); have+=t; } return w!=0; }
static vector<vector<M>> Rs; static vector<vector<int>> Par; static vector<size_t> Head; static vector<int> kw;
// trace multiplicities: element index i at level d
static void trace(int d,long i){ while(d>=1){ while(i>=(long)Head[d]){ kw[d]++; i=Par[d][i-Head[d]]; if(i==-1) return; } d--; } }
// returns -2 ok; otherwise index of parent (or -1) whose sum with g has a run -> kw filled
static bool extend(int d,int v){ const vector<M>& R=Rs[d-1]; vector<M>& out=Rs[d]; out=R; Par[d].clear(); Head[d]=R.size(); cur++; for(M m:R) ins(m);
  size_t head=out.size(); M g=(((M)1<<v)|((M)1<<(v+d)))&FULL; if(!g) return true;
  auto add=[&](M s,long p)->int{ s&=FULL; if(s&&ins(s)){ if(hasrun(s)){ fill(kw.begin(),kw.end(),0); kw[d]=1; if(p>=0) trace(d,p); return -1;} out.push_back(s); Par[d].push_back((int)p); } return 0; };
  if(add(g,-1)<0) return false;
  for(size_t i=0;i<head;i++){ M m=R[i]; if(add((m<<v)|(m<<(v+d)),i)<0) return false; }
  for(size_t i=head;i<out.size();i++){ M m=out[i]; if(add((m<<v)|(m<<(v+d)),i)<0) return false; }
  return true; }
static long long nint=0,nR=0,nN=0,nX=0;
static void rec(int d, vector<int>& b){
  if(d>r){ if(bad(b)){ nX++; printf("X"); for(int e=1;e<=r;e++) printf(" %d",b[e]); puts(""); } else { nN++; printf("N"); for(int e=1;e<=r;e++) printf(" %d",b[e]); puts(""); } return; }
  { vector<int> c=b; for(int e=d;e<=r;e++) c[e]=1; if(!bad(c)){ nN++; printf("N"); for(int e=1;e<d;e++) printf(" %d",b[e]); puts(""); return; } }
  nint++; b[d]=0; Rs[d]=Rs[d-1]; Head[d]=Rs[d].size(); Par[d].clear(); rec(d+1,b);
  for(int v=r+1-d; v>=1; v--){ b[d]=v; if(!extend(d,v)){ nR++; printf("R"); for(int e=1;e<=d;e++) printf(" %d",b[e]); printf(" |"); for(int e=1;e<=d;e++) printf(" %d",kw[e]); puts(""); break; } rec(d+1,b); }
  b[d]=0; }
int main(int argc,char**argv){ r=atoi(argv[1]); T=r*(r+4)/3; K=T; if(K>127){puts("too big");return 1;} FULL=((((M)1)<<K)-1)&~(M)1;
  tab=(M*)malloc(CAP*sizeof(M)); stamp=(uint32_t*)calloc(CAP,4); Rs.assign(r+2,{}); Par.assign(r+2,{}); Head.assign(r+2,0); kw.assign(r+2,0); vector<int> b(r+2,0); rec(1,b);
  fprintf(stderr,"r %d T %d internal %lld R %lld N %lld X %lld\n",r,T,nint,nR,nN,nX); }

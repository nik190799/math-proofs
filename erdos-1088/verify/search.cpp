// search.cpp. usage: search LIST n mode args   (LIST: one pattern per line, 15 hex digits, position = order)
//  search LIST n run OUTDIR PIECE LIM NWORKERIDX   pieces with flock, resume
//  search LIST n samp STEP OFFSET LIM CAP          every STEP-th position with its true tail list
//  search LIST n one POS LIM [show]                single position
//  search LIST n order OUT ROUND                   adaptive order: smallest number of columns first, recomputed every ROUND deletions
// result(p) = does a colouring of K_n exist that contains pattern p and whose sixes all lie in LIST[p..end] ?
#include <bits/stdc++.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32; typedef unsigned char uc;
static inline int ix(int i,int j){return i<j?j*(j-1)/2+i:i*(i-1)/2+j;}
static vector<array<uc,15>> pat; static int N,n;static vector<int> grp;
static inline u64 rg(const uc*c,int q){uc m[16];memset(m,255,16);int k=0;u64 r=0;for(int e=0;e<q;e++){if(m[c[e]]==255)m[c[e]]=k++;r=r<<4|m[c[e]];}return r;}
static uc PM[720][15];
// ---- tables: labelled five -> small hash code(4 colours)+1 <<16 | mask of 5th colour
static vector<u64> FK; static vector<int> FI; static const u32 FM=(1u<<18)-1; static vector<u32> OFF,SZ; static vector<u32> T; static vector<vector<u32>> dummy;
static inline u32 fh(u64 k){return (u32)((k*0x9E3779B97F4A7C15ull)>>46)&FM;}
static inline int five(u64 k){u32 i=fh(k);while(FI[i]>=0){if(FK[i]==k)return FI[i];i=(i+1)&FM;}return -1;}
static inline u32 ch(u32 c){return (c*0x9E3779B1u)>>15;}
static inline u32* slot(int f,u32 code){u32 s=SZ[f];u32*b=&T[OFF[f]];u32 i=ch(code)&s;while(b[i]){if((b[i]>>16)==code+1)return b+i;i=(i+1)&s;}return nullptr;}
static void build(int from){vector<u64> A;A.reserve((size_t)(N-from)*720);for(int p=from;p<N;p++){size_t s=A.size();for(int q=0;q<720;q++){uc c[15];for(int e=0;e<15;e++)c[e]=pat[p][PM[q][e]];A.push_back(rg(c,15));}sort(A.begin()+s,A.end());A.erase(unique(A.begin()+s,A.end()),A.end());}
 sort(A.begin(),A.end());A.erase(unique(A.begin(),A.end()),A.end());
 FK.assign(FM+1,0);FI.assign(FM+1,-1);OFF.clear();SZ.clear();T.clear();size_t i=0;
 while(i<A.size()){u64 f=A[i]>>20;size_t j=i;int g=0;u64 last=~0ull;while(j<A.size()&&(A[j]>>20)==f){if((A[j]>>4)!=last){g++;last=A[j]>>4;}j++;}
  u32 s=4;while(s<g*3u/2+1)s*=2;int id=OFF.size();OFF.push_back(T.size());SZ.push_back(s-1);T.resize(T.size()+s,0);u32 h=fh(f);while(FI[h]>=0)h=(h+1)&FM;FI[h]=id;FK[h]=f;
  u32*b=&T[OFF[id]];for(size_t x=i;x<j;x++){u32 code=A[x]>>4&0xffff;u32 y=ch(code)&(s-1);while(b[y]&&(b[y]>>16)!=code+1)y=(y+1)&(s-1);b[y]=(code+1)<<16|(b[y]&0xffff)|1u<<(A[x]&15);}i=j;}
 fprintf(stderr,"tail %d labelled sixes %zu labelled fives %zu table %zu\n",N-from,A.size(),OFF.size(),T.size());}
static void del(int p){for(int q=0;q<720;q++){uc c[15];for(int e=0;e<15;e++)c[e]=pat[p][PM[q][e]];u64 k=rg(c,15);u32*s=slot(five(k>>20),k>>4&0xffff);*s&=~(1u<<(k&15));}}
static int OPTMAX=getenv("OPTMAX")?atoi(getenv("OPTMAX")):4000,THR=getenv("THR")?atoi(getenv("THR")):0,THR2=getenv("THR2")?atoi(getenv("THR2")):3;
// ---- search
struct Col{uc c[13];uc nw;int b;};
struct Q5{const u32*t;u32 s;uc q[4];uc k5;uc inv[10];u64 pal;uc nm[64];};
static vector<array<uc,4>> QD[14];static vector<u32> QM[14]; static uc D[14][14]; static long nodes[15],looks; static int maxm; static double tlim; static bool stop; static long tick,small;
static double cpu(){timespec t;clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t);return t.tv_sec+1e-9*t.tv_nsec;}
struct Ctx{int m,k;const Col*u;vector<Q5> q;bool dead;
 void set(int m_,int k_,const Col&U){m=m_;k=k_;u=&U;dead=false;int nq=QD[m].size();if((int)q.size()<nq)q.resize(nq);for(int i=0;i<nq;i++)q[i].t=nullptr;nn0=m>6?(m-1)*(m-2)*(m-3)/6:nq;}
 int nn0;
 bool fill(Q5&z,int h){auto&a=QD[m][h];const Col&U=*u;uc c[10]={D[a[0]][a[1]],D[a[0]][a[2]],D[a[1]][a[2]],D[a[0]][a[3]],D[a[1]][a[3]],D[a[2]][a[3]],U.c[a[0]],U.c[a[1]],U.c[a[2]],U.c[a[3]]};
  memset(z.nm,255,64);z.k5=0;z.pal=0;u64 r=0;for(int e=0;e<10;e++){if(z.nm[c[e]]==255){z.inv[z.k5]=c[e];z.nm[c[e]]=z.k5++;z.pal|=1ull<<c[e];}r=r<<4|z.nm[c[e]];}
  int f=five(r);if(f<0){dead=true;return false;}z.t=&T[OFF[f]];z.s=SZ[f];z.q[0]=a[0];z.q[1]=a[1];z.q[2]=a[2];z.q[3]=a[3];return true;}
 // quads of the m points whose highest private colour of v is number z (positions in 'must', none in 'not'); w = concrete colours of v
 inline u64 mask(const uc*w,u64 al,u32 must,u32 no,int lo,int nq){const u32*qm=QM[m].data();
  if(dead)return 0;for(int h=lo;h<nq;h++){u32 y0=qm[h];if((y0&no)||(must&&!(y0&must)))continue;Q5&z=q[h];if(!z.t&&!fill(z,h))return 0;uc x[4]={w[z.q[0]],w[z.q[1]],w[z.q[2]],w[z.q[3]]};uc nn=z.k5;u32 code=0;uc ne[4];u64 pal=z.pal;for(int i=0;i<4;i++){uc y=z.nm[x[i]];if(y==255){y=nn;ne[nn-z.k5]=x[i];z.nm[x[i]]=nn++;pal|=1ull<<x[i];}code=code<<4|y;}
   for(int i=z.k5;i<nn;i++)z.nm[ne[i-z.k5]]=255;looks++;
   u32 i=ch(code)&z.s,g;while((g=z.t[i])&&(g>>16)!=code+1)i=(i+1)&z.s;g&=0xffff;if(!g)return 0;
   u64 r=(g>>nn&1)?~pal:0;g&=(1u<<nn)-1;while(g){int b=__builtin_ctz(g);g&=g-1;r|=1ull<<(b<z.k5?z.inv[b]:ne[b-z.k5]);}
   al&=r;if(!al)return 0;}
  return al;}
 // all options of (u,v); cb(w, x, number of fresh colours beyond u's) returns true to stop
 u32 pm[14],later[14],chm[14];
 template<class F> bool opts(const Col&v,F&&cb){uc w[14];for(int i=0;i<v.nw;i++)pm[i]=0;for(int x=0;x<m;x++){w[x]=v.c[x];if(v.c[x]>=k&&v.c[x]-k<v.nw)pm[v.c[x]-k]|=1u<<x;}
  // a private colour of v may be the edge to its last placed point only: then pm is still non-empty, since every private colour occurs in v.c
  u32 all=0;for(int i=v.nw-1;i>=0;i--){later[i]=all;all|=pm[i];}
  u64 al=mask(w,~0ull,0,all,0,nn0);if(!al)return false;for(int i=0;i<v.nw;i++)chm[i]=~0u;oldq=nn0<(int)QD[m].size();return go(v,cb,w,0,0,0,al);}
 bool oldq;
 template<class F> bool go(const Col&v,F&cb,uc*w,int z,u32 used,int fr,u64 al){int B=k+u->nw;
  if(z==v.nw){int tot=B+fr;if(tot>=62){fprintf(stderr,"palette overflow\n");exit(9);}al&=(2ull<<tot)-1;if(al&&oldq)al=mask(w,al,0,0,nn0,QD[m].size());while(al){int x=__builtin_ctzll(al);al&=al-1;if(cb(w,x,max(tot,x+1)-B))return true;}return false;}
  for(int y=0;y<=u->nw;y++){if(!(chm[z]>>y&1)||(y<u->nw&&(used>>y&1)))continue;int c=y<u->nw?k+y:B+fr;for(u32 t=pm[z];t;t&=t-1)w[__builtin_ctz(t)]=c;u64 a2=mask(w,al,pm[z],later[z],0,nn0);if(a2&&go(v,cb,w,z+1,y<u->nw?used|1u<<y:used,fr+(y==u->nw),a2))return true;}
  return false;}
};
static Ctx CX[14],CY[14]; static uc FD[14][14];
struct BM{int K,w;vector<u64> a;void init(int k){K=k;w=(k+63)/64;a.assign((size_t)K*w,0);}u64*r(int i){return &a[(size_t)i*w];}bool g(int i,int j){return r(i)[j>>6]>>(j&63)&1;}void st(int i,int j){r(i)[j>>6]|=1ull<<(j&63);}void cl(int i,int j){r(i)[j>>6]&=~(1ull<<(j&63));}};
static inline int pcn(const u64*a,const u64*b,int w){int s=0;for(int i=0;i<w;i++)s+=__builtin_popcountll(a[i]&b[i]);return s;}
static void expand(int m,int k,const Col&U,const vector<Col>&W,const vector<int>&nb,vector<Col>&Z){Ctx&C=CY[m];C.set(m,k,U);for(int j:nb)C.opts(W[j],[&](uc*w,int x,int nf){Col z;memcpy(z.c,w,m);z.c[m]=x;z.nw=nf;z.b=j;Z.push_back(z);return false;});}
// weights: wt[v] = upper bound for the number of new points that can have column v at the same time (1 if v is not joined to itself)
struct Wt{vector<int> w;vector<u64> L;void init(int K){w.assign(K,1);L.assign((K+63)/64,0);}void set(int i,int x){w[i]=x;if(x>1)L[i>>6]|=1ull<<(i&63);else L[i>>6]&=~(1ull<<(i&63));}};
static inline int extra(const u64*a,const u64*b,const Wt&W,int w){int s=0;for(int i=0;i<w;i++){u64 t=a[i]&b[i]&W.L[i];while(t){s+=W.w[i*64+__builtin_ctzll(t)]-1;t&=t-1;}}return s;}
// weighted degree of v in S: how many further points can stand beside one point of column v (the diagonal bit is set exactly for wt>1, it counts wt-1)
static inline int wdeg(BM&G,int v,const u64*S,const Wt&W){return pcn(G.r(v),S,G.w)+extra(G.r(v),S,W,G.w)-(W.w[v]>1&&(S[v>>6]>>(v&63)&1)?1:0);}
// can the set S carry 'need' points ? greedy independent classes, each counts its largest weight
static bool colours(BM&G,const u64*S,const Wt&W,int need){static thread_local vector<u64> un,q;un.assign(S,S+G.w);q.resize(G.w);int c=0;if(need<=0)return true;while(1){bool any=false;for(int i=0;i<G.w;i++){q[i]=un[i];any|=un[i]!=0;}if(!any)return false;int mx=1;
  for(int i=0;i<G.w;i++)while(q[i]){int b=__builtin_ctzll(q[i]);int v=i*64+b;mx=max(mx,W.w[v]);un[i]&=~(1ull<<b);q[i]&=~(1ull<<b);u64*r=G.r(v);for(int j=i;j<G.w;j++)q[j]&=~r[j];}
  c+=mx;if(c>=need)return true;}}
static void core(BM&G,vector<u64>&S,const Wt&W,int need){bool ch=need>0;while(ch){ch=false;for(int i=0;i<G.w;i++){u64 t=S[i];while(t){int b=__builtin_ctzll(t);t&=t-1;int v=i*64+b;if(wdeg(G,v,S.data(),W)<need){S[i]&=~(1ull<<b);ch=true;}}}}}
// removes edges that cannot lie in a set of R points (common neighbourhood, the two columns themselves included with weight-1, cannot carry R-2); false if nothing is left
static bool thin(BM&G,vector<u64>&in,const Wt&W,int R,int rounds){static thread_local vector<u64> S;S.resize(G.w);bool ch=true;
 while(1){core(G,in,W,R-1);if(!colours(G,in.data(),W,R))return false;if(!ch||rounds--<=0||R<3)return true;ch=false;
  for(int i=0;i<G.K;i++)if(in[i>>6]>>(i&63)&1){u64*r=G.r(i);for(int x=i>>6;x<G.w;x++){u64 t=r[x]&in[x];if(x==i>>6)t&=~((2ull<<(i&63))-1);while(t){int j=x*64+__builtin_ctzll(t);t&=t-1;if(!G.g(i,j))continue;int s=0;u64*q=G.r(j);for(int y=0;y<G.w;y++)s+=__builtin_popcountll(S[y]=r[y]&q[y]&in[y]);
     bool keep=W.w[i]>1||W.w[j]>1||s+extra(S.data(),S.data(),W,G.w)>=R-2&&colours(G,S.data(),W,R-2);if(!keep){G.cl(i,j);G.cl(j,i);ch=true;}}}}}}
static void add(int p){for(int q=0;q<720;q++){uc c[15];for(int e=0;e<15;e++)c[e]=pat[p][PM[q][e]];u64 k=rg(c,15);*slot(five(k>>20),k>>4&0xffff)|=1u<<(k&15);}}
// ---- stored options of a pair of columns (u,v): which private colours agree, and the colour of the edge uv
struct Opt{u64 mt;int x;}; // nibble i of mt = private index of v equal to private colour i of u (15 none); x: 0..63 palette, 64+i private i of u, 128+j private j of v only, 255 new; -1 end of list
struct View{uc mu[14],mv[14];int x;};
static View view(const Opt&o,int nu,int nv,bool flip){View z;memset(z.mu,15,28);z.x=o.x;if(!flip){for(int i=0;i<nu;i++){int j=o.mt>>(4*i)&15;z.mu[i]=j;if(j<15)z.mv[j]=i;}return z;}
 for(int i=0;i<nv;i++){int j=o.mt>>(4*i)&15;z.mv[i]=j;if(j<15)z.mu[j]=i;}
 if(o.x>=64&&o.x<128){int i=o.x-64;z.x=z.mv[i]<15?64+z.mv[i]:128+i;}else if(o.x>=128&&o.x<255)z.x=64+(o.x-128);return z;}
struct Node{BM G;Wt W1;int m,k;const vector<Col>*W;bool has=false;vector<u32> idx;vector<Opt> pool;
 u32 ref(int i,int j){return idx[(size_t)i*G.K+j];}};
static void record(Node&P,const Ctx&C,int i,int j,const uc*w,int x){const Col&v=(*P.W)[j];int B=C.k+C.u->nw;Opt o;o.mt=~0ull;o.x=x<C.k?x:x<B?64+x-C.k:255;if(v.nw>14||C.u->nw>14){fprintf(stderr,"too many private colours\n");exit(9);}
 for(int q=0;q<v.nw;q++){int c=w[__builtin_ctz(C.pm[q])];if(c<B)o.mt=(o.mt&~(15ull<<(4*(c-C.k))))|(u64)q<<(4*(c-C.k));else if(c==x)o.x=128+q;}P.pool.push_back(o);}
// child columns z1 (context C, from parent column b1) and z2 (from b2): only options that restrict to a stored parent option; old quads need no test
template<class F> static bool optsP(Ctx&C,const Col&a,const Col&v,Node&P,const uc*na,const uc*nv,F&&cb){
 u32 r=P.ref(a.b,v.b);if(!r)return false;bool flip=r>>31;const Opt*o=&P.pool[(r&0x7fffffff)-1];const Col&A=(*P.W)[a.b],&V=(*P.W)[v.b];int m=C.m,k=C.k;uc w[14];
 for(int i=0;i<v.nw;i++)C.pm[i]=0;for(int x=0;x<m;x++){w[x]=v.c[x];if(v.c[x]>=k)C.pm[v.c[x]-k]|=1u<<x;}u32 all=0;for(int i=v.nw-1;i>=0;i--){C.later[i]=all;all|=C.pm[i];}
 u64 base=C.mask(w,~0ull,0,all,0,C.nn0);if(!base)return false;C.oldq=false;
 u64 pa=(1ull<<P.k)-1;for(int i=0;i<A.nw;i++)pa|=1ull<<na[i];u32 own=0;for(int i=0;i<A.nw;i++)if(na[i]>=k)own|=1u<<(na[i]-k); // private colours of z1 that come from b1
 u32 free1=((1u<<a.nw)-1)&~own,fresh=1u<<a.nw;
 for(;o->x!=-1;o++){View z=view(*o,A.nw,V.nw,flip);bool ok=true;u32 un1=0;for(int i=0;i<A.nw&&ok;i++){int j=z.mu[i];if(j<15){if((na[i]<k||nv[j]<k)&&na[i]!=nv[j])ok=false;}else{if(na[i]>=k)un1|=1u<<(na[i]-k);else for(int q=0;q<V.nw;q++)if(nv[q]==na[i])ok=false;}}
  if(!ok)continue;for(int i=0;i<v.nw;i++)C.chm[i]=free1|un1|fresh; // colours of z2 that come only from the last edge
  for(int j=0;j<V.nw;j++)if(nv[j]>=k)C.chm[nv[j]-k]=z.mv[j]<15?1u<<(na[z.mv[j]]-k):free1|fresh;
  u64 al=base;if(z.x<64)al&=1ull<<z.x;else if(z.x<128)al&=1ull<<na[z.x-64];else if(z.x==255)al&=~pa;
  if(!al)continue;auto cb2=[&](uc*ww,int x,int nf){int xx=z.x;if(xx>=128){if(xx<255){int j=xx-128;int c=nv[j]<k?nv[j]:ww[__builtin_ctz(C.pm[nv[j]-k])];if(c!=x)return false;}
     else for(int j=0;j<V.nw;j++){int c=nv[j]<k?nv[j]:ww[__builtin_ctz(C.pm[nv[j]-k])];if(c==x)return false;}}return (bool)cb(ww,x,nf);};
  if(C.go(v,cb2,w,0,0,0,al))return true;}
 return false;}
static void expandN(Node&P,int bx,const vector<int>&nb,vector<Col>&Z){int m=P.m,k=P.k;const Col&U=(*P.W)[bx];for(int j:nb){u32 r=P.ref(bx,j);if(!r)continue;const Col&V=(*P.W)[j];for(const Opt*o=&P.pool[(r&0x7fffffff)-1];o->x!=-1;o++){View z=view(*o,U.nw,V.nw,r>>31);
   int nm[14],B=k+U.nw,fr=0;for(int q=0;q<V.nw;q++)nm[q]=z.mv[q]<15?k+z.mv[q]:B+fr++;Col c;for(int x=0;x<m;x++)c.c[x]=V.c[x]<k?V.c[x]:nm[V.c[x]-k];c.c[m]=z.x<64?z.x:z.x<128?k+z.x-64:z.x<255?nm[z.x-128]:B+fr++;c.nw=fr;c.b=j;Z.push_back(c);}}}
static bool solve(int m,int k,vector<Col>&W,int R,Node*PN){nodes[m]++;if(m>maxm)maxm=m;if(R==0){memcpy(FD,D,sizeof D);return true;}if(W.empty())return false;
 if(R==1){memcpy(FD,D,sizeof D);for(int x=0;x<m;x++)FD[x][m]=FD[m][x]=W[0].c[x];return true;}
 int K=W.size();Node ME;BM&G=ME.G;BM*PG=PN?&PN->G:nullptr;ME.m=m;ME.k=k;ME.W=&W;G.init(K);int w=G.w;vector<u64> in(w,0);for(int i=0;i<K;i++)in[i>>6]|=1ull<<(i&63);vector<char> done(K,0);
 if(PG){ // potential graph from the parent
  // columns sorted by b: fill row per parent index
  vector<int> st(PG->K+1,0);for(auto&c:W)st[c.b+1]++;for(int i=0;i<PG->K;i++)st[i+1]+=st[i];
  for(int i=0;i<K;i++){u64*r=PG->r(W[i].b);if(i&&W[i].b==W[i-1].b){memcpy(G.r(i),G.r(i-1),w*8);continue;}for(int x=0;x<PG->w;x++){u64 t=r[x];while(t){int b=x*64+__builtin_ctzll(t);t&=t-1;for(int j=st[b];j<st[b+1];j++)G.st(i,j);}}}
 }else for(int i=0;i<K;i++)for(int x=0;x<w;x++)G.r(i)[x]=in[x];
 // loops are treated as possible (optimistic) until tested
 Wt&L=ME.W1;L.init(K);int need=R-1;for(int i=0;i<K;i++)L.set(i,PN?min(R,PN->W1.w[W[i].b]):R); // optimistic until tested
 if(PG){if(!thin(G,in,L,R,THR))return false;for(int i=0;i<K;i++)for(int x=0;x<w;x++)G.r(i)[x]&=in[x];}
 vector<int> deg(K),stack;for(int i=0;i<K;i++)deg[i]=wdeg(G,i,in.data(),L);
 bool par=PN&&PN->has;ME.has=R>2&&K<=OPTMAX;if(ME.has)ME.idx.assign((size_t)K*K,0);vector<array<uc,14>> names;
 if(par){names.resize(K);for(int i=0;i<K;i++){const Col&V=(*PN->W)[W[i].b];for(int x=0;x<m-1;x++)if(V.c[x]>=PN->k)names[i][V.c[x]-PN->k]=W[i].c[x];}}
 Ctx&C=CX[m];
 auto test=[&](int b,int j)->bool{size_t s=ME.pool.size();auto cb=[&](uc*w,int x,int){if(!ME.has)return true;record(ME,C,b,j,w,x);return false;};
  bool r=par?optsP(C,W[b],W[j],*PN,names[b].data(),names[j].data(),cb):C.opts(W[j],cb);if(!ME.has)return r;if(ME.pool.size()==s)return false;Opt e;e.mt=0;e.x=-1;ME.pool.push_back(e);if(ME.pool.size()>1u<<30){fprintf(stderr,"pool\n");exit(9);}
  ME.idx[(size_t)j*K+b]=(u32)(s+1)|1u<<31;ME.idx[(size_t)b*K+j]=s+1;return true;};
 auto isin=[&](int i){return in[i>>6]>>(i&63)&1;};
 auto kill=[&](int i){if(!isin(i))return;in[i>>6]&=~(1ull<<(i&63));stack.push_back(i);while(!stack.empty()){int v=stack.back();stack.pop_back();u64*r=G.r(v);for(int x=0;x<w;x++){u64 t=r[x]&in[x];while(t){int y=x*64+__builtin_ctzll(t);t&=t-1;if((deg[y]-=L.w[v])<need){in[y>>6]&=~(1ull<<(y&63));stack.push_back(y);}}}}};
 auto weight=[&](int b,int x){int d=L.w[b]-x;if(!d)return;L.set(b,x);u64*r=G.r(b);vector<int> low;for(int y=0;y<w;y++){u64 t=r[y]&in[y];while(t){int j=y*64+__builtin_ctzll(t);t&=t-1;if((deg[j]-=d)<need)low.push_back(j);}}if(x==1)G.cl(b,b);for(int j:low)kill(j);};
 for(int i=0;i<K;i++)if(isin(i)&&deg[i]<need)kill(i);
 // columns joined to themselves first: exact test, then bound of the multiplicity by a small search over copies of this column alone
 vector<char> tested(K,0);
 for(int b=0;b<K;b++)if(isin(b)&&L.w[b]>1){if((++tick&63)==0&&cpu()>tlim){stop=true;return false;}C.set(m,k,W[b]);if(!test(b,b)){weight(b,1);continue;}
  if(ME.has&&L.w[b]>2&&m<=7){vector<Col> Z;expandN(ME,b,vector<int>(1,b),Z);for(int x=0;x<m;x++)D[x][m]=D[m][x]=W[b].c[x];int t=2;long keep[15];memcpy(keep,nodes,sizeof keep);int km=maxm;while(t<L.w[b]&&solve(m+1,k+W[b].nw,Z,t,&ME)){t++;}if(stop)return false;maxm=km;long s=0;for(int i=0;i<15;i++){s+=nodes[i]-keep[i];nodes[i]=keep[i];}small+=s;weight(b,t);}}
 while(1){int b=-1;for(int i=0;i<K;i++)if(isin(i)&&!done[i]&&(b<0||deg[i]<deg[b]))b=i;if(b<0)break;
  if((++tick&63)==0&&cpu()>tlim){stop=true;return false;}
  done[b]=1;C.set(m,k,W[b]);u64*r=G.r(b);bool dead=false;for(int x=0;x<w&&!dead;x++){u64 t=r[x]&in[x];while(t){int j=x*64+__builtin_ctzll(t);t&=t-1;if(j==b||done[j]||!isin(j))continue;
    if(!test(b,j)){G.cl(b,j);G.cl(j,b);if((deg[j]-=L.w[b])<need)kill(j);if(isin(b)&&(deg[b]-=L.w[j])<need)kill(b);if(!isin(b)){dead=true;break;}}}}}
 vector<u64> S(w);vector<Col> Z;vector<int> nb;
 bool first=true;while(1){if(!thin(G,in,L,R,first?THR2:0))return false;first=false;
  int bx=-1,bd=1<<30;for(int i=0;i<K;i++)if(isin(i)){int d=wdeg(G,i,in.data(),L);if(d<bd){bd=d;bx=i;}}
  for(int x=0;x<w;x++)S[x]=G.r(bx)[x]&in[x];core(G,S,L,R-2);
  if(colours(G,S.data(),L,R-1)){nb.clear();for(int i=0;i<K;i++)if(S[i>>6]>>(i&63)&1)nb.push_back(i);Z.clear();
   for(int x=0;x<m;x++)D[x][m]=D[m][x]=W[bx].c[x];if(ME.has)expandN(ME,bx,nb,Z);else expand(m,k,W[bx],W,nb,Z);if(solve(m+1,k+W[bx].nw,Z,R-1,&ME))return true;if(stop)return false;}
  in[bx>>6]&=~(1ull<<(bx&63));L.set(bx,1);}
}
static int columns(int p,vector<Col>&Z){int k0=0;for(int j=1;j<6;j++)for(int i=0;i<j;i++){D[i][j]=D[j][i]=pat[p][ix(i,j)];}
 int k5=0;for(int e=0;e<10;e++)k5=max(k5,pat[p][e]+1);for(int e=0;e<15;e++)k0=max(k0,pat[p][e]+1); // pattern is a restricted growth string: colours of the first five are 0..k5-1
 u64 f=0;for(int e=0;e<10;e++)f=f<<4|pat[p][e];int id=five(f);Z.clear();if(id<0)return k0;Col U;for(int i=0;i<5;i++)U.c[i]=D[i][5];U.nw=k0-k5;vector<Col> W;vector<int> nb;
 for(u32 i=0;i<=SZ[id];i++){u32 g=T[OFF[id]+i];if(!(g&0xffff))continue;u32 c=(g>>16)-1;for(int b=0;b<16;b++)if(g>>b&1){Col z;for(int x=0;x<4;x++)z.c[x]=c>>(4*(3-x))&15;z.c[4]=b;int mx=k5-1;for(int x=0;x<5;x++)mx=max(mx,(int)z.c[x]);z.nw=mx+1-k5;nb.push_back(W.size());W.push_back(z);}}
 expand(5,k5,U,W,nb,Z);sort(Z.begin(),Z.end(),[](const Col&a,const Col&b){return memcmp(a.c,b.c,6)<0;});for(size_t i=0;i<Z.size();i++)Z[i].b=i;return k0;}
struct Res{char v;size_t K;long nd,lk;int mx;double t;long n7,n8;};
static set<string> FILT,SKIP;
static Res doit(int p,double lim){Res r;double t0=cpu();vector<Col> W;for(auto&x:nodes)x=0;looks=0;maxm=0;stop=false;tlim=t0+lim;int k0=columns(p,W);if(FILT.size()){size_t hit=0;vector<Col> Y;for(auto&z:W){string s;for(int i=0;i<6;i++)s+="0123456789abcdefghijklmnop"[z.c[i]];if(FILT.count(s)){Y.push_back(z);hit++;}}if(hit!=FILT.size()-1){fprintf(stderr,"filter: %zu of %zu columns found\n",hit,FILT.size()-1);exit(6);}for(size_t i=0;i<Y.size();i++)Y[i].b=i;W=Y;}r.K=W.size();bool f=solve(6,k0,W,n-6,nullptr);r.v=f?'O':stop?'L':'C';r.nd=0;for(long x:nodes)r.nd+=x;r.lk=looks;r.mx=maxm;r.t=cpu()-t0;r.n7=nodes[7];r.n8=nodes[8];return r;}
static string S(int p){string s;for(uc c:pat[p])s+="0123456789abcdef"[c];return s;}
static u64 fnv(const string&s,u64 h){for(uc c:s){h^=c;h*=1099511628211ull;}return h;}
static string found(){string s;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int c=FD[i][j];s+=(char)(c<10?'0'+c:c<36?'a'+c-10:'A'+c-36);}return s;}
int main(int c,char**a){ifstream f(a[1]);n=atoi(a[2]);string mode=a[3],l;if(!f){fprintf(stderr,"cannot read %s\n",a[1]);return 4;}while(getline(f,l)){{bool ok=l.size()==15||(l.size()>16&&l[15]==' '&&l.find_first_not_of("0123456789",16)==string::npos);int mx=-1;for(int i=0;ok&&i<15;i++){int d=l[i]>='0'&&l[i]<='9'?l[i]-'0':l[i]>='a'&&l[i]<='e'?l[i]-'a'+10:99;if(d>mx+1)ok=0;else mx=max(mx,d);}if(!ok){fprintf(stderr,"bad line %zu: %s\n",pat.size()+1,l.c_str());return 4;}}grp.push_back(l.size()>16?atoi(l.c_str()+16):0);l=l.substr(0,15);array<uc,15>p;for(int i=0;i<15;i++)p[i]=l[i]<='9'?l[i]-'0':l[i]-'a'+10;uc t[15];memcpy(t,p.data(),15);u64 r=rg(t,15);for(int i=0;i<15;i++)p[i]=r>>(4*(14-i))&15;pat.push_back(p);}
 N=pat.size();int v[6]={0,1,2,3,4,5},q=0;do{for(int j=1;j<6;j++)for(int i=0;i<j;i++)PM[q][ix(i,j)]=ix(v[i],v[j]);q++;}while(next_permutation(v,v+6));
 for(int m=5;m<14;m++){for(int d=3;d<m;d++)for(int z=2;z<d;z++)for(int y=1;y<z;y++)for(int x=0;x<y;x++)QD[m].push_back({(uc)x,(uc)y,(uc)z,(uc)d});reverse(QD[m].begin(),QD[m].end());for(auto&t:QD[m])QM[m].push_back(1u<<t[0]|1u<<t[1]|1u<<t[2]|1u<<t[3]);}
 u64 ho=14695981039346656037ull,hl=ho;{vector<string> s;for(int p=0;p<N;p++){s.push_back(S(p));ho=fnv(s.back()+"\n",ho);}sort(s.begin(),s.end());if(unique(s.begin(),s.end())!=s.end()){fprintf(stderr,"duplicate pattern in list\n");return 2;}s.clear();for(int p=0;p<N;p++)s.push_back(S(p));sort(s.begin(),s.end());for(auto&x:s)hl=fnv(x+"\n",hl);}
 fprintf(stderr,"N %d n %d list-hash %016llx order-hash %016llx\n",N,n,hl,ho);
 auto line=[&](FILE*o,int p,const Res&r){fprintf(o,"%d %s %c K %zu nodes %ld n7 %ld n8 %ld looks %ld depth %d t %.3f",p,S(p).c_str(),r.v,r.K,r.nd,r.n7,r.n8,r.lk,r.mx,r.t);if(r.v=='O')fprintf(o," %s",found().c_str());fprintf(o,"\n");};
 if(getenv("FILT")&&mode!="one"){fprintf(stderr,"FILT only with mode one\n");return 5;}
 if(getenv("FILT")){ifstream g(getenv("FILT"));if(!g){fprintf(stderr,"no filter file\n");return 5;}string z;FILT.insert("none");while(g>>z&&z!="END")FILT.insert(z);if(z!="END"){fprintf(stderr,"filter file has no END\n");return 5;}}
 if(getenv("SKIP")){ifstream g(getenv("SKIP"));if(!g){fprintf(stderr,"no skip file\n");return 5;}string z;while(g>>z)SKIP.insert(z);}   // positions left to sevens.py: printed with letter S (not closed)
 if(mode=="cols"){int p=atoi(a[4]);build(p);vector<Col> W;columns(p,W);for(auto&z:W){string s=S(p);for(int i=0;i<6;i++)s+="0123456789abcdefghijklmnop"[z.c[i]];printf("%s\n",s.c_str());}}
 else if(mode=="one"){printf("# list %016llx order %016llx N %d n %d%s\n",hl,ho,N,n,getenv("FILT")?" filter":"");int p=atoi(a[4]);build(p);line(stdout,p,doit(p,atof(a[5])));}
 else if(mode=="samp"){int st=atoi(a[4]),of=atoi(a[5]);double lim=atof(a[6]),cap=atof(a[7]);build(0);int cur=0;double tot=0;int cnt=0,cl=0;double t0=cpu();for(int p=of;p<N&&cpu()-t0<cap;p+=st){while(cur<p)del(cur++);Res r=doit(p,lim);line(stdout,p,r);fflush(stdout);tot+=r.t;cnt++;cl+=r.v=='C';}printf("SAMPLE %d closed %d mean %.4f total est %.2f h\n",cnt,cl,tot/cnt,tot/cnt*N/3600);}
 else if(mode=="probe"){int p0=atoi(a[4]),st=atoi(a[5]);double lim=atof(a[6]);build(p0);for(int p=p0+st/2;p<N;p+=st){Res r=doit(p,lim);line(stdout,p,r);fflush(stdout);}}
 else if(mode=="order"){ // LIST lines may carry a group number after the pattern: groups in increasing order, inside a group fewest columns first, recomputed every ROUND deletions
  int rd=atoi(a[5]);build(0);ofstream o(a[4]);vector<int> K(N);vector<Col>W;for(int g=0;g<=*max_element(grp.begin(),grp.end());g++){vector<int> left;for(int p=0;p<N;p++)if(grp[p]==g)left.push_back(p);
   while(left.size()){for(int p:left){columns(p,W);K[p]=W.size();}stable_sort(left.begin(),left.end(),[&](int x,int y){return K[x]<K[y];});size_t z=0;while(z<left.size()&&((int)z<rd||K[left[z]]<12))z++;for(size_t i=0;i<z;i++){o<<S(left[i])<<"\n";del(left[i]);}left.erase(left.begin(),left.begin()+z);if(K[0]>=0&&cpu()>0)fprintf(stderr,"group %d left %zu %.0fs\n",g,left.size(),cpu());}}}
 else if(mode=="run"){string dir=a[4];int P=atoi(a[5]);double lim=atof(a[6]);mkdir(dir.c_str(),0755);mkdir((dir+"/lock").c_str(),0755);char h[200];snprintf(h,200,"# list %016llx order %016llx N %d n %d piece %d",hl,ho,N,n,P);
  string hf=dir+"/HEAD";{ifstream z(hf);string s;if(getline(z,s)){if(s!=h){fprintf(stderr,"directory belongs to another list/order/piece\n%s\n%s\n",s.c_str(),h);return 3;}}else{string tn=hf+"."+to_string(getpid());{ofstream o(tn);o<<h<<"\n";}rename(tn.c_str(),hf.c_str());}}
  int cur=-1,np=(N+P-1)/P;bool down=c>7&&string(a[7])=="down";int from=c>8?atoi(a[8]):0;for(int bb=0;bb<np;bb++){int b=down?np-1-bb:bb;if(b*P<from)continue;char nm[32];snprintf(nm,32,"p%05d",b);string rf=dir+"/"+nm+".txt",lf=dir+"/lock/"+nm;struct stat st;if(!stat(rf.c_str(),&st)&&st.st_size>0)continue;int fd=open(lf.c_str(),O_CREAT|O_RDWR,0644);if(flock(fd,LOCK_EX|LOCK_NB)){close(fd);continue;}if(!stat(rf.c_str(),&st)&&st.st_size>0){close(fd);continue;}
   int s=b*P,e=min(N,s+P);if(cur<0){cur=0;build(0);}while(cur<s)del(cur++);while(cur>s)add(--cur);string tn=rf+".tmp";FILE*o=fopen(tn.c_str(),"w");fprintf(o,"%s lim %g\n",h,lim);int bad=0;double tt=0;
   for(int p=s;p<e;p++){while(cur<p)del(cur++);Res r;if(SKIP.count(S(p))){r=Res();r.v='S';r.K=0;r.nd=r.n7=r.n8=r.lk=r.mx=0;r.t=0;}else r=doit(p,lim);line(o,p,r);tt+=r.t;if(r.v!='C'){bad++;FILE*g=fopen((dir+"/LEFT.txt").c_str(),"a");line(g,p,r);fclose(g);}}
   fprintf(o,"END %d positions, not closed %d, %.1fs\n",e-s,bad,tt);fflush(o);fsync(fileno(o));fclose(o);rename(tn.c_str(),rf.c_str());close(fd);}}
}

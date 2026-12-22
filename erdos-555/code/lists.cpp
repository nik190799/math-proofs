// All 19-point graphs with at least 42 lines and no 6-cycle, built from 2-connected blocks.
//  Blk[n]  = 2-connected C6-free graphs on n points with >= T[n] lines  (K2 counts as a block)
//  Con[n]  = connected, NOT 2-connected C6-free graphs, either (<=4 leaf blocks and >=U[n] lines) or >=F[n] lines
// Blk[n]: G has a min-degree point v, d=deg v (2..5). H=G-v is connected, has <=d leaf blocks, lines >= max(T,ceil(dn/2))-d,
//   so H is in Blk[n-1] or Con[n-1]; add v to every d-set S with no path of 4 lines between two of its points.
// Con[n]: leaf block B in Blk[k] glued in one point to a connected R on n-k+1 points.
// All table inclusions are ASSERTED at run time against maxima actually found, nothing about maxima is assumed.
// nauty is used for canonical forms and orbits only.
// usage: lists MODE N outprefix ; MODE 0 = every graph (control, small N), 1 = the thresholds needed for 19 points, N = 19
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <algorithm>
#include <ctime>
extern "C"{
#include "nauty.h"
}
using namespace std; typedef unsigned u; typedef array<unsigned long long,3> Key;
struct G{int n; u a[20];};
static long ncalls=0;
static Key canon(const G&g,int*orbOut=0){ static DEFAULTOPTIONS_GRAPH(o); o.getcanon=TRUE; statsblk st; graph h[20],c[20]; int lab[20],ptn[20],orb[20];
  for(int i=0;i<g.n;i++){h[i]=0; for(int j=0;j<g.n;j++) if(g.a[i]>>j&1) h[i]|=bit[j];}
  densenauty(h,lab,ptn,orb,&o,&st,1,g.n,c); ncalls++;
  if(orbOut) memcpy(orbOut,orb,sizeof(int)*g.n);
  Key k={0,0,0}; int p=0; for(int i=1;i<g.n;i++)for(int j=0;j<i;j++,p++) if(c[i]&bit[j]) k[p>>6]|=1ULL<<(p&63); return k;}
static G unkey(const Key&k,int n){G g; g.n=n; memset(g.a,0,sizeof g.a); int p=0; for(int i=1;i<n;i++)for(int j=0;j<i;j++,p++) if(k[p>>6]>>(p&63)&1){g.a[i]|=1u<<j;g.a[j]|=1u<<i;} return g;}
static int lines(const Key&k){return __builtin_popcountll(k[0])+__builtin_popcountll(k[1])+__builtin_popcountll(k[2]);}
static u comp(const G&g,u alive){ u s=alive&-alive,f=s; while(f){u nx=0; while(f){int i=__builtin_ctz(f);f&=f-1;nx|=g.a[i];} f=nx&alive&~s; s|=f;} return s;}
static u cutpts(const G&g){u all=(1u<<g.n)-1,c=0; for(int v=0;v<g.n;v++){u al=all&~(1u<<v); if(al&&comp(g,al)!=al)c|=1u<<v;} return c;}
// leaf blocks = components K of G-cutset touching exactly one cut point ; plus K2-type handled since pendant point is such a component
static int leaves(const G&g,u cut){ if(!cut) return 1; u rest=((1u<<g.n)-1)&~cut; int L=0; while(rest){u k=comp(g,rest); rest&=~k; u nb=0; for(u t=k;t;t&=t-1) nb|=g.a[__builtin_ctz(t)]; if(__builtin_popcount(nb&cut)==1)L++;} return L;}
// w[i] = points joined to i by a path with exactly 4 lines (5 different points)
static void p4(const G&g,u*w){ int n=g.n; memset(w,0,sizeof(u)*20);
  for(int m=0;m<n;m++) for(u A=g.a[m];A;A&=A-1){int a=__builtin_ctz(A); for(u B=A&(A-1);B;B&=B-1){int b=__builtin_ctz(B);
    // x-a-m-b-y
    u X=g.a[a]&~(1u<<m|1u<<b), Y=g.a[b]&~(1u<<m|1u<<a);
    for(u x=X;x;x&=x-1){int i=__builtin_ctz(x); u y=Y&~(1u<<i); w[i]|=y; for(u z=y;z;z&=z-1) w[__builtin_ctz(z)]|=1u<<i;}}}}
static vector<Key> Blk[21],Con[21]; int T[21],U[21],F[21],mxB[21],mxC[21],N,MODE; 
static void uniq(vector<Key>&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
static void need(bool ok,const char*s,int a,int b,int c){ if(!ok){printf("ASSERT FAILED %s %d %d %d\n",s,a,b,c); exit(1);} }
static size_t lim=2000000; 
static void push(vector<Key>&v,const Key&k){v.push_back(k); if(v.size()>=lim){uniq(v); if(v.size()>lim/2) lim*=2;}}
static void ext(const G&h,int e,int n,vector<Key>&out){
  u w[20]; p4(h,w); u cut=cutpts(h); int L=leaves(h,cut); int dg[20],md=99; for(int i=0;i<h.n;i++){dg[i]=__builtin_popcount(h.a[i]); md=min(md,dg[i]);}
  for(int d=2;d<=5&&d<=md+1;d++){ if(d<L||e+d<T[n]) continue;
    u must=0; for(int i=0;i<h.n;i++) if(dg[i]<d) must|=1u<<i; if(__builtin_popcount(must)>d) continue;
    u ok=(1u<<h.n)-1; bool bad=false; for(u t=must;t;t&=t-1){int i=__builtin_ctz(t); if(w[i]&must) bad=true; ok&=~w[i];} if(bad) continue;
    ok&=~must; 
    // recursive choice
    struct R{static void go(const G&h,const u*w,u S,u ok,int left,vector<Key>&out){
      if(!left){ G g=h; g.n++; g.a[h.n]=S; for(u t=S;t;t&=t-1) g.a[__builtin_ctz(t)]|=1u<<h.n; if(cutpts(g)) return; push(out,canon(g)); return;}
      while(ok){int i=__builtin_ctz(ok); ok&=ok-1; go(h,w,S|1u<<i,ok&~w[i],left-1,out);} }};
    R::go(h,w,must,ok,d-__builtin_popcount(must),out);
  }}
static void glue(int n){ // Con[n]
  vector<Key>&out=Con[n]; int need0=min(U[n],F[n]);
  for(int k=2;k<n;k++){ int r=n-k+1; 
    // completeness of the ingredients
    int mR=max(mxB[r],mxC[r]);
    need(need0-mxB[k]>=min(U[r],F[r])||min(U[r],F[r])<=r-1,"R threshold",n,k,need0);
    need(U[n]-mxB[k]>=U[r]||U[r]<=r-1,"U closure",n,k,U[n]); need(F[n]-mxB[k]>=F[r]||F[r]<=r-1,"F closure",n,k,F[n]);
    need(need0-mxB[k]>=T[r]||T[r]<=r,"block R threshold",n,k,need0);
    need(need0-mR>=T[k]||T[k]<=k,"leaf block threshold",n,k,need0);
    vector<pair<G,u>> bs; for(auto&q:Blk[k]){G b=unkey(q,k); int o[20]; canon(b,o); u rep=0; for(int i=0;i<k;i++) if(o[i]==i) rep|=1u<<i; bs.push_back({b,rep});}
    for(int src=0;src<2;src++) for(auto&q:(src?Con[r]:Blk[r])){ int er=lines(q); if(er+mxB[k]<need0) continue; G g=unkey(q,r); int o[20]; canon(g,o);
      for(size_t bi=0;bi<bs.size();bi++){ int e=er+lines(Blk[k][bi]); if(e<need0) continue; const G&b=bs[bi].first;
        for(int x=0;x<r;x++) if(o[x]==x) for(u t=bs[bi].second;t;t&=t-1){int y=__builtin_ctz(t); G h=g; h.n=n; for(int i=r;i<n;i++) h.a[i]=0;
          int mp[20],c=r; for(int i=0;i<k;i++) mp[i]=(i==y)?x:c++; for(int i=0;i<k;i++)for(int j=0;j<k;j++) if(b.a[i]>>j&1) h.a[mp[i]]|=1u<<mp[j];
          if(e<F[n]&&leaves(h,cutpts(h))>4) continue; push(out,canon(h)); }}}}
  uniq(out); }
int main(int c,char**v){ MODE=atoi(v[1]); N=atoi(v[2]); setvbuf(stdout,0,_IONBF,0);
  int TT[21]={0,0,1,3,4,5,6,7,8,9,10,11,18,21,24,27,30,34,38,42,48};
  // ordinary guesses for maxima, only used to choose U,F (closure is asserted afterwards with the true maxima)
  int gb[21]={0,0,1,3,6,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}; for(int k=6;k<=20;k++) gb[k]=(5*(k-1))/2;
  for(int n=0;n<=20;n++){T[n]=MODE?TT[n]:0; mxB[n]=mxC[n]=-99;}
  if(MODE){ // U from the d=2..5 step, then closed under removal of a leaf block; F from the final question
    int fin[21]; for(int n=0;n<=20;n++){U[n]=F[n]=999;fin[n]=999;} fin[18]=41;fin[19]=42;fin[20]=48;
    for(int n=3;n<=N;n++) for(int d=2;d<=5;d++) U[n-1]=min(U[n-1],max(T[n],(d*n+1)/2)-d);
    for(int n=N;n>=2;n--){F[n]=min(F[n],fin[n]); for(int k=2;k<n;k++){U[n-k+1]=min(U[n-k+1],U[n]-gb[k]);F[n-k+1]=min(F[n-k+1],F[n]-gb[k]);}}
  } else for(int n=0;n<=20;n++) U[n]=F[n]=0;
  mxC[1]=-99; Blk[2].push_back(Key{1,0,0}); mxB[2]=1; Con[1].push_back(Key{0,0,0}); 
  Con[1].clear();
  for(int n=2;n<=N;n++){ 
    if(n>2){ for(int d=2;d<=5;d++){int e=max(T[n],(d*n+1)/2)-d; need(e>=T[n-1]||T[n-1]<=n-1,"T step",n,d,e); need(e>=U[n-1]||U[n-1]<=n-2,"U step",n,d,e);}
      need(5*(n-2)>=2*max(mxB[n-1],mxC[n-1]),"d<=5",n,0,0);
      for(int src=0;src<2;src++) for(auto&q:(src?Con[n-1]:Blk[n-1])) ext(unkey(q,n-1),lines(q),n,Blk[n]);
      uniq(Blk[n]); }
    for(auto&q:Blk[n]) mxB[n]=max(mxB[n],lines(q));
    glue(n); for(auto&q:Con[n]) mxC[n]=max(mxC[n],lines(q));
    printf("n=%d T=%d U=%d F=%d blocks=%zu con=%zu maxB=%d maxC=%d nauty=%ld cpu=%.1f\n",n,T[n],U[n],F[n],Blk[n].size(),Con[n].size(),mxB[n],mxC[n],ncalls,clock()/1e6);
    long hb[200]={0},hc[200]={0}; for(auto&q:Blk[n])hb[lines(q)]++; for(auto&q:Con[n])hc[lines(q)]++;
    for(int e=0;e<200;e++) if(hb[e]||hc[e]) printf(" %d:%ld+%ld",e,hb[e],hc[e]); printf("\n");
    if(!MODE||n>=18){char fn[300]; sprintf(fn,"%s_%d.txt",v[3],n); FILE*f=fopen(fn,"w"); int lo=n==18?41:n==19?42:n==20?48:0; if(!MODE)lo=0;
      for(int s=0;s<2;s++)for(auto&q:(s?Con[n]:Blk[n])) if(lines(q)>=lo){G g=unkey(q,n); for(int i=0;i<n;i++) fprintf(f,"%u%c",g.a[i],i==n-1?'\n':' ');} fclose(f);}
  }}

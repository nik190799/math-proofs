// Placements of G disjoint from H up to Aut(H) x Aut(G), and an independent count of all labelled placements.
#pragma once
#include "split.hpp"
#define MAXN 64
extern "C"{
#include "nauty.h"
}
#include <unordered_map>
#include <unordered_set>
typedef __int128 i128;
static double ngroup; static graph ncan[64]; static int norb[64];
static void nrun(graph*g,int n,int*lab,int*ptn,bool canon){
  static DEFAULTOPTIONS_GRAPH(o);statsblk st;o.getcanon=canon;o.defaultptn=FALSE;
  densenauty(g,lab,ptn,norb,&o,&st,1,n,canon?ncan:NULL);
  ngroup=st.grpsize1;for(int i=0;i<st.grpsize2;i++)ngroup*=10;}
static void plain(const Adj&g,u32 fixedset,const int*seq,int k){ // orbits/size with seq[0..k-1] fixed pointwise
  graph a[19];int lab[19],ptn[19];for(int i=0;i<19;i++){a[i]=0;FOR(v,g.a[i])a[i]|=bit[v];}
  int n=0;for(int i=0;i<k;i++)lab[n]=seq[i],ptn[n++]=0;
  for(int v=0;v<19;v++)if(!(fixedset>>v&1))lab[n]=v,ptn[n++]=1;
  ptn[18]=0;nrun(a,19,lab,ptn,false);}
struct K2{u64 a,b;bool operator==(const K2&o)const{return a==o.a&&b==o.b;}};
struct HK{size_t operator()(const K2&k)const{return k.a^(k.b*0x9e3779b97f4a7c15ULL);}};
struct HU{size_t operator()(u32 k)const{return k*0x9e3779b97f4a7c15ULL>>7;}};
static u64 mix(u64 h,u64 x){h^=x;h*=0xff51afd7ed558ccdULL;h^=h>>32;h*=0xc4ceb9fe1a85ec53ULL;h^=h>>29;return h;}
struct Placer{
  Adj H,G;int ord[19];std::vector<int> gt[19];double autH,autG;
  std::unordered_map<u32,u32,HU> reps; int img[19];
  std::unordered_set<K2,HK> seen; std::vector<Adj> cls; i128 orbitsum; u64 leaves,nodes,cap=~0ull;/*cap: controls only*/
  void setH(const Adj&h){H=h;reps.clear();plain(H,0,NULL,0);autH=ngroup;}
  void setG(const Adj&g){G=g;u32 done=0;
    for(int k=0;k<19;k++){int b=-1,bs=-1;for(int v=0;v<19;v++)if(!(done>>v&1)){int s=PC(g.a[v]&done)*20+PC(g.a[v]);if(s>bs)bs=s,b=v;}
      plain(G,done,ord,k);if(!k)autG=ngroup;gt[k].clear();
      for(int x=0;x<19;x++)if(x!=b&&!(done>>x&1)&&norb[x]==norb[b])gt[k].push_back(x);
      ord[k]=b;done|=1u<<b;}}
  void leaf(){leaves++;
    Adj Q;memset(&Q,0,sizeof Q);for(int v=0;v<19;v++)FOR(w,G.a[v])Q.a[img[v]]|=1u<<img[w];
    graph a[38];int lab[38],ptn[38];
    for(int i=0;i<19;i++){a[i]=bit[19+i];a[19+i]=bit[i];FOR(v,H.a[i])a[i]|=bit[v];FOR(v,Q.a[i])a[19+i]|=bit[19+v];}
    for(int i=0;i<38;i++)lab[i]=i,ptn[i]=1;ptn[18]=ptn[37]=0;
    nrun(a,38,lab,ptn,true);
    K2 k={1,2};for(int i=0;i<38;i++)k.a=mix(k.a,ncan[i]),k.b=mix(k.b,ncan[i]+77);
    if(seen.insert(k).second){cls.push_back(Q);i128 pr=(i128)autH*(i128)autG,st=(i128)ngroup;if(pr%st)exit(5);orbitsum+=pr/st;}}
  void go(int k,u32 used,const u32*dom){
    if(leaves>=cap)return; if(k==19){leaf();return;} nodes++;
    auto it=reps.find(used);u32 R;
    if(it!=reps.end())R=it->second;else{int s[19];for(int i=0;i<k;i++)s[i]=img[ord[i]];plain(H,used,s,k);
      R=0;for(int v=0;v<19;v++)if(norb[v]==v)R|=1u<<v;reps[used]=R;}
    int v=ord[k];
    FOR(u,dom[v]&R&~used){img[v]=u;u32 nu=used|1u<<u,d[19];memcpy(d,dom,sizeof d);
      FOR(w,G.a[v])d[w]&=~H.a[u];
      for(int x:gt[k])d[x]&=~0u<<u<<1;
      bool ok=true;for(int i=k+1;i<19&&ok;i++)ok=(d[ord[i]]&~nu)!=0;
      if(ok)go(k+1,nu,d);}}
  void enumerate(){seen.clear();cls.clear();orbitsum=0;leaves=nodes=0;u32 d[19];
    for(int v=0;v<19;v++){d[v]=0;for(int u=0;u<19;u++)if(PC(G.a[v])+PC(H.a[u])<=18)d[v]|=1u<<u;}
    go(0,0,d);}
};
// ---- independent count: number of bijections f with f(S) disjoint from T, by dynamic programming over a frontier
struct K3{u64 a,b;bool operator==(const K3&o)const{return a==o.a&&b==o.b;}};
struct HK3{size_t operator()(const K3&k)const{return mix(k.a,k.b);}};
static u64 dpmax;
static i128 countDP(const Adj&S,const Adj&T){
  int cl[19];for(int i=0;i<19;i++){cl[i]=i;for(int j=0;j<i;j++)if((T.a[i]&~(1u<<j))==(T.a[j]&~(1u<<i))){cl[i]=cl[j];break;}}
  int ord[19];u32 done=0;
  for(int k=0;k<19;k++){int b=-1,bs=1<<30;for(int v=0;v<19;v++)if(!(done>>v&1)){u32 nd=done|1u<<v;int f=0;FOR(x,nd)if(S.a[x]&~nd)f++;
      int s=f*100-PC(S.a[v]&done)*5-PC(S.a[v]);if(s<bs)bs=s,b=v;}ord[k]=b;done|=1u<<b;}
  typedef std::unordered_map<K3,i128,HK3> M;M cur,nx;cur[{0,0}]=1;done=0;std::vector<int> fr;
  for(int k=0;k<19;k++){int v=ord[k];nx.clear();u32 nd=done|1u<<v;std::vector<int> nf;for(int x:fr)if(S.a[x]&~nd)nf.push_back(x);if(S.a[v]&~nd)nf.push_back(v);
    if(nf.size()>12){fprintf(stderr,"frontier\n");exit(3);}
    for(auto&kv:cur){u32 used=kv.first.a&((1u<<19)-1);int im[19];for(size_t i=0;i<fr.size();i++)im[fr[i]]=(i<8?kv.first.a>>(19+5*i):kv.first.b>>(5*(i-8)))&31;
      u32 ok=~used&((1u<<19)-1);for(int x:fr)if(S.a[x]>>v&1)ok&=~T.a[im[x]];
      // one representative per class of unused twins
      u32 left=ok;
      while(left){int u=__builtin_ctz(left);u32 same=0;FOR(w,left)if(cl[w]==cl[u])same|=1u<<w;left&=~same;int mult=PC(same);
        im[v]=u;
        // rename twins: frontier images first, then other used ones
        u32 us=used|1u<<u,nu=0;int cntAll[19]={0},pos[19]={0};FOR(w,us)cntAll[cl[w]]++;
        u64 a=0,b=0;int mem[19][19],mc[19]={0};for(int w=0;w<19;w++)mem[cl[w]][mc[cl[w]]++]=w;
        for(size_t i=0;i<nf.size();i++){int c=cl[im[nf[i]]];u64 w=mem[c][pos[c]++];if(i<8)a|=w<<(19+5*i);else b|=w<<(5*(i-8));}
        for(int c=0;c<19;c++)for(int t=0;t<cntAll[c];t++)nu|=1u<<mem[c][t];
        nx[{a|nu,b}]+=kv.second*mult;}
    }
    cur.swap(nx);dpmax=std::max<u64>(dpmax,cur.size());fr=nf;done=nd;}
  i128 t=0;for(auto&kv:cur)t+=kv.second;return t;}

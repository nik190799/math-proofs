// Exact two-colour split test. Given R (19 pts), decide whether R = A + D, A,D both without 6-cycle,
// |A|>=amin, A containing at least `need` (2 or 3) five-point sets carrying >=9 A-lines, pairwise sharing <=1 point.
#pragma once
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
typedef uint32_t u32; typedef uint64_t u64;
#define PC __builtin_popcount
#define FOR(b,m) for(u32 _##b=(m),b;_##b&&((b=__builtin_ctz(_##b)),1);_##b&=_##b-1)
struct Adj{u32 a[19];};
static inline int lines(const Adj&g){int s=0;for(int i=0;i<19;i++)s+=PC(g.a[i]);return s/2;}
static inline bool closes(const Adj&g,int u,int v){ // is there a path with 5 lines u..v?
  u32 uv=(1u<<u)|(1u<<v);
  FOR(a,g.a[u]&~uv) FOR(d,g.a[v]&~uv&~(1u<<a)){
    u32 B=g.a[a]&~uv&~(1u<<d), C=g.a[d]&~uv&~(1u<<a);
    if(!B||!C)continue;
    FOR(b,B) if(g.a[b]&C) return true; // b not in C-neighbour of itself: no loops, so c!=b
  }
  return false;}
static inline void put(Adj&g,int u,int v){g.a[u]|=1u<<v;g.a[v]|=1u<<u;}
static inline void del(Adj&g,int u,int v){g.a[u]&=~(1u<<v);g.a[v]&=~(1u<<u);}
struct St{Adj A,D,U;};
struct Splitter{
  int amin,dmax; u64 nodes=0,pairsN=0; Adj sol; bool found=false;
  // propagate to a fixpoint; false = contradiction
  bool prop(St&s){
    for(;;){bool ch=false;
      for(int u=0;u<19;u++) FOR(v,s.U.a[u]>>u>>1<<u<<1){
        if(closes(s.A,u,v)){ if(closes(s.D,u,v))return false; del(s.U,u,v);put(s.D,u,v);ch=true;}
        else if(closes(s.D,u,v)){del(s.U,u,v);put(s.A,u,v);ch=true;}
      }
      if(lines(s.D)>dmax)return false;
      if(!ch)return true;}}
  bool rec(St s){
    nodes++; if(!prop(s))return false;
    if(lines(s.D)==dmax){ // everything else must be A
      for(int u=0;u<19;u++) FOR(v,s.U.a[u]>>u>>1<<u<<1){if(closes(s.A,u,v))return false;put(s.A,u,v);}
      memset(&s.U,0,sizeof s.U);}
    int bu=-1,bv=-1,bs=-1;
    for(int u=0;u<19;u++) FOR(v,s.U.a[u]>>u>>1<<u<<1){
      int w=PC(s.D.a[u])+PC(s.D.a[v])+PC(s.A.a[u])+PC(s.A.a[v]); if(w>bs)bs=w,bu=u,bv=v;}
    if(bu<0){sol=s.A;found=true;return true;}
    St t=s; del(t.U,bu,bv);put(t.A,bu,bv); if(rec(t))return true;
    del(s.U,bu,bv);put(s.D,bu,bv);return rec(s);}
  struct P{u32 S;int x,y;}; // x,y = missing line (in D or absent), x<0 none
  // add piece to state; false = contradiction
  bool add(St&s,const P&p,const Adj&R){
    FOR(u,p.S) FOR(v,p.S&(~0u<<u<<1)){
      if((int)u==p.x&&(int)v==p.y){
        if(s.A.a[u]>>v&1)return false;
        if(s.U.a[u]>>v&1){if(closes(s.D,u,v))return false;del(s.U,u,v);put(s.D,u,v);}
        continue;}
      if(s.D.a[u]>>v&1)return false;
      if(s.U.a[u]>>v&1){if(closes(s.A,u,v))return false;del(s.U,u,v);put(s.A,u,v);}}
    return true;}
  std::vector<P> ps;
  void pieces(const Adj&R){
    ps.clear();
    for(int a=0;a<19;a++)for(int b=a+1;b<19;b++){int m1=!(R.a[a]>>b&1);
     for(int c=b+1;c<19;c++){int m2=m1+!(R.a[a]>>c&1)+!(R.a[b]>>c&1);if(m2>1)continue;
      for(int d=c+1;d<19;d++){u32 T=(1u<<a)|(1u<<b)|(1u<<c);int m3=m2+3-PC(R.a[d]&T);if(m3>1)continue;T|=1u<<d;
       for(int e=d+1;e<19;e++){int m4=m3+4-PC(R.a[e]&T);if(m4>1)continue;
        u32 S=T|1u<<e;
        if(m4==1){FOR(u,S)FOR(v,S&(~0u<<u<<1))if(!(R.a[u]>>v&1))ps.push_back({S,(int)u,(int)v});}
        else{ps.push_back({S,-1,-1});FOR(u,S)FOR(v,S&(~0u<<u<<1))ps.push_back({S,(int)u,(int)v});}
       }}}}}
  bool run(const Adj&R,int amin_,int need){
    amin=amin_;dmax=lines(R)-amin;found=false; if(dmax<0)return false;
    pieces(R);int n=ps.size();
    St z;memset(&z,0,sizeof z);z.U=R;
    for(int p=0;p<n;p++){
      for(int q=p+1;q<n;q++){ if(PC(ps[p].S&ps[q].S)>1)continue;
        if(need==3){bool any=false;for(int r=q+1;r<n&&!any;r++)any=PC(ps[r].S&ps[p].S)<2&&PC(ps[r].S&ps[q].S)<2;if(!any)continue;}
        St s=z; if(!add(s,ps[p],R)||!add(s,ps[q],R))continue;
        pairsN++; if(!prop(s))continue;
        if(need==2){if(rec(s))return true;continue;}
        for(int r=q+1;r<n;r++){ if(PC(ps[r].S&ps[p].S)>1||PC(ps[r].S&ps[q].S)>1)continue;
          St t=s; if(!add(t,ps[r],R))continue; if(rec(t))return true;}
      }}
    return false;}
};

// Lemma 7 and Lemma 8 (Section 4), every rounding upwards. Input lines "N n T Q"; output 1 or 2 if N points must contain a good n-set, 0 if undecided.
// Arguments: number of cells for the standard deviation, number of pairs kept.
#include <cstdio>
#include <cmath>
#include <cfenv>
#include <vector>
#include <algorithm>
using namespace std; typedef double d; typedef pair<d,d> P;
static inline d O(d x){asm volatile("":"+x"(x));return x;}
static d add(d a,d b){return O(O(a)+O(b));} static d mul(d a,d b){return O(O(a)*O(b));} static d dv(d a,d b){return O(O(a)/O(b));}
static d subl(d a,d b){return -add(b,-a);} static d mull(d a,d b){return -mul(-a,b);} static d dvl(d a,d b){return -dv(-a,b);}
bool simple(d N,int n,d kap,d b){ // Lemma 7
  for(int k=4;k<n;k++){d D=N-k+1; d R=subl(D,kap); if(R<=0)return false;
    d w=(2*b<D)?mul(b,add(D,-b)):mul(D,D)/4; d bn=dv(mul(dv(k,k-3),w),R);
    kap=min(dv(add(mul(k,kap),bn),k-2),mul(dv(k,k-3),kap)); b=min(bn,kap); if(kap>=N-k)return false;} return true;}
bool var(d N,int n,d kap,d b,int ns,int q){
  vector<P> S{{kap,b}},W;
  for(int k=4;k<n;k++){ d D=N-k+1; W.clear();
    for(auto&t:S){ d K=t.first,B=min(t.second,K); d Rl=subl(D,K),Rh=add(D,-K); if(Rl<=0)return false;
      d S2=(2*B<K)?mul(B,add(K,-B)):mul(K,K)/4; d top=O(sqrt(S2))+1e-9; d f=dv(k,k-3);
      for(int i=0;i<=ns;i++){ d lo=top*3*i/ns, x=S2;
        if(i<ns){ d h=top*3*(i+1)/ns; d rt=nextafter(O(sqrt(mull(h,h)+0.0)),0); // lower of sqrt(h^2+4S2)
          d in=-add(-mull(h,h),-mull(4,S2)); rt=nextafter(O(sqrt(in)),0); d den=-add(-h,-rt); x=min(S2,dv(mul(mul(2,h),S2),den)); }
        d se=min(lo,Rl); d red=dvl(mull(se,se),Rh); d K1=add(K,-red);
        d bn=mul(f,add(B,dv(x,Rl))); d kn=min(dv(add(mul(k,K1),bn),k-2),mul(f,K1)); W.push_back({kn,min(bn,kn)}); } }
    sort(W.begin(),W.end(),[](const P&a,const P&b){return a.first!=b.first?a.first>b.first:a.second>b.second;});
    S.clear(); d mb=-1; for(auto&t:W) if(t.second>mb){S.push_back(t);mb=t.second;}
    int m=S.size(); if(m>q){ vector<P> U; for(int i=0;i<q;i++){int a=(long)i*m/q,e=(long)(i+1)*m/q; if(a<e)U.push_back({S[a].first,S[e-1].second});} S=U;}
    if(S[0].first>=N-k)return false; }
  return true;}
int main(int c,char**v){ int ns=atoi(v[1]),q=atoi(v[2]); fesetround(FE_UPWARD); double N,T,Q;int n;
  while(scanf("%lf %d %lf %lf",&N,&n,&T,&Q)==4){ // T,Q rounded up by reading? enlarge anyway
    T=T*(1+1e-15);Q=Q*(1+1e-15);
    d C2l=mull(N,N-1)/2, C3l=dvl(mull(mull(N,N-1),N-2),6); d G=subl(C3l,T); int r=0;
    if(G>0){ d k2=dv(mul(3,T),C2l); if(k2<N-2){ if(n==3)r=1; else {d b=dv(mul(4,Q),G),k3=add(mul(3,k2),b);
      if(k3<N-3){ b=min(b,k3); r= n==4?1: simple(N,n,k3,b)?1: var(N,n,k3,b,ns,q)?2:0; }}}}
    printf("%d\n",r); fflush(stdout);} }

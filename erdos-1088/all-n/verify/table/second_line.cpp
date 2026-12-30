// Second program for Lemmas 31 and 33: integer sets K, all REAL x: K = first p points ((n-1)-free, any scale), K+x contains a good (n-1)-set, N points in all.
// x generic: count the labels that are common to all good sets of K; x special: finite list in (1/2)Z. No quotients, no lattices.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<ll> S;
static int H,N; static ll found=0,spec=0,gmax=0,best=0,cmax=0,nK=0;
struct A{S a,d;};
static void gs(const S&P,int k,int from,S&cur,S&ds,vector<A>&o){if((int)cur.size()==k){A x{cur,ds};sort(x.d.begin(),x.d.end());o.push_back(x);return;}
 for(int i=from;i<(int)P.size();i++){size_t z=ds.size();bool ok=1;for(ll c:cur){ll e=llabs(P[i]-c);if(find(ds.begin(),ds.end(),e)!=ds.end()){ok=0;break;}ds.push_back(e);}if(ok){cur.push_back(P[i]);gs(P,k,i+1,cur,ds,o);cur.pop_back();}ds.resize(z);}}
static vector<A> goodsets(const S&P,int k,const S&fix){S c=fix,d;for(size_t i=0;i<c.size();i++)for(size_t j=0;j<i;j++)d.push_back(llabs(c[i]-c[j]));vector<A>o;gs(P,k,0,c,d,o);return o;}
static bool lab(const A&g,ll y){for(ll a:g.a)if(binary_search(g.d.begin(),g.d.end(),y-a))return true;return false;}
static void dfs(S&P,const S&Y){best=max(best,(ll)P.size());if((int)P.size()==N){found++;printf("FOUND");for(ll x:P)printf(" %lld",x);puts("");return;}
 for(size_t j=0;j<Y.size()&&P.size()+Y.size()-j>=(size_t)N;j++){ll y=Y[j];S Z(Y.begin()+j+1,Y.end());auto g=goodsets(P,H,{y});for(auto&h:g){S W;for(ll z:Z)if(lab(h,z))W.push_back(z);Z.swap(W);if(P.size()+1+Z.size()<(size_t)N)break;}
  if(P.size()+1+Z.size()>=(size_t)N){P.push_back(y);dfs(P,Z);P.pop_back();}}}
// all sets for one K2 and one x (integers), G2 = the good (n-2)-sets of K2
static void one(const S&K2,const vector<A>&G2,ll x){int p=K2.size(),need=N-p-1;if(x<=K2.back())return;S Y;bool first=1,none=1;for(auto&h:G2){if(lab(h,x))continue;none=0;A e=h;for(ll a:h.a)e.d.push_back(x-a);e.a.push_back(x);sort(e.d.begin(),e.d.end());
   if(first){set<ll>s;for(ll a:e.a)for(ll d:e.d)if(a+d>x)s.insert(a+d);Y.assign(s.begin(),s.end());first=0;}else{S W;for(ll y:Y)if(lab(e,y))W.push_back(y);Y.swap(W);} if((int)Y.size()<need)break;}
  if(none)return;spec++;cmax=max(cmax,(ll)Y.size());if((int)Y.size()<need)return;S P=K2;P.push_back(x);dfs(P,Y);}
static void doK(S K){nK++;int p=K.size(),need=N-p-1;auto G=goodsets(K,H-1,{});if(G.empty()){puts("NO GOOD");exit(1);}
 set<ll>DK,MK;for(ll a:K)for(ll b:K)if(b>a)DK.insert(b-a);for(ll a:K)for(ll d:DK)MK.insert(a+d);
 int g=0;for(ll d:DK){bool ok=1;for(auto&h:G)if(!binary_search(h.d.begin(),h.d.end(),d)){ok=0;break;}g+=ok;}for(ll c:K){bool ok=1;for(auto&h:G)if(find(h.a.begin(),h.a.end(),c)==h.a.end()){ok=0;break;}g+=ok;}
 for(ll m:MK)if(m>K.back()){bool ok=1;for(auto&h:G)if(!lab(h,m)){ok=0;break;}g+=ok;} gmax=max(gmax,(ll)g);if(g>=need){printf("GEN");for(ll y:K)printf(" %lld",y);puts("");} // generic x is then treated by second_generic.py
 set<ll>Z;for(ll m:MK){Z.insert(2*m);for(ll d:DK)Z.insert(2*(m-d));for(ll c:K)Z.insert(m+c);}
 S K2;for(ll a:K)K2.push_back(2*a);vector<A>G2=G;for(auto&h:G2){for(auto&a:h.a)a*=2;for(auto&a:h.d)a*=2;}
 for(ll x:Z)one(K2,G2,x);}
int main(int c,char**v){H=atoi(v[1])-1;N=atoi(v[2]);bool q=c>3;string l;while(getline(cin,l)){if(l[0]=='X'){istringstream s(l.substr(1));S K;ll x,y;s>>x;while(s>>y)K.push_back(y);one(K,goodsets(K,H-1,{}),x);continue;} /* one x only, from second_generic.py */ if(l[0]!='P')continue;istringstream s(l.substr(1));S K;ll x;while(s>>x)K.push_back(x);sort(K.begin(),K.end());ll m=K[0],M=K.back();S a,b;for(ll y:K){a.push_back(y-m);b.push_back(M-y);}sort(b.begin(),b.end());doK(a);if(a!=b)doK(b);}
 printf("n %d N %d oriented K %lld special (K,x) %lld max generic %lld max cand %lld found %lld largest %lld\n",H+1,N,nK,spec,gmax,cmax,found,best);}

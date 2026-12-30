// General n: all n-free N-point sets P on a line whose first p points are a given (n-1)-free K (integer set or family), K+s_{p+1} not (n-1)-free.
// Families are lists of vectors in Z^r; a real specialisation is a functional; relations = quotients by primitive vectors. H=n-1.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<ll,3> V; 
static int N,n_,H; static set<vector<ll>> out; static ll nst[4],nleaf; static int maxg=0; static set<vector<V>> fams; static bool XM=false; // XM: K+x itself is known not (n-1)-free; use all good H-sets of K+x
V sub(const V&a,const V&b){return{a[0]-b[0],a[1]-b[1],a[2]-b[2]};} V addv(const V&a,const V&b){return{a[0]+b[0],a[1]+b[1],a[2]+b[2]};}
V sgn(V a){for(int i=0;i<3;i++){if(a[i]>0)return a;if(a[i]<0){for(auto&x:a)x=-x;return a;}}return a;}
bool zero(const V&a){return !(a[0]|a[1]|a[2]);}
V prim(V a){ll g=0;for(ll x:a)g=__gcd(g,llabs(x));if(g)for(auto&x:a)x/=g;return sgn(a);}
static ll dot(const V&f,const V&q){return f[0]*q[0]+f[1]*q[1];}
// all good k-sets containing the points in cur (indices), extending with indices >= from
template<class T,class D> void goods(const vector<T>&S,int k,vector<int>&cur,vector<T>&ds,int from,D dist,vector<vector<int>>&res,size_t lim){
  if((int)cur.size()==k){res.push_back(cur);return;} for(int i=from;i<(int)S.size();i++){ size_t o=ds.size();bool ok=1;for(int c:cur){T d=dist(S[i],S[c]);if(find(ds.begin(),ds.end(),d)!=ds.end()){ok=0;break;}ds.push_back(d);}
    if(ok){cur.push_back(i);goods(S,k,cur,ds,i+1,dist,res,lim);cur.pop_back();} ds.resize(o); if(res.size()>=lim)return;}}
static V dv(const V&a,const V&b){return sgn(sub(a,b));} static ll d1(const ll&a,const ll&b){return llabs(a-b);}
struct A1{ll a[8];vector<ll>d;}; // integers: sorted differences
static bool kills(const A1&A,ll y){for(int i=0;i<H;i++){ll r=y-A.a[i];for(ll e:A.d)if(e==r)return 1;}return 0;}
static A1 mk(const vector<ll>&S,const vector<int>&ix){A1 A;for(int i=0;i<H;i++)A.a[i]=S[ix[i]];for(int i=0;i<H;i++)for(int j=0;j<i;j++)A.d.push_back(llabs(A.a[i]-A.a[j]));return A;}
static void dfs(vector<ll>&S,const vector<ll>&Y,vector<A1>G){ // Y: candidates > max S killed by all good sets in G (= all good H-sets of S)
  if((int)S.size()==N){ll g=0,m=*min_element(S.begin(),S.end()),M=*max_element(S.begin(),S.end());for(ll x:S)g=__gcd(g,x-m);vector<ll>a,b;for(ll x:S){a.push_back((x-m)/g);b.push_back((M-x)/g);}sort(a.begin(),a.end());sort(b.begin(),b.end());out.insert(min(a,b));return;}
  for(size_t j=0;j<Y.size()&&S.size()+Y.size()-j>=(size_t)N;j++){ ll y=Y[j]; vector<ll>S2=S;S2.push_back(y); vector<ll>Y2(Y.begin()+j+1,Y.end());
    if(S2.size()==(size_t)N){dfs(S2,Y2,{});continue;}
    vector<ll>R;R.push_back(y);for(ll s:S)R.push_back(s); vector<int>cur{0};vector<ll>ds;vector<vector<int>>res;goods<ll>(R,H,cur,ds,1,d1,res,1<<30);
    vector<A1>G2;for(auto&x:res){G2.push_back(mk(R,x)); size_t w=0;for(ll z:Y2)if(kills(G2.back(),z))Y2[w++]=z;Y2.resize(w); if(S2.size()+w<(size_t)N)break;}
    if(S2.size()+Y2.size()>=(size_t)N)dfs(S2,Y2,{});}}
static void leaf(const vector<V>&Q){ nleaf++; int p=Q.size()-1;vector<ll>s;ll x=Q[p][0];bool up=1,dn=1;for(int i=0;i<p;i++){if(Q[i][0]>=x)up=0;if(Q[i][0]<=x)dn=0;}
  if(!up&&!dn)return; for(auto&q:Q)s.push_back(up?q[0]:-q[0]);x=s[p]; vector<ll>R{x};R.insert(R.end(),s.begin(),s.end()-1);
  vector<int>cur{0};if(XM)cur.clear();vector<ll>ds;vector<vector<int>>res;goods<ll>(R,H,cur,ds,XM?0:1,d1,res,1<<30); if(res.empty()){if(XM){puts("NO GOOD SET IN X MODE");exit(1);}return;}
  vector<ll>Y;{A1 A=mk(R,res[0]);for(int i=0;i<H;i++)for(ll d:A.d)if(A.a[i]+d>x)Y.push_back(A.a[i]+d);}
  sort(Y.begin(),Y.end());Y.erase(unique(Y.begin(),Y.end()),Y.end());int need=N-p-1;
  for(size_t g=1;g<res.size()&&(int)Y.size()>=need;g++){A1 A=mk(R,res[g]);size_t w=0;for(ll y:Y)if(kills(A,y))Y[w++]=y;Y.resize(w);}
  if((int)Y.size()<need)return; dfs(s,Y,{});}
static vector<V> quot(vector<V> Q,V v,int r){while(1){int c=0,m=-1;for(int i=0;i<r;i++)if(v[i]){c++;if(m<0||llabs(v[i])<llabs(v[m]))m=i;} if(c==1){for(auto&q:Q){swap(q[m],q[r-1]);q[r-1]=0;}return Q;}
    for(int i=0;i<r;i++)if(i!=m&&v[i]){ll t=v[i]/v[m];v[i]-=t*v[m];for(auto&q:Q)q[i]-=t*q[m];}}} // functionals on Z^r/v: dual coordinates
static vector<V> hnf(vector<V> Q,int r){int c=0;for(size_t i=0;i<Q.size()&&c<r;i++)while(1){int m=-1,k=0;for(int j=c;j<r;j++)if(Q[i][j]){k++;if(m<0||llabs(Q[i][j])<llabs(Q[i][m]))m=j;} if(!k)break; if(k==1){for(auto&q:Q)swap(q[c],q[m]);if(Q[i][c]<0)for(auto&q:Q)q[c]=-q[c];
        for(int j=0;j<c;j++){ll t=Q[i][j]/Q[i][c];if(Q[i][j]-t*Q[i][c]<0)t--;for(auto&q:Q)q[j]-=t*q[c];}c++;break;}
      for(int j=c;j<r;j++)if(j!=m&&Q[i][j]){ll t=Q[i][j]/Q[i][m];for(auto&q:Q)q[j]-=t*q[m];}}
  return Q;}
static set<vector<V>> seen[4]; static const size_t GLIM=400;
static void rec(vector<V> Q,int r){ int p=Q.size()-1; {set<V>t(Q.begin(),Q.end());if((int)t.size()<p+1)return;}
  Q=hnf(Q,r); if(r==1){ll g=0;for(auto&q:Q)g=__gcd(g,q[0]);for(auto&q:Q)q[0]/=g;}
  if(!seen[r].insert(Q).second)return; nst[r]++; if(r==1){leaf(Q);return;}
  vector<V>S;S.push_back(Q[p]);S.insert(S.end(),Q.begin(),Q.end()-1); vector<vector<int>>res;{vector<int>cur{0};if(XM)cur.clear();vector<V>ds;goods<V>(S,H,cur,ds,XM?0:1,dv,res,1<<30);}
  if(res.empty())return; // K+x formally (n-1)-free
  {mt19937 rng(7);shuffle(res.begin(),res.end(),rng);if(res.size()>GLIM)res.resize(GLIM);} // any subfamily of the good sets gives true necessary conditions
  auto labels=[&](const vector<int>&A){set<V>s;for(int i:A)for(int j:A)for(int k:A)if(k!=0&&k!=i&&k!=j)s.insert(sub(addv(S[i],S[j]),S[k]));for(auto&q:Q)s.erase(q);return s;}; // S[0]=x
  auto relS=[&](const vector<V>&E,set<V>&R){vector<V>d;for(size_t i=0;i<E.size();i++)for(size_t j=0;j<i;j++)d.push_back(sub(E[i],E[j]));for(size_t i=0;i<d.size();i++)for(size_t j=0;j<i;j++){R.insert(prim(sub(d[i],d[j])));R.insert(prim(addv(d[i],d[j])));}};
  auto rels=[&](const vector<int>&A,set<V>&R){vector<V>E;for(int i:A)E.push_back(S[i]);relS(E,R);};
  set<V>R;vector<set<V>>L;for(auto&A:res)L.push_back(labels(A)); size_t b0=0;for(size_t g=0;g<L.size();g++)if(L[g].size()<L[b0].size())b0=g; rels(res[b0],R);
  vector<V>cell; auto incone=[&](const V&f){for(int i=0;i<p;i++)if(dot(f,sub(Q[p],Q[i]))<=0)return false;return true;};
  if(r==2){ set<V>w; auto wall=[&](const V&q){V e=prim(q);if(zero(e))return;V f={-e[1],e[0],0},h={e[1],-e[0],0};for(auto&z:{f,h}){bool ok=1;for(int i=0;i<p;i++)ok&=dot(z,sub(Q[p],Q[i]))>=0;if(ok){w.insert(z);if(incone(z))R.insert(e);}}};
    for(int i=0;i<p;i++)wall(sub(Q[p],Q[i]));for(auto&y:L[b0])wall(sub(y,Q[p]));for(int i=0;i<p;i++)for(int j=0;j<i;j++)wall(sub(Q[i],Q[j]));
    vector<V>u(w.begin(),w.end());if(u.size()<2)return; sort(u.begin(),u.end(),[](const V&a,const V&b){return a[0]*b[1]-a[1]*b[0]>0;});
    for(size_t i=0;i+1<u.size();i++){V f=addv(u[i],u[i+1]);if(!incone(f))return;cell.push_back(f);}}
  else cell.push_back(V{0,0,0});
  int need=N-p-1;
  for(size_t o=0;o<cell.size();o++){ vector<V>gen;vector<pair<V,vector<int>>>ng;
    for(auto&y:L[b0]){if(r==2&&dot(cell[o],sub(y,Q[p]))<=0)continue;vector<int>w;for(size_t g=0;g<L.size();g++)if(!L[g].count(y))w.push_back(g);if(w.empty())gen.push_back(y);else ng.push_back({y,w});}
    int g=gen.size(),skip=need-1-g;maxg=max(maxg,g);
    if(skip<0){skip=0; // include/exclude search; a formally good n-set must be destroyed by a relation
      function<void(vector<V>&,size_t)>go=[&](vector<V>&T,size_t from){ if((int)T.size()==N){vector<V>t=T;sort(t.begin(),t.end());fams.insert(t);return;}
        if((int)(T.size()+gen.size()-from)<N)return; V y=gen[from]; vector<V>U{y};U.insert(U.end(),T.begin(),T.end());vector<int>cur{0};vector<V>ds;vector<vector<int>>f;goods<V>(U,n_,cur,ds,1,dv,f,1);
        if(f.empty()){T.push_back(y);go(T,from+1);T.pop_back();} else {vector<V>E;for(int i:f[0])E.push_back(U[i]);relS(E,R);}
        go(T,from+1);}; vector<V>T=Q;go(T,0);}
    sort(ng.begin(),ng.end(),[](auto&a,auto&b){return a.second.size()>b.second.size();}); while(skip-->0&&!ng.empty())ng.pop_back();
    vector<char>done(ng.size(),0);size_t left=ng.size();
    while(left){vector<int>cnt(L.size(),0);for(size_t i=0;i<ng.size();i++)if(!done[i])for(int w:ng[i].second)cnt[w]++;int b=max_element(cnt.begin(),cnt.end())-cnt.begin();rels(res[b],R);
      for(size_t i=0;i<ng.size();i++)if(!done[i]&&!L[b].count(ng[i].first)){done[i]=1;left--;for(auto&l:L[b])R.insert(prim(sub(ng[i].first,l)));}} }
  R.erase(V{0,0,0});
  for(auto&v:R){if(r==2&&!incone(V{-v[1],v[0],0})&&!incone(V{v[1],-v[0],0}))continue;rec(quot(Q,v,r),r-1);}}
int main(int c,char**a){ n_=atoi(a[1]);H=n_-1;N=atoi(a[2]);int pmin=atoi(a[3]),pmax=atoi(a[4]);int from=c>5?atoi(a[5]):0,to=c>6?atoi(a[6]):1<<30;XM=getenv("XM")!=nullptr;string line;int t=0;auto t0=time(0);
  // input "P a b c.." integer set, or "F k:m k:m .." family k+m*t
  while(getline(cin,line)){vector<V>K;int r=1;istringstream s(line.substr(1));string w;if(line[0]=='P'||line[0]=='Z'){while(s>>w)K.push_back({stoll(w),0,0});}else if(line[0]=='F'){r=2;ll k,m;while(s>>w){sscanf(w.c_str(),"%lld:%lld",&k,&m);K.push_back({k,m,0});}}else continue;
    int p=K.size();if(p<pmin||p>pmax)continue;t++;if(t<=from||t>to)continue; for(auto&x:seen)x.clear(); if(XM){for(int e=0;e<p;e++){if(r==1&&e&&e<p-1)continue;vector<V>K2=K;swap(K2[e],K2[p-1]);V o=K2[0];for(auto&q:K2)q=sub(q,o);rec(K2,r);}continue;}
    V o=K[0];for(auto&q:K)q=sub(q,o);K=hnf(K,r);for(auto&q:K)q[r]=0;V x={0,0,0};x[r]=1;K.push_back(x);rec(K,r+1);
    if(t%100==0||r==2)fprintf(stderr,"type %d p %d rank %d states %lld %lld %lld found %zu time %ld\n",t,p,r,nst[3],nst[2],nst[1],out.size(),time(0)-t0);}
  printf("n %d N %d types %d leaves %lld max generic %d families %zu sets %zu\n",n_,N,t,nleaf,maxg,fams.size(),out.size());
  for(auto&s:out){printf("P");for(ll x:s)printf(" %lld",x);puts("");} for(auto&f:fams){printf("FAMILY");for(auto&q:f)printf(" (%lld,%lld)",q[0],q[1]);puts("");}}

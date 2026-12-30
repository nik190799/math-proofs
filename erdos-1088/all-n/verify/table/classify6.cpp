// All 6-free N-point sets P on a line whose first p points K form a given 5-free type (p = |K|), K + s_{p+1} not 5-free.
// Everything is linear algebra over Z: a family is a list of vectors in Z^r (r>=2: free ratios), specialisation = quotient by a primitive vector.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<ll,4> V;
static int N; static set<vector<ll>> out; static ll nst[5],nleaf; static int maxg=0; static bool fam=false;
static bool EQ=false; // second mode: N=2p+1, last point 2*s_{p+1}-s_1, every good 5-set among the first p+1 points contains s_1 and s_{p+1}
V sub(const V&a,const V&b){V c;for(int i=0;i<4;i++)c[i]=a[i]-b[i];return c;} V addv(const V&a,const V&b){V c;for(int i=0;i<4;i++)c[i]=a[i]+b[i];return c;}
V sgn(V a){for(int i=0;i<4;i++){if(a[i]>0)return a;if(a[i]<0){for(auto&x:a)x=-x;return a;}}return a;}
bool zero(const V&a){return !(a[0]|a[1]|a[2]|a[3]);}
V prim(V a){ll g=0;for(ll x:a)g=__gcd(g,llabs(x));if(g)for(auto&x:a)x/=g;return sgn(a);}
bool goodV(const V*p,int n){V d[15];int c=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){d[c]=sgn(sub(p[i],p[j]));for(int k=0;k<c;k++)if(d[k]==d[c])return 0;c++;}return 1;}
bool good1(const ll*p,int n){ll d[15];int c=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){ll e=llabs(p[i]-p[j]);for(int k=0;k<c;k++)if(d[k]==e)return 0;d[c++]=e;}return 1;}
// does y (y>max) keep A+y bad?  A good 5-set, integers
static inline bool kills(const ll*A,ll y){for(int i=0;i<5;i++){ll r=y-A[i];for(int j=0;j<5;j++)for(int k=0;k<j;k++){ll e=llabs(A[j]-A[k]);if(e==r)return 1;}}return 0;} // midpoints cannot occur, y>max A
static bool ext(const vector<ll>&S,ll y){int n=S.size();ll a[6];a[5]=y;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){a[0]=S[i];a[1]=S[j];a[2]=S[k];a[3]=S[l];if(!good1(a,4))continue;for(int m=l+1;m<n;m++){a[4]=S[m];if(good1(a,6))return 0;}}return 1;}
static void dfs(vector<ll>&S,const vector<ll>&Y,int i){if((int)S.size()==N){ll g=0,m=*min_element(S.begin(),S.end()),M=*max_element(S.begin(),S.end());for(ll x:S)g=__gcd(g,x-m);vector<ll>a,b;for(ll x:S){a.push_back((x-m)/g);b.push_back((M-x)/g);}sort(a.begin(),a.end());sort(b.begin(),b.end());out.insert(min(a,b));return;}
  for(int j=i;j<(int)Y.size()&&(int)S.size()+(int)Y.size()-j>=N;j++)if(ext(S,Y[j])){S.push_back(Y[j]);dfs(S,Y,j+1);S.pop_back();}}
static void leaf(const vector<V>&Q){ nleaf++; int p=Q.size()-1; vector<ll>s;ll x=Q[p][0];bool up=1,dn=1;for(int i=0;i<p;i++){if(Q[i][0]>=x)up=0;if(Q[i][0]<=x)dn=0;}
  if(!up&&!dn)return; for(auto&q:Q)s.push_back(up?q[0]:-q[0]); x=s[p];
  vector<array<ll,5>>G;ll a[5];a[4]=x;for(int i=0;i<p;i++)for(int j=i+1;j<p;j++)for(int k=j+1;k<p;k++)for(int l=k+1;l<p;l++){a[0]=s[i];a[1]=s[j];a[2]=s[k];a[3]=s[l];if(good1(a,5))G.push_back({a[0],a[1],a[2],a[3],a[4]});}
  if(G.empty())return; if(EQ){ll mn=*min_element(s.begin(),s.end());if(mn!=s[0])return;for(auto&g:G){bool h=0;for(ll z:g)h|=z==mn;if(!h)return;}}
  vector<ll>Y;const ll*A=G[0].data();for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<5;k++)if(j!=k){ll y=A[i]+A[j]-A[k];if(y>x)Y.push_back(y);}
  sort(Y.begin(),Y.end());Y.erase(unique(Y.begin(),Y.end()),Y.end());int need=N-p-1;
  for(size_t g=1;g<G.size()&&(int)Y.size()>=need;g++){size_t w=0;for(ll y:Y)if(kills(G[g].data(),y))Y[w++]=y;Y.resize(w);}
  if((int)Y.size()<need)return;
  if(EQ){ll mn=*min_element(s.begin(),s.end()),z=2*x-mn;auto it=lower_bound(Y.begin(),Y.end(),z);if(it==Y.end()||*it!=z)return;Y.erase(it,Y.end());if(!ext(s,z))return;s.push_back(z);}
  dfs(s,Y,0);}
// quotient of Z^r by primitive v: unimodular column operations taking v to e_{r-1}
static vector<V> quot(vector<V> Q,V v,int r){ // act on coordinates: functional basis change. keep v and points transformed together
  while(1){int c=0,m=-1;for(int i=0;i<r;i++)if(v[i]){c++;if(m<0||llabs(v[i])<llabs(v[m]))m=i;} if(c==1){for(auto&q:Q){swap(q[m],q[r-1]);q[r-1]=0;}return Q;}
    for(int i=0;i<r;i++)if(i!=m&&v[i]){ll t=v[i]/v[m];v[i]-=t*v[m];for(auto&q:Q)q[i]-=t*q[m];}}}
static vector<V> hnf(vector<V> Q,int r){int c=0;for(size_t i=0;i<Q.size()&&c<r;i++){ // column operations on coordinates c..r-1, rows = points
    while(1){int m=-1,k=0;for(int j=c;j<r;j++)if(Q[i][j]){k++;if(m<0||llabs(Q[i][j])<llabs(Q[i][m]))m=j;} if(!k)break; if(k==1){for(auto&q:Q)swap(q[c],q[m]);if(Q[i][c]<0)for(auto&q:Q)q[c]=-q[c];
        for(int j=0;j<c;j++){ll t=Q[i][j]/Q[i][c];if(Q[i][j]-t*Q[i][c]<0)t--;for(auto&q:Q)q[j]-=t*q[c];}c++;break;}
      for(int j=c;j<r;j++)if(j!=m&&Q[i][j]){ll t=Q[i][j]/Q[i][m];for(auto&q:Q)q[j]-=t*q[m];}}}
  return Q;}
static set<vector<V>> seen[5];
static void rec(vector<V> Q,int r){ int p=Q.size()-1;
  {set<V>t(Q.begin(),Q.end());if((int)t.size()<p+1)return;}
  Q=hnf(Q,r); if(r==1){ll g=0;for(auto&q:Q)g=__gcd(g,q[0]);for(auto&q:Q)q[0]/=g;}
  if(!seen[r].insert(Q).second)return; nst[r]++; if(r==1){leaf(Q);return;}
  // rank 2: is there a ratio with x beyond K?  (left to the leaves)
  vector<array<V,5>>G;for(int i=0;i<p;i++)for(int j=i+1;j<p;j++)for(int k=j+1;k<p;k++)for(int l=k+1;l<p;l++){array<V,5>a={Q[i],Q[j],Q[k],Q[l],Q[p]};if(goodV(a.data(),5))G.push_back(a);}
  auto labels=[&](const array<V,5>&A){set<V>s;for(int i=0;i<5;i++)for(int j=0;j<=i;j++)for(int k=0;k<4;k++)if(k!=i&&k!=j&&!(i==j&&i!=4&&0))s.insert(sub(addv(A[i],A[j]),A[k]));for(auto&q:Q)s.erase(q);return s;};
  // labels: y=a+b-c with c in K, a,b in A (a=b allowed); y>x>K excludes c=x and midpoints
  auto rels=[&](const array<V,5>&A,set<V>&R){V d[10];int c=0;for(int i=0;i<5;i++)for(int j=0;j<i;j++)d[c++]=sub(A[i],A[j]);for(int i=0;i<10;i++)for(int j=0;j<i;j++){R.insert(prim(sub(d[i],d[j])));R.insert(prim(addv(d[i],d[j])));}};
  set<V>R;
  if(G.empty()){ // K+x formally 5-free: every specialisation is 5-free as well
    return; }
  vector<set<V>>L;for(auto&A:G)L.push_back(labels(A));
  size_t b0=0;for(size_t g=0;g<G.size();g++)if(L[g].size()<L[b0].size())b0=g; rels(G[b0],R);
  // rank 2: real specialisations are functionals f on Z^2; the open cone f(x-k)>0 for all k in K is cut into cells on which all signs f(y-x), f(k-k') are constant.
  // A functional on a wall between two cells is itself a relation and goes into R.
  if(EQ){ // Q[0] is the minimum: every good 5-set of K+x that avoids Q[0] must be destroyed by a relation
    int f=-1;for(size_t g=0;g<G.size()&&f<0;g++){bool h=0;for(int j=0;j<4;j++)h|=G[g][j]==Q[0];if(!h)f=g;}
    if(f>=0){R.clear();rels(G[f],R);R.erase(V{0,0,0,0});
      for(auto&v:R){if(r==2){V f1={-v[1],v[0],0,0},f2={v[1],-v[0],0,0};auto ok=[&](const V&z){auto D=[&](const V&q){return z[0]*q[0]+z[1]*q[1];};ll lo=D(Q[0]),hi=D(Q[p]);if(lo>=hi)return false;for(int i=1;i<p;i++){ll y=D(Q[i]);if(y<=lo||y>=hi)return false;}return true;};if(!ok(f1)&&!ok(f2))continue;}
        rec(quot(Q,v,r),r-1);}
      return;}
  }
  vector<V>cell; auto dot=[](const V&f,const V&q){return f[0]*q[0]+f[1]*q[1];};
  auto incone=[&](const V&f){for(int i=0;i<p;i++)if(dot(f,sub(Q[p],Q[i]))<=0)return false;return true;};
  if(r==2){ set<V>w; auto wall=[&](const V&q,bool cone){V e=prim(q);if(zero(e))return;V f={-e[1],e[0],0,0},h={e[1],-e[0],0,0};for(auto&z:{f,h}){bool ok=1;for(int i=0;i<p;i++)ok&=dot(z,sub(Q[p],Q[i]))>=0;if(ok){w.insert(z);if(incone(z))R.insert(e);}}};
    for(int i=0;i<p;i++)wall(sub(Q[p],Q[i]),1);for(auto&y:L[b0])wall(sub(y,Q[p]),0);for(int i=0;i<p;i++)for(int j=0;j<i;j++)wall(sub(Q[i],Q[j]),0);
    vector<V>u(w.begin(),w.end());if(u.size()<2)return; // empty open cone
    // walls lie in a cone of angle < 180 degrees: sort by cross product
    sort(u.begin(),u.end(),[](const V&a,const V&b){return a[0]*b[1]-a[1]*b[0]>0;});
    for(size_t i=0;i+1<u.size();i++){V f=addv(u[i],u[i+1]);if(!incone(f)){return;}cell.push_back(f);}}
  else cell.push_back(V{0,0,0,0});
  for(size_t o=0;o<cell.size();o++){
    if(EQ&&r==2){bool m=1;for(int i=1;i<p;i++)m&=dot(cell[o],sub(Q[i],Q[0]))>0;if(!m)continue;}
  vector<V>gen;vector<pair<V,vector<int>>>ng;for(auto&y:L[b0]){if(r==2&&dot(cell[o],sub(y,Q[p]))<=0)continue; vector<int>w;for(size_t g=0;g<G.size();g++)if(!L[g].count(y))w.push_back(g);if(w.empty())gen.push_back(y);else ng.push_back({y,w});}
  int need=N-p-1,g=gen.size();maxg=max(maxg,g); int skip=need-1-g;
  if(skip<0){skip=0; // generic branch: every need-subset of gen must contain, with Q, a formally good 6-set; add its relations
    // include/exclude search over gen: a formally good 6-set inside Q+chosen must be destroyed by a relation
    function<bool(const vector<V>&,V,V*)>wit=[&](const vector<V>&T,V y,V*e){int n=T.size();e[0]=y;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){e[1]=T[i];e[2]=T[j];if(!goodV(e,3))continue;for(int k=j+1;k<n;k++){e[3]=T[k];if(!goodV(e,4))continue;for(int l=k+1;l<n;l++){e[4]=T[l];if(!goodV(e,5))continue;for(int m=l+1;m<n;m++){e[5]=T[m];if(goodV(e,6))return true;}}}}return false;};
    function<void(vector<V>&,size_t)>go=[&](vector<V>&T,size_t from){ if((int)T.size()==N){fam=true;printf("FAMILY rank %d:",r);for(auto&q:T){printf(" (");for(int i=0;i<r;i++)printf("%lld%s",q[i],i<r-1?",":")");}puts("");return;}
      if((int)(T.size()+gen.size()-from)<N)return; V y=gen[from],e[6]; if(!wit(T,y,e)){T.push_back(y);go(T,from+1);T.pop_back();}
      else{V d[15];int c=0;for(int i=0;i<6;i++)for(int j=0;j<i;j++)d[c++]=sub(e[i],e[j]);for(int i=0;i<15;i++)for(int j=0;j<i;j++){R.insert(prim(sub(d[i],d[j])));R.insert(prim(addv(d[i],d[j])));}}
      go(T,from+1);}; vector<V>T=Q;go(T,0);}
  sort(ng.begin(),ng.end(),[](auto&a,auto&b){return a.second.size()>b.second.size();});
  while(skip-->0&&!ng.empty())ng.pop_back(); // dropped labels
  vector<char>done(ng.size(),0);size_t left=ng.size();
  while(left){vector<int>cnt(G.size(),0);for(size_t i=0;i<ng.size();i++)if(!done[i])for(int w:ng[i].second)cnt[w]++;int b=max_element(cnt.begin(),cnt.end())-cnt.begin();rels(G[b],R);
    for(size_t i=0;i<ng.size();i++)if(!done[i]&&!L[b].count(ng[i].first)){done[i]=1;left--;for(auto&l:L[b])R.insert(prim(sub(ng[i].first,l)));}}
  }
  R.erase(V{0,0,0,0});
  for(auto&v:R){if(r==2&&!incone(V{-v[1],v[0],0,0})&&!incone(V{v[1],-v[0],0,0}))continue;rec(quot(Q,v,r),r-1);}}
int main(int c,char**a){ N=atoi(a[1]);int pmin=atoi(a[2]),pmax=atoi(a[3]);string line;int t=0;auto t0=time(0); int from=c>4?atoi(a[4]):0,to=c>5?atoi(a[5]):1<<30; set<vector<V>> dup; EQ=getenv("EQ")!=nullptr;
  while(getline(cin,line)){vector<V>K;int r;
    if(line[0]=='Z'){istringstream s(line.substr(1));ll x;while(s>>x)K.push_back(V{x,0,0,0});r=1;}
    else if(line[0]=='G'){int mode;ll v[3];sscanf(line.c_str(),"G mode%d v %lld %lld %lld",&mode,v,v+1,v+2);size_t q=line.find(':');while((q=line.find('(',q))!=string::npos){ll x,y,z;sscanf(line.c_str()+q,"(%lld,%lld,%lld)",&x,&y,&z);K.push_back(V{x,y,z,0});q++;}
      r=3;if(mode==1){K=quot(K,V{v[0],v[1],v[2],0},3);r=2;}}
    else continue;
    int p=K.size(); if(p<pmin||p>pmax)continue; t++; if(t<=from||t>to)continue;
    V o=K[0];for(auto&q:K)q=sub(q,o); K=hnf(K,r); for(auto&s:seen)s.clear();
    for(auto&q:K){q[r]=0;} V x={0,0,0,0};x[r]=1;K.push_back(x);
    ll b[5];memcpy(b,nst,sizeof b);size_t o0=out.size(); if(!EQ)rec(K,r+1);else for(int e=0;e<p;e++){vector<V>K2=K;swap(K2[0],K2[e]);V o2=K2[0];for(auto&q:K2)q=sub(q,o2);for(auto&s:seen)s.clear();rec(K2,r+1);}
    if(r>1||t%100==0){fprintf(stderr,"type %d p %d rank %d: states %lld %lld %lld %lld  found %zu  time %ld\n",t,p,r,nst[4]-b[4],nst[3]-b[3],nst[2]-b[2],nst[1]-b[1],out.size(),time(0)-t0);}
  }
  printf("N %d types %d leaves %lld max generic %d families %d sets %zu\n",N,t,nleaf,maxg,(int)fam,out.size());
  for(auto&s:out){printf("P");for(ll x:s)printf(" %lld",x);puts("");}}

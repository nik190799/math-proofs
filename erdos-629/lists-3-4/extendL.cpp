// extendL K p q P E M : stdin = families L0 of triples (the L-sets avoiding x); those with a degree > K or not served by p triples and q four-sets are skipped.
// Adds K distinct pairs T (L-sets T+x) in all ways such that all degrees of L are at most K and L fits (E, M) (see serve.cpp; here n counts x and m = max(n, M)).
// A completion L is reported (HIT) if for EVERY element z of degree K the L-sets avoiding z are served by p triples and q four-sets, and L is served by P four-sets.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
#include <omp.h>
using namespace std;
typedef uint32_t Set; typedef vector<Set> Family; typedef unsigned long long u64;
static thread_local int P, Q, a0; static int CAP;
static int size(Set x){ return __builtin_popcount(x); }

// ---------- relabelling ----------
static int elements(const Family& f){ Set u=0; for(Set e:f) u|=e; return size(u); }   // elements are 0..n-1
static void refine(const Family& f, vector<u64>& c){
  int n=c.size();
  for(int round=0; round<4; round++){
    vector<u64> d(n);
    for(int v=0; v<n; v++){
      vector<u64> h;
      for(Set e:f) if(e>>v&1){ u64 s=0,p=1; for(int w=0;w<n;w++) if(w!=v && (e>>w&1)){ s+=c[w]*c[w]*0x9E3779B97F4A7C15ULL+c[w]; p*=c[w]|1; } h.push_back(s^(p*0xD6E8FEB86659FD93ULL)); }
      sort(h.begin(),h.end());
      u64 x=c[v]*0xBF58476D1CE4E5B9ULL+7; for(u64 y:h){ x=(x^y)*0x94D049BB133111EBULL; x^=x>>29; } d[v]=x;
    }
    c=d;
  }
}
static Family relabel(const Family& f){
  int n=elements(f); vector<u64> c(n,1); vector<int> pos(n,-1); refine(f,c);
  for(int k=0;k<n;k++){
    int b=-1; for(int v=0;v<n;v++) if(pos[v]<0 && (b<0||c[v]<c[b])) b=v;
    pos[b]=k; bool tie=false; for(int v=0;v<n;v++) if(pos[v]<0 && c[v]==c[b]) tie=true;
    if(tie){ c[b]=1000003ULL*(k+2); refine(f,c); }
  }
  Family g; for(Set e:f){ Set x=0; for(int v=0;v<n;v++) if(e>>v&1) x|=1u<<pos[v]; g.push_back(x); }
  sort(g.begin(),g.end()); return g;
}

// ---------- can P small and Q large sets serve f? ----------
struct Server{
  vector<Set> T, B; vector<vector<int>> sub; u64 nodes=0;
  bool solve(const vector<int>& U, vector<double> w, int p, int q, int rounds){
    nodes++; if(U.empty()) return true; if(p+q==0) return false;
    int best=U[0]; for(int i:U) if(sub[i].size()<sub[best].size()) best=i;
    vector<double> z(B.size());
    for(int r=0;;r++){
      fill(z.begin(),z.end(),0.); double tot=0,m1=0,m2=0;
      for(int i:U){ tot+=w[i]; for(int j:sub[i]) z[j]+=w[i]; }
      for(size_t j=0;j<B.size();j++) if(size(B[j])==a0) m1=max(m1,z[j]); else m2=max(m2,z[j]);
      if(tot > p*max(m1,m2)+q*m2){                                            // promising: check exactly in integers
        vector<int64_t> y(B.size(),0); int64_t t=0,M1=0,M2=0;
        for(int i:U){ int64_t k=(int64_t)floor(w[i]/tot*1e12); t+=k; for(int j:sub[i]) y[j]+=k; }
        for(size_t j=0;j<B.size();j++) if(size(B[j])==a0) M1=max(M1,y[j]); else M2=max(M2,y[j]);
        if(t > p*max(M1,M2)+q*M2) return false;
      }
      if(r==rounds) break;
      double r1=(p&&m1>0)?1/max(m1,m2):0, r2=(q&&m2>0)?1/m2:0, s=0;
      for(int i:U){ double y=0; for(int j:sub[i]) y=max(y,z[j]*(size(B[j])==a0?r1:r2)); w[i]*=exp(-0.7*y); s+=w[i]; }
      for(int i:U) w[i]/=s;
    }
    vector<pair<double,int>> o; for(int j:sub[best]) if(size(B[j])==a0? p>0 : q>0) o.push_back({-z[j],j});
    sort(o.begin(),o.end());
    for(auto& c:o){ Set x=B[c.second]; vector<int> V; for(int i:U) if((T[i]&x)!=x) V.push_back(i);
      bool small=size(x)==a0; if(solve(V,w,p-small,q-!small,40)) return true; }
    return false;
  }
};

static bool served(const Family& f, u64& nodes){
  Server v; vector<double> w; bool small=false; int F=f.size();
  // minimal transversals: branch on the first unhit set, elements tried earlier are forbidden, every chosen element keeps a private set
  function<void(Set,Set)> go=[&](Set t,Set forb){ int u=-1; for(int i=0;i<F;i++) if(!(f[i]&t)){ u=i; break; }
    Set priv=0; for(Set e:f){ Set x=e&t; if(x && !(x&(x-1))) priv|=x; } if(priv!=t) return;
    if(u<0){ if(size(t)<a0) small=true; else { v.T.push_back(t); w.push_back(pow(0.25,size(t))); } return; }
    for(Set c=f[u]&~forb;c;c&=c-1){ Set b=c&-c; go(t|b,forb); if(small) return; forb|=b; } };
  go(0,0); if(small) return false;
  v.sub.resize(v.T.size());
  unordered_map<Set,int> id;
  for(size_t i=0;i<v.T.size();i++) for(Set x=v.T[i];x;x=(x-1)&v.T[i]) if(size(x)==a0||size(x)==a0+1){
    auto it=id.emplace(x,(int)v.B.size()); if(it.second) v.B.push_back(x); v.sub[i].push_back(it.first->second); }
  vector<int> U(v.T.size()); iota(U.begin(),U.end(),0);
  bool r=v.solve(U,w,P,Q,200); nodes+=v.nodes; return r;
}

#include <iostream>
#include <sstream>

#include <mutex>
#include <shared_mutex>
static unordered_map<u64,vector<pair<Family,bool>>> memo[64]; static shared_mutex mx[64]; 
static bool ok(const Family& f,int p,int q){ // cached: f served by p pairs + q triples
  Family g; // compress elements
  { Set u=0; for(Set e:f) u|=e; int m[32],k=0; for(int x=0;x<32;x++) m[x]= u>>x&1 ? k++ : -1; for(Set e:f){ Set y=0; for(int x=0;x<32;x++) if(e>>x&1) y|=1u<<m[x]; g.push_back(y);} }
  g=relabel(g); u64 h=0; for(Set e:g) h=(h^e)*0x9E3779B97F4A7C15ULL, h^=h>>31; int b=h&63;
  { shared_lock<shared_mutex> l(mx[b]); auto it=memo[b].find(h); if(it!=memo[b].end()) for(auto&x:it->second) if(x.first==g) return x.second; }
  P=p;Q=q;a0=3; u64 n=0; bool r=served(g,n);
  unique_lock<shared_mutex> l(mx[b]); memo[b][h].push_back({g,r}); return r; }
// F = H plus j triples (without y), n elements: palette condition for F with y joined
static bool pal(const Family& f,int n,int E,int MM){ Set nb[32]={0}; int tot=0; for(Set e:f){ Set x= size(e)==2 ? e|1u<<n : e; tot+=3; for(Set b=x;b;b&=b-1) nb[__builtin_ctz(b)]|=x; }
  int cov=0; for(int x=0;x<=n;x++) if(nb[x]) cov+=size(nb[x])-1; int m=max(n+1,MM); return tot-cov/2 <= E-m*(m-1)/2; }
int main(int argc,char** argv){
  int K=atoi(argv[1]),p=atoi(argv[2]),q=atoi(argv[3]),PP=atoi(argv[4]); CAP=K; const int E=atoi(argv[5]),MM=atoi(argv[6]); string line; vector<string> in; while(getline(cin,line)) if(line.size()>3) in.push_back(line);
  size_t tm=0,tf=0,th=0,skipped=0;
  for(auto& line:in){
    stringstream ss(line); string t; Family b; while(ss>>t){ Set e=0; for(char c:t) e|=1u<<(c-'a'); b.push_back(e); }
    { bool skip=false; for(int x=0;x<32;x++){ int d=0; for(Set e:b) d+=e>>x&1; if(d>K) skip=true; } if(skip||!ok(b,p,q)){ skipped++; continue; } }
    set<Family> level{relabel(b)};
    for(int k=0;k<K;k++){ vector<Family> v(level.begin(),level.end()); vector<set<Family>> part(omp_get_max_threads());
      #pragma omp parallel for schedule(dynamic,4)
      for(size_t i=0;i<v.size();i++){ auto& f=v[i]; int n=elements(f); Set full=0; for(int x=0;x<n;x++){ int d=0; for(Set e:f) d+=e>>x&1; if(d>=CAP) full|=1u<<x; }
        vector<int> fr; for(int x=0;x<n;x++) if(!(full>>x&1)) fr.push_back(x); int m=fr.size();
        auto put=[&](Set o){ Set e=o|(((1u<<(2-size(o)))-1)<<n); if(find(f.begin(),f.end(),e)!=f.end()) return; Family g=f; g.push_back(e); if(!pal(g,elements(g),E,MM)) return; part[omp_get_thread_num()].insert(relabel(g)); };
        put(0); for(int a=0;a<m;a++){ put(1u<<fr[a]); for(int c=a+1;c<m;c++){ put(1u<<fr[a]|1u<<fr[c]); } } }
      level.clear(); for(auto&s:part) level.insert(s.begin(),s.end()); }
    vector<Family> v(level.begin(),level.end()); size_t nf=0,nh=0;
    #pragma omp parallel for schedule(dynamic,64) reduction(+:nf,nh)
    for(size_t i=0;i<v.size();i++){ auto& f=v[i]; int n=elements(f); Family R=f; for(Set&e:R) if(size(e)==2) e|=1u<<n;
      bool good=true; for(int z=0;z<n&&good;z++){ Family g; for(Set e:R) if(!(e>>z&1)) g.push_back(e); if((int)(R.size()-g.size())==K) good=ok(g,p,q); }
      if(!good) continue; nf++; P=PP;Q=0;a0=4; u64 w=0; bool sv=served(R,w);
      if(sv){ P=p+q; Q=0; a0=3; sv=served(R,w); }  /* and R itself must be served by p+q = |L| triples */
      if(sv){ nh++;
        #pragma omp critical
        { printf("HIT"); for(Set e:R){ printf(" "); for(int x=0;x<32;x++) if(e>>x&1) printf("%c",x<26?'a'+x:'A'+x-26);} printf("\n"); } } }
    tm+=v.size(); tf+=nf; th+=nh; if(getenv("V")){ printf("%s : %zu completions, %zu pass filter, %zu served\n",line.c_str(),v.size(),nf,nh); fflush(stdout);} }
  printf("extendL %d %d %d %d: bases %zu, completions %zu, pass filter %zu, served %zu\n",K,p,q,PP,in.size()-skipped,tm,tf,th);
}
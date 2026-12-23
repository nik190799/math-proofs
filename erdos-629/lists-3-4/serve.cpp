// serve S N P Q CAP [E M]
// Goes through all families of N distinct S-sets (S = 3 or 4) in which every element lies in at most CAP sets, up to isomorphism, and prints
// each family F for which some P sets of size a and Q sets of size a+1 "serve" F: every transversal of F contains one of them.
// Here a = 3 if S = 3, and a = 2 if S = 4. A family is excluded by non-negative integer weights w on its minimal transversals with
//     sum of w  >  P * (largest load of an a-set or (a+1)-set) + Q * (largest load of an (a+1)-set),
// where the load of a set B is the sum of w(T) over transversals T containing B; if no such weights are found, by exhaustive branching.
// The weights are found in floating point, rounded, and checked in 64-bit integers.
// With E and M only families that "fit" are generated: with n the number of elements and m = max(n+1, M),
//     (pairs of elements in sets, counted with multiplicity) - (different pairs in sets)  <=  E - m(m-1)/2.
// This passes to subfamilies, so it is applied after every added set.
// P = Q = 0 with S = 3, N = 9: P and Q depend on the largest degree D of the family: (5,6), (5,5), (5,4), (4,4), (3,4) for D <= 4, D = 5, 6, 7, 8.
// Isomorphism: families with equal relabelled form are merged, so no class is lost; a class may be listed more than once.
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
static int S, N, CAP, a0, MMIN=32, PAIRS=100000; static thread_local int P, Q;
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
    if(u<0){ if(size(t)<a0) small=true; else { v.T.push_back(t); w.push_back(pow(1.0/S,size(t))); } return; }
    for(Set c=f[u]&~forb;c;c&=c-1){ Set b=c&-c; go(t|b,forb); if(small) return; forb|=b; } };
  go(0,0); if(small) return false;
  v.sub.resize(v.T.size());
  unordered_map<Set,int> id;
  for(size_t i=0;i<v.T.size();i++) for(Set x=v.T[i];x;x=(x-1)&v.T[i]) if(size(x)==a0||size(x)==a0+1){
    auto it=id.emplace(x,(int)v.B.size()); if(it.second) v.B.push_back(x); v.sub[i].push_back(it.first->second); }
  vector<int> U(v.T.size()); iota(U.begin(),U.end(),0);
  bool r=v.solve(U,w,P,Q,200); nodes+=v.nodes; return r;
}

static bool allowed(const Family& f){
  if(PAIRS>=100000) return true;
  int n=elements(f), m=max(n+1,MMIN), lim=PAIRS-m*(m-1)/2; if(lim<0) return false;
  Set nb[32]={0}; for(Set e:f) for(Set b=e;b;b&=b-1) nb[__builtin_ctz(b)]|=e;
  int covered=0; for(int x=0;x<n;x++) covered+=size(nb[x])-1;
  return (int)f.size()*S*(S-1)/2-covered/2<=lim;
}

int main(int argc,char** argv){
  if(argc!=6 && argc!=8){ fprintf(stderr,"usage: serve S N P Q CAP [E M]\n"); return 2; }
  S=atoi(argv[1]); N=atoi(argv[2]); P=atoi(argv[3]); Q=atoi(argv[4]); CAP=atoi(argv[5]); int P0=P,Q0=Q; bool nine= S==3 && N==9 && P==0 && Q==0; a0= S==3?3:2; if(argc==8){ PAIRS=atoi(argv[6]); MMIN=atoi(argv[7]); }
  if((S!=3&&S!=4)||N<1||S*N>32) return 2;
  set<Family> level; level.insert(Family{(1u<<S)-1});
  for(int k=1;k<N;k++){                                                       // add one set at a time
    vector<Family> v(level.begin(),level.end()); vector<set<Family>> part(omp_get_max_threads());
    #pragma omp parallel for schedule(dynamic,16)
    for(size_t i=0;i<v.size();i++){
      const Family& f=v[i]; int n=elements(f); Set full=0; vector<int> deg(n,0);
      for(Set e:f) for(int x=0;x<n;x++) deg[x]+=e>>x&1;
      for(int x=0;x<n;x++) if(deg[x]>=CAP) full|=1u<<x;
      for(int old=0;old<=S&&old<=n;old++){
        Set fresh=((1u<<(S-old))-1)<<n;
        vector<int> c(old); iota(c.begin(),c.end(),0);
        while(true){
          Set e=fresh; for(int x:c) e|=1u<<x;
          if(!(e&full) && find(f.begin(),f.end(),e)==f.end()){ Family g=f; g.push_back(e); if(allowed(g)) part[omp_get_thread_num()].insert(relabel(g)); }
          int j=old-1; while(j>=0&&c[j]==n-old+j) j--; if(j<0) break; c[j]++; for(int t=j+1;t<old;t++) c[t]=c[t-1]+1;
        }
      }
    }
    v.clear(); v.shrink_to_fit(); level.clear(); for(auto& s:part){ level.merge(s); s.clear(); }
  }
  vector<Family> v(level.begin(),level.end()), hit; u64 nodes=0;
  #pragma omp parallel for schedule(dynamic,64) reduction(+:nodes)
  for(size_t i=0;i<v.size();i++){ u64 n=0; P=P0; Q=Q0; if(nine){ int D=0; for(int x=0;x<32;x++){ int d=0; for(Set e:v[i]) d+=e>>x&1; D=max(D,d); } if(D<=4){P=5;Q=6;} else if(D==5){P=5;Q=5;} else if(D==6){P=5;Q=4;} else if(D==7){P=4;Q=4;} else {P=3;Q=4;} }
    if(served(v[i],n)){
      #pragma omp critical
      hit.push_back(v[i]); } nodes+=n; }
  sort(hit.begin(),hit.end());
  printf("serve %d %d %d %d %d: families %zu, served %zu\n",S,N,P,Q,CAP,v.size(),hit.size());
  for(auto& f:hit){ int n=elements(f); for(Set e:f){ printf(" "); for(int x=0;x<n;x++) if(e>>x&1) printf("%c",'a'+x); } printf("\n"); }
}

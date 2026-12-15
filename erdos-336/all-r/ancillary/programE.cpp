// programE.cpp: real-profile enumeration in a fixed label universe, mapped into Program B's Q-model vectors.
// Own code (from the definitions only). For n, m, class string J, every unit A < n/2:
//  universe U(A) = { d in [1,r]\{n} : d mod n in {+-jA : j in J} }; n present with b_n = 1; b_d >= 2 for d < n.
//  Enumerate ALL profiles on U(A) (b_d absent or in [lo, r+1-d]) whose LITERAL H (pair edges + top edges) is connected
//  and that are minimal (raising any bottom by one, incl. b_n, or deleting at max, disconnects H); drop BCP profiles.
//  For each survivor: (1) literal l_d vs Prefix Lemma l = r+1+t-b-d with t = [b>=2 & helpers in D];
//  (2) Q-connectivity of the literal lengths; (3) Program B coverage: the vector (min(l_d, LMAX_d)) on the non-A labels is a
//  dumped programB vector key, and some dumped staircase point (vA, vA') <= (l_A, l_A'); (4) for that dumped vector V the
//  real profile's Reach branch (t=1 iff l=V and literal t=1) has real b <= ub, helpers in D, and the ub-BCP test is false.
// usage: programE n m J dumpfile [profile_out]
#include <bits/stdc++.h>
using namespace std;
int n,m,r; vector<int> U; int NU; int B[128]; // B[d] = bottom or 0
static inline bool inP(int x,int y){ int d=y-x; return d>=1 && d<=r && B[d] && x>=B[d]; }
int par[128]; int fnd(int x){ while(par[x]!=x){ par[x]=par[par[x]]; x=par[x]; } return x; }
bool E[128][128];
bool hconn(int* l /*may be null*/){
  for(int i=1;i<=r;i++){ par[i]=i; for(int j=1;j<=r;j++) E[i][j]=0; }
  for(int d=1;d<=r;d++){ if(!B[d]) continue; for(int x=B[d];x+d<=r;x++) E[x][x+d]=1; }
  for(int s1=1;s1<=r;s1++){ if(!inP(s1,r+1)) continue; for(int s2=s1+1;s2<=r;s2++) if(inP(s2,r+1)&&inP(s1+1,s2+1)) E[s1][s2]=1; }
  if(l) for(int d=0;d<=r;d++) l[d]=0;
  int comps=r;
  for(int i=1;i<=r;i++) for(int j=i+1;j<=r;j++) if(E[i][j]){ if(l) l[j-i]++; int a=fnd(i),b=fnd(j); if(a!=b){ par[a]=b; comps--; } }
  return comps==1;
}
int lo(int d){ return d<n?2:1; } int hi(int d){ return r+1-d; }
bool hasBCP(){ for(int p=1;p<=r;p++) if(B[p]) for(int q=p+1;q<=r;q++) if(B[q] && __gcd(p,q)==1 && max(B[p],B[q])+p+q<=r+2) return true; return false; }
// programB dump: key = A + lengths of non-A labels (programB's LV order), value = list of (lA, lA')
map<string, vector<pair<int,int>>> dumpMap;
long cnt[16];
FILE* pout=nullptr;
int A; vector<int> LV; vector<int> LMAX; int iA,iAp;
int md(long x){ x%=n; if(x<0) x+=n; return (int)x; }
void leaf(){
  if(!hconn(nullptr)) return;
  // minimality: raise each bottom by one (delete if at max)
  for(int d=1;d<=r;d++) if(B[d]){ int sv=B[d]; B[d]=(sv+1>hi(d))?0:sv+1; bool c=hconn(nullptr); B[d]=sv; if(c) return; }
  cnt[0]++;
  if(hasBCP()){ cnt[1]++; return; }
  cnt[2]++;
  if(pout){ for(int d=1;d<=r;d++) if(B[d]) fprintf(pout,"%d:%d ",d,B[d]); fprintf(pout,"\n"); }
  int l[128]; hconn(l);
  // (1) Prefix Lemma
  int t[128]; for(int d=1;d<=r;d++){ t[d]=0; if(!B[d]||d==n) continue; int tl=l[d]-(r+1-B[d]-d);
    int h1=r+2-B[d], h2=r+2-B[d]-d; bool tp = B[d]>=2 && h1>=1&&h1<=r&&B[h1] && h2>=1&&h2<=r&&B[h2];
    if(tl!=(tp?1:0)){ cnt[3]++; if(cnt[3]<5){ printf("PREFIX-MISMATCH d=%d b=%d l=%d tp=%d | ",d,B[d],l[d],tp); for(int e=1;e<=r;e++) if(B[e]) printf("%d:%d ",e,B[e]); printf("\n"); } }
    t[d]=tl; }
  for(int d=1;d<=r;d++) if(!B[d] && l[d]){ cnt[3]++; }
  // (2) Q-connectivity
  { vector<int> p(n); iota(p.begin(),p.end(),0); function<int(int)> f=[&](int x){ while(p[x]!=x){ p[x]=p[p[x]]; x=p[x]; } return x; }; int comps=n;
    for(int d=1;d<=r;d++){ if(!B[d]||d==n) continue; for(int y=0;y<l[d];y++){ int a=f(y%n), b=f((y+d)%n); if(a!=b){ p[a]=b; comps--; } } }
    if(comps!=1){ cnt[4]++; return; } }
  // (3) programB coverage
  string key=to_string(A); for(size_t i=0;i<LV.size();i++){ if((int)i==iA||(int)i==iAp) continue; key+=" "+to_string(min(l[LV[i]],LMAX[i])); }
  auto it=dumpMap.find(key); if(it==dumpMap.end()){ cnt[5]++; if(cnt[5]<5){ printf("NOKEY %s | ",key.c_str()); for(int e=1;e<=r;e++) if(B[e]) printf("%d:%d ",e,B[e]); printf("\n"); } return; }
  int la = iA>=0? l[LV[iA]]:0, lap= iAp>=0? l[LV[iAp]]:0;
  int bestv=-1, bestw=-1; for(auto&pt:it->second) if(pt.first<=la && pt.second<=lap){ bestv=pt.first; bestw=pt.second; break; }
  if(bestv<0){ cnt[6]++; if(cnt[6]<5) printf("NODOM %s lA=%d lA'=%d\n",key.c_str(),la,lap); return; }
  cnt[7]++;
  // (4) branch consistency for V
  vector<int> V(LV.size()); for(size_t i=0;i<LV.size();i++) V[i]=min(l[LV[i]],LMAX[i]); if(iA>=0) V[iA]=bestv; if(iAp>=0) V[iAp]=bestw;
  map<int,long> ub; vector<int> hel; bool ok=true;
  for(size_t i=0;i<LV.size();i++){ if(!V[i]) continue; int d=LV[i]; int tt = (l[d]==V[i] && t[d]==1); long u=(long)r+1+tt-V[i]-d; ub[d]=u;
    if(B[d]>u) ok=false; if(tt){ hel.push_back(V[i]); hel.push_back(V[i]+d); } }
  for(int h:hel){ if(h==n) continue; if(h<1||h>r||!B[h]) { ok=false; continue; } long hb=r+1-h; if(B[h]>hb) ok=false; auto j=ub.find(h); if(j!=ub.end()) j->second=min(j->second,hb); else ub[h]=hb; }
  vector<pair<int,long>> W(ub.begin(),ub.end()); W.push_back({n,1}); bool bcp=false;
  for(size_t a=0;a<W.size();a++) for(size_t c=a+1;c<W.size();c++) if(__gcd(W[a].first,W[c].first)==1 && max(W[a].second,W[c].second)+W[a].first+W[c].first<=r+2) bcp=true;
  if(!ok) cnt[8]++; if(bcp) cnt[9]++;
}
long nodes=0;
void dfs(int k){
  nodes++;
  // prune: undecided at lowest bottoms
  if(k<NU){ int sv[64]; for(int i=k;i<NU;i++){ sv[i]=B[U[i]]; B[U[i]]=lo(U[i]); } bool c=hconn(nullptr); for(int i=k;i<NU;i++) B[U[i]]=sv[i]; if(!c) return; }
  else { leaf(); return; }
  int d=U[k];
  B[d]=0; dfs(k+1);
  for(int b=lo(d);b<=hi(d);b++){ B[d]=b; dfs(k+1); }
  B[d]=0;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); m=atoi(argv[2]); string J=argv[3]; r=n+m; set<int> js; for(char c:J) js.insert(c-'0');
  // read dump
  { FILE* f=fopen(argv[4],"r"); char buf[4096]; while(fgets(buf,sizeof buf,f)){ stringstream ss(buf); int a; ss>>a; vector<pair<int,int>> v; string tok; while(ss>>tok){ int d,l; sscanf(tok.c_str(),"%d:%d",&d,&l); v.push_back({d,l}); }
      // identify A, A' by value
      string key=to_string(a); int vA=0,vAp=0; for(auto&p:v){ if(p.first==a) vA=p.second; else if(p.first==n-a) vAp=p.second; else key+=" "+to_string(p.second); }
      dumpMap[key].push_back({vA,vAp}); } fclose(f); }
  if(argc>5) pout=fopen(argv[5],"w");
  long tot[16]={0};
  for(int a=1;2*a<n;a++){ if(__gcd(a,n)!=1) continue; A=a;
    // universe (same rule as programB): residues +-jA
    U.clear(); LV.clear(); LMAX.clear(); iA=iAp=-1;
    for(int d=1;d<=r;d++){ if(d==n) continue; int res=d%n; bool in=false; for(int j:js) if(md((long)j*a)==res||md(-(long)j*a)==res) in=true; if(!in) continue;
      int lm = d<n? r-d : r+1-d; lm=min(lm,n); if(lm<=0) continue; if(d==a) iA=LV.size(); if(d==n-a) iAp=LV.size(); LV.push_back(d); LMAX.push_back(lm);
      if(hi(d)>=lo(d)) U.push_back(d); }
    NU=U.size(); memset(B,0,sizeof B); B[n]=1; memset(cnt,0,sizeof cnt); nodes=0;
    // order: larger domains last
    sort(U.begin(),U.end(),[&](int x,int y){ return hi(x)-lo(x)<hi(y)-lo(y); });
    dfs(0);
    for(int i=0;i<16;i++) tot[i]+=cnt[i];
  }
  printf("REAL n=%d m=%d r=%d J=%s minimal=%ld bcp=%ld survivors=%ld prefixMismatch=%ld notQconn=%ld noKey=%ld noDom=%ld covered=%ld branchViol=%ld branchBCP=%ld\n",
    n,m,r,J.c_str(),tot[0],tot[1],tot[2],tot[3],tot[4],tot[5],tot[6],tot[7],tot[8],tot[9]);
  if(pout) fclose(pout);
}

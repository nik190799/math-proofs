// Program C (64-bit variant): abstract engine for the thin strip at small r, Prefix-Lemma quotient model (no theta, no classes, no caps).
// Model: labels d in [1,r]\{n}; length l_d >= 0 (0 = not an edge label / dropped); Q on Z/n, edges {y, y+d}, 0<=y<l_d,
// must be connected. Pattern = minimal connected length vector (lowering any l_d by 1, incl. 1->0, disconnects).
// For a pattern, each edge label has t in {0,1}: t=0: ub = r+1-l-d (>= 2 below n, >= 1 above);
// t=1: ub = r+2-l-d (>= 2), helpers l and l+d are labels (or n) with ub r+1-h (h<=r; >=2 below n). Arbitrary helpers.
// Branch excluded if a BCP exists at ub (incl. n with b_n=1). Else exact cover C(F) = sum b + M + ceil((M+r)/n) <= TGT.
// usage: programC64 r n [tdelta] [mode] [realfile]
//  mode bits: 1 = no helpers in covers (teeth), 2 = no no-BCP exclusion, 4 = disable partial-cover pruning (validation),
//             8 = no kill list, 16 = covers restricted to pairs (no fill/triple)
#include <bits/stdc++.h>
using namespace std;
int n,r,m; long TGT; int MODE=0; int PMIN=1; int NOFC=0, FCN=100, FCMAX=100;
int gcdi(int a,int b){return b?gcdi(b,a%b):a;}
int md(long x){x%=n; if(x<0)x+=n; return (int)x;}
long costOf(long sb,long M){ return sb+M+(M+r+n-1)/n; }
// ---------------- exact cover (same routine as programA/pc_c4_c8.cpp) ----------------
static int curA[64], bestp[64], tmpA[64];
long evalM(const int*a){ long M=0; for(int i=0;i<n;i++){ if(a[i]>=INT_MAX/2) return -1; if(a[i]>M) M=a[i]; } return M; }
bool coverSearch(const vector<pair<int,long>>& L, long tgt, string& desc, long& found, int level){
  int K=L.size(); const int INF=INT_MAX/2;
  for(int i=0;i<K;i++){ int d=L[i].first; if(gcdi(md(d),n)!=1) continue; long M=(long)(n-1)*d; long C=(long)(n-1)*L[i].second+M+(M+r+n-1)/n;
    if(C<=tgt){ found=C; desc="single "+to_string(d)+"x"+to_string(n-1); return true;} }
  for(int i=0;i<K;i++) for(int j=0;j<K;j++){ if(i==j) continue; int p=L[i].first,q=L[j].first; long bp=L[i].second,bq=L[j].second;
    if(gcdi(gcdi(md(p),md(q)),n)!=1 && level==0) continue;
    for(int x=1;x<n;x++){ if(x*bp + (long)(n-1) > tgt) break;
      for(int t=0;t<n;t++) bestp[t]=INF; for(int a=0;a<=x;a++){ int rr=md((long)a*p); if((long)a*p<bestp[rr]) bestp[rr]=a*p; }
      memcpy(curA,bestp,sizeof(int)*n);
      for(int y=1;y<n;y++){ long sb=x*bp+y*bq; if(sb+(n-1) > tgt) break;
        for(int t=0;t<n;t++){ int s=bestp[md((long)t-(long)y*q)]; if(s<INF && s+y*q<curA[t]) curA[t]=s+y*q; }
        if(level==0){ long M=evalM(curA); if(M>=0){ long C=costOf(sb,M); if(C<=tgt){found=C; desc="pair "+to_string(p)+"x"+to_string(x)+" "+to_string(q)+"x"+to_string(y); return true;} } }
        else { for(int f=0;f<K;f++){ if(f==i||f==j) continue; int fv=L[f].first; long bf=L[f].second;
            memcpy(tmpA,curA,sizeof(int)*n);
            for(int z=1;z<=level;z++){ long sbz=sb+z*bf; if(sbz+(n-1)>tgt) break;
              for(int t=0;t<n;t++){ int s=curA[md((long)t-(long)z*fv)]; if(s<INF && s+z*fv<tmpA[t]) tmpA[t]=s+z*fv; }
              long M=evalM(tmpA); if(M>=0){ long C=costOf(sbz,M); if(C<=tgt){found=C; desc="pair+fill "+to_string(p)+"x"+to_string(x)+" "+to_string(q)+"x"+to_string(y)+" "+to_string(fv)+"x"+to_string(z); return true;} } } } }
      } } }
  return false;
}
bool coverGeneral3(const vector<pair<int,long>>& L, long tgt, string& desc, long& found){
  int K=L.size(); const int INF=INT_MAX/2; vector<int> a1(n),a2(n),a3(n);
  for(int i=0;i<K;i++) for(int j=i+1;j<K;j++) for(int k=j+1;k<K;k++){
    int p=L[i].first,q=L[j].first,s=L[k].first; long bp=L[i].second,bq=L[j].second,bs=L[k].second;
    if(gcdi(gcdi(gcdi(md(p),md(q)),md(s)),n)!=1) continue;
    for(int x=1;x<n;x++){ if(x*bp+(n-1)>tgt) break;
      fill(a1.begin(),a1.end(),INF); for(int a=0;a<=x;a++){int rr=md((long)a*p); a1[rr]=min(a1[rr],a*p);}
      a2=a1;
      for(int y=1;y<n;y++){ if(x*bp+y*bq+(n-1)>tgt) break;
        for(int t=0;t<n;t++){ int v=a1[md((long)t-(long)y*q)]; if(v<INF) a2[t]=min(a2[t],v+y*q);}
        a3=a2;
        for(int z=1;z<n;z++){ long sb=x*bp+y*bq+z*bs; if(sb+(n-1)>tgt) break;
          for(int t=0;t<n;t++){ int v=a2[md((long)t-(long)z*s)]; if(v<INF) a3[t]=min(a3[t],v+z*s);}
          long M=evalM(a3.data()); if(M>=0){ long C=costOf(sb,M); if(C<=tgt){found=C; desc="triple "+to_string(p)+"x"+to_string(x)+" "+to_string(q)+"x"+to_string(y)+" "+to_string(s)+"x"+to_string(z); return true;} } } } } }
  return false;
}
struct Fam{vector<pair<int,int>> f; string desc;};
deque<Fam> fcache;
bool evalFam(const Fam& F,const map<int,long>& bm,long tgt,long& C){
  const int INF=INT_MAX/2; int a[64]; for(int t=0;t<n;t++)a[t]=INF; a[0]=0; long sb=0;
  for(auto&pr:F.f){ auto it=bm.find(pr.first); if(it==bm.end()) return false; sb+=pr.second*it->second; if(sb+n-1>tgt) return false;
    for(int c=0;c<pr.second;c++){ int b2[64]; memcpy(b2,a,sizeof(int)*n); int d=pr.first;
      for(int t=0;t<n;t++) if(a[t]<INF){ int u=md((long)t+d); if(a[t]+d<b2[u]) b2[u]=a[t]+d; } memcpy(a,b2,sizeof(int)*n);} }
  long M=evalM(a); if(M<0) return false; C=costOf(sb,M); return C<=tgt; }
Fam parseFam(const string& desc){ Fam F; F.desc=desc; stringstream ss(desc); string w; ss>>w; while(ss>>w){ size_t x=w.find('x'); F.f.push_back({stoi(w.substr(0,x)),stoi(w.substr(x+1))}); } return F; }
// full cover test with memo; quick=true: singles/pairs + cache only
unordered_map<string,int> memoFull, memoQuick;
long nCoverCalls=0;
FILE* certf=nullptr;
int cover(vector<pair<int,long>> key, bool quick, string* outdesc=nullptr){
  sort(key.begin(),key.end());
  string ks; for(auto&p:key){ ks+=to_string(p.first)+"/"+to_string(p.second)+" "; }
  auto& memo = quick? memoQuick: memoFull;
  auto it=memo.find(ks); if(it!=memo.end() && !outdesc) return it->second;
  nCoverCalls++;
  map<int,long> bm(key.begin(),key.end()); string desc; long found=0; int res=0;
  for(size_t fi=0;fi<fcache.size();fi++){ long C; if(evalFam(fcache[fi],bm,TGT,C)){ res=1; desc=fcache[fi].desc; Fam F=fcache[fi]; fcache.erase(fcache.begin()+fi); fcache.push_front(F); break; } }
  if(!res){
    if(coverSearch(key,TGT,desc,found,0)) res=1;
    else if(!quick && !(MODE&16)){ if(coverSearch(key,TGT,desc,found,2)) res=1; else if(coverGeneral3(key,TGT,desc,found)) res=1; }
    if(res){ fcache.push_front(parseFam(desc)); if((int)fcache.size()>FCMAX) fcache.pop_back(); }
  }
  memo[ks]=res; if(res && !quick) memoQuick[ks]=1;
  if(outdesc) *outdesc=desc;
  return res;
}
// ---------------- labels ----------------
vector<int> LBV; int NL; int lmaxv[64], lov[64], idxOf[128];
bool kill2[64][64], kill1[64];
// ---------------- Q connectivity ----------------
bool qconn(const int* len){ // len indexed by label index
  uint64_t adj[64]; for(int v=0;v<n;v++) adj[v]=0;
  for(int i=0;i<NL;i++){ int l=min(len[i],n); int d=LBV[i]%n; for(int y=0;y<l;y++){ int z=(y+d)%n; adj[y]|=1ull<<z; adj[z]|=1ull<<y; } }
  uint64_t seen=1, fr=1; uint64_t all=(n==64)?~0ull:((1ull<<n)-1);
  while(fr){ uint64_t nf=0; for(uint64_t f=fr; f; f&=f-1){ int v=__builtin_ctzll(f); nf|=adj[v]; } nf&=~seen; seen|=nf; fr=nf; }
  return seen==all;
}
// ---------------- engine ----------------
int len[64]; long stLeaf=0, stNonMin=0, stPruneCert=0, stExcl=0, stFail=0, stCertLeaf=0, stNodes=0, stBr=0;
unordered_set<string> leafKeys; bool recordLeaves=false;
string lkey(const int* L){ string s; for(int i=0;i<NL;i++) if(L[i]>0){ s+=to_string(LBV[i])+":"+to_string(L[i])+" "; } return s; }
int failPrint=0;
// returns 1 certified, 0 fail, -1 excluded (no feasible branch)
int evalPattern(const int* L, bool verbose){
  vector<int> pres; for(int i=0;i<NL;i++) if(L[i]>0) pres.push_back(i);
  int k=pres.size(); bool anyFeas=false;
  for(int tm=0; tm<(1<<k); tm++){
    map<int,long> ub; bool bad=false; vector<int> helpers;
    for(int a=0;a<k && !bad;a++){ int i=pres[a], d=LBV[i], l=L[i]; int t=tm>>a&1; long b=r+1+t-l-d;
      if(t){ if(b<2){bad=true;break;} helpers.push_back(l); helpers.push_back(l+d); }
      else if(b<lov[i]){bad=true;break;}
      ub[d]=b; }
    if(bad) continue;
    for(int h:helpers){ if(h==n) continue; if(h>r||h<1){bad=true;break;} long hb=r+1-h; if(h<n && hb<2){bad=true;break;}
      auto it=ub.find(h); if(it!=ub.end()) it->second=min(it->second,hb); else ub[h]=hb; }
    if(bad) continue;
    // BCP exclusion (n present with b_n = 1)
    if(!(MODE&2)){ bool bcp=false; vector<pair<int,long>> V(ub.begin(),ub.end()); V.push_back({n,1});
      for(size_t a=0;a<V.size()&&!bcp;a++) for(size_t c=a+1;c<V.size();c++){ int p=V[a].first,q=V[c].first; if(gcdi(p,q)!=1) continue; if(max(V[a].second,V[c].second)+p+q<=r+2){bcp=true;break;} }
      if(bcp){ if(certf){ fprintf(certf,"%d %d |",r,n); for(int a=0;a<k;a++) fprintf(certf," %d:%d:%d",LBV[pres[a]],L[pres[a]],tm>>a&1); fprintf(certf," | %d | BCP\n",tm);} continue; } }
    anyFeas=true; stBr++;
    vector<pair<int,long>> key;
    for(auto&p:ub){ if(MODE&1){ bool isEdge=false; for(int i:pres) if(LBV[i]==p.first) isEdge=true; if(!isEdge) continue; } key.push_back(p); }
    // kill list: a killed pair (max bottoms) among present values
    bool killed=false;
    if(!(MODE&8)) for(size_t a=0;a<key.size()&&!killed;a++){ int ia=idxOf[key[a].first]; if(ia<0) continue; if(kill1[ia]) killed=true;
      for(size_t c=a+1;c<key.size();c++){ int ic=idxOf[key[c].first]; if(ic>=0 && kill2[ia][ic]){killed=true;break;} } }
    if(killed){ if(certf){ fprintf(certf,"%d %d |",r,n); for(int a=0;a<k;a++) fprintf(certf," %d:%d:%d",LBV[pres[a]],L[pres[a]],tm>>a&1); fprintf(certf," | %d | KILL\n",tm);} continue; }
    string desc; int ok=cover(key,false, certf? &desc: nullptr);
    if(!ok){ if(verbose && failPrint<20){ failPrint++; printf("FAIL r=%d n=%d tm=%d pattern=%s ub:",r,n,tm,lkey(L).c_str()); for(auto&p:key) printf(" %d/%ld",p.first,p.second); printf("\n"); } return 0; }
    if(certf){ fprintf(certf,"%d %d |",r,n); for(int a=0;a<k;a++) fprintf(certf," %d:%d:%d",LBV[pres[a]],L[pres[a]],tm>>a&1); fprintf(certf," | %d |",tm); for(auto&p:key) fprintf(certf," %d/%ld",p.first,p.second); fprintf(certf," | %s\n",desc.c_str()); }
  }
  return anyFeas?1:-1;
}
vector<int> presentIdx;
// Pareto tables: for label indices i<j, entries (x copies of LBV[i], y of LBV[j], M = max least rep), x+y>=1
struct PE{short x,y; int M;}; vector<PE> PT[64][64];
void buildPT(){
  const int INF=INT_MAX/2;
  for(int i=0;i<NL;i++) for(int j=i+1;j<NL;j++){
    int p=LBV[i], q=LBV[j]; vector<int> G0(n,INF), G(n), H(n); vector<int> Mp(n*n,INF);
    G0[0]=0;
    for(int x=0;x<n;x++){ if(x>0){ int z=md((long)x*p); G0[z]=min(G0[z],x*p);} G=G0;
      for(int y=0;y<n;y++){ if(y>0){ for(int z=0;z<n;z++){ int zz=md((long)z-q); int c=G[zz]<INF?G[zz]+q:INF; H[z]=min(G[z],c);} G=H; }
        int M=0; for(int z=0;z<n;z++) M=max(M,G[z]); Mp[x*n+y]=M; } }
    for(int x=0;x<n;x++) for(int y=0;y<n;y++){ int M=Mp[x*n+y]; if(M>=INF) continue; if(x>0&&Mp[(x-1)*n+y]<=M) continue; if(y>0&&Mp[x*n+y-1]<=M) continue; PT[i][j].push_back({(short)x,(short)y,M}); }
  }
}
// quick exact cover test: singles and pairs (all counts) of present labels at bottoms bb[]
bool quickPairs(const vector<int>& idx, const long* bb){
  for(size_t a=0;a<idx.size();a++) for(size_t c=a+1;c<idx.size();c++){ int i=idx[a], j=idx[c]; long bi=bb[a], bj=bb[c]; if(i>j){ swap(i,j); swap(bi,bj);} 
    for(auto&e:PT[i][j]){ long C=e.x*bi+e.y*bj+e.M+(e.M+r+n-1)/n; if(C<=TGT) return true; } }
  if(idx.size()==1){ int i=idx[0]; if(gcdi(LBV[i]%n,n)==1){ long M=(long)(n-1)*LBV[i]; if((n-1)*bb[0]+M+(M+r+n-1)/n<=TGT) return true; } }
  return false;
}
bool compatible(int i){ if(!(MODE&8) && kill1[i]) return false; if(MODE&8) return true; for(int j:presentIdx) if(kill2[i][j]) return false; return true; }
void dfs(int i){
  stNodes++;
  if((stNodes&((1<<24)-1))==0){ fprintf(stderr,"prog nodes=%ld leaves=%ld nonmin=%ld pruned=%ld fail=%ld calls=%ld depth=%d lens=%s\n",stNodes,stLeaf,stNonMin,stPruneCert,stFail,nCoverCalls,i,lkey(len).c_str()); }
  if(qconn(len)){ // leaf: rest 0
    // minimality
    for(int j:presentIdx){ len[j]--; bool c=qconn(len); len[j]++; if(c){ stNonMin++; return; } }
    stLeaf++; if(stLeaf%200==0) fprintf(stderr,"leaf %ld nodes %ld fail %ld br %ld clock %.1f %s\n",stLeaf,stNodes,stFail,stBr,(double)clock()/CLOCKS_PER_SEC,lkey(len).c_str()); if(recordLeaves) leafKeys.insert(lkey(len));
    int res=evalPattern(len,true);
    if(res==1) stCertLeaf++; else if(res==0){ stFail++; if(getenv("MAXFAIL") && stFail>=atol(getenv("MAXFAIL"))){ printf("STOP at FAIL=%ld after leaves=%ld nodes=%ld\n",stFail,stLeaf,stNodes); exit(0);} } else stExcl++;
    return; }
  if(i==NL) return;
  // feasibility: rest at max (compatible ones)
  { int tmp[64]; memcpy(tmp,len,sizeof(int)*NL); for(int j=i;j<NL;j++) if(compatible(j)) tmp[j]=lmaxv[j]; if(!qconn(tmp)) return; }
  len[i]=0; dfs(i+1);
  if(!compatible(i)) return;
  presentIdx.push_back(i);
  // partial-cover prune: decided labels at worst ub r+2-l-d (t=1, no helpers) >= every completion's ub.
  // Cover success is monotone in l (ub decreases), so find the least certified l by binary search.
  int lcut=lmaxv[i]+1;
  if(!(MODE&4) && (int)presentIdx.size()>=PMIN){
    auto ok=[&](int l)->bool{ len[i]=l; long bb[64]; for(size_t a=0;a<presentIdx.size();a++){ int j=presentIdx[a]; bb[a]=(long)r+2-len[j]-LBV[j]; } nCoverCalls++; if(quickPairs(presentIdx,bb)) return true;
      if((int)presentIdx.size()<3 || NOFC) return false;
      map<int,long> bm; for(size_t a=0;a<presentIdx.size();a++) bm[LBV[presentIdx[a]]]=bb[a];
      for(size_t fi=0;fi<fcache.size() && (int)fi<FCN;fi++){ long C; if(evalFam(fcache[fi],bm,TGT,C)) return true; }
      return false; };
    if(ok(lmaxv[i])){ int lo=0, hi=lmaxv[i]; while(hi-lo>1){ int mid=(lo+hi)/2; if(ok(mid)) hi=mid; else lo=mid; } lcut=hi; stPruneCert++; }
  }
  for(int l=1;l<lcut;l++){ len[i]=l; dfs(i+1); }
  len[i]=0; presentIdx.pop_back();
}
int main(int argc,char**argv){
  r=atoi(argv[1]); n=atoi(argv[2]); long tdelta=argc>3?atol(argv[3]):0; MODE=argc>4?atoi(argv[4]):0;
  const char* realf=argc>5?argv[5]:nullptr; if(getenv("CERT")) certf=fopen(getenv("CERT"),"w");
  m=r-n; long T=(long)r*(r+4)/3; TGT=T+n-r-tdelta;
  memset(idxOf,-1,sizeof(idxOf));
  if(getenv("PMIN")) PMIN=atoi(getenv("PMIN")); if(getenv("NOFC")) NOFC=1; if(getenv("FCN")) FCN=atoi(getenv("FCN")); if(getenv("FCMAX")) FCMAX=atoi(getenv("FCMAX"));
  int ORD=getenv("ORD")?atoi(getenv("ORD")):0;
  for(int d=r; d>=1; d--){ if(d==n) continue; int lo=d<n?2:1; if(r+1-d<lo) continue; LBV.push_back(d); }
  if(ORD==1) reverse(LBV.begin(),LBV.end());
  if(ORD==2) stable_sort(LBV.begin(),LBV.end(),[&](int a,int b){ return gcdi(a%n,n)<gcdi(b%n,n); }); // units first, then by gcd, d descending inside
  if(ORD==3){ stable_sort(LBV.begin(),LBV.end(),[&](int a,int b){ return gcdi(a%n,n)<gcdi(b%n,n); }); }
  NL=LBV.size(); for(int i=0;i<NL;i++){ idxOf[LBV[i]]=i; lov[i]=LBV[i]<n?2:1; lmaxv[i]=min(r-LBV[i], n); }
  int nk=0;
  for(int i=0;i<NL;i++){ string ds; long f; vector<pair<int,long>> k1={{LBV[i],(long)r+1-LBV[i]}}; kill1[i]=coverSearch(k1,TGT,ds,f,0); }
  for(int i=0;i<NL;i++) for(int j=i+1;j<NL;j++){ vector<pair<int,long>> k2={{LBV[i],(long)r+1-LBV[i]},{LBV[j],(long)r+1-LBV[j]}}; string ds; long f;
    kill2[i][j]=kill2[j][i]=coverSearch(k2,TGT,ds,f,0); nk+=kill2[i][j]; }
  fprintf(stderr,"kills done %.1f\n",(double)clock()/CLOCKS_PER_SEC); buildPT(); fprintf(stderr,"PT done %.1f\n",(double)clock()/CLOCKS_PER_SEC);
  if(realf) recordLeaves=true;
  memset(len,0,sizeof(len));
  auto t0=clock();
  dfs(0);
  printf("r=%d n=%d m=%d TGT=%ld labels=%d kills=%d/%d kill1=%d nodes=%ld leaves=%ld nonmin=%ld prunedCert=%ld certLeaf=%ld excluded=%ld FAIL=%ld branches=%ld coverCalls=%ld cpu=%.1fs\n",
    r,n,m,TGT,NL,nk,NL*(NL-1)/2,(int)count(kill1,kill1+NL,true),stNodes,stLeaf,stNonMin,stPruneCert,stCertLeaf,stExcl,stFail,stBr,nCoverCalls,(double)(clock()-t0)/CLOCKS_PER_SEC);
  if(realf){ // validation against real profiles: "d:b ..." per line (first field group before '|')
    FILE* f=fopen(realf,"r"); char buf[4096]; long tot=0, notQ=0, inLeaf=0, byPrune=0, missing=0, notCert=0;
    while(fgets(buf,sizeof buf,f)){ string s(buf); s=s.substr(0,s.find('|')); stringstream ss(s); string w; map<int,int> B;
      while(ss>>w){ size_t c=w.find(':'); B[stoi(w.substr(0,c))]=stoi(w.substr(c+1)); }
      tot++; int L[64]={0}, L0[64]={0};
      for(auto&p:B){ int d=p.first; if(d==n) continue; int i=idxOf[d]; if(i<0){ printf("REAL label out of universe %d\n",d); continue; }
        int l0=r+1-p.second-d; int t=0; if(p.second>=2){ int h1=l0+1,h2=l0+1+d; bool o1=(h1==n)||B.count(h1), o2=(h2==n)||B.count(h2); t=o1&&o2; }
        L0[i]=l0; L[i]=min(l0+t,n); }
      if(!qconn(L)){ notQ++; if(notQ<5) printf("REAL not Q-connected: %s\n",buf); continue; }
      // greedy lowering to a minimal vector
      bool ch=true; while(ch){ ch=false; for(int i=0;i<NL;i++) if(L[i]>0){ L[i]--; if(qconn(L)) ch=true; else L[i]++; } }
      string k=lkey(L);
      if(leafKeys.count(k)){ inLeaf++; int res=evalPattern(L,false); if(res!=1){ notCert++; printf("REAL leaf not certified res=%d %s",res,buf);} }
      else { vector<pair<int,long>> key; for(int i=0;i<NL;i++) if(L[i]>0) key.push_back({LBV[i],(long)r+2-L[i]-LBV[i]});
        if(cover(key,false)) byPrune++; else { missing++; if(missing<5) printf("REAL MISSING %s -> %s\n",buf,k.c_str()); } }
    }
    printf("VALIDATE r=%d n=%d real=%ld notQconnected=%ld inLeafSet=%ld(notCert %ld) inPrunedSubtree=%ld MISSING=%ld\n",r,n,tot,notQ,inLeaf,notCert,byPrune,missing);
  }
  if(certf) fclose(certf);
}

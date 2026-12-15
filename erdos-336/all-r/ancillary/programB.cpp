// programB.cpp: engine for the PC and Q models (own code, written from the definitions; independent of programA/).
// Universe: labels d in [1,r]\{n} with d mod n == j*A (mod n) for j in +-J (class set), A unit < n/2.
// Model PC: label d (class j) has arcs [iA, iA+l) (j>0, i=0..j-1) / [-iA, -iA+l) (j<0, i=1..|j|); union must miss <=1 residue;
//           plus gcd(edge labels, n) = 1.
// Model Q : graph on Z/n with edges {y, y+d}, 0<=y<l_d, must be connected (Prefix-Lemma quotient, as in programC.cpp).
// Lengths: 0 <= l_d <= lmax_d = min(n, r-d (d<n) / r+1-d (d>n), cap for |j|=3 if cap3>=0).
// Enumeration: DFS over all labels except A (value A) and A' (value n-A); per leaf the exact Pareto staircase of (l_A,l_A').
// Pruning: decided labels at worst bottoms r+2-l-d have an exact cover => every larger length / every completion certified.
// Covers: C(F) = sum b + M + ceil((M+r)/n) <= TGT = floor(r(r+4)/3) - m, exact M (least sub-multiset sum per residue).
// Failures: refinement by Reach-Lemma branches per edge label (b <= r+1-l-d, or b = r+2-l-d and helpers l, l+d in D),
//           b>=2 below n, BCP exclusion at upper bounds (with n, b_n=1), covers over labels+helpers (pairs, pair+fill, triples).
// usage: programB n m J mode(0 PC,1 Q) cap3(-1 none) tdelta flags [Alist comma or 'all'] ; flags: 1 = no refinement (teeth)
#include <bits/stdc++.h>
using namespace std;
int n,m,r; long TGT; int MODEL, CAP3, FLAGS; long TD;
int gcdi(int a,int b){ return b?gcdi(b,a%b):a; }
int md(long x){ x%=n; if(x<0)x+=n; return (int)x; }
long costOf(long sb,long M){ return sb+M+(M+r+n-1)/n; }
const int INF=INT_MAX/4;
// ---------------- labels for the current A ----------------
int A; vector<int> LV, LJ, LMAX; int NL; int iA=-1, iAp=-1; vector<int> other;
// ---------------- pair Pareto tables (x copies of i, y of j, x+y<=n) ----------------
struct PE{ int x,y,M; };
map<pair<int,int>, vector<PE>> PT;
const vector<PE>& pairTab(int p,int q){ // p<q values
  auto key=make_pair(p,q); auto it=PT.find(key); if(it!=PT.end()) return it->second;
  vector<PE>& out=PT[key];
  if(gcdi(gcdi(md(p),md(q)),n)!=1) return out;
  vector<int> f(n),g(n); vector<int> Mrow(n+1,INF), Mprev(n+1,INF);
  for(int x=0;x<=n;x++){
    fill(f.begin(),f.end(),INF); for(int a=0;a<=x;a++){ int t=md((long)a*p); f[t]=min(f[t],a*p); }
    g=f; fill(Mrow.begin(),Mrow.end(),INF);
    for(int y=0;x+y<=n;y++){
      if(y>0){ for(int t=0;t<n;t++){ int s=f[md((long)t-(long)y*q)]; if(s<INF && s+y*q<g[t]) g[t]=s+y*q; } }
      int M=0; for(int t=0;t<n;t++){ if(g[t]>M) M=g[t]; }
      Mrow[y]=M;
      if(M<INF){ bool dom=(y>0 && Mrow[y-1]<=M) || (x>0 && Mprev[y]<=M); if(!dom) out.push_back({x,y,M}); }
    }
    Mprev=Mrow;
  }
  return out;
}
// ---------------- cover tests ----------------
// key: (value, bottom). Returns best cost found by pairs/singles (LONG_MAX if none).
long quickBest(const vector<pair<int,long>>& key, string* desc){
  long best=LONG_MAX;
  for(size_t a=0;a<key.size();a++){ int d=key[a].first; if(gcdi(md(d),n)==1){ long M=(long)(n-1)*d; long C=costOf((n-1)*key[a].second,M); if(C<best){best=C; if(desc) *desc="single "+to_string(d)+"x"+to_string(n-1);} } }
  for(size_t a=0;a<key.size();a++) for(size_t c=a+1;c<key.size();c++){
    int p=key[a].first,q=key[c].first; long bp=key[a].second,bq=key[c].second; if(p>q){ swap(p,q); swap(bp,bq);}
    for(auto&e:pairTab(p,q)){ long C=e.x*bp+e.y*bq+e.M+(e.M+r+n-1)/n; if(C<best){ best=C; if(desc) *desc="pair "+to_string(p)+"x"+to_string(e.x)+" "+to_string(q)+"x"+to_string(e.y);} } }
  return best;
}
bool quickOK(const vector<pair<int,long>>& key){
  for(size_t a=0;a<key.size();a++){ int d=key[a].first; if(gcdi(md(d),n)==1){ long M=(long)(n-1)*d; if(costOf((n-1)*key[a].second,M)<=TGT) return true; } }
  for(size_t a=0;a<key.size();a++) for(size_t c=a+1;c<key.size();c++){
    int p=key[a].first,q=key[c].first; long bp=key[a].second,bq=key[c].second; if(p>q){ swap(p,q); swap(bp,bq);}
    for(auto&e:pairTab(p,q)){ if(e.x*bp+e.y*bq+e.M+(e.M+r+n-1)/n<=TGT) return true; } }
  return false;
}
// exact family evaluation
long famCost(const vector<pair<int,int>>& F, const map<int,long>& bm){
  vector<int> a(n,INF), b2(n); a[0]=0; long sb=0;
  for(auto&pr:F){ auto it=bm.find(pr.first); if(it==bm.end()) return LONG_MAX; sb+=pr.second*it->second;
    for(int c=0;c<pr.second;c++){ b2=a; int d=pr.first; for(int t=0;t<n;t++) if(a[t]<INF){ int u=md((long)t+d); if(a[t]+d<b2[u]) b2[u]=a[t]+d; } a=b2; } }
  long M=0; for(int t=0;t<n;t++){ if(a[t]>=INF) return LONG_MAX; M=max(M,(long)a[t]); } return costOf(sb,M);
}
deque<vector<pair<int,int>>> fcache;
// heavier: pair + 1..2 fill copies of a third label; triples (all counts) — exact DP
bool heavy(const vector<pair<int,long>>& key, string& desc){
  map<int,long> bm(key.begin(),key.end());
  for(size_t i=0;i<fcache.size();i++){ long C=famCost(fcache[i],bm); if(C<=TGT){ auto F=fcache[i]; fcache.erase(fcache.begin()+i); fcache.push_front(F); desc="cache"; for(auto&pr:F) desc+=" "+to_string(pr.first)+"x"+to_string(pr.second); return true; } }
  int K=key.size(); vector<int> f(n),g(n),h(n),h2(n);
  auto found=[&](vector<pair<int,int>> F,string d){ desc=d; fcache.push_front(F); if(fcache.size()>50) fcache.pop_back(); return true; };
  // pair + fill
  for(int i=0;i<K;i++) for(int j=0;j<K;j++){ if(i==j) continue; int p=key[i].first,q=key[j].first; long bp=key[i].second,bq=key[j].second;
    for(int x=1;x<n;x++){ if(x*bp+n-1>TGT) break; fill(f.begin(),f.end(),INF); for(int a=0;a<=x;a++){ int t=md((long)a*p); f[t]=min(f[t],a*p);} g=f;
      for(int y=1;y<n;y++){ long sb=x*bp+y*bq; if(sb+n-1>TGT) break; for(int t=0;t<n;t++){ int s=f[md((long)t-(long)y*q)]; if(s<INF&&s+y*q<g[t]) g[t]=s+y*q; }
        for(int k=0;k<K;k++){ if(k==i||k==j) continue; int s3=key[k].first; long b3=key[k].second; h=g;
          for(int z=1;z<=2;z++){ long sbz=sb+z*b3; if(sbz+n-1>TGT) break; h2=h; for(int t=0;t<n;t++){ int s=g[md((long)t-(long)z*s3)]; if(s<INF&&s+z*s3<h2[t]) h2[t]=s+z*s3; } h=h2;
            long M=0; bool ok=true; for(int t=0;t<n;t++){ if(h[t]>=INF){ok=false;break;} M=max(M,(long)h[t]); }
            if(ok && costOf(sbz,M)<=TGT) return found({{p,x},{q,y},{s3,z}},"pair+fill "+to_string(p)+"x"+to_string(x)+" "+to_string(q)+"x"+to_string(y)+" "+to_string(s3)+"x"+to_string(z)); } } } } }
  // triples all counts
  for(int i=0;i<K;i++) for(int j=i+1;j<K;j++) for(int k=j+1;k<K;k++){
    int p=key[i].first,q=key[j].first,s3=key[k].first; long bp=key[i].second,bq=key[j].second,b3=key[k].second;
    if(gcdi(gcdi(gcdi(md(p),md(q)),md(s3)),n)!=1) continue;
    for(int x=1;x<n;x++){ if(x*bp+n-1>TGT) break; fill(f.begin(),f.end(),INF); for(int a=0;a<=x;a++){ int t=md((long)a*p); f[t]=min(f[t],a*p);} g=f;
      for(int y=1;y<n;y++){ if(x*bp+y*bq+n-1>TGT) break; for(int t=0;t<n;t++){ int s=f[md((long)t-(long)y*q)]; if(s<INF&&s+y*q<g[t]) g[t]=s+y*q; } h=g;
        for(int z=1;z<n;z++){ long sb=x*bp+y*bq+z*b3; if(sb+n-1>TGT) break; for(int t=0;t<n;t++){ int s=g[md((long)t-(long)z*s3)]; if(s<INF&&s+z*s3<h[t]) h[t]=s+z*s3; }
          long M=0; bool ok=true; for(int t=0;t<n;t++){ if(h[t]>=INF){ok=false;break;} M=max(M,(long)h[t]); }
          if(ok && costOf(sb,M)<=TGT) return found({{p,x},{q,y},{s3,z}},"triple "+to_string(p)+"x"+to_string(x)+" "+to_string(q)+"x"+to_string(y)+" "+to_string(s3)+"x"+to_string(z)); } } } }
  return false;
}
// ---------------- stats ----------------
long sVec=0, sQuick=0, sHeavy=0, sRef=0, sFail=0, sPrune=0, sRefBr=0, sRefBCP=0; long minMargin=LONG_MAX; string minMarginVec;
FILE* certf=nullptr; long certEvery=0;
string vecStr(const vector<int>& L){ string s; for(int i=0;i<NL;i++) if(L[i]>0) s+=to_string(LV[i])+":"+to_string(L[i])+" "; return s; }
// refinement of a failing vector
bool refine(const vector<int>& L, string& why){
  vector<int> pres; for(int i=0;i<NL;i++) if(L[i]>0) pres.push_back(i);
  int k=pres.size(); bool allok=true; int feas=0;
  for(int tm=0;tm<(1<<k);tm++){
    map<int,long> ub; bool bad=false; vector<int> hel;
    for(int a=0;a<k&&!bad;a++){ int i=pres[a], d=LV[i], l=L[i], t=tm>>a&1; long b=(long)r+1+t-l-d; int lo=d<n?2:1; if(b<lo){bad=true;break;} ub[d]=b; if(t){ hel.push_back(l); hel.push_back(l+d);} }
    if(bad) continue;
    for(int h:hel){ if(h==n) continue; if(h<1||h>r){bad=true;break;} long hb=r+1-h; if(h<n&&hb<2){bad=true;break;} auto it=ub.find(h); if(it!=ub.end()) it->second=min(it->second,hb); else ub[h]=hb; }
    if(bad) continue;
    vector<pair<int,long>> V(ub.begin(),ub.end()); V.push_back({n,1}); bool bcp=false;
    for(size_t a=0;a<V.size()&&!bcp;a++) for(size_t c=a+1;c<V.size();c++) if(gcdi(V[a].first,V[c].first)==1 && max(V[a].second,V[c].second)+V[a].first+V[c].first<=r+2){bcp=true;break;}
    if(bcp){ sRefBCP++; if(certf) fprintf(certf,"REFBCP n=%d m=%d A=%d tm=%d | %s|\n",n,m,A,tm,vecStr(L).c_str()); continue; }
    feas++; sRefBr++;
    vector<pair<int,long>> key(ub.begin(),ub.end()); string desc; long best=quickBest(key,&desc);
    if(best<=TGT){ if(certf) { fprintf(certf,"REF n=%d m=%d A=%d tm=%d | %s| ",n,m,A,tm,vecStr(L).c_str()); for(auto&p:key) fprintf(certf,"%d/%ld ",p.first,p.second); fprintf(certf,"| %s\n",desc.c_str()); } continue; }
    if(heavy(key,desc)){ if(certf){ fprintf(certf,"REF n=%d m=%d A=%d tm=%d | %s| ",n,m,A,tm,vecStr(L).c_str()); for(auto&p:key) fprintf(certf,"%d/%ld ",p.first,p.second); fprintf(certf,"| %s\n",desc.c_str()); } continue; }
    why="branch tm="+to_string(tm)+" ub:"; for(auto&p:key) why+=" "+to_string(p.first)+"/"+to_string(p.second);
    allok=false; break;
  }
  return allok;
}
FILE* dumpf=nullptr;
void evalVec(const vector<int>& L){
  sVec++; if(dumpf){ fprintf(dumpf,"%d",A); for(int i=0;i<NL;i++) fprintf(dumpf," %d:%d",LV[i],L[i]); fprintf(dumpf,"\n"); }
  vector<pair<int,long>> key; for(int i=0;i<NL;i++) if(L[i]>0) key.push_back({LV[i],(long)r+2-L[i]-LV[i]});
  string desc; long best=quickBest(key,(certf&&certEvery&&sVec%certEvery==0)?&desc:nullptr);
  if(best<=TGT){ sQuick++; if(TGT-best<minMargin){ minMargin=TGT-best; minMarginVec="n="+to_string(n)+" A="+to_string(A)+" "+vecStr(L); }
    if(!desc.empty()){ fprintf(certf,"VEC n=%d m=%d A=%d | %s| ",n,m,A,vecStr(L).c_str()); for(auto&p:key) fprintf(certf,"%d/%ld ",p.first,p.second); fprintf(certf,"| %s\n",desc.c_str()); }
    return; }
  if(heavy(key,desc)){ sHeavy++; return; }
  sRef++;
  string why;
  if(FLAGS&1){ sFail++; if(sFail<=10) printf("FAIL(noref) n=%d m=%d A=%d %s\n",n,m,A,vecStr(L).c_str()); return; }
  if(!refine(L,why)){ sFail++; if(sFail<=20) printf("FAIL n=%d m=%d A=%d %s %s\n",n,m,A,vecStr(L).c_str(),why.c_str()); }
  else if(sRef<=5 || getenv("SHOWREF")) printf("  refined-ok n=%d m=%d A=%d %s\n",n,m,A,vecStr(L).c_str());
}
// ---------------- connectivity ----------------
vector<int> cov; // PC coverage counters
vector<vector<int>> startsOf; // arc starts per label
void arcAdd(int i,int l,int s){ for(int st:startsOf[i]) for(int y=0;y<l;y++) cov[md((long)st+y)]+=s; }
// DSU for Q
vector<int> par; int fnd(int x){ while(par[x]!=x){ par[x]=par[par[x]]; x=par[x]; } return x; }
int comps;
void unite(int a,int b){ a=fnd(a); b=fnd(b); if(a!=b){ par[a]=b; comps--; } }
bool qconnWith(const vector<int>& L){ par.resize(n); for(int i=0;i<n;i++) par[i]=i; comps=n;
  for(int i=0;i<NL;i++){ int d=LV[i]%n; for(int y=0;y<L[i];y++) unite(y,(y+d)%n); } return comps==1; }
vector<int> Lcur;
int gcdOthersPresent(){ int g=n; for(int i=0;i<NL;i++) if(Lcur[i]>0) g=gcdi(g,LV[i]%n); return g; }
void leaf(){
  // staircase for (A, A')
  int la=iA>=0?LMAX[iA]:0, lap=iAp>=0?LMAX[iAp]:0;
  vector<pair<int,int>> pts;
  if(MODEL==0){
    vector<int> U; for(int p=0;p<n;p++) if(cov[p]==0) U.push_back(p); // sorted by dA = p
    int u=U.size(); vector<int> t1(u+1,-1), t2(u+1,-1); // suffix top-2 of dA' = (p+A)%n
    for(int i=u-1;i>=0;i--){ int v=(U[i]+A)%n; t1[i]=t1[i+1]; t2[i]=t2[i+1]; if(v>t1[i]){ t2[i]=t1[i]; t1[i]=v; } else if(v>t2[i]) t2[i]=v; }
    int prevNeed=INT_MAX;
    for(int i=-1;i<u;i++){ int v = (i<0)?0:U[i]+1; if(v>la) break; int need = t2[i+1]+1; // R = U[i+1..]
      if(need>lap) continue; if(need<prevNeed){ pts.push_back({v,need}); prevNeed=need; } if(need==0) break; }
  } else {
    // Q: g(l_A) = least l_A' with connectivity; nonincreasing
    vector<int> L=Lcur; int cur=lap; int prevNeed=INT_MAX;
    for(int v=0;v<=la;v++){ if(iA>=0) L[iA]=v; if(iAp>=0) L[iAp]=cur; if(!qconnWith(L)) continue;
      while(cur>0){ L[iAp]=cur-1; if(qconnWith(L)) cur--; else { L[iAp]=cur; break; } }
      if(cur<prevNeed){ pts.push_back({v,cur}); prevNeed=cur; } if(cur==0) break; }
  }
  for(auto&pt:pts){ vector<int> L=Lcur; if(iA>=0) L[iA]=pt.first; if(iAp>=0) L[iAp]=pt.second;
    if(MODEL==0 && pt.first==0 && pt.second==0 && gcdOthersPresent()!=1){ // gcd fails: next vectors (1,0),(0,1)
      if(iA>=0 && LMAX[iA]>=1){ L[iA]=1; evalVec(L); L[iA]=0; } if(iAp>=0 && LMAX[iAp]>=1){ L[iAp]=1; evalVec(L);} continue; }
    if(MODEL==0 && gcdOthersPresent()!=1 && ((iA<0||L[iA]==0)&&(iAp<0||L[iAp]==0))) continue;
    // prune: with A,A' included quick check happens in evalVec
    evalVec(L); }
}
vector<int> presentO;
void dfs(int k){
  if(k==(int)other.size()){ leaf(); return; }
  int i=other[k];
  Lcur[i]=0; dfs(k+1);
  // cover prune: decided labels (present among other[0..k]) with l_i = l, worst bottoms
  int lcut=LMAX[i]+1;
  auto ok=[&](int l){ vector<pair<int,long>> key; for(int j:presentO) key.push_back({LV[j],(long)r+2-Lcur[j]-LV[j]}); key.push_back({LV[i],(long)r+2-l-LV[i]}); return quickOK(key); };
  if(!getenv("NOPRUNE") && LMAX[i]>=1 && ok(LMAX[i])){ int lo=0,hi=LMAX[i]; while(hi-lo>1){ int mid=(lo+hi)/2; if(ok(mid)) hi=mid; else lo=mid; } lcut=hi; sPrune++;
    if(certf && certEvery && sPrune%certEvery==0){ vector<pair<int,long>> key; string vs; for(int j:presentO){ key.push_back({LV[j],(long)r+2-Lcur[j]-LV[j]}); vs+=to_string(LV[j])+":"+to_string(Lcur[j])+" "; } key.push_back({LV[i],(long)r+2-lcut-LV[i]}); vs+=to_string(LV[i])+":"+to_string(lcut)+" ";
      string desc; quickBest(key,&desc); fprintf(certf,"VEC n=%d m=%d A=%d | %s| prune | %s\n",n,m,A,vs.c_str(),desc.c_str()); } }
  presentO.push_back(i);
  int lastl=0;
  for(int l=1;l<lcut;l++){ Lcur[i]=l; if(MODEL==0) for(int st:startsOf[i]) cov[md((long)st+l-1)]++; lastl=l;
    dfs(k+1); }
  if(MODEL==0) for(int l=1;l<=lastl;l++) for(int st:startsOf[i]) cov[md((long)st+l-1)]--;
  presentO.pop_back();
  Lcur[i]=0;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); m=atoi(argv[2]); string J=argv[3]; MODEL=atoi(argv[4]); CAP3=atoi(argv[5]); TD=atol(argv[6]); FLAGS=atoi(argv[7]);
  string Al=argc>8?argv[8]:"all"; if(getenv("CERT")) { certf=fopen(getenv("CERT"),"w"); certEvery=getenv("CERTEVERY")?atol(getenv("CERTEVERY")):997; }
  if(getenv("DUMP")) dumpf=fopen(getenv("DUMP"),"w");
  r=n+m; long T=(long)r*(r+4)/3; TGT=T+n-r-TD;
  vector<int> As; if(Al=="all"){ for(int a=1;a<n/2+ (n%2); a++) if(gcdi(a,n)==1 && 2*a<n) As.push_back(a); } else { stringstream ss(Al); string w; while(getline(ss,w,',')) As.push_back(stoi(w)); }
  set<int> js; for(char c:J) js.insert(c-'0');
  auto t0=clock(); long totVec=0;
  for(int a:As){ A=a; PT.clear(); fcache.clear(); LV.clear(); LJ.clear(); LMAX.clear(); iA=iAp=-1;
    for(int d=1; d<=r; d++){ if(d==n) continue; int res=d%n; int jj=0; for(int j:js){ if(md((long)j*A)==res){jj=j;break;} if(md(-(long)j*A)==res){jj=-j;break;} } if(!jj) continue;
      int lm = d<n ? r-d : r+1-d; lm=min(lm,n); if(abs(jj)==3 && CAP3>=0) lm=min(lm,CAP3); if(lm<=0) continue;
      if(d==A) iA=LV.size(); if(d==n-A) iAp=LV.size(); LV.push_back(d); LJ.push_back(jj); LMAX.push_back(lm); }
    NL=LV.size(); startsOf.assign(NL,{});
    for(int i=0;i<NL;i++){ int j=LJ[i]; if(j>0) for(int q=0;q<j;q++) startsOf[i].push_back(md((long)q*A)); else for(int q=1;q<=-j;q++) startsOf[i].push_back(md(-(long)q*A)); }
    other.clear(); for(int i=0;i<NL;i++) if(i!=iA && i!=iAp) other.push_back(i);
    // order others: small lmax first
    sort(other.begin(),other.end(),[&](int x,int y){ return LMAX[x]<LMAX[y]; });
    cov.assign(n,0); Lcur.assign(NL,0); presentO.clear();
    long v0=sVec, f0=sFail; dfs(0);
    if(getenv("PERA")) printf(" A=%d labels=%d vecs=%ld fails=%ld\n",A,NL,sVec-v0,sFail-f0);
  }
  printf("RES n=%d m=%d r=%d TGT=%ld model=%s J=%s cap3=%d td=%ld flags=%d As=%zu vecs=%ld quick=%ld heavy=%ld refined=%ld refBranches=%ld refBCP=%ld prunes=%ld FAIL=%ld minMarginQuick=%ld [%s] cpu=%.1fs\n",
    n,m,r,TGT,MODEL?"Q":"PC",J.c_str(),CAP3,TD,FLAGS,As.size(),sVec,sQuick,sHeavy,sRef,sRefBr,sRefBCP,sPrune,sFail,minMargin,minMarginVec.c_str(),(double)(clock()-t0)/CLOCKS_PER_SEC);
  if(certf) fclose(certf); if(dumpf) fclose(dumpf);
}

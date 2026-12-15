// Program A, cells C4-C8: pc_c2_c3_c13 extended to label classes ±jθ (j in a shape list), per-class caps, required edge classes.
// usage: pc_c4_c8_uncapped n0 n1 parity shape [tdelta] [verbose] [mlo mhi] [rlo rhi]
//  shape 4: C4 E1 {1,2,3 all edge}; 5: B2 {1,3}; 6: BB {2,3}; 7: {2,3,6} all edge
//  env CAP3 (0 flat9, 1 L23-1=9,8,8,7, 2 L13-1=4-m, 99 none), CAP6 (as CAP3, default 2), NOHELP, NOBCP, GEN(0 all,1 generic,2 nongeneric), GENC, SKIP3
// base: pc_c2_c3_c13.cpp: PC segment form + Reach Lemma, but every no-BCP pattern
// is decided by an EXACT cover at its upper-bound vector (no leaf table, no closure step).
// usage: pc_c2_c3_c13 n0 n1 parity(1 odd,0 even) mode(0 = core (+helpers); 1 = V2 case I: c-labels, |3A-n|<=9, D3 absent)
//        [cap for 3θ arcs, 0=none] [tdelta: target lowered by this (teeth)] [verbose] [mlo mhi] [rlo rhi]
#include <bits/stdc++.h>
using namespace std;
int n,A,m,r; long TGT;
struct Lab{int d; int cls; int cap; vector<int> st;};
vector<Lab> LB;
int gcdi(int a,int b){return b?gcdi(b,a%b):a;}
int md(long x){x%=n; if(x<0)x+=n; return (int)x;}
// ---------------- exact cover ----------------
// labels: (value d, bound b). Returns true if some family F has C(F) <= tgt. desc gets the family.
static int curA[512], bestp[512], tmpA[512];
long evalM(const int*a){ long M=0; for(int i=0;i<n;i++){ if(a[i]>=INT_MAX/2) return -1; if(a[i]>M) M=a[i]; } return M; }
long costOf(long sb,long M){ return sb+M+(M+r+n-1)/n; }
bool coverSearch(const vector<pair<int,long>>& L, long tgt, string& desc, long& found, int level){
  int K=L.size(); const int INF=INT_MAX/2;
  // singles
  for(int i=0;i<K;i++){ int d=L[i].first; if(gcdi(md(d),n)!=1) continue; long M=(long)(n-1)*d; long C=(long)(n-1)*L[i].second+M+(M+r+n-1)/n;
    if(C<=tgt){ found=C; desc="single "+to_string(d)+"x"+to_string(n-1); return true;} }
  // pairs (+ optional fill of 1 or 2 copies at level>=1)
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
// general DP fallback: up to 3 distinct labels, all counts (bounded by sum b <= tgt)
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
  const int INF=INT_MAX/2; static int a[512]; for(int t=0;t<n;t++)a[t]=INF; a[0]=0; long sb=0;
  for(auto&pr:F.f){ auto it=bm.find(pr.first); if(it==bm.end()) return false; sb+=pr.second*it->second; if(sb+n-1>tgt) return false;
    for(int c=0;c<pr.second;c++){ static int b2[512]; memcpy(b2,a,sizeof(int)*n); int d=pr.first;
      for(int t=0;t<n;t++) if(a[t]<INF){ int u=md((long)t+d); if(a[t]+d<b2[u]) b2[u]=a[t]+d; } memcpy(a,b2,sizeof(int)*n);} }
  long M=evalM(a); if(M<0) return false; C=costOf(sb,M); return C<=tgt; }
Fam parseFam(const string& desc){ Fam F; F.desc=desc; stringstream ss(desc); string w; ss>>w; while(ss>>w){ size_t x=w.find('x'); F.f.push_back({stoi(w.substr(0,x)),stoi(w.substr(x+1))}); } return F; }

int capOf(int mode,int m){ if(mode==0) return 9; if(mode==1){int t[4]={9,8,8,7}; return t[m];} if(mode==2) return 4-m; return 100000; }
int main(int argc,char**argv){
  int n0=atoi(argv[1]), n1=atoi(argv[2]); int par=atoi(argv[3]); int shape=atoi(argv[4]); int WEAK=getenv("WEAK")?atoi(getenv("WEAK")):0;
  long tdelta=argc>5?atol(argv[5]):0; int verbose=argc>6?atoi(argv[6]):0;
  int mlo=argc>7?atoi(argv[7]):0, mhi=argc>8?atoi(argv[8]):3; int rlo=argc>9?atoi(argv[9]):0, rhi=argc>10?atoi(argv[10]):100000;
  int CAP3=getenv("CAP3")?atoi(getenv("CAP3")):0, CAP6=getenv("CAP6")?atoi(getenv("CAP6")):2;
  int NOHELP=getenv("NOHELP")?atoi(getenv("NOHELP")):0, NOBCP=getenv("NOBCP")?atoi(getenv("NOBCP")):0;
  int GEN=getenv("GEN")?atoi(getenv("GEN")):0, GENC=getenv("GENC")?atoi(getenv("GENC")):10, SKIP3=getenv("SKIP3")?atoi(getenv("SKIP3")):1;
  int MINIMAL=getenv("MINIMAL")?atoi(getenv("MINIMAL")):1;
  int DROPC=getenv("DROPC")?atoi(getenv("DROPC")):0;
  int AMOD=getenv("AMOD")?atoi(getenv("AMOD")):1, AOFF=getenv("AOFF")?atoi(getenv("AOFF")):0; // A sampling for teeth/partial
  vector<int> cls; vector<int> need;
  if(shape==2){cls={1,2}; need={1,2};} else if(shape==4){cls={1,2,3}; need={1,2,3};} else if(shape==5){cls={1,3}; need={1,3};} else if(shape==6){cls={2,3}; need={2,3};} else if(shape==7){cls={2,3,6}; need={2,3,6};}
  else {fprintf(stderr,"bad shape\n"); return 1;}
  for(n=n0;n<=n1;n++){ if((n&1)!=par) continue; if(SKIP3 && n%3==0) continue;
   for(m=mlo;m<=mhi;m++){ r=n+m; if(r<rlo||r>rhi) continue; long T=(long)r*(r+4)/3; TGT=T+n-r-tdelta;
    fcache.clear(); long cntPat=0,cntFail=0,cntMemo=0,lvl[4]={0,0,0,0}; long minMargin=LONG_MAX; long failGen=0,failNon=0,cntDom=0; set<int> failA;
    map<vector<pair<int,long>>,int> memo;
    for(A=1;2*A<n;A++){ if(gcdi(A,n)!=1) continue; if(A%AMOD!=AOFF) continue;
      bool generic=true; for(int j=1;j<=4;j++){ int v=md((long)j*A); if(min(v,n-v)<GENC) generic=false; }
      if(GEN==1&&!generic) continue; if(GEN==2&&generic) continue;
      LB.clear(); bool okA=true;
      for(int j:cls) for(int sg=-1;sg<=1;sg+=2){ int v=md((long)sg*j*A); if(v==0){okA=false;continue;}
        int cap=100000; if(j==3) cap=capOf(CAP3,m); if(j==6) cap=capOf(CAP6,m);
        for(int k=0;k<=1;k++){ int d=v+k*n; if(d>r) continue; int capk=cap; if(k==1 && getenv("LIFTUNCAP")) capk=100000;
          // skip duplicate values (e.g. small n coincidences)
          bool dup=false; for(auto&L:LB) if(L.d==d) dup=true; if(dup) continue;
          Lab L; L.d=d; L.cls=sg*j; L.cap=capk;
          for(int i=0;i<j;i++) L.st.push_back(sg>0? md((long)i*A) : md(-(long)(i+1)*A));
          LB.push_back(L);} }
      int K=LB.size();
      set<int> Sset; for(auto&L:LB) for(int s:L.st) Sset.insert(md(s));
      vector<int> S(Sset.begin(),Sset.end()); int ns=S.size();
      vector<int> segS(ns),segE(ns); for(int i=0;i<ns;i++){segS[i]=S[i]; segE[i]= (i+1<ns)? S[i+1]-1 : (S[0]+n-1)%n; }
      vector<int> pts; for(int i=0;i<ns;i++){pts.push_back(segE[i]); if(segE[i]!=segS[i]) pts.push_back(md(segE[i]-1));}
      vector<vector<int>> cand(K);
      for(int i=0;i<K;i++){ set<int> cs={0,-1,1}; for(int s:LB[i].st) for(int P:pts) cs.insert(md(P-s)+1);
        for(int x:cs){ if(x>LB[i].cap) continue; if(MINIMAL && x==-1) continue; cand[i].push_back(x);} }
      vector<int> lv(K);
      function<void(int)> rec=[&](int i){
        if(i==K){
          auto cov=[&](int P){ for(int j=0;j<K;j++) if(lv[j]>0) for(int s:LB[j].st) if(md(P-s)<lv[j]) return true; return false;};
          int missed=-1; int nmiss=0;
          for(int sg=0;sg<ns;sg++){ if(!cov(segE[sg])){ nmiss++; if(missed>=0 && !(WEAK==1 && nmiss<=2)) return; missed=sg; if(segE[sg]!=segS[sg] && !cov(md(segE[sg]-1))) return; } }
          for(int c:need){ bool h=false; for(int j=0;j<K;j++) if(lv[j]>0 && abs(LB[j].cls)==c) h=true; if(!h) return; }
          if(MINIMAL){ // skip patterns dominated by a one-step-lower PC pattern of the same shape
            auto pcok=[&]()->bool{ int mi=-1; for(int sg=0;sg<ns;sg++){ if(!cov(segE[sg])){ if(mi>=0) return false; mi=sg; if(segE[sg]!=segS[sg] && !cov(md(segE[sg]-1))) return false; } }
              for(int c:need){ bool h=false; for(int j=0;j<K;j++) if(lv[j]>0 && abs(LB[j].cls)==c) h=true; if(!h) return false; } return true; };
            for(int j=0;j<K;j++) if(lv[j]>0){ int keep=lv[j]; int lower=0; for(int x:cand[j]) if(x>=0 && x<keep) lower=max(lower,x);
              lv[j]=lower; bool ok=pcok(); lv[j]=keep; if(ok){ cntDom++; return; } } }
          for(int mask=0;mask<(1<<K);mask++){
            bool okm=true; map<int,long> ub; vector<int> helpers;
            for(int j=0;j<K;j++){ if(lv[j]==0){ if(mask>>j&1){okm=false;break;} continue;}
              int d=LB[j].d; int t=(mask>>j)&1; long b;
              if(lv[j]==-1){ if(t){okm=false;break;} b=r+1-d; }
              else { b=r+1+t-lv[j]-d; if(t){ int h1=lv[j], h2=lv[j]+d; if(!NOHELP){ if(h1>r||h2>r){okm=false;break;} helpers.push_back(h1); helpers.push_back(h2);} } }
              long lo = d<n?2:1; if(b<lo){okm=false;break;}
              ub[d]=b; }
            if(!okm) continue;
            for(int h:helpers){ if(h==n) continue; long hb=r+1-h; if(h<n && hb<2){okm=false;break;}
              if(ub.count(h)) ub[h]=min(ub[h],hb); else ub[h]=hb; }
            if(!okm) continue;
            ub[n]=1;
            bool bcp=false; vector<pair<int,long>> V(ub.begin(),ub.end());
            if(!NOBCP) for(size_t a=0;a<V.size()&&!bcp;a++) for(size_t b2=a+1;b2<V.size();b2++){ int p=V[a].first,q=V[b2].first; if(gcdi(p,q)!=1) continue; if(max(V[a].second,V[b2].second)+p+q<=r+2){bcp=true;break;} }
            if(bcp) continue;
            cntPat++;
            vector<pair<int,long>> key; for(auto&p:V) if(p.first!=n){ if(WEAK==2){ bool edge=false; for(int j=0;j<K;j++) if(lv[j]!=0 && LB[j].d==p.first) edge=true; if(!edge) continue;} if(DROPC){ bool drop=false; for(int j=0;j<K;j++) if(abs(LB[j].cls)==DROPC && LB[j].d==p.first) drop=true; if(drop) continue;} key.push_back(p);}
            auto it=memo.find(key); int res;
            if(it!=memo.end()){ res=it->second; cntMemo++; }
            else { string desc; long found=0; res=-1;
              map<int,long> bm(key.begin(),key.end());
              for(size_t fi=0;fi<fcache.size();fi++){ long C; if(evalFam(fcache[fi],bm,TGT,C)){ res=0; found=C; desc=fcache[fi].desc; Fam F=fcache[fi]; fcache.erase(fcache.begin()+fi); fcache.push_front(F); break; } }
              if(res<0){
              if(coverSearch(key,TGT,desc,found,0)) res=0; else if(coverSearch(key,TGT,desc,found,2)) res=1; else if(coverGeneral3(key,TGT,desc,found)) res=2;
              if(res>=0){ fcache.push_front(parseFam(desc)); if(fcache.size()>30) fcache.pop_back(); } }
              memo[key]=res;
              if(res>=0) minMargin=min(minMargin,TGT-found);
              if(verbose>1 && res>=0 && (memo.size()%(verbose>2?1:97))==0){ printf("OK %d %d %ld %ld | %s |",n,r,TGT,found,desc.c_str()); for(auto&p:key) printf(" %d/%ld",p.first,p.second); printf("\n"); }
              if(res<0){ if(verbose && cntFail<5){ printf("FAIL n=%d m=%d r=%d A=%d gen=%d TGT=%ld:",n,m,r,A,(int)generic,TGT); for(int j=0;j<K;j++) printf(" [%d l%d]",LB[j].d,lv[j]); printf(" |"); for(auto&p:key) printf(" %d/%ld",p.first,p.second); printf("\n");} } }
            if(res<0){ cntFail++; if(generic) failGen++; else failNon++; failA.insert(A);} else lvl[res]++;
          }
          return; }
        for(int cc:cand[i]){ lv[i]=cc; rec(i+1);} };
      rec(0);
    }
    printf("n=%d m=%d r=%d TGT=%ld patterns=%ld distinct=%zu FAIL=%ld (gen %ld non %ld, #A %zu) (byPair %ld, byPairFill %ld, byTriple %ld) minMarginFound=%ld dominated=%ld\n",n,m,r,TGT,cntPat,memo.size(),cntFail,failGen,failNon,failA.size(),lvl[0],lvl[1],lvl[2],minMargin==LONG_MAX?-1:minMargin,cntDom);
    fflush(stdout);
   }}
}

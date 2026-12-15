// Program D (exceptional odd n): independent real-profile check of the thin strip (case L, n = d1, m = r-n <= 3).
// Written from the definitions (pairs, profiles, generators, runs), the monotonicity lemma and the definitions of
// H(P) (vertex set [1,r]; pair edge {x,y} iff (x,y) in P; top edge {x,y} iff (x,r+1),(y,r+1),(x+1,y+1) in P),
// BCP (coprime p<q in D with max(b_p,b_q)+p+q <= r+2), case L (connected, no BCP, every bottom-1 d has 2d > r+3),
// minimality (raising any single bottom by 1, or deleting a difference at its max bottom, disconnects H).
// No code shared with the other programs.
// usage: programD_odd r n killmode(0/1) prefix
//   killmode 1: pairs {p,q} whose max-bottom profile {n:1,p:r+1-p,q:r+1-q} has a witness are "killed";
//   enumerate only minimal profiles avoiding killed pairs (others are certified by the kill witness, Lemma 7.3(ii)).
#include <bits/stdc++.h>
using namespace std;
typedef bitset<1024> BS;
int r, n, T, KILL, NOCERT=0;
int lo_[64], hi_[64];
bool compat[64][64], single_ok[64];

// ---------- graph ----------
// b[d] = 0 absent, else bottom
static inline bool inP(const int* b, int x, int y){ int d=y-x; if(d<1||d>r) return false; if(!b[d]) return false; return x>=b[d] && y<=r+1; }
bool connected(const int* b){
  uint64_t full=0; for(int i=1;i<=r;i++) full|=1ULL<<i;
  uint64_t M[64]; int ds[64], nd=0; int e1[400],e2[400],ne=0; int pres[64],np=0;
  for(int d=1;d<=r;d++) if(b[d]){ pres[np++]=d; int lo=b[d],hi=r-d; if(lo<=hi){ uint64_t m=0; for(int x=lo;x<=hi;x++) m|=1ULL<<x; M[nd]=m; ds[nd++]=d; } }
  // top edges {s1,s2}: (s1,r+1),(s2,r+1),(s1+1,s2+1) in P
  for(int i=0;i<np;i++) for(int j=0;j<np;j++){ int d1=pres[i], d2=pres[j]; if(d1<=d2) continue;
    int s1=r+1-d1, s2=r+1-d2; if(s1<1) continue; if(b[d1]>s1||b[d2]>s2) continue;
    int e=d1-d2; if(b[e] && b[e]<=s1+1){ e1[ne]=s1; e2[ne++]=s2; } }
  uint64_t S=1ULL<<1;
  for(;;){ uint64_t Tm=S;
    for(int k=0;k<nd;k++){ Tm|=((Tm&M[k])<<ds[k])|((Tm>>ds[k])&M[k]); }
    for(int k=0;k<ne;k++) if(((Tm>>e1[k])|(Tm>>e2[k]))&1ULL) Tm|=(1ULL<<e1[k])|(1ULL<<e2[k]);
    if(Tm==S) break; S=Tm; }
  return S==full;
}
bool connected_slow(const int* b){
  uint64_t adj[64]; for(int i=1;i<=r;i++) adj[i]=0;
  for(int x=1;x<=r;x++) for(int y=x+1;y<=r;y++){
    bool e = inP(b,x,y) || (inP(b,x,r+1) && inP(b,y,r+1) && inP(b,x+1,y+1));
    if(e){ adj[x]|=1ULL<<y; adj[y]|=1ULL<<x; } }
  uint64_t seen=1ULL<<1, fr=seen;
  while(fr){ uint64_t nf=0; for(int x=1;x<=r;x++) if(fr>>x&1) nf|=adj[x]; nf&=~seen; seen|=nf; fr=nf; }
  for(int i=1;i<=r;i++) if(!(seen>>i&1)) return false; return true;
}
int gcdi(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
bool hasBCP(const int* b){
  for(int p=1;p<=r;p++) if(b[p]) for(int q=p+1;q<=r;q++) if(b[q]) if(gcdi(p,q)==1 && max(b[p],b[q])+p+q<=r+2) return true;
  return false;
}
// ---------- witness search ----------
// sum of k copies of {b, b+d} = k*b + d*{0..k}
struct Wit{ int kn; vector<pair<int,int>> ks; int top; };
bool runcheck(const BS& Y, int L, int &pos){ // r consecutive ones within [0, L]
  if(L < r-1) return false;
  BS Z=Y; int len=1; // Z bit i => Y has ones i..i+len-1
  while(len<r){ int s=min(len, r-len); Z &= (Z>>s); len+=s; }
  for(int i=0;i+r-1<=L;i++) if(Z[i]){ pos=i; return true; }
  return false;
}
// try multiset with given non-n labels/counts; loop kn
bool tryset(const int* b, const vector<pair<int,int>>& ks, Wit& w){
  long base=0; BS X; X[0]=1;
  for(auto&pr:ks){ int d=pr.first,k=pr.second; base+= (long)k*b[d]; BS Xn=X; for(int i=1;i<=k;i++) Xn |= (X<<(d*i)); X=Xn; }
  if(base > T-r) return false;
  BS Y=X;
  for(int kn=0; base+kn<=T-r; kn++){
    if(kn>0) Y |= (X<<(n*kn));
    if(kn==0 && ks.empty()) continue;
    int L = T-1-base-kn; int pos;
    if(runcheck(Y,L,pos)){ w.kn=kn; w.ks=ks; w.top=base+kn+pos+r-1; return true; }
  }
  return false;
}
bool findWitness(const int* b, Wit& w, int maxLabels=3){
  vector<int> L; for(int d=1;d<=r;d++) if(b[d] && d!=n) L.push_back(d);
  // singles
  for(int a:L) for(int ka=1; (long)ka*b[a]<=T-r; ka++){ if(tryset(b,{{a,ka}},w)) return true; }
  if(maxLabels<2) return false;
  for(size_t i=0;i<L.size();i++) for(size_t j=i+1;j<L.size();j++){ int a=L[i],c=L[j];
    for(int ka=1;(long)ka*b[a]<=T-r;ka++) for(int kc=1;(long)ka*b[a]+(long)kc*b[c]<=T-r;kc++) if(tryset(b,{{a,ka},{c,kc}},w)) return true; }
  if(maxLabels<3) return false;
  for(size_t i=0;i<L.size();i++) for(size_t j=i+1;j<L.size();j++) for(size_t l=j+1;l<L.size();l++){ int a=L[i],c=L[j],e=L[l];
    for(int ka=1;(long)ka*b[a]<=T-r;ka++) for(int kc=1;(long)ka*b[a]+(long)kc*b[c]<=T-r;kc++)
      for(int ke=1;(long)ka*b[a]+(long)kc*b[c]+(long)ke*b[e]<=T-r;ke++) if(tryset(b,{{a,ka},{c,kc},{e,ke}},w)) return true; }
  return false;
}
string profStr(const int* b){ string s; for(int d=1;d<=r;d++) if(b[d]){ s+=to_string(d)+":"+to_string(b[d])+" "; } return s; }
string witStr(const Wit& w){ string s=to_string(n)+"x"+to_string(w.kn); for(auto&p:w.ks) s+=" "+to_string(p.first)+"x"+to_string(p.second); return s; }

// ---------- enumeration ----------
int b[64]; vector<int> order; long nodes=0, leaves=0, certified=0, failed=0, bad=0;
FILE *fout, *ffail;
bool optimisticConnected(int idx){ // assigned as is, unassigned compatible labels at lowest bottom
  int bb[64]; for(int d=1;d<=r;d++) bb[d]=b[d];
  for(size_t i=idx;i<order.size();i++){ int d=order[i]; bool ok=single_ok[d];
    for(int e=1;e<=r && ok;e++) if(b[e] && e!=n && !compat[d][e]) ok=false;
    bb[d]= ok? lo_[d] : 0; }
  return connected(bb);
}
bool raisedConnected(int d){ int old=b[d]; b[d] = (old+1>hi_[d])?0:old+1; bool c=connected(b); b[d]=old; return c; }
void leaf(){
  leaves++;
  // literal re-tests
  if(!connected_slow(b)||hasBCP(b)){ bad++; return; }
  for(int d=1;d<=r;d++) if(b[d]==1 && 2*d<=r+3){ bad++; return; }
  for(int d=1;d<n;d++) if(b[d]==1){ bad++; return; }
  for(int d=1;d<=r;d++) if(b[d] && raisedConnected(d)) return; // not minimal
  for(int d=1;d<=r;d++) if(b[d]){ int o=b[d]; b[d]=(o+1>hi_[d])?0:o+1; bool c=connected_slow(b); b[d]=o; if(c){ bad++; return; } }
  if(NOCERT){ certified++; fprintf(fout,"%s\n",profStr(b).c_str()); return; }
  Wit w; string ps=profStr(b);
  if(findWitness(b,w)){ certified++; fprintf(fout,"%s| %s | %d\n",ps.c_str(),witStr(w).c_str(),w.top); }
  else { failed++; fprintf(ffail,"%s\n",ps.c_str()); }
}
void dfs(int idx){
  nodes++;
  if(!optimisticConnected(idx)) return;
  // minimality prune: an assigned label whose raise keeps H connected with unassigned absent -> never minimal
  { int bb[64]; for(int d=1;d<=r;d++) bb[d]=b[d];
    // (b already has unassigned = 0)
    for(int d=1;d<=r;d++) if(b[d]){ if(raisedConnected(d)) return; } }
  if(idx==(int)order.size()){ leaf(); return; }
  int d=order[idx];
  // absent
  b[d]=0; dfs(idx+1);
  bool ok=single_ok[d]; for(int e=1;e<=r && ok;e++) if(b[e] && e!=n && !compat[d][e]) ok=false;
  if(ok) for(int v=lo_[d]; v<=hi_[d]; v++){
    b[d]=v; bool bcp=false;
    for(int e=1;e<=r;e++) if(b[e] && e!=d && gcdi(d,e)==1 && max(v,b[e])+d+e<=r+2){bcp=true;break;}
    if(!bcp) dfs(idx+1);
  }
  b[d]=0;
}
int main(int argc,char**argv){
  r=atoi(argv[1]); n=atoi(argv[2]); KILL=atoi(argv[3]); string pre=argv[4]; if(getenv("NOCERT")) NOCERT=1;
  T = r*(r+4)/3;
  for(int d=1;d<=r;d++){ lo_[d]= d<n?2:1; hi_[d]=r+1-d; }
  for(int d=1;d<=r;d++){ single_ok[d]=(d!=n) && lo_[d]<=hi_[d]; for(int e=1;e<=r;e++) compat[d][e]=true; }
  if(getenv("ALLOW")){ set<int> A; { string a=getenv("ALLOW"); size_t p=0; while(p<a.size()){ size_t q=a.find(',',p); if(q==string::npos) q=a.size(); int c=atoi(a.substr(p,q-p).c_str()); A.insert(c%n); A.insert((n-c%n)%n); p=q+1; } }
    for(int d=1;d<=r;d++) if(d!=n && !A.count(d%n)) single_ok[d]=false; }
  FILE* fk=fopen((pre+".kill").c_str(),"w");
  long nk=0, np=0;
  if(KILL){
    for(int p=1;p<=r;p++) if(single_ok[p]) for(int q=p+1;q<=r;q++) if(single_ok[q]){
      np++; int bb[64]={0}; bb[n]=1; bb[p]=hi_[p]; bb[q]=hi_[q]; Wit w;
      if(findWitness(bb,w,2)){ compat[p][q]=compat[q][p]=false; nk++; fprintf(fk,"%s| %s | %d\n",profStr(bb).c_str(),witStr(w).c_str(),w.top); }
    }
  }
  fclose(fk);
  fprintf(stderr,"r=%d n=%d T=%d kills %ld/%ld\n",r,n,T,nk,np);
  fout=fopen((pre+".cert").c_str(),"w"); ffail=fopen((pre+".fail").c_str(),"w");
  for(int d=1;d<=r;d++) b[d]=0; b[n]=1;
  // order: larger d first (they carry top edges), n excluded
  for(int d=r;d>=1;d--) if(d!=n) order.push_back(d);
  if(getenv("CERTFILE")){ FILE* fi=fopen(getenv("CERTFILE"),"r"); char line[4096]; long ok=0,bad2=0;
    while(fgets(line,sizeof line,fi)){ for(int d=1;d<=r;d++) b[d]=0; char* p=line; int d,v,off; while(sscanf(p,"%d:%d%n",&d,&v,&off)==2){ b[d]=v; p+=off; }
      Wit w; if(findWitness(b,w)){ ok++; fprintf(fout,"%s| %s | %d\n",profStr(b).c_str(),witStr(w).c_str(),w.top);} else { bad2++; fprintf(ffail,"%s\n",profStr(b).c_str()); } }
    printf("certfile: certified %ld failed %ld\n",ok,bad2); return 0; }
  if(getenv("TRACE")){ int tb[64]={0}; char* p=getenv("TRACE"); int d,v,off; while(sscanf(p,"%d:%d%n",&d,&v,&off)==2){ tb[d]=v; p+=off; }
    for(size_t i=0;i<=order.size();i++){ for(int d=1;d<=r;d++) b[d]=0; b[n]=1; for(size_t j=0;j<i;j++) b[order[j]]=tb[order[j]];
      bool oc=optimisticConnected(i); int mp=0; for(int d=1;d<=r;d++) if(b[d]&&raisedConnected(d)) mp=d;
      printf("idx %zu oc=%d minprune=%d\n",i,oc,mp); }
    return 0; }
  dfs(0);
  fclose(fout); fclose(ffail);
  printf("r=%d n=%d kills=%ld/%ld nodes=%ld leaves=%ld minimal_certified=%ld failed=%ld bad=%ld\n",r,n,nk,np,nodes,leaves,certified,failed,bad);
}

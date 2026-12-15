// Theorem K end-to-end and Growth Lemma GL, from definitions (definitions of H(P)).
#include <bits/stdc++.h>
using namespace std;
int r; int b[64];
bool P(int i,int j){ if(i<1||j>r+1||i>=j) return false; int d=j-i; return b[d] && i>=b[d]; }
bool deg_all(){ for(int x=1;x<=r;x++){ bool e=false; for(int y=1;y<=r&&!e;y++) if(y!=x){ int a=min(x,y),c=max(x,y); if(P(a,c)) e=true; else if(P(a,r+1)&&P(c,r+1)&&P(a+1,c+1)) e=true;} if(!e) return false;} return true; }
bool conn(){ vector<int> seen(r+1,0); seen[1]=1; vector<int> st={1}; int c=1; while(!st.empty()){int x=st.back(); st.pop_back(); for(int y=1;y<=r;y++) if(!seen[y]&&y!=x){int a=min(x,y),cc=max(x,y); if(P(a,cc)||(P(a,r+1)&&P(cc,r+1)&&P(a+1,cc+1))){seen[y]=1;c++;st.push_back(y);}}} return c==r; }
int T(){ return r*(r+4)/3; }
int gam(int e){ if(e<=0) return 0; static int g[7]={0,2,4,6,9,14,17}; return e<=6?g[e]:(e+3)*(e+3)/4-1; }
// exact min growth cost from length l to r, with path
int growth(int l, vector<int>* path){
  const int INF=1e9; vector<int> cost(r+1,INF), from(r+1,-1), via(r+1,-1); if(l>=r) return 0; cost[l]=0;
  for(int L=l;L<r;L++) if(cost[L]<INF) for(int d=1;d<=r;d++) if(b[d]&&d<=L){ int L2=min(r,L+d); if(cost[L]+b[d]<cost[L2]){cost[L2]=cost[L]+b[d];from[L2]=L;via[L2]=d;} }
  if(path && cost[r]<INF){ int L=r; while(L!=l){ path->push_back(via[L]); L=from[L]; } }
  return cost[r];
}
// least top of an r-run in Minkowski sum of generators (multiset of differences)
int leasttop(const vector<int>& ds){
  long base=0, tot=0; for(int d:ds){ base+=b[d]; tot+=d; }
  vector<char> S(tot+1,0); S[0]=1; long cur=0;
  for(int d:ds){ for(long x=cur;x>=0;x--) if(S[x]) S[x+d]=1; cur+=d; }
  int run=0; for(long x=0;x<=tot;x++){ run=S[x]?run+1:0; if(run>=r) return base+x; }
  return INT_MAX;
}
long nGL=0,glFail=0,nK=0,kFail=0,predFail=0,profsK=0;
void check(bool doK){
  if(!deg_all()) return;
  // GL: every l with e<=l+1, e>=1, l>=4 if e>=3, l>=2 if e==2
  for(int l=1;l<r;l++){ int e=r-l; if(e>l+1) continue; if(e>=3&&l<4) continue; if(e==2&&l<2&&!getenv("NOFIX")) continue;
     nGL++; int c=growth(l,nullptr); if(c>gam(e)){ glFail++; if(glFail<5){printf("GL fail r=%d l=%d cost=%d gamma=%d:",r,l,c,gam(e)); for(int d=1;d<=r;d++) printf(" %d",b[d]); puts("");} } }
  if(!doK || !conn()) return;
  bool any=false;
  for(int q=2;q<=r;q++) if(b[q]) for(int p=1;p<q;p++) if(b[p] && __gcd(p,q)==1 && max(b[p],b[q])+p+q<=r+2){
    any=true; nK++;
    int L=p+2*q-1, best=INT_MAX, bestpred=INT_MAX;
    for(int j=0;j<=r;j++){ int l=L+j*q; vector<int> ds; for(int i=0;i<q-1;i++) ds.push_back(p); for(int i=0;i<p+j;i++) ds.push_back(q);
       vector<int> path; int g=growth(min(l,r),&path); if(g>=1e9) continue;
       int pred=(q-1)*b[p]+(p+j)*b[q]+(p-1)*(q-1)+r-1+g;
       for(int d:path) ds.push_back(d);
       int lt=leasttop(ds); if(lt>pred){ predFail++; }
       best=min(best,lt); bestpred=min(bestpred,pred);
       if(l>=r) break; }
    if(best>T()-1){ kFail++; if(kFail<5){printf("K fail r=%d p=%d q=%d best=%d T-1=%d:",r,p,q,best,T()-1); for(int d=1;d<=r;d++) printf(" %d",b[d]); puts("");} }
  }
  if(any) profsK++;
}
void rec(int d){ if(d>r){check(true);return;} for(int v=0;v<=r+1-d;v++){b[d]=v;rec(d+1);} }
int main(int argc,char**argv){ r=atoi(argv[1]);
  if(argc>2){ long N=atol(argv[2]); mt19937 g(atoi(argv[3])); for(long k=0;k<N;k++){ int dens=1+g()%4; for(int d=1;d<=r;d++){ int mx=r+1-d; if(g()%(dens+1)==0) b[d]=0; else { int lo=max(1,mx-(int)(g()%(mx))); b[d]= (g()%2)? lo : 1+g()%mx; } } check(true);} }
  else rec(1);
  printf("r=%d GL instances=%ld GL fails=%ld | BCP profiles=%ld (pairs %ld) K fails=%ld, actual>predicted=%ld\n",r,nGL,glFail,profsK,nK,kFail,predFail); }

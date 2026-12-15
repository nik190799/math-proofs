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

int obj(){ if(!deg_all()) return -1000; int best=-999; for(int l=1;l<r;l++){int e=r-l; if(e>l+1) continue; if(e>=3&&l<4) continue; if(e==2&&l<2) continue; int c=growth(l,nullptr); if(c>=1e9) {best=max(best,999); continue;} best=max(best,c-gam(e));} return best; }
int main(int argc,char**argv){ r=atoi(argv[1]); int iters=atoi(argv[2]); mt19937 g(atoi(argv[3])); int gbest=-999;
 for(int rs=0;rs<40;rs++){ for(int d=1;d<=r;d++) b[d]=1+g()%(r+1-d); int cur=obj();
  for(int it=0;it<iters;it++){ int d=1+g()%r; int old=b[d]; int mx=r+1-d; b[d]= (g()%5==0)?0:1+g()%mx; int v=obj(); if(v>=cur) cur=v; else b[d]=old; }
  if(cur>gbest){gbest=cur; printf("r=%d restart %d best cost-gamma=%d :",r,rs,cur); for(int d=1;d<=r;d++) printf(" %d",b[d]); puts("");} }
 printf("r=%d final max(cost-gamma)=%d\n",r,gbest); }

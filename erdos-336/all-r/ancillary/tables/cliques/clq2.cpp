// own clique enumeration. usage: clq nlo nhi mode   mode 0 = ratio rule, 1 = exact crude-count rule (per m=0..3)
#include <bits/stdc++.h>
using namespace std;
int n;
long md(long a){a%=n; if(a<0)a+=n; return a;}
int inv(int a){ for(int x=1;x<n;x++) if(md((long)a*x)==1) return x; return -1; }
int cls(long a){ a=md(a); return min<long>(a,n-a); }
// K(n,c): min over y>=0 of y + (maxgap of {0,c,..,yc}) - 1, maxgap circular
int Kc(int c){
  set<int> S; multiset<int> gaps; S.insert(0); gaps.insert(n); int best=n-1;
  for(int y=1;y<n;y++){ int p=md((long)y*c); if(S.count(p)) break;
    auto it=S.lower_bound(p); int nx = (it==S.end())? *S.begin()+n : *it;
    int pv = (it==S.begin())? *S.rbegin()-n : *prev(it);
    gaps.erase(gaps.find(nx-pv)); gaps.insert(p-pv); gaps.insert(nx-p); S.insert(p);
    int K=y+*gaps.rbegin()-1; best=min(best,K); }
  return best;
}
int main(int argc,char**argv){
  int lo=atoi(argv[1]),hi=atoi(argv[2]),mode=atoi(argv[3]);
  for(n=lo;n<=hi;n+=2){
    vector<int> Kv(n,0); if(mode==1) for(int c=1;c<n;c++) if(__gcd(c,n)==1) Kv[c]=Kc(c);
    vector<int> C; for(int a=1;a<=n/2;a++) if(__gcd(a,n)==1) C.push_back(a);
    int mlo= mode==0?0:0, mhi= mode==0?0:3;
    for(int m=mlo;m<=mhi;m++){
      long r=n+m, T=r*(r+4)/3, TGT=T+n-r;
      set<int> R; int i2=inv(2), i3=(n%3)?inv(3):-1;
      R.insert(1); R.insert(2); R.insert(i2); if(n%3){R.insert(cls(3)); R.insert(i3); R.insert(cls(3L*i2)); R.insert(cls(2L*i3));}
      for(int v:vector<int>(R.begin(),R.end())) { R.erase(v); R.insert(cls(v)); }
      auto comp=[&](int a,int b)->bool{ int c=md((long)b*inv(a)); if(mode==0) return R.count(cls(c));
        long K=Kv[c]; long Cc=K*(r+1)+((K+1)*r+n-1)/n; if(getenv("NOCOSET")&&n%3==0&&(md(c-1)%(n/3)==0||md(c+1)%(n/3)==0)&&cls(c)!=1) return false; return Cc>TGT; };
      int N=C.size(); vector<vector<char>> adj(N,vector<char>(N,0));
      for(int i=0;i<N;i++) for(int j=0;j<N;j++) if(i!=j) adj[i][j]=comp(C[i],C[j]);
      // shapes
      vector<set<int>> shapes; for(int t=1;t<n;t++) if(__gcd(t,n)==1){
        int js[2][3]={{1,2,3},{2,3,6}}; for(int k=0;k<2;k++){ set<int> s; for(int j:js[k]){ long v=md((long)j*t); if(__gcd((int)v,n)==1) s.insert(cls(v)); } shapes.push_back(s);} }
      // enumerate maximal cliques by simple recursion (graphs are sparse)
      vector<vector<int>> bad; int nmax=0;
      function<void(vector<int>&,int)> rec=[&](vector<int>& cur,int start){
        bool ext=false; for(int k=0;k<N;k++){ bool ok=true; for(int x:cur) if(x==k||!adj[x][k]){ok=false;break;} if(ok){ext=true; if(k>=start){cur.push_back(k); rec(cur,k+1); cur.pop_back();}} }
        if(!ext && cur.size()>=1){ nmax++; set<int> s; for(int x:cur) s.insert(C[x]); bool in=false; for(auto&sh:shapes){ if(includes(sh.begin(),sh.end(),s.begin(),s.end())){in=true;break;} } if(!in){ vector<int> v(s.begin(),s.end()); bad.push_back(v);} } };
      vector<int> cur; rec(cur,0);
      // also: max over pairs check of ratio-rule vs exact rule consistency
      long extraX=0; if(mode==1){ for(int c=1;c<n;c++) if(__gcd(c,n)==1){ long K=Kv[c]; long Cc=K*(r+1)+((K+1)*r+n-1)/n; if(Cc>TGT && !R.count(cls(c))){ extraX++; if(!(n%3==0&&(md(c-1)%(n/3)==0||md(c+1)%(n/3)==0))) printf("NONCOSET-UNTYPED n=%d r=%ld c=%d\n",n,r,c);}  } }
      if(!bad.empty()||extraX){ printf("n=%d m=%d r=%ld maxcliques=%d exotic=%zu untypedSurvivors=%ld :",n,m,r,nmax,bad.size(),extraX);
        for(auto&v:bad){ printf(" {"); for(size_t i=0;i<v.size();i++) printf("%s%d",i?",":"",v[i]); printf("}"); } printf("\n"); }
    }
  }
  printf("done %d..%d mode %d\n",lo,hi,mode);
}

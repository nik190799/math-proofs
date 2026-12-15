// exhaustive search for untwisted even-core profiles violating every leaf of Theorem OE.
// labels: core values (A, n-A, 2A, n-2A and +kn reps <= r), n with b=1. Hypotheses: H connected, no BCP, not S' (an even edge label).
#include <bits/stdc++.h>
using namespace std;
int r,n,m,A; vector<int> D; int b[400];
int par[400]; int fnd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
inline bool inP(int x,int y){int d=y-x; return d>=1 && y<=r+1 && b[d] && x>=b[d];}
int tops[400];
bool connected(){
  for(int i=1;i<=r;i++)par[i]=i; int comp=r;
  for(int d:D) if(b[d]) for(int x=b[d];x+d<=r;x++){int u=fnd(x),v=fnd(x+d); if(u!=v){par[u]=v;comp--;}}
  int nt=0; for(int s=1;s<=r;s++) if(inP(s,r+1)) tops[nt++]=s;
  for(int i=0;i<nt;i++) for(int j=i+1;j<nt;j++) if(inP(tops[i]+1,tops[j]+1)){int u=fnd(tops[i]),v=fnd(tops[j]); if(u!=v){par[u]=v;comp--;}}
  return comp==1;
}
bool hasEdge(int d){ if(!b[d]) return false; if(r-d-b[d]+1>0) return true;
  int nt=0; for(int s=1;s<=r;s++) if(inP(s,r+1)) tops[nt++]=s;
  for(int i=0;i<nt;i++) for(int j=i+1;j<nt;j++) if(tops[j]-tops[i]==d && inP(tops[i]+1,tops[j]+1)) return true; return false;}
bool bcp(){ for(int p:D) for(int q:D) if(p<q && b[p]&&b[q] && __gcd(p,q)==1 && max(b[p],b[q])+p+q<=r+2) return true; return false;}
long cnt=0, bad=0;
vector<int> rest; 
bool leafany(){
  auto dl=[&](int d)->long{ return (d>=1&&d<=r&&b[d])? (long)b[d]-m : 1000000; };
  int B=2*A,Ap=n-A,Bp=n-2*A; long dA=dl(A),dB=dl(B),dAp=dl(Ap),dBp=dl(Bp); long b11=(2*n-2*A<=r&&b[2*n-2*A])?b[2*n-2*A]:1000000;
  return (dB<=3&&dAp<=3)||(dA<=3&&dBp<=A+3)||(dB<=3&&dBp<=A+3)||(dB<=A+3&&dBp<=A+3)||(dA<=3-A)||(dB<=3-A)||
   (dBp<=A+3&&2*A>=n-m-2)||(dBp<=3+3*A-n)||(b11<=m+A-n+3)||(dAp<=3+A-n);
}
void rec(int i){
  if(i==(int)rest.size()){ cnt++;
    if(bcp()) return; if(!connected()) return;
    bool ev=false; for(int d:D) if(d!=n && d%2==0 && hasEdge(d)) ev=true; if(!ev) return;
    bad++; if(bad<=20){printf("VIOLATION r=%d n=%d A=%d:",r,n,A); for(int d:D) if(b[d]) printf(" %d:%d",d,b[d]); printf("\n");}
    return; }
  int d=rest[i]; int lo=d<n?2:1, hi=r+1-d;
  b[d]=0; rec(i+1);
  for(int v=lo;v<=hi;v++){b[d]=v; rec(i+1);} b[d]=0;
}
int main(int argc,char**argv){
  r=atoi(argv[1]);
  for(n=2;n<=r;n+=2){ if(!(2*n>r+3 && 3*n>2*r-6)) continue; m=r-n;
   for(A=1;2*A<n;A+=2){ if(__gcd(A,n)!=1) continue;
    memset(b,0,sizeof b); D.clear(); set<int> vals; int base[4]={A,n-A,2*A,n-2*A};
    for(int v:base) for(int k=0;v+k*n<=r;k++) vals.insert(v+k*n);
    D.assign(vals.begin(),vals.end()); D.push_back(n); b[n]=1;
    // main labels in leaf conditions first: loop them, prune by leafany, then rest
    vector<int> mainL; for(int v:{A,n-A,2*A,n-2*A,2*n-2*A}) if(v<=r && vals.count(v) && find(mainL.begin(),mainL.end(),v)==mainL.end()) mainL.push_back(v);
    rest.clear(); for(int d:vals) if(find(mainL.begin(),mainL.end(),d)==mainL.end()) rest.push_back(d);
    // iterate main labels
    function<void(int)> mr=[&](int i){
      if(i==(int)mainL.size()){ if(leafany()) return; rec(0); return; }
      int d=mainL[i]; int lo=d<n?2:1, hi=r+1-d;
      b[d]=0; mr(i+1); for(int v=lo;v<=hi;v++){b[d]=v; mr(i+1);} b[d]=0; };
    mr(0);
   }}
  printf("r=%d leaf-violating candidates %ld, violations (connected, no BCP, not S') %ld\n",r,cnt,bad);
}

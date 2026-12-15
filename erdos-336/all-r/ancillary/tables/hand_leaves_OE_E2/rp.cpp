// random minimal real profiles in the untwisted even core; test leaf conditions of Theorem OE.
#include <bits/stdc++.h>
using namespace std;
int r,n,m,A; vector<int> D; int b[2000]; // b[d]=0 absent
mt19937_64 rng(12345);
int par[2000]; int fnd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
bool inP(int x,int y){int d=y-x; return d>=1 && y<=r+1 && b[d] && x>=b[d];}
bool connected(){
  for(int i=1;i<=r;i++)par[i]=i; int comp=r;
  auto uni=[&](int x,int y){x=fnd(x);y=fnd(y);if(x!=y){par[x]=y;comp--;}};
  for(int d:D) if(b[d]) for(int x=b[d];x+d<=r;x++) uni(x,x+d);
  // top edges
  vector<int> tops; for(int s=1;s<=r;s++) if(inP(s,r+1)) tops.push_back(s);
  for(size_t i=0;i<tops.size();i++) for(size_t j=i+1;j<tops.size();j++){int s1=tops[i],s2=tops[j]; if(inP(s1+1,s2+1)) uni(s1,s2);}
  return comp==1;
}
int ledges(int d){ if(!b[d]) return 0; int l=max(0,r-d-b[d]+1); // pair edges
  vector<int> tops; for(int s=1;s<=r;s++) if(inP(s,r+1)) tops.push_back(s);
  for(int s1:tops) for(int s2:tops) if(s2-s1==d && inP(s1+1,s2+1)) l++; return l;}
bool bcp(){ for(int p:D) for(int q:D) if(p<q && b[p]&&b[q] && __gcd(p,q)==1 && max(b[p],b[q])+p+q<=r+2) return true; return false;}
int main(int argc,char**argv){
  r=atoi(argv[1]); int samples=atoi(argv[2]); rng.seed(atoi(argv[3]));
  long T=(long)r*(r+4)/3; long tot=0,noleaf=0,disc=0,bcpc=0,sprime=0; map<string,long> hit;
  vector<pair<int,int>> nA; for(int nn=2;nn<=r;nn+=2) if(2*nn>r+3 && 3*nn>2*r-6) for(int a=1;2*a<nn;a+=2) if(__gcd(a,nn)==1) nA.push_back({nn,a});
  for(int it=0;it<samples;it++){
    auto pr=nA[rng()%nA.size()]; n=pr.first; A=pr.second; m=r-n;
    memset(b,0,sizeof b); D.clear();
    set<int> vals; int base[4]={A,n-A,2*A,n-2*A};
    for(int v:base) for(int k=0;v+k*n<=r;k++) vals.insert(v+k*n);
    D.assign(vals.begin(),vals.end()); D.push_back(n);
    for(int d:D){ if(d==n){b[d]=1;continue;} int lo=d<n?2:1, hi=r+1-d; if(hi<lo){b[d]=0;continue;}
      // random low-ish start, sometimes absent
      if(rng()%5==0){b[d]=0;continue;} b[d]=lo+(int)(rng()%max(1,(hi-lo+1)/3+1)); if(b[d]>hi)b[d]=hi; }
    if(!connected()){disc++;continue;}
    // minimize: random raises by steps
    vector<int> lab; for(int d:D) if(d!=n) lab.push_back(d);
    bool moved=true;
    while(moved){ moved=false; shuffle(lab.begin(),lab.end(),rng);
      for(int d:lab){ if(!b[d]) continue; int old=b[d]; int hi=r+1-d;
        // try remove, else raise as far as possible (binary search on monotone connectivity)
        b[d]=0; if(connected()){moved=true;continue;} b[d]=old;
        int lo2=old, hi2=hi; // find largest v in [old,hi] with connected
        while(lo2<hi2){int mid=(lo2+hi2+1)/2; b[d]=mid; if(connected()) lo2=mid; else hi2=mid-1;}
        b[d]=lo2; if(lo2>old) moved=true; }
    }
    if(bcp()){bcpc++;continue;}
    // not S': some edge label is ±2θ class (even)
    bool even_edge=false; for(int d:D) if(d!=n && b[d] && d%2==0 && ledges(d)>0) even_edge=true;
    if(!even_edge){sprime++;continue;}
    tot++;
    auto dl=[&](int d)->long{ return (d>=1&&d<=r&&b[d])? (long)b[d]-m : 1000000; };
    int B=2*A,Ap=n-A,Bp=n-2*A;
    long dA=dl(A),dB=dl(B),dAp=dl(Ap),dBp=dl(Bp); long b11=(2*n-2*A<=r&&b[2*n-2*A])?b[2*n-2*A]:1000000;
    vector<string> L;
    if(dB<=3&&dAp<=3)L.push_back("L1"); if(dA<=3&&dBp<=A+3)L.push_back("L3"); if(dB<=3&&dBp<=A+3)L.push_back("L4");
    if(dB<=A+3&&dBp<=A+3)L.push_back("L5"); if(dA<=3-A)L.push_back("L6"); if(dB<=3-A)L.push_back("L7");
    if(dBp<=A+3&&2*A>=n-m-2)L.push_back("L8"); if(dBp<=3+3*A-n)L.push_back("L9"); if(b11<=m+A-n+3)L.push_back("L11");
    if(dAp<=3+A-n)L.push_back("L12");
    if(L.empty()){noleaf++; if(noleaf<=10){printf("NOLEAF r=%d n=%d A=%d:",r,n,A); for(int d:D) if(b[d]) printf(" %d:%d",d,b[d]); printf("\n");}}
    else hit[L[0]]++;
  }
  printf("r=%d tested %ld noleaf %ld (disc %ld bcp %ld S' %ld) first-leaf:",r,tot,noleaf,disc,bcpc,sprime);
  for(auto&k:hit) printf(" %s:%ld",k.first.c_str(),k.second); printf("\n");
}

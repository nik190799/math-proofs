// Theorem S end-to-end on real profiles (own code). Builds the proof's F per case,
// computes M exactly (least subset sum per residue), C, and verifies the run by bitset.
#include <bits/stdc++.h>
using namespace std;
int r,n; int b[80]; mt19937 rng(1);
bool P(int i,int j){ if(i<1||j>r+1||i>=j) return false; int d=j-i; return b[d]&&i>=b[d]; }
bool edge(int x,int y){ int a=min(x,y),c=max(x,y); return P(a,c)||(P(a,r+1)&&P(c,r+1)&&P(a+1,c+1)); }
bool conn(){ vector<int> s(r+1,0); s[1]=1; vector<int> st={1}; int c=1; while(!st.empty()){int x=st.back(); st.pop_back(); for(int y=1;y<=r;y++) if(!s[y]&&y!=x&&edge(x,y)){s[y]=1;c++;st.push_back(y);}} return c==r; }
int ld(int d){ int l=0; for(int x=1;x+d<=r;x++) if(edge(x,x+d)) l++; return l; }
int T(){ return r*(r+4)/3; }
long cdiv(long a,long c){ return (a+c-1)/c; }
// cover form value C(F) and exact run check
struct Res{ long C; long top; bool cover; };
Res evalF(const vector<int>& F){
  long sb=0,sd=0; for(int d:F){ sb+=b[d]; sd+=d; }
  vector<long> least(n,LONG_MAX); vector<char> S(sd+1,0); S[0]=1; long cur=0;
  for(int d:F){ for(long x=cur;x>=0;x--) if(S[x]) S[x+d]=1; cur+=d; }
  for(long x=0;x<=sd;x++) if(S[x] && least[x%n]==LONG_MAX) least[x%n]=x;
  Res R; R.cover=true; long M=0; for(int i=0;i<n;i++){ if(least[i]==LONG_MAX){R.cover=false; R.C=LONG_MAX; R.top=LONG_MAX; return R;} M=max(M,least[i]); }
  R.C=sb+M+cdiv(M+r,n);
  long N=cdiv(M+r,n)-1; // N copies of g_n
  vector<char> S2(sd+N*n+1,0); for(long x=0;x<=sd;x++) if(S[x]) for(long k=0;k<=N;k++) S2[x+k*n]=1;
  long base=sb+N; int run=0; R.top=LONG_MAX; for(long x=0;x<(long)S2.size();x++){ run=S2[x]?run+1:0; if(run>=r){R.top=base+x;break;} }
  return R;
}
// proof's construction; returns case and F (best i in S2)
string build(vector<int>& F){
  vector<int> lab; for(int d=1;d<=r;d++) if(b[d]&&d%n) lab.push_back(d);
  for(int d:lab){ int g=__gcd(d%n,n); if(g>=2){ // Case N
     F.assign(n/g-1,d);
     // spanning tree of Q's image on Z/g, from actual H-edges
     vector<int> par(g); iota(par.begin(),par.end(),0); function<int(int)> f=[&](int x){return par[x]==x?x:par[x]=f(par[x]);};
     for(int e:lab){ int l=ld(e); for(int y=0;y<l;y++){ int u=f(((r-(r-y))%n+n)%n%g), v=f((y+e)%n%g); (void)u; int a=f(y%n%g), c=f((y+e)%n%g); if(a!=c){par[a]=c; F.push_back(e);} } }
     return "N"; } }
  // all units
  for(int x:lab) for(int y:lab){ int a=x%n, c0=y%n; if(c0==a||c0==n-a) continue;
     int ainv=1; while((long)ainv*a%n!=1) ainv++; int c=(long)c0*ainv%n; int cp=min(c,n-c);
     F.assign(cp-1,x); for(int k=0;k<cdiv(n,cp)-1;k++) F.push_back(y); return "U"; }
  int a=lab[0]%n; int lp=0,dp=0,lm=0,dm=0;
  for(int d:lab){ int l=ld(d); if(d%n==a){ if(l>lp||!dp){lp=l;dp=d;} } else { if(l>lm||!dm){lm=l;dm=d;} } }
  if(lp>=n-1){ F.assign(n-1,dp); return "S1"; } if(lm>=n-1){ F.assign(n-1,dm); return "S1"; }
  long best=LONG_MAX; vector<int> bf;
  for(int i=0;i<n;i++){ if(i>0&&!dp) continue; if(n-1-i>0&&!dm) continue; vector<int> G(i,dp); for(int k=0;k<n-1-i;k++) G.push_back(dm); Res R=evalF(G); if(R.C<best){best=R.C;bf=G;} }
  F=bf; return "S2";
}
long cnt[4]={0},fail=0,runfail=0,coverfail=0; long minslack=LONG_MAX;
void test(){
  vector<int> F; string c=build(F); Res R=evalF(F); int k=c=="N"?0:c=="U"?1:c=="S1"?2:3; cnt[k]++;
  if(!R.cover){ coverfail++; return; }
  long tgt=T()+n-r; minslack=min(minslack,tgt-R.C);
  if(R.C>tgt){ fail++; if(fail<6){printf("S fail r=%d n=%d case %s C=%ld tgt=%ld:",r,n,c.c_str(),R.C,tgt); for(int d=1;d<=r;d++) printf(" %d",b[d]); puts("");} }
  if(R.top>T()-1 && R.C<=tgt) runfail++;
}
int main(int argc,char**argv){ r=atoi(argv[1]); int mode=atoi(argv[2]); long cntN=atol(argv[3]); rng.seed(atoi(argv[4]));
  long done=0;
  if(mode==0){ // random connected profiles with some bottom-1 n<= (r+3)/2
    while(done<cntN){ int nn=2+rng()%((r+3)/2-1); for(int d=1;d<=r;d++){ int mx=r+1-d; b[d]=(rng()%3==0)?0:max(1,mx-(int)(rng()%(1+mx/2))); } b[nn]=1;
      if(!conn()) continue; n=nn; test(); done++; } }
  else { // Case S adversarial: D subset of {0,+-a mod n}; hill-climb C - tgt
    n=atoi(argv[5]); int a=atoi(argv[6]);
    for(long rs=0;rs<cntN;rs++){ for(int d=1;d<=r;d++){ int m=d%n; bool ok=(m==0||m==a||m==n-a); b[d]= ok&&rng()%2 ? 1+rng()%(r+1-d):0; } b[n]=1; if(!conn()) {rs--; continue;}
      auto score=[&](){ vector<int> F; string c=build(F); Res R=evalF(F); return make_pair(R.C-(long)(T()+n-r),c); };
      long cur=score().first;
      for(int it=0;it<400;it++){ int d=1+rng()%r; int m=d%n; if(!(m==0||m==a||m==n-a)||d==n) continue; int old=b[d]; b[d]=(rng()%4==0)?0:1+rng()%(r+1-d); if(!conn()){b[d]=old;continue;} long v=score().first; if(v>=cur) cur=v; else b[d]=old; }
      test(); done++; } }
  printf("r=%d mode=%d tested=%ld [N %ld U %ld S1 %ld S2 %ld] target fails=%ld cover fails=%ld run>T-1 despite C<=tgt=%ld minslack=%ld\n",r,mode,done,cnt[0],cnt[1],cnt[2],cnt[3],fail,coverfail,runfail,minslack); }

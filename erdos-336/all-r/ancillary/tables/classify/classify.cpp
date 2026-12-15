// classify connected profiles into the leaves of the decision tree.
// Written from the definitions: H(P) with top edges, Prefix Lemma, covers,
// S', GP, GP2, core relations, Theorem A, E, E2,
// Theorem O hypotheses, H, TW, A+.
// usage: classify r < profiles   (lines "d:b d:b ...")     -> per-leaf counts on stdout
//        classify r gen N seed mode   (random case-L profiles, mode 0 any, 1 core-biased, 2 thin m<=3) 
#include <bits/stdc++.h>
using namespace std;
int R; long T(long r){return r*(r+4)/3;}
struct Prof{ int b[200]; }; // b[d]=0 absent
static bool inP(const Prof&p,int x,int y){int d=y-x; return d>=1&&d<=R&&p.b[d]&&x>=p.b[d];}
// edges of H: returns adjacency via union-find and per-difference edge counts l[d]
struct UF{int p[256];void init(int n){for(int i=0;i<=n;i++)p[i]=i;}int f(int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;}void u(int a,int b){p[f(a)]=f(b);}};
static void hgraph(const Prof&p,int l[],bool &conn){
  static bool E[200][200]; for(int i=1;i<=R;i++)for(int j=1;j<=R;j++)E[i][j]=0;
  for(int d=1;d<=R;d++){l[d]=0; if(!p.b[d])continue; for(int x=p.b[d];x+d<=R;x++)E[x][x+d]=1;}
  for(int s1=1;s1<=R;s1++){ if(!inP(p,s1,R+1))continue; for(int s2=s1+1;s2<=R;s2++) if(inP(p,s2,R+1)&&inP(p,s1+1,s2+1)) E[s1][s2]=1; }
  UF uf; uf.init(R);
  for(int i=1;i<=R;i++)for(int j=i+1;j<=R;j++) if(E[i][j]){ l[j-i]++; uf.u(i,j);} 
  conn=true; for(int i=2;i<=R;i++) if(uf.f(i)!=uf.f(1)) conn=false;
}
static bool hasBCP(const Prof&p){for(int a=1;a<=R;a++)if(p.b[a])for(int c=a+1;c<=R;c++)if(p.b[c]&&__gcd(a,c)==1&&max(p.b[a],p.b[c])+a+c<=R+2)return true;return false;}
static int md(long a,int n){a%=n;if(a<0)a+=n;return a;}
static int inv(int a,int n){for(int x=1;x<n;x++)if((long)a*x%n==1)return x;return -1;}
// exact two-label K
static map<pair<int,int>,int> Kc;
static int Kexact(int n,int c){ auto key=make_pair(n,c); auto it=Kc.find(key); if(it!=Kc.end())return it->second;
  int g=__gcd(c,n); int ord=n/g; int Y=ord-1; vector<int> pos(Y+1),nx(n),pv(n); vector<char> in(n,0);
  for(int k=0;k<=Y;k++){pos[k]=(int)((long)k*c%n);in[pos[k]]=1;}
  int first=-1,last=-1; for(int x=0;x<n;x++)if(in[x]){if(first<0)first=x;else{nx[last]=x;pv[x]=last;}last=x;} nx[last]=first;pv[first]=last;
  int mg=0; for(int x=0;x<n;x++)if(in[x]){int d=(nx[x]-x+n)%n;if(d==0)d=n;mg=max(mg,d);} int best=Y+mg-1;
  for(int k=Y;k>=1;k--){int x=pos[k];int a=pv[x],b=nx[x];nx[a]=b;pv[b]=a;int d=(b-a+n)%n;if(d==0)d=n;mg=max(mg,d);best=min(best,(k-1)+mg-1);} 
  Kc[key]=best; return best;}
static int pairK(int n,int c){ int k=min(Kexact(n,c),Kexact(n,n-c)); if(__gcd(c,n)==1){int ci=inv(c,n);k=min(k,Kexact(n,ci));} return k; }
static int shortrel(int n,int al,int ga){ // min i^2+j^2 over nonzero (i,j) with i*al+j*ga = 0 mod n, |i|,|j|<=7; 99 if none
  int best=99; for(int i=-7;i<=7;i++)for(int j=-7;j<=7;j++){ if(!i&&!j)continue; if(md((long)i*al+(long)j*ga,n)==0) best=min(best,i*i+j*j);} return best;}
static bool coreUnitPair(int n,int c){ // gamma = c alpha, both units
  if(c==1||c==n-1) return true;
  if(n%2){ int i2=inv(2,n); return c==2||c==n-2||c==i2||c==n-i2; }
  int N=n/2; return c==md(1+N,n)||c==md(-1+N,n)||c==md(1-N,n)||c==md(-1-N,n);
}
static bool coreGcd2(int n,int j){ // gcd-2 label e = j theta
  if(j==2||j==n-2) return true; if(n%4==2){int N=n/2; if(j==md(N+1,n)||j==md(N-1,n)) return true;} return false;}
map<string,long> cnt; map<string,string> example;
static void add(const string&k,const Prof&p){cnt[k]++; if(!example.count(k)){string s;for(int d=1;d<=R;d++)if(p.b[d])s+=to_string(d)+":"+to_string(p.b[d])+" ";example[k]=s;}}
static string classify(const Prof&p, bool &ok){
  int l[200]; bool conn; hgraph(p,l,conn); ok=conn; if(!conn) return "NOTCONN";
  bool b1=false; for(int d=1;d<=R;d++)if(p.b[d]==1)b1=true; if(!b1) return "BUG-nobottom1";
  if(p.b[1]==1) return "trivial(b1=1)";
  if(hasBCP(p)) return "K(BCP)";
  for(int d=1;d<=R;d++) if(p.b[d]==1 && 2*d<=R+3) return "S(bottom1<=(r+3)/2)";
  int n=0; for(int d=1;d<=R;d++) if(p.b[d]==1){n=d;break;}
  int m=R-n; string pre="L:";
  if(3*n<=2*R-6) return pre+"L1(n<=2r/3-2)";
  vector<int> labs, edge; for(int d=1;d<=R;d++) if(p.b[d]&&d!=n){labs.push_back(d); if(l[d]>=1) edge.push_back(d);} 
  // S': every edge label a unit, all = +-a
  { bool sp=!edge.empty(); int a=-1; for(int d:edge){int rho=d%n; if(__gcd(rho,n)!=1){sp=false;break;} if(a<0)a=rho; else if(rho!=a&&rho!=n-a){sp=false;break;}}
    if(sp){ bool s1=false; for(int d:edge) if(l[d]>=n-1) s1=true; return pre+(s1?"S1'":"S2L(S2')"); } }
  vector<int> rho(R+1,0); for(int d:labs) rho[d]=d%n;
  for(int d:labs){int g=__gcd(rho[d],n); if(g>=4&&4*g<=n) return pre+"GP(N)";}
  for(int d:labs){int g=__gcd(rho[d],n); if((g==3||3*g==n)&&g>=2&&m>=2) return pre+"A(ii)";}
  vector<int> units; for(int d:labs) if(__gcd(rho[d],n)==1) units.push_back(d);
  // pairs (unit alpha, label gamma) not core-related
  bool thinpair=false, thinA=false; bool needExactOnly=false;
  for(int a:units){ int ai=inv(rho[a],n); for(int c2:labs){ if(c2==a) continue; int gr=rho[c2]; if(gr==rho[a]||gr==n-rho[a]) continue;
      int c=md((long)gr*ai,n); int g=__gcd(gr,n);
      bool core;
      if(g==1) core=coreUnitPair(n,c); else if(g==2) core=coreGcd2(n,c); else if(2*g==n) core=true /*label class N: Lemma H*/; else core=false;
      if(core) continue;
      int sr=shortrel(n,rho[a],gr);
      if(sr>=64){ if(R>=273) return pre+"GP2"; }
      else if(m>=4 && R>=34){ if(g==1) return pre+"A(i)[PropR]"; if(g==2) return pre+"E2+A"; }
      else if(m>=4){ int K=pairK(n,c); long C=(long)K*(R+1)+((long)(K+1)*R+n-1)/n; if(C<=T(R)+n-R) return pre+(g==1?"A(i)-smallr(exact K)":"E2-smallr(exact K)"); return pre+"HOLE:r<34,m>=4,rate-3 pair fails exact K"; }
      // exact crude two-label count (as tables/px/pairk2.c) 
      int K=pairK(n,c); long C=(long)K*(R+1)+((long)(K+1)*R+n-1)/n;
      if(C<=T(R)+n-R){ if(sr>=64) return pre+"PAIRX(no short rel, r<273)"; else needExactOnly=true; continue; }
      thinpair=true;
      // A+ applicability
      if(m<=3 && g==1){ int L13[4]={5,4,3,2}, L23[4]={10,9,9,8};
        if((c==3||c==n-3) && l[c2]>=L13[m]) thinA=true;
        int c3=md(3L*inv(1,n),n); (void)c3;
        if(n%2==1){ // 2 gamma = +-3 alpha  <=> c = +-3/2
          int h=md(3L*inv(2,n),n); if((c==h||c==n-h) && l[c2]>=L23[m]) thinA=true; }
      }
  }}
  if(needExactOnly && !thinpair) return pre+"PAIRX(short non-core, closed by exact K)";
  // Lemma E: two gcd-2 labels non-collinear
  if(n%2==0){ vector<int> e2; for(int d:labs) if(__gcd(rho[d],n)==2) e2.push_back(rho[d]);
    for(size_t i=0;i<e2.size();i++)for(size_t j=i+1;j<e2.size();j++) if(e2[i]!=e2[j]&&e2[i]!=n-e2[j]) return pre+"E(two gcd-2)"; 
    if(p.b[n/2]) return pre+"H(N in D)";
  }
  bool g3low=false; for(int d:labs){int g=__gcd(rho[d],n); if(g==3||3*g==n) g3low=true;}
  if(thinpair||g3low){ if(g3low&&!thinpair){ int LG[2]={3,2}; for(int d:labs){int g=__gcd(rho[d],n); if((g==3)&&m<=1&&l[d]>=LG[m]) thinA=true;} }
    return pre+(thinA?"THIN:A+applies":"THIN:residual"); }
  if(n%2==0){ bool has3N=false; for(int d:labs) if(rho[d]==n/2) has3N=true; if(has3N) return pre+"H-GAP(3N in D, N not in D)"; }
  // core
  if(units.empty()) return pre+"BUG-core-without-unit";
  int th=rho[units[0]];
  if(n%2==1){ // odd core: all labels in +-th, +-2th (or relabel)
    return pre+"ODD-CORE(ThmO)"; }
  int N=n/2; bool tw0=false,tw1=false; for(int d:labs){int x=rho[d]; if(x==th||x==n-th) tw0=true; if(x==md(th+N,n)||x==md(-th-N,n)) tw1=true;}
  // twist relative to the class of th: labels +-th vs +-(th+N)
  if(tw0&&tw1) return pre+"TW(twisted mix)";
  return pre+"EVEN-UNTWISTED(open)";
}
static bool parse(const string&s,Prof&p){ memset(p.b,0,sizeof p.b); stringstream ss(s); string t; bool any=false; while(ss>>t){int d,b; if(sscanf(t.c_str(),"%d:%d",&d,&b)!=2)return false; p.b[d]=b; any=true;} return any; }
// random case-L generator
mt19937_64 rng;
static int rnd(int a,int b){return a+(int)(rng()%(unsigned long)(b-a+1));}
static bool caseL(const Prof&p){ int l[200]; bool c; hgraph(p,l,c); if(!c)return false; if(hasBCP(p))return false; for(int d=1;d<=R;d++) if(p.b[d]==1&&2*d<=R+3) return false; return true; }
static bool gen(Prof&p,int mode){
  int n; if(mode==2) n=R-rnd(0,3); else n=rnd((R+5)/2,R); if(2*n<=R+3) return false; int m=R-n;
  for(int att=0;att<40;att++){ memset(p.b,0,sizeof p.b); p.b[n]=1;
    vector<int> cand;
    if(mode==1||mode==2){ int th; do th=rnd(1,n-1); while(__gcd(th,n)!=1);
      vector<int> cls={th,n-th,md(2L*th,n),md(-2L*th,n)}; if(n%2==0){cls.push_back(md(th+n/2,n));cls.push_back(md(-th-n/2,n)); if(rng()%3==0) cls.push_back(n/2);} 
      if(mode==2){ cls.push_back(md(3L*th,n)); cls.push_back(md(-3L*th,n)); }
      for(int x:cls){ if(x>0&&x<=R&&x!=n) cand.push_back(x); if(x>0&&x+n<=R) cand.push_back(x+n);} 
      for(int k=0;k<2;k++) if(rng()%4==0) cand.push_back(rnd(1,R)); }
    else { for(int d=1;d<=R;d++) if(d!=n && rng()%3==0) cand.push_back(d); }
    for(int d:cand){ if(d==n||p.b[d]) continue; int lo=(d>n)?1:2; int hi=R+1-d; if(lo>hi) continue; double u=(rng()%1000000)/1e6; p.b[d]=lo+(int)((hi-lo+1)*u*u*u); if(p.b[d]>hi)p.b[d]=hi; }
    int tries=0; while(!caseL(p) && tries<3*R){ tries++; // lower a random bottom or add a label
      int d=rnd(1,R); if(d==n) continue; int lo=(d>n)?1:2; if(p.b[d]>lo) p.b[d]--; else if(!p.b[d]&&R+1-d>=lo) p.b[d]=R+1-d; 
      if(hasBCP(p)){ p.b[d]=0; } }
    if(!caseL(p)) continue;
    // minimise: raise bottoms / delete while staying case L (case L is closed under raising)
    vector<int> ds; for(int d=1;d<=R;d++) if(p.b[d]&&d!=n) ds.push_back(d); shuffle(ds.begin(),ds.end(),rng);
    for(int d:ds){ int old=p.b[d]; p.b[d]=0; if(caseL(p)) continue; p.b[d]=old; while(p.b[d]<R+1-d){p.b[d]++; if(!caseL(p)){p.b[d]--;break;}} }
    int dmin=0; for(int d=1;d<=R;d++) if(p.b[d]==1){dmin=d;break;} if(dmin!=n) continue; // keep n = d1
    return true; }
  return false; }
int main(int argc,char**argv){ R=atoi(argv[1]);
  if(argc>2 && string(argv[2])=="gen"){ long N=atol(argv[3]); rng.seed(atol(argv[4])); int mode=atoi(argv[5]); long got=0;
    while(got<N){ Prof p; if(!gen(p,mode)) continue; got++; bool ok; string k=classify(p,ok); add(k,p);} }
  else { string line; Prof p; while(getline(cin,line)){ if(!parse(line,p)) continue; bool ok; string k=classify(p,ok); add(k,p);} }
  for(auto&kv:cnt) printf("r=%d %-45s %9ld  e.g. %s\n",R,kv.first.c_str(),kv.second,example[kv.first].c_str());
}

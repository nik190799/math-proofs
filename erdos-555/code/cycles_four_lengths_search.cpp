// Search for the certificates of Theorem 2 of proof-cycles-four-lengths.md (Section 5).
//
// Build:  g++ -Ofast -march=native -mprefer-vector-width=512 -std=c++17 -o search cycles_four_lengths_search.cpp
// Usage:  REG=r LO=i HI=j ./search 4 threshold seconds root kind output [excluded types...]
//
// The part is given by REG and the threshold: 1 40000 is I4, 9 60000 is II4 and 8 20000 is III4 (the
// small parts I3 and II3 are in data/four-lengths/). Only the branches LO <= i < HI at the root are
// searched; the others are listed as left out. The script make-four-lengths.sh makes all pieces.
//
// The proof does not depend on this program. The linear programs are solved in floating point, but a
// certificate is written only after a test in integers, and the checking program tests everything
// again. Another processor or compiler can give another tree, which is just as good if the checking
// program accepts it. All pieces of one root should come from the same build.
//
// Method: at every node a linear program bounds the total weight. If the bound is small enough, the
// dual solution is rounded to integers and written. Otherwise the program picks an entry of a type of
// F without a witness in F and branches on its possible witnesses.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const int FR=20; int s; typedef array<signed char,4> T; ll THI; double thr,tl; long nodes=0,lps=0,its=0,cutsn=0,cold=0,certfail=0; bool stop_=false;
int LO=0,HI=1000000,LO2=0,HI2=1000000,CH=-1,CH2=-1,SC=8; double SCW=20; int ROOT=0; T F0; map<int,long> dep; FILE*lg=nullptr; const double BM=60; const int CAP=192;
auto t0=chrono::steady_clock::now(); double el(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
inline int lab(int e){return e/3;} inline int val(int e){return e%3;}
static unsigned char CT[64][64];
inline int comp(const T&a,const T&b,int mask){int r=0;for(int c=0;c<4;c++)r|=CT[(int)a[c]][(int)b[c]]&-(mask>>c&1);return r&2?2:r;}
bool single(const T&a){for(int c=0;c<s;c++)if(lab(a[c])==FR)return false;return true;}
string str(const T&t){string r;for(int c=0;c<s;c++){r+=lab(t[c])==FR?'*':char('a'+lab(t[c]));r+="0h1"[val(t[c])];}return r;}
struct Row{char k;int a,b,c;}; // L c l | T c l | Q c l | U c | R c l l2 | M mk | O | K id
struct Cut{int id,mk;vector<char>in;};
ll cpI[5];
struct Node{vector<T>A;vector<char>al;vector<T>F;array<int,4>u;vector<Row>R;vector<Cut>K; // K parallel store for rows 'K' (index in b)
 vector<double>M;int m=0;vector<double>rb,x,p;vector<ll>bi;vector<int>B;vector<double>Bi;/*m x CAP*/};
int cutid=0,RD=0,PK=1,BB=2,PROBE=0,HONLY=0;double kw=1,eRec=0,eTm=0;mt19937_64 rng(12345);
const signed char MK=63; // marker entries of the column lam
// b1 = coefficient of lam in the right side (rhs = rhs()/1e4 + b1*lam)
struct Cfg{int s,i0,i1,l0,l1,vc,vb,A,B;int in[4][2],out[4][2];}; // capacity of colours 1..s-1, of the last colour, vc*t<=vb, claim A+Bt, masks with/without the last colour by number of colours left
const Cfg CF[10]={{},{4,1,0,0,1,1,1,4,2,{{0,0},{2,0},{3,0},{4,0}},{{0,0},{0,2},{2,1},{3,1}}},{4,1,0,1,1,2,1,6,0,{{0,0},{2,0},{3,0},{4,0}},{{0,0},{2,2},{3,2},{4,2}}},
 {4,0,1,1,0,3,2,2,3,{{0,0},{0,2},{0,3},{0,4}},{{0,0},{2,0},{2,1},{2,2}}},{3,0,1,1,0,1,1,2,2,{{0,0},{0,2},{0,3},{0,0}},{{0,0},{2,0},{2,1},{0,0}}},{4,1,0,1,1,3,1,6,0,{{0,0},{2,0},{3,0},{4,0}},{{0,0},{2,2},{3,2},{4,2}}},
 {4,3,0,4,1,2,1,18,3,{{0,0},{6,0},{9,0},{12,0}},{{0,0},{8,2},{11,2},{14,2}}},
 {4,2,0,3,1,1,1,13,1,{{0,0},{4,0},{6,0},{8,0}},{{0,0},{6,2},{8,2},{10,2}}},
 {4,0,1,1,0,2,1,2,3,{{0,0},{0,2},{0,3},{0,4}},{{0,0},{2,0},{2,1},{2,2}}},
 {4,1,0,1,1,1,1,6,1,{{0,0},{2,0},{3,0},{4,0}},{{0,0},{2,2},{3,2},{4,2}}}};
int REG=1;
int rh(const Row&r,int w){const Cfg&g=CF[REG];int L=s-1;auto cap=[&](int c){return w?(c==L?g.l1:g.i1):(c==L?g.l0:g.i0);};switch(r.k){case'L':return cap(r.a);case'T':return -2*cap(r.a);case'R':return -cap(r.a);case'V':return w?-g.vc:g.vb;
 case'M':{int k=s-__builtin_popcount(r.a);return (r.a>>L&1)?g.in[k][w]:g.out[k][w];}case'O':{int z=0;for(int c=0;c<s;c++)z+=(val(F0[c])==0?2:val(F0[c])==2?-2:0)*cap(c);return z;}}return 0;}
int b1(const Row&r){return rh(r,1);}
// doubled coefficient and rhs*1e4
int co(const Node&n,const Row&r,int j){if(j==0)return -2*b1(r);const T&t=n.A[j];switch(r.k){
 case'L':return lab(t[r.a])==r.b?val(t[r.a]):0; case'T':return lab(t[r.a])==r.b?-2:0;
 case'Q':if(lab(t[r.a])!=r.b)return 0;else{int v=val(t[r.a]);return v==2?2:v==0?-2:0;}
 case'U':if(lab(t[r.a])!=FR)return 0;else{int v=val(t[r.a]);return v==2?2:v==0?-2:0;}
 case'R':return(lab(t[r.a])==r.b||lab(t[r.a])==r.c)?-val(t[r.a]):0;
 case'M':for(int c=0;c<s;c++)if(r.a>>c&1&&val(t[c]))return 0;return 2;
 case'V':return 0; case'O':{int z=0;for(int c=0;c<s;c++)if(lab(t[c])==0){int v=val(t[c]),x=val(F0[c]);if(x==2)z+=v==0?1:v==2?-2:0;if(x==0&&v==2)z++;}return 2*z;}
 case'K':return n.K[r.b].in[j]?2:0;}return 0;}
ll rhs(const Row&r){return 10000LL*rh(r,0);}
double cst(const Node&n,int e){if(e==0)return -BB;return e>=0?(n.al[e]?1:-BM):e<=-1000?-BM:0;}
void addrow(Node&n,const Row&r){int i=n.m,N=n.A.size();assert(i<CAP);n.R.push_back(r);n.bi.push_back(rhs(r));for(int j=0;j<N;j++)n.M[(size_t)j*CAP+i]=co(n,r,j)*.5;
 double b=rhs(r)*1e-4+1e-6*((cutsn*7+i*37)%23+1);n.rb.push_back(b);n.Bi.resize((i+1)*CAP,0.0);double ax=0;vector<double>g(CAP,0.0);
 for(int k=0;k<i;k++)if(n.B[k]>=0){double a=n.M[(size_t)n.B[k]*CAP+i];if(a){ax+=a*n.x[k];for(int q=0;q<i;q++)g[q]+=a*n.Bi[k*CAP+q];}}
 for(int k=0;k<=i;k++)n.Bi[k*CAP+i]=0; double*z=&n.Bi[i*CAP];
 if(b-ax>=0){for(int q=0;q<i;q++)z[q]=-g[q];z[i]=1;n.B.push_back(-1-i);n.x.push_back(b-ax);n.p.push_back(0);}
 else{for(int q=0;q<i;q++)z[q]=g[q];z[i]=-1;n.B.push_back(-1000-i);n.x.push_back(ax-b);n.p.push_back(BM);for(int q=0;q<i;q++)n.p[q]-=BM*g[q];}
 n.m++;}
void rep(Node&n){int m=n.m;for(int q=0;q<m;q++)n.p[q]=0;for(int k=0;k<m;k++){double c=cst(n,n.B[k]);if(c)for(int q=0;q<m;q++)n.p[q]+=c*n.Bi[k*CAP+q];}}
void coldstart(Node&n){auto R=n.R;n.R.clear();n.bi.clear();n.rb.clear();n.x.clear();n.p.clear();n.B.clear();n.Bi.clear();n.m=0;for(auto&r:R)addrow(n,r);cold++;}
double sbound(const Node&n){int m=n.m,N=n.A.size();double tot=0,mn=1;alignas(64)double pp[CAP];for(int i=0;i<m;i++){pp[i]=max(0.0,n.p[i]);tot+=pp[i]*n.bi[i]*1e-4;}
 for(int j=1;j<N;j++)if(n.al[j]){double r=0;const double*q=&n.M[(size_t)j*CAP];for(int i=0;i<m;i++)r+=pp[i]*q[i];if(r<mn)mn=r;}
 if(mn<1e-3)return 1e9;double r0=0;for(int i=0;i<m;i++)r0+=pp[i]*n.M[i];if(r0<-BB*mn)tot+=(-BB*mn-r0)*CF[REG].vb/CF[REG].vc;return tot/mn;}
double simplex(Node&n){lps++;int N=n.A.size();alignas(64)double d[CAP];double res=1e9;int it=0;
 for(;it<4000;it++){int m=n.m;int e=INT_MIN;double be=1e-8;const double*p=n.p.data();
  for(int j=0;j<N;j++)if(n.al[j]){double r=0;const double*q=&n.M[(size_t)j*CAP];for(int i=0;i<m;i++)r+=p[i]*q[i];r=(j?1:-BB)-r;if(r>be){be=r;e=j;}}
  for(int i=0;i<m;i++)if(-p[i]>be){be=-p[i];e=-1-i;}
  if(e==INT_MIN)break;
  if(it%4==3&&be<.5){res=sbound(n);if(res<=thr-2e-5){its+=it;return res;}}
  if(e>=0){const double*q=&n.M[(size_t)e*CAP];for(int i=0;i<m;i++){double z=0;const double*b=&n.Bi[i*CAP];for(int k=0;k<m;k++)z+=b[k]*q[k];d[i]=z;}}else for(int i=0;i<m;i++)d[i]=n.Bi[i*CAP-1-e];
  int r=-1;double q=1e18;for(int i=0;i<m;i++)if(d[i]>1e-9){double z=n.x[i]/d[i];if(z<q-1e-13||(z<q+1e-13&&d[i]>d[r])){q=z;r=i;}} if(r<0)break;
  double dr=1/d[r];double*br=&n.Bi[r*CAP];for(int j=0;j<m;j++)br[j]*=dr;n.x[r]*=dr;if(n.x[r]<0)n.x[r]=0;for(int i=0;i<m;i++)if(i!=r&&fabs(d[i])>1e-13){double f=d[i];double*b=&n.Bi[i*CAP];for(int j=0;j<m;j++)b[j]-=f*br[j];n.x[i]-=f*n.x[r];}
  for(int j=0;j<m;j++)n.p[j]+=be*br[j];n.B[r]=e;}
 its+=it;return sbound(n);}
double solve(Node&n){double v=simplex(n);if(v>thr-2e-5){double o=0;for(int k=0;k<n.m;k++)o+=cst(n,n.B[k])*n.x[k];if(fabs(o-v)>1e-3&&v>-1){coldstart(n);v=simplex(n);}}return v;}
bool okm(const T&a,int mk){if(!single(a)&&comp(a,a,mk))return false;if(mk==(1<<s)-1)return true;for(int c=0;c<s;c++)if(!(mk>>c&1)&&val(a[c]))return true;return false;}
void getw(const Node&n,vector<double>&w){w.assign(n.A.size(),0);for(int k=0;k<n.m;k++)if(n.B[k]>=0&&n.al[n.B[k]])w[n.B[k]]=n.x[k];}
int pool(Node&n,const vector<double>&w){int N=n.A.size(),add=0;vector<Row>P;
 for(int c=0;c<s;c++){P.push_back({'U',c,0,0});for(int l=0;l<n.u[c];l++){P.push_back({'Q',c,l,0});for(int k=0;k<l;k++)P.push_back({'R',c,l,k});}}
 for(int mk=1;mk<(1<<s)-1;mk++)P.push_back({'M',mk,0,0});
 for(auto&r:P){double z=0;for(int j=0;j<N;j++)if(w[j]>0)z+=w[j]*co(n,r,j)*.5;if(z>rhs(r)*1e-4+1e-3){bool dup=false;for(auto&q:n.R)if(q.k==r.k&&q.a==r.a&&q.b==r.b&&q.c==r.c)dup=true;if(!dup){addrow(n,r);add++;}}}
 return add;}
int cliq(Node&n,const vector<double>&w){int N=n.A.size(),add=0;auto&A=n.A;vector<int>S;for(int j=0;j<N;j++)if(w[j]>1e-6)S.push_back(j);sort(S.begin(),S.end(),[&](int a,int b){return w[a]>w[b];});
 for(int mk=1;mk<(1<<s);mk++){double b=cpI[s-__builtin_popcount(mk)]*1e-4,best=b+0.02;vector<int>bq;
  for(int st:S){if(w[st]<0.05)break;if(!okm(A[st],mk))continue;vector<int>Q{st};double z=w[st];for(int j:S)if(j!=st&&okm(A[j],mk)){bool ok=true;for(int k:Q)if(comp(A[j],A[k],mk)){ok=false;break;}if(ok){Q.push_back(j);z+=w[j];}}if(z>best){best=z;bq=Q;}}
  if(bq.size()&&n.m<CAP-40){Cut K;K.id=++cutid;K.mk=mk;K.in.assign(N,0);
   for(int j:bq)K.in[j]=1;vector<int>Q=bq;for(int j=0;j<N;j++)if(n.al[j]&&!K.in[j]&&okm(A[j],mk)){bool ok=true;for(int k:Q)if(comp(A[j],A[k],mk)){ok=false;break;}if(ok){Q.push_back(j);K.in[j]=1;}}
   if(lg){fprintf(lg,"K%d %d ",K.id,mk);for(int j:Q)fputs(str(A[j]).c_str(),lg);fputc('\n',lg);}n.K.push_back(K);cutsn++;addrow(n,{'K',K.id,(int)n.K.size()-1,mk});add++;}}
 return add;}
double bound(Node&n,vector<double>&w,int rounds){double v=solve(n);for(int r=0;v>thr-2e-5;r++){getw(n,w);int a=pool(n,w);if(!a){if(r>=rounds)break;a=cliq(n,w);if(!a)break;}v=solve(n);}
 return v;}
// exact integer certificate; true if proved. First p*2^22 rounded up, then p*D rounded to nearest for small common denominators D.
bool cert(const Node&n,string&out){int m=n.m,N=n.A.size();vector<ll>P(m);bool ok=false;
 for(int D=0;D<=5000&&!ok;D++){ll tot=0;
  if(D==0){for(int i=0;i<m;i++)P[i]=n.p[i]>1e-7?(ll)ceil(n.p[i]*4194304):0;}
  else{bool g=true;for(int i=0;i<m&&g;i++){double z=max(0.0,n.p[i])*D;P[i]=llround(z);if(fabs(z-P[i])>1e-5*D+1e-7||fabs(z-P[i])>.01)g=false;}if(!g)continue;}
  for(int i=0;i<m;i++)tot+=P[i]*n.bi[i];
  ll mn=LLONG_MAX;for(int j=1;j<N;j++)if(n.al[j]){ll r=0;const double*q=&n.M[(size_t)j*CAP];for(int i=0;i<m;i++)if(P[i])r+=P[i]*(ll)llround(q[i]*2);mn=min(mn,r);}
  if(mn<0)continue;{ll r0=0;for(int i=0;i<m;i++)r0+=P[i]*(ll)llround(n.M[i]*2);ll df=-(ll)BB*mn-r0;if(df>0){ll q=(df+2*CF[REG].vc-1)/(2*CF[REG].vc);assert(n.R[0].k=='V');P[0]+=q;tot+=q*n.bi[0];}}
  ok=(mn>=0&&tot<0)||(mn>0&&2*(__int128)tot<=(__int128)THI*mn);}
 if(ok&&lg){out="P";char b[64];for(int i=0;i<m;i++)if(P[i]){auto&r=n.R[i];if(r.k=='K')sprintf(b," K%d:%lld",r.a,P[i]);else if(r.k=='O'||r.k=='V')sprintf(b," %c:%lld",r.k,P[i]);else if(r.k=='U'||r.k=='M')sprintf(b," %c%d:%lld",r.k,r.a,P[i]);else if(r.k=='R')sprintf(b," R%d,%d,%d:%lld",r.a,r.b,r.c,P[i]);else sprintf(b," %c%d,%d:%lld",r.k,r.a,r.b,P[i]);out+=b;}out+="\n";}
 return ok;}
inline bool selfw(const T&t,int c){if(val(t[c])!=1)return false;for(int d=0;d<s;d++)if(d!=c&&val(t[d]))return false;return true;}
inline bool wit(const T&t,int c,const T&y){int v=val(t[c]);if(lab(t[c])!=lab(y[c])||val(y[c])!=(v==2?0:1))return false;return comp(t,y,((1<<s)-1)&~(1<<c))<2;}
bool in(const vector<T>&F,const T&t){return find(F.begin(),F.end(),t)!=F.end();}
bool filter(Node&n){int N=n.A.size();static vector<int>bk[4][FR+1][3];bool ch=true;while(ch){ch=false;for(int c=0;c<s;c++)for(auto&x:bk[c])for(auto&y:x)y.clear();
  for(int j=1;j<N;j++)if(n.al[j])for(int c=0;c<s;c++)bk[c][lab(n.A[j][c])][val(n.A[j][c])].push_back(j);
  for(int i=1;i<N;i++)if(n.al[i]){const T&t=n.A[i];bool ok=true;for(int c=0;c<s&&ok;c++)if(val(t[c])&&!selfw(t,c)){bool f=false;int mk=((1<<s)-1)&~(1<<c);for(int j:bk[c][lab(t[c])][val(t[c])==2?0:1])if(n.al[j]&&comp(t,n.A[j],mk)<2){f=true;break;}ok=f;}
   if(!ok){n.al[i]=0;ch=true;if(in(n.F,t))return false;}}}return true;}
void orbit(const vector<T>&F,const array<int,4>&u,const T&t,set<T>&O){O.insert(t);int P[4]={0,1,2,3};
 do{if(P[s-1]!=s-1)continue;bool ok=true;int mp[4][FR+1];memset(mp,-1,sizeof mp);for(int c=0;c<s&&ok;c++){if(u[c]!=u[P[c]])ok=false;for(auto&f:F)if(ok){if(val(f[c])!=val(f[P[c]])){ok=false;break;}int a=lab(f[c]),b=lab(f[P[c]]);if(mp[c][a]==-1)mp[c][a]=b;else if(mp[c][a]!=b)ok=false;}
   for(int a=0;a<u[c]&&ok;a++)for(int b=0;b<a;b++)if(mp[c][a]==mp[c][b])ok=false;}
  if(ok){T y{};for(int c=0;c<s;c++){int l=lab(t[c]);y[P[c]]=(l==FR?FR:mp[c][l])*3+val(t[c]);}O.insert(y);}
 }while(next_permutation(P,P+s));}
void rowsfor(Node&n,const array<int,4>&u0){ // base rows for labels not yet having them
 for(int c=0;c<s;c++)for(int l=0;l<n.u[c];l++){if(l>=u0[c])addrow(n,{'L',c,l,0});bool hub=false;for(auto&f:n.F)hub|=f[c]==l*3+2;if(hub){bool h=false;for(auto&r:n.R)if(r.k=='T'&&r.a==c&&r.b==l)h=true;if(!h)addrow(n,{'T',c,l,0});}}}
void child(const Node&n,const T&t,Node&k){T ti=t;k.u=n.u;for(int c=0;c<s;c++)if(lab(t[c])==FR){ti[c]=n.u[c]*3+val(t[c]);k.u[c]++;}
 k.F=n.F;k.F.push_back(ti);int N=n.A.size();vector<int>par,mapo(N,-1);vector<char>bas(N,0);for(int e:n.B)if(e>=0)bas[e]=1;
 for(int j=0;j<N;j++){if(j==0){k.A.push_back(n.A[0]);k.al.push_back(1);par.push_back(0);mapo[0]=0;continue;}bool got=false;if(n.al[j]){const T&a=n.A[j];vector<T>L{a};for(int c=0;c<s;c++)if(lab(t[c])==FR&&lab(a[c])==FR){int z=L.size();for(int i=0;i<z;i++){T b=L[i];b[c]=n.u[c]*3+val(a[c]);L.push_back(b);}}
   for(size_t q=0;q<L.size();q++)if(comp(L[q],ti,15)==2){if(q==0){got=true;mapo[j]=k.A.size();}k.A.push_back(L[q]);k.al.push_back(1);par.push_back(j);}}
  if(!got&&bas[j]){mapo[j]=k.A.size();k.A.push_back(n.A[j]);k.al.push_back(0);par.push_back(j);}}
 // drop rows with basic slack among lazily added kinds
 vector<char>dr(n.m,0),dc(n.m,0);for(int r=0;r<n.m;r++){int e=n.B[r];if(e<0&&e>-1000){int i=-1-e;char c=n.R[i].k;if(c=='K'||c=='R'||c=='M'||c=='Q'||c=='U'){dr[r]=1;dc[i]=1;}}}
 vector<int>ni(n.m,-1);int m=0;for(int i=0;i<n.m;i++)if(!dc[i])ni[i]=m++;k.m=m;int K=k.A.size();k.M.assign((size_t)K*CAP,0.0);k.Bi.assign(m*CAP,0.0);
 for(int i=0;i<n.m;i++)if(!dc[i]){Row r=n.R[i];if(r.k=='K'){Cut q;q.id=n.K[r.b].id;q.mk=n.K[r.b].mk;q.in.resize(K);for(int j=0;j<K;j++)q.in[j]=n.K[r.b].in[par[j]];k.K.push_back(q);r.b=k.K.size()-1;}k.R.push_back(r);k.rb.push_back(n.rb[i]);k.bi.push_back(n.bi[i]);k.p.push_back(n.p[i]);
  for(int j=0;j<K;j++)k.M[(size_t)j*CAP+ni[i]]=co(k,r,j)*.5;}
 int z=0;for(int r=0;r<n.m;r++)if(!dr[r]){int e=n.B[r];k.B.push_back(e>=0?mapo[e]:e<=-1000?-1000-ni[-1000-e]:-1-ni[-1-e]);k.x.push_back(n.x[r]);for(int i=0;i<n.m;i++)if(!dc[i])k.Bi[z*CAP+ni[i]]=n.Bi[r*CAP+i];z++;}
 rep(k);rowsfor(k,n.u);}
void rec(Node&n){if(stop_)return;if(el()>tl){stop_=true;return;}nodes++;eRec+=kw;dep[n.F.size()]++;vector<double>w;vector<char>W;bool have=false;int depth=n.F.size();
 while(true){double ti0=el();if(!filter(n)){if(lg)fputs("X\n",lg);return;}rep(n);double v=bound(n,w,RD);if(nodes<=2&&!PROBE){printf("  node bound %.4f cand %zu F %d rows %d\n",v,n.A.size(),depth,n.m);fflush(stdout);}
  if(v<=thr+1e-5){string o;bool ok=cert(n,o);if(!ok){if(getenv("DBG"))printf("cf v %.6f sb %.6f\n",v,sbound(n));coldstart(n);simplex(n);ok=cert(n,o);if(!ok&&getenv("DBG"))printf("  after %.6f\n",sbound(n));}if(ok){eTm+=kw*(el()-ti0);if(lg)fputs(o.c_str(),lg);return;}certfail++;}
  if(el()>tl){stop_=true;return;}getw(n,w);int N=n.A.size();
  if(!have){vector<vector<char>>C;vector<int>cnt;vector<pair<int,int>>id;for(int fi=0;fi<depth;fi++)for(int c=0;c<s;c++){const T&f=n.F[fi];if(val(f[c])&&!selfw(f,c)){bool ok=false;for(auto&y:n.F)if(wit(f,c,y))ok=true;if(ok)continue;vector<char>X(N,0);int k=0;for(int j=0;j<N;j++)if(n.al[j]&&!in(n.F,n.A[j])&&wit(f,c,n.A[j]))X[j]=1,k++;C.push_back(X);cnt.push_back(k);id.push_back({fi,c});}}
   if(C.size()){have=true;vector<int>o(C.size());iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return cnt[a]<cnt[b];});int bk=o[0];
    if(cnt[bk]&&C.size()>1){double bb=1e18;vector<char>sal=n.al;auto sB=n.B;auto sx=n.x,sp=n.p,sBi=n.Bi;for(int q=0;q<(int)o.size()&&q<SC;q++){int k=o[q];for(int j=0;j<N;j++)n.al[j]=sal[j]&&!C[k][j];rep(n);double z=max(thr,simplex(n));if(z>8)z=8;z=z*SCW+log(cnt[k]);if(z<bb){bb=z;bk=k;}n.al=sal;n.B=sB;n.x=sx;n.p=sp;n.Bi=sBi;}}
    W=C[bk];if(lg)fprintf(lg,"W %d %d\n",id[bk].first,id[bk].second);}}
  int pick=-1;if(have){double bw=-1;for(int j=0;j<N;j++)if(W[j]&&n.al[j]){double g=w[j];if(PK==1){int h=0;for(int c=0;c<s;c++)h+=val(n.A[j][c]);g=w[j]+(8-h)*10;}if(PK==2){int h=0;for(int c=0;c<s;c++)h+=val(n.A[j][c]);g=w[j]+h*10;}if(PK==3){int h=0;for(int c=0;c<s;c++)h+=lab(n.A[j][c])==FR;g=w[j]+h*10;}if(PK==5){int h=0,f=0;for(int c=0;c<s;c++)h+=val(n.A[j][c]),f+=lab(n.A[j][c])==FR;g=w[j]+(8-h)*10+f*2;}if(PK==6){int h=0,f=0;for(int c=0;c<s;c++)h+=val(n.A[j][c]),f+=lab(n.A[j][c])==FR;g=w[j]+(8-h)*10-f*2+20;}if(PK==7){int h=0;for(int c=0;c<s;c++)h+=val(n.A[j][c])>0;g=w[j]+(8-h)*10;}if(PK==4){int h=0;for(int c=0;c<s;c++)h+=lab(n.A[j][c])!=FR;g=w[j]+h*10;}if(g>bw){bw=g;pick=j;}}if(pick<0){if(lg)fputs("X\n",lg);return;}}
  else{double bs=-1;for(int i=1;i<N;i++)if(w[i]>1e-7&&!in(n.F,n.A[i])){double z=0;for(int j=1;j<N;j++)if(j!=i&&w[j]>1e-7){int q=comp(n.A[i],n.A[j],15);if(q<2)z+=min(w[i],w[j])*(q?.3:1);}if(z>bs){bs=z;pick=i;}}
   if(pick<0){printf("REAL value %.5f lam %.5f\n",v,w[0]);for(int j=1;j<N;j++)if(w[j]>1e-7)printf("  %s %.5f\n",str(n.A[j]).c_str(),w[j]);for(auto&f:n.F)puts(str(f).c_str());fflush(stdout);if(lg)fputs("REAL\n",lg);stop_=true;return;}}
  T pt=n.A[pick];
  eTm+=kw*(el()-ti0);if(PROBE){int r=1;if(have){r=0;for(int j=0;j<N;j++)if(W[j]&&n.al[j])r++;}double pl=1.0/(r+1);if(uniform_real_distribution<double>(0,1)(rng)<pl){kw/=pl;Node k;child(n,pt,k);rec(k);return;}kw/=(1-pl);set<T>O;orbit(n.F,n.u,pt,O);for(int j=0;j<N;j++)if(n.al[j]&&O.count(n.A[j]))n.al[j]=0;continue;}
  bool run=true;if(depth==1){CH++;CH2=-1;run=CH>=LO&&CH<HI;if(CH>=HI){stop_=true;if(lg)fputs("END\n",lg);puts("stopped at HI");return;}}
  if(depth==2&&(LO2||HI2<1000000)){CH2++;run=CH2>=LO2&&CH2<HI2;if(CH2>=HI2){if(lg)fputs("END\n",lg);puts("stopped at HI2");stop_=true;return;}}
  if(lg)fprintf(lg,"%s %s\n",run?"B":"S",str(pt).c_str());double e0=el();long n0=nodes;
  if(run){Node k;child(n,pt,k);rec(k);}
  if(depth==1){printf("child %d %s %s nodes %ld t %.1f\n",CH,str(pt).c_str(),!run?"SKIPPED":stop_?"UNFINISHED":"done",nodes-n0,el()-e0);fflush(stdout);}
  if(depth==2&&getenv("TR")){printf("  sub %d.%d nodes %ld t %.1f\n",CH,CH2,nodes-n0,el()-e0);fflush(stdout);}
  if(stop_)return;set<T>O;orbit(n.F,n.u,pt,O);for(int j=0;j<N;j++)if(n.al[j]&&O.count(n.A[j]))n.al[j]=0;}
}
int main(int ac,char**av){for(int a=0;a<63;a++)for(int b=0;b<63;b++)CT[a][b]=(a/3==b/3&&a%3+b%3>=2)?(a/3==FR?1:2):0;s=atoi(av[1]);THI=atoll(av[2]);thr=THI*1e-4;tl=atof(av[3]);string root=av[4];ROOT=atoi(av[5]);if(string(av[6])!="-")lg=fopen(av[6],"w");set<string>dead;for(int i=7;i<ac;i++)dead.insert(av[i]);
 auto E=[](const char*a,int&v){if(getenv(a))v=atoi(getenv(a));};E("LO",LO);E("HI",HI);E("LO2",LO2);E("HI2",HI2);E("SC",SC);E("RD",RD);E("PK",PK);E("PROBE",PROBE);E("HONLY",HONLY);E("REG",REG);assert(!RD&&CF[REG].s==s&&THI==10000*CF[REG].A||getenv("FREE"));BB=CF[REG].B;if(getenv("SCW"))SCW=atof(getenv("SCW"));
 cpI[0]=s==2?20000:10000;cpI[1]=20000;cpI[2]=30000;cpI[3]=getenv("M3")?atoi(getenv("M3")):40010;cpI[4]=1000000000;
 Node n;{T m;m.fill(MK);n.A.push_back(m);n.al.push_back(1);}T f{};for(int i=0;i<s;i++)f[i]=string("0h1").find(root[i]);F0=f;n.u={1,1,1,1};int NN=pow(6,s)+.5;
 if(lg){fprintf(lg,"H %d %lld %s %d",REG==1?4:REG,THI,root.c_str(),HONLY?1:ROOT);for(auto&d:dead)fprintf(lg," %s",d.c_str());fputc('\n',lg);}
 for(int q=0;q<NN;q++){T t{};int z=q;string k;int h=0,ze=0,self=0;for(int i=0;i<s;i++){int y=z%6;z/=6;t[i]=(y/3?FR:0)*3+y%3;int v=y%3;h+=v==2;ze+=v==0;self|=v>0;k+="0h1"[v];}
  if(!self||(h==0&&(ze>=3||(ze==2&&!(s==4&&(REG>1||val(t[s-1])==0))))))continue;if(HONLY&&(h||ze))continue;sort(k.begin(),k.end()-1,[](char a,char b){string o="1h0";return o.find(a)<o.find(b);});if(dead.count(k))continue;if(comp(t,f,15)<2)continue;n.A.push_back(t);n.al.push_back(1);}
 n.F={f};n.M.assign(n.A.size()*CAP,0.0);array<int,4>z0{0,0,0,0};addrow(n,{'V',0,0,0});rowsfor(n,z0);if(ROOT==2)addrow(n,{'O',0,0,0});
 if(PROBE){if(getenv("SEED"))rng.seed(atoi(getenv("SEED")));vector<double>Q,Tm;Node base=n;for(int p=0;p<PROBE&&el()<tl;p++){Node c=base;kw=1;eRec=eTm=0;rec(c);Q.push_back(eRec);Tm.push_back(eTm);}double a=0,b=0,e=0;for(double x:Q)a+=x;a/=Q.size();for(double x:Q)b+=(x-a)*(x-a);b=sqrt(b)/Q.size();for(double x:Tm)e+=x;e/=Q.size();printf("PROBE %s %zu nodes %.4g +- %.2g time %.4g\n",root.c_str(),Q.size(),a,b,e);return 0;}
 rec(n);if(lg)fclose(lg);printf("root %s thr %.4f %s nodes %ld lps %ld its %ld cuts %ld cold %ld certfail %ld time %.1f depth",root.c_str(),thr,stop_?"PARTIAL":"DONE",nodes,lps,its,cutsn,cold,certfail,el());for(auto&d:dep)printf(" %d:%ld",d.first,d.second);puts("");}

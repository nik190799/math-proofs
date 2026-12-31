// The least value of V(H) over all colour models H of six points of the kind of Section 6.10 (the models of Lemma U1 and the one with 15 colours), in whole numbers. Reads the numbers that certificate.py writes to standard input.
// usage: models K       (K = 0, 1, 2, 3: the models whose first five points carry the five-point model number K, K+4, K+8, ...; every model occurs in at least one of the four parts)
//        models stars   (all patterns of a good six-point set A and one more point v such that A+v is not good: the types of (A-u,v) for the six points u of A)
//        models eval FILE      prints V for every line of FILE (15 colours, pairs in the order 01 02 03 04 05 12 13 14 15 23 24 25 34 35 45), and then lines with # that count events; used by test_sets.py
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <set>
using namespace std; typedef long long ll; typedef __int128 LL; typedef unsigned long long u64;
static int E[6][6];                                             // number of the pair ij: 01 02 03 04 05 12 13 14 15 23 24 25 34 35 45
struct Mod{int c[15];int d(int i,int j)const{return c[E[i][j]];}};
static ll rd(){ll x;if(scanf("%lld",&x)!=1){puts("bad input");exit(1);}return x;}
[[noreturn]] static void die(const char*s){puts(s);exit(1);}
// ---- the certificate
static int SHIFT; static ll lam[14],D1,D2,D3,wt[4],wp[3],wf[2];   // the weights of the three kinds of squares are wt/D1, wp/D2, wf/D3
static vector<ll> G0,G2; static int n2=203; static int st2[46656];
struct Type{int pat[6];int n;vector<int>st;vector<ll>G;}; static vector<Type>ty;
static signed char ftype[46656];static unsigned char fperm[46656][4];
struct Cut{int s,sig[10],a,b;ll k1,k0;}; static vector<Cut>cuts;
struct Hit{int a,b;ll k1,k0;int id;}; static bool CNT=false; static vector<ll> HB,HA; static map<int,ll> HT;   // CNT: events are counted, only for eval
 static unordered_map<u64,vector<Hit>>CH[6]; static vector<array<int,6>>ORD[6]; static set<int> PROF[6];      // class sizes of the patterns as one number, only used to skip subsets that fit no pattern
static int norm(const int*x,int n,int*y){int m[16];memset(m,-1,sizeof m);int q=0;for(int i=0;i<n;i++){if(m[x[i]]<0)m[x[i]]=q++;y[i]=m[x[i]];}return q;}
static int h6(const int*x){int y[6];norm(x,6,y);int h=0;for(int i=0;i<6;i++)h=h*6+y[i];return h;}
static int prof(const int*p,int n){int h=0;for(int i=0;i<n;i++)h+=p[i]*p[i]*p[i]+(p[i]>1)*17*p[i];return h;}
static vector<ll> gram(const vector<vector<ll>>&r,const vector<vector<int>>&perm){ // sum over g of <r[g a], r[g b]>
 int n=r.size(),d=n?r[0].size():0;vector<ll>P((size_t)n*n);for(int a=0;a<n;a++)for(int b=0;b<n;b++){LL s=0;for(int i=0;i<d;i++)s+=(LL)r[a][i]*r[b][i];if(s>(1ll<<52)||s<-(1ll<<52))die("too large");P[(size_t)a*n+b]=(ll)s;}
 vector<ll>G((size_t)n*n,0);for(auto&g:perm)for(int a=0;a<n;a++)for(int b=0;b<n;b++)G[(size_t)a*n+b]+=P[(size_t)g[a]*n+g[b]];return G;}
static vector<vector<ll>> vecs(int n,vector<int>&code){ // n states: code, list (feature, weight); then the matrix L (features x columns).  result: L^T s for every state
 int nf=rd(),nc=rd();vector<vector<pair<int,int>>>s(n);code.resize(n);for(int i=0;i<n;i++){code[i]=rd();int k=rd();while(k--){int f=rd(),w=rd();s[i].push_back({f,w});}}
 vector<vector<ll>>L(nf,vector<ll>(nc)),r(n,vector<ll>(nc,0));for(auto&x:L)for(auto&y:x)y=rd();for(int i=0;i<n;i++)for(auto&p:s[i])for(int j=0;j<nc;j++)r[i][j]+=p.second*L[p.first][j];return r;}
// code of (four labelled points with pattern pat, one new point): four digits, 0..5 = colour class of the pattern, 6.. = new colours in order of appearance
static int code4(const int*cl,const int*e){int m[16];memset(m,-1,sizeof m);int q=6,h=0;for(int i=0;i<4;i++){int x=cl[e[i]];if(x<0){if(m[e[i]]<0)m[e[i]]=q++;x=m[e[i]];}h=h*10+x;}return h;}
static void readcert(){for(auto&x:lam)x=rd();for(ll*d:{&D1,&D2,&D3}){*d=rd();if(*d<=0||*d>=(1ll<<49))die("denominator");}SHIFT=rd();if(SHIFT<0||SHIFT>18)die("shift");for(auto&x:wt)x=rd();for(auto&x:wp)x=rd();for(auto&x:wf)x=rd();vector<int>code;auto r=vecs(3,code);G0=gram(r,{{0,1,2}});
 int e[4][4],k=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)e[i][j]=e[j][i]=k++;
 r=vecs(n2,code);memset(st2,-1,sizeof st2);vector<int>sw(n2),id(n2),rv(n2);for(int i=0;i<n2;i++)st2[code[i]]=i,id[i]=i;
 for(int i=0;i<n2;i++){int x[6],h=code[i];for(int j=5;j>=0;j--)x[j]=h%6,h/=6;auto re=[&](int a,int b,int c,int d){int p[4]={a,b,c,d},y[6],q=0;for(int u=0;u<4;u++)for(int v=u+1;v<4;v++)y[q++]=x[e[p[u]][p[v]]];int z=st2[h6(y)];if(z<0)die("state");return z;};sw[i]=re(0,1,3,2);rv[i]=re(1,0,2,3);}
 for(int i=0;i<n2;i++)if(r[i]!=r[sw[i]])die("a feature depends on the order of the two new points");
 G2=gram(r,{id,rv});memset(ftype,-1,sizeof ftype);int nt=rd();ty.resize(nt);for(auto&t:ty){for(int&x:t.pat)x=rd();t.n=rd();auto r=vecs(t.n,code);t.st.assign(10000,-1);for(int i=0;i<t.n;i++)t.st[code[i]]=i;
  vector<vector<int>>P;int p[4]={0,1,2,3};do{int y[6],q=0,z[6];for(int u=0;u<4;u++)for(int v=u+1;v<4;v++)y[q++]=t.pat[e[p[u]][p[v]]];norm(y,6,z);if(memcmp(z,t.pat,sizeof z))continue;
   int mp[6];for(int i=0;i<6;i++)mp[y[i]]=t.pat[i];vector<int>g(t.n);for(int i=0;i<t.n;i++){int d[4]={code[i]/1000,code[i]/100%10,code[i]/10%10,code[i]%10},f[4],cl[16];for(int j=0;j<16;j++)cl[j]=j<6?mp[j]:-1;for(int j=0;j<4;j++)f[j]=d[p[j]];int h=t.st[code4(cl,f)];if(h<0)die("state missing");g[i]=h;}P.push_back(g);}while(next_permutation(p,p+4));
  int me=&t-&ty[0];do{int y[6],q=0,z[6];for(int u=0;u<4;u++)for(int v=u+1;v<4;v++)y[e[p[u]][p[v]]]=t.pat[q++];norm(y,6,z);int h=h6(z);if(ftype[h]<0){ftype[h]=me;for(int i=0;i<4;i++)fperm[h][i]=p[i];}}while(next_permutation(p,p+4));   // the four points in the order p have pattern t.pat
  t.G=gram(r,P);}
 int nc=rd();for(int i=0;i<nc;i++){Cut c;c.s=rd();int m=c.s*(c.s-1)/2;u64 h=1;vector<int>pr(10);for(int j=0;j<m;j++){c.sig[j]=rd();h=h*16+c.sig[j];pr[c.sig[j]]++;}PROF[c.s].insert(prof(pr.data(),10));c.a=rd();c.b=rd();c.k1=rd();c.k0=rd();CH[c.s][h].push_back({c.a,c.b,c.k1,c.k0,i});}
 for(int s=3;s<=5;s++){int p[6]={0,1,2,3,4,5};set<vector<int>>seen;do{if(seen.insert(vector<int>(p,p+s)).second){array<int,6>a;copy(p,p+6,a.begin());ORD[s].push_back(a);}}while(next_permutation(p,p+6));}}
// ---- the last step (Lemmas 36 and 37): a good five-point set Q and one more point v.  The type of (Q,v) is a number with 20 bits: bit of R = 1 if the pair (bits 0..9) or triple (bits 10..19) R of Q is a reason; the least number over all renamings is taken
static map<int,ll> PEN; static vector<array<int,20>> PM; static int BP[5][5],BT[5][5][5];      // PEN: type -> what is subtracted for it (whole number, unit 2^-50, rounded up)
static void ini5(){int k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)BP[i][j]=BP[j][i]=k++;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int l=j+1;l<5;l++){int a[3]={i,j,l};do BT[a[0]][a[1]][a[2]]=k;while(next_permutation(a,a+3));k++;}
 int p[5]={0,1,2,3,4};do{array<int,20>q;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){q[BP[i][j]]=BP[p[i]][p[j]];for(int l=j+1;l<5;l++)q[BT[i][j][l]]=BT[p[i]][p[j]][p[l]];}PM.push_back(q);}while(next_permutation(p,p+5));}
static void readpen(){int n=rd();while(n--){int m=rd();if(PEN.count(m))die("a type is repeated");PEN[m]=rd();}}
static int least(int m){int b=1<<30;for(auto&q:PM){int r=0;for(int i=0;i<20;i++)if(m>>i&1)r|=1<<q[i];b=min(b,r);}return b;}
template<class D> static bool twoeq(const int*p,int n,D d){int c[16],k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)c[k++]=d(p[i],p[j]);for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(c[i]==c[j])return true;return false;}
template<class D> static int reasons(const int*o,int v,D d){int m=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){int p[3]={o[i],o[j],v};if(twoeq(p,3,d))m|=1<<BP[i][j];for(int l=j+1;l<5;l++){int q[4]={o[i],o[j],o[l],v};if(twoeq(q,4,d))m|=1<<BT[i][j][l];}}return m;}
static LL laststep(const Mod&M){LL s=0;for(int v=0;v<6;v++){int o[5],k=0;for(int i=0;i<6;i++)if(i!=v)o[k++]=i;auto d=[&](int i,int j){return M.d(i,j);};if(twoeq(o,5,d))continue;auto it=PEN.find(least(reasons(o,v,d)));if(it==PEN.end())die("unknown type");s+=it->second;if(CNT)HT[it->first]++;}return s;}
// every edge from v to A has one of the 15 colours of A or a new one.  Prints the number of colourings, the number of those with A+v good, the number of different rows, and the rows: six types, sorted, and the number of points common to all reasons of (A,v)
static void stars(){set<array<int,7>>S;int e[6],t=0,good=0;unordered_map<int,int>L;auto rec=[&](auto&R,int i,int m)->void{if(i<6){for(int x=0;x<=m;x++){e[i]=x;R(R,i+1,max(m,x+1));}return;}t++;
  auto d=[&](int a,int b){return a==6?e[b]:b==6?e[a]:E[a][b];};array<int,7>r;bool sp=false;for(int x=0;x<6;x++){if(e[x]<15)sp=true;for(int y=0;y<x;y++)if(e[x]==e[y])sp=true;}if(!sp){good++;return;}
  for(int u=0;u<6;u++){int o[5],k=0;for(int j=0;j<6;j++)if(j!=u)o[k++]=j;int m5=reasons(o,6,d);auto it=L.find(m5);if(it==L.end())it=L.emplace(m5,least(m5)).first;r[u]=it->second;}sort(r.begin(),r.begin()+6);
  int I=63;for(int x=0;x<6;x++)for(int y=x+1;y<6;y++){int p[3]={x,y,6};if(twoeq(p,3,d))I&=1<<x|1<<y;for(int z=y+1;z<6;z++){int q[4]={x,y,z,6};if(twoeq(q,4,d))I&=1<<x|1<<y|1<<z;}}r[6]=__builtin_popcount(I);S.insert(r);};
 rec(rec,0,15);printf("%d %d %zu\n",t,good,S.size());for(auto&r:S)printf("%d %d %d %d %d %d %d\n",r[0],r[1],r[2],r[3],r[4],r[5],r[6]);}
// ---- the counts cnt_0, ..., cnt_10 of the table in Section 5.6 and cnt_11, cnt_12, cnt_13 of Section 6.7
static void counts(const Mod&M,ll*o){auto d=[&](int i,int j){return M.d(i,j);};memset(o,0,14*sizeof(ll));
 for(int a=0;a<6;a++)for(int b=0;b<6;b++)for(int c=b+1;c<6;c++)if(a!=b&&a!=c&&d(a,b)==d(a,c)){o[0]++;if(d(b,c)==d(a,b)&&a<b)o[3]++;}
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=a+1;c<6;c++)for(int e=c+1;e<6;e++)if(c!=b&&e!=b&&d(a,b)==d(c,e))o[1]++;
 for(int b=0;b<6;b++)for(int c=0;c<6;c++)if(c!=b){int bc=d(b,c);
  auto A=[&](int v){return d(v,b)==d(v,c);};auto B=[&](int v){return d(v,b)==bc;};auto C=[&](int v){return d(v,c)==bc;};
  for(int v=0;v<6;v++)if(v!=b&&v!=c){if(A(v)&&B(v))o[4]++;for(int x=0;x<6;x++)if(x!=b&&x!=c&&x!=v){if(B(v)&&C(x))o[2]++;
    if(A(v)&&A(x)){o[5]++;if(d(b,v)==d(b,x))o[7]++;}if(A(v)&&B(x))o[6]++;if(B(v)&&B(x)&&d(c,v)==d(c,x))o[8]++;
    if(d(b,v)==d(c,x)&&d(b,x)==d(c,v)&&d(b,v)!=d(b,x)){o[9]++;if(bc==d(v,x)){if(bc==d(b,v)||bc==d(b,x))o[12]++;else o[11]++;}if(bc==d(b,v))o[13]++;}if(B(v)&&C(x)&&d(b,x)==d(v,x)&&d(c,v)==d(v,x))o[10]++;}}}}
// ---- v(H) * 2^50, rounded down
static LL value(const Mod&M){ll o[14];counts(M,o);LL s=-laststep(M);for(int i=0;i<14;i++)s+=(LL)lam[i]*o[i];
 for(int k=3;k<=5;k++)if(!CH[k].empty()){bool good[64]={0};for(int q=0;q<64;q++)if(__builtin_popcount(q)==k){int p[16]={0};for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(q>>i&1&&q>>j&1)p[M.d(i,j)]++;good[q]=PROF[k].count(prof(p,16));}
  for(auto&t:ORD[k]){int mk=0;for(int i=0;i<k;i++)mk|=1<<t[i];if(!good[mk])continue;int cl[16],m[16],q=0;memset(m,-1,sizeof m);u64 h=1;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){int x=M.d(t[i],t[j]);if(m[x]<0){cl[q]=x;m[x]=q++;}h=h*16+m[x];}auto it=CH[k].find(h);if(it==CH[k].end())continue;
   for(auto&c:it->second){s-=c.k0;if(CNT)HB[c.id]++;for(int z=k;z<6;z++){int v=t[z];auto ok=[&](int a){if(a<0)return true;if(a<64)return M.d(v,t[a>>3])==M.d(v,t[a&7]);a-=64;return M.d(v,t[a>>4])==cl[a&15];};if(ok(c.a)&&ok(c.b)){s+=c.k1;if(CNT)HA[c.id]++;}}}}}
 LL q1=0,q2=0,q3=0;int tr[20],mk[20],n=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){int a=M.d(i,j),b=M.d(i,k),c=M.d(j,k);mk[n]=1<<i|1<<j|1<<k;tr[n++]=(a==b&&b==c)?2:(a==b||b==c||a==c)?1:0;}
 for(int i=0;i<20;i++)for(int j=0;j<20;j++)q1+=(LL)wt[__builtin_popcount(mk[i]&mk[j])]*G0[3*tr[i]+tr[j]];
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){int r[4],k=0;for(int i=0;i<6;i++)if(i!=a&&i!=b)r[k++]=i;int S[6];k=0;for(int x=0;x<4;x++)for(int y=x+1;y<4;y++){int e[6]={M.d(a,b),M.d(a,r[x]),M.d(a,r[y]),M.d(b,r[x]),M.d(b,r[y]),M.d(r[x],r[y])};S[k++]=st2[h6(e)];}
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)q2+=(LL)wp[i==j?2:i+j==5?0:1]*G2[(size_t)S[i]*n2+S[j]];                    // i+j=5: the two pairs are disjoint
  {int y[6],u=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)y[u++]=M.d(r[i],r[j]);int h=h6(y);if(ftype[h]>=0){const Type&t=ty[ftype[h]];const unsigned char*p=fperm[h];u=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)y[u++]=M.d(r[p[i]],r[p[j]]);int z[6];norm(y,6,z);if(memcmp(z,t.pat,sizeof z))die("pattern");
    int cl[16];memset(cl,-1,sizeof cl);for(int i=0;i<6;i++)cl[y[i]]=z[i];int e1[4],e2[4];for(int i=0;i<4;i++)e1[i]=M.d(r[p[i]],a),e2[i]=M.d(r[p[i]],b);int x=t.st[code4(cl,e1)],w=t.st[code4(cl,e2)];if(x<0||w<0)die("state missing");
    size_t N=t.n;q3+=(LL)wf[1]*t.G[x*N+w]+(LL)wf[0]*(t.G[x*N+x]+t.G[w*N+w]);}}}
 auto up=[&](LL q,ll D){LL z=q*((LL)1<<SHIFT),f=z/D;if(f*D<z)f++;return f;};return s-up(q1,D1)-up(q2,D2)-up(q3,D3);}      // subtract the three square parts, each rounded up (the inner products are below 2^57, the weights add up to at most D < 2^49, the shift is at most 18: all below 2^124)
// ---- impossible equalities (Lemma 17)
static bool impossible(const Mod&M,int n){auto d=[&](int i,int j){return M.d(i,j);};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int cen=0;bool eq=d(i,j)==d(i,k)&&d(i,j)==d(j,k);for(int x=0;x<n;x++)if(x!=i&&x!=j&&x!=k&&d(x,i)==d(x,j)&&d(x,j)==d(x,k)){cen++;if(eq&&d(x,i)==d(i,j))return true;}   // I2
  if(cen>1)return true;                                                                                                                      // I1
  if(cen||eq)for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(x!=i&&x!=j&&x!=k&&y!=i&&y!=j&&y!=k&&d(i,x)==d(i,y)&&d(j,x)==d(j,y)&&d(k,x)==d(k,y))return true;}   // I3
 if(n==6)for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int p=0;p<6;p++)for(int q=p+1;q<6;q++)for(int r=p+1;r<6;r++)for(int s=r+1;s<6;s++){if(p==a||p==b||q==a||q==b||r==a||r==b||s==a||s==b||r==q||s==q)continue;
  if(d(a,p)==d(a,q)&&d(b,p)==d(b,q)&&d(a,r)==d(a,s)&&d(b,r)==d(b,s)&&!(d(p,r)==d(q,s)&&d(p,s)==d(q,r)))return true;}                                  // I4
 return false;}
// ---- all models: the first five points carry a five-point model in standard numbering whose number is the largest among the six five-point subsets.  So every model of six points occurs in at least one numbering.
static unordered_map<u64,int>rank5; static vector<array<int,10>>five;
static u64 key10(const int*x){int y[10];norm(x,10,y);u64 h=0;for(int i=0;i<10;i++)h=h*16+y[i];return h;}
static void make5(){int e[5][5],k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)e[i][j]=e[j][i]=k++;vector<array<int,10>>all;array<int,10>a;auto rec=[&](auto&f,int i,int m)->void{if(i==10){all.push_back(a);return;}for(int x=0;x<=m;x++){a[i]=x;f(f,i+1,max(m,x+1));}};rec(rec,0,0);
 map<u64,int>num;vector<u64>can;for(auto&x:all){u64 b=~0ull;int p[5]={0,1,2,3,4};do{int y[10],q=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)y[q++]=x[e[p[i]][p[j]]];b=min(b,key10(y));}while(next_permutation(p,p+5));can.push_back(b);
  if(b==key10(x.data())){Mod M;for(int i=0;i<15;i++)M.c[i]=15;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)M.c[E[i][j]]=x[e[i][j]];if(!impossible(M,5)){num[b]=five.size();five.push_back(x);}}}
 for(size_t i=0;i<all.size();i++)if(num.count(can[i]))rank5[key10(all[i].data())]=num[can[i]];printf("five-point patterns %zu, usable models of five points %zu\n",all.size(),five.size());}
template<class F> static void extend(int f,F g){Mod M;int m0=0,k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){int x=five[f][k++];M.c[E[i][j]]=x;m0=max(m0,x+1);}
 int c[5];auto rec=[&](auto&R,int i,int m)->void{if(i==5){for(int j=0;j<5;j++)M.c[E[j][5]]=c[j];
   for(int o=0;o<5;o++){int y[10],q=0;for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(a!=o&&b!=o)y[q++]=M.d(a,b);auto it=rank5.find(key10(y));if(it==rank5.end()||it->second>f)return;}if(!impossible(M,6))g(M);return;}
  for(int x=0;x<=m;x++){c[i]=x;R(R,i+1,max(m,x+1));}};rec(rec,0,m0);}
int main(int ac,char**av){int k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)E[i][j]=E[j][i]=k++;ini5();if(ac==2&&!strcmp(av[1],"stars")){stars();return 0;}readcert();readpen();
 if(ac==3&&!strcmp(av[1],"eval")){FILE*f=fopen(av[2],"r");if(!f)die("no file");Mod M;CNT=true;HA.assign(100000,0);HB=HA;auto fin=[&]{for(auto&p:HT)printf("#type %d %lld\n",p.first,p.second);for(size_t i=0;i<HA.size();i++)if(HB[i])printf("#root %zu %lld %lld\n",i,HB[i],HA[i]);return 0;};for(;;){for(int i=0;i<15;i++)if(fscanf(f,"%d",M.c+i)!=1)return fin();printf("%.12Lf\n",(long double)value(M)/((LL)1<<50));}}
 if(ac!=2||strlen(av[1])!=1||av[1][0]<'0'||av[1][0]>'3')die("arguments");
 make5();LL best=(LL)1<<120;long num=0;for(size_t f=av[1][0]-'0';f<five.size();f+=4)extend(f,[&](const Mod&M){LL v=value(M);num++;if(v<best)best=v;});
 printf("models evaluated %ld (with repetitions)\nMIN %lld\n",num,(ll)best);}

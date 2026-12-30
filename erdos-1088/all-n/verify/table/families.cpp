// Families P_t = {k + m t}: upper bound, uniform in all real t>0 that are not exceptional, for the number of places off the line. Exact integers.
// input line: "k:m k:m ...".
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<ll,4> P; // polynomial in t, degree<=3
P operator+(P a,P b){for(int i=0;i<4;i++)a[i]+=b[i];return a;} P operator-(P a,P b){for(int i=0;i<4;i++)a[i]-=b[i];return a;}
P operator*(P a,P b){P c={0,0,0,0};for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(a[i]&&b[j]){if(i+j>3){puts("DEGREE");exit(1);}c[i+j]+=a[i]*b[j];}return c;}
bool zero(const P&a){return !(a[0]|a[1]|a[2]|a[3]);} P ab(P a){for(int i=3;i>=0;i--){if(a[i]>0)return a;if(a[i]<0)return P{-a[0],-a[1],-a[2],-a[3]};}return a;}
struct G5{P a[5],d[10],s[10];}; typedef array<P,3> C; // {type, s,0} or {1,i,d}
static int GOAL=655; static set<pair<ll,ll>> EX; // exceptional t=a/b
P strip(P p){ // divide by (b t - a) for exceptional t=a/b as long as possible; allowed because t is not exceptional
  for(auto&e:EX){ll a=e.first,b=e.second;while(1){P q={0,0,0,0},r=p;bool ok=1;for(int i=3;i>=1;i--){if(r[i]%b){ok=0;break;}q[i-1]=r[i]/b;r[i-1]+=q[i-1]*a;}if(!ok||r[0]!=0||zero(p))break;p=q;if(!p[1]&&!p[2]&&!p[3])break;}}return p;}
int main(int ac,char**av){ const ll T=ac>1?atoi(av[1]):40,U=ac>2?atoi(av[2]):16;if(ac>3)GOAL=atoi(av[3]); string line; FILE*sp=fopen("fam_special.txt","w"); int worst=0;
 while(getline(cin,line)){ vector<P>X;istringstream is(line);string w;while(is>>w){ll k,m;sscanf(w.c_str(),"%lld:%lld",&k,&m);X.push_back(P{k,m,0,0});} int n=X.size(); if(!n)continue;
  // all exceptional t: |d|=|d'| or equal midpoints for some pairs, as roots of linear forms
  EX.clear();EX.insert({0,1});auto addx=[&](ll a,ll b){ll h=__gcd(a,b);EX.insert({a/h,b/h});};
  {vector<P>f;for(int i=0;i<n;i++)for(int j=0;j<n;j++){if(i!=j)f.push_back(X[i]-X[j]);}
   for(size_t i=0;i<f.size();i++)for(size_t j=0;j<f.size();j++){P e=f[i]-f[j];if(e[1]&&e[0]*e[1]<0){ll a=llabs(e[0]),b=llabs(e[1]);addx(a,b);}}
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)for(int l=0;l<n;l++){P e=X[i]+X[j]-X[k]-X[l];if(e[1]&&e[0]*e[1]<0){ll a=llabs(e[0]),b=llabs(e[1]);addx(a,b);}}}
  for(auto&e:EX){set<ll>q;for(auto&p:X)q.insert(e.second*p[0]+e.first*p[1]);if((int)q.size()<n)continue;fprintf(sp,"P");for(ll x:q)fprintf(sp," %lld",x);fprintf(sp,"\n");}
  vector<G5>g;for(int m=0;m<(1<<n);m++)if(__builtin_popcount(m)==5){G5 h;int c=0;for(int i=0;i<n;i++)if(m>>i&1)h.a[c++]=X[i];c=0;bool ok=1;for(int i=0;i<5&&ok;i++)for(int j=0;j<i&&ok;j++){h.d[c]=ab(h.a[i]-h.a[j]);h.s[c]=h.a[i]+h.a[j];for(int q=0;q<c;q++)if(h.d[q]==h.d[c])ok=0;c++;}if(ok)g.push_back(h);}
  mt19937 rng(1);shuffle(g.begin(),g.end(),rng); const P Z={0,0,0,0},O={1,0,0,0};
  auto curves=[&](const G5&h){vector<C>o;for(auto&s:h.s)o.push_back({Z,s,Z});for(auto&i:h.a)for(auto&d:h.d)o.push_back({O,i,d});return o;};
  auto has=[&](const G5&h,const C&c){auto v=curves(h);return find(v.begin(),v.end(),c)!=v.end();};
  auto C0=curves(g[0]); vector<int>cnt(U*T+1,0); int gener=0,pairs=0; vector<vector<vector<P>>>ALL;
  for(auto&c1:C0){int o=-1;for(size_t j=1;j<g.size();j++)if(!has(g[j],c1)){o=j;break;} if(o<0){puts("COMMON CURVE");return 1;}
   for(auto&c2:curves(g[o])){ P S,Q,D; bool l1=zero(c1[0]),l2=zero(c2[0]);
     if(l1&&l2)continue; // different parallel lines (t not exceptional)
     if(!l1&&!l2){if(c1[1]==c2[1])continue; P e=c1[2]*c1[2]-c1[1]*c1[1],f=c2[2]*c2[2]-c2[1]*c2[1];D=c2[1]-c1[1];S=e-f;Q=D*e+S*c1[1];}
     else{const C&l=l1?c1:c2,&k=l1?c2:c1;D=O;S=l[1];Q=k[2]*k[2]-k[1]*k[1]+S*k[1];}
     // on the line identically?  4QD - S^2 = 0 (degree 4: compare by values at 6 points)
     {bool on=1;for(ll t=1;t<=6;t++){auto ev=[&](const P&p){return p[0]+t*(p[1]+t*(p[2]+t*p[3]));};if(4*ev(Q)*ev(D)!=ev(S)*ev(S))on=0;}if(on)continue;}
     pairs++; vector<vector<P>>L;
     for(size_t j=0;j<g.size()&&L.size()<14;j++){vector<P>v;bool bad=0;for(auto&s:g[j].s){P p=S-D*s;if(zero(p)){bad=1;break;}v.push_back(strip(p));}
       for(int i=0;i<5&&!bad;i++){P b=Q-S*g[j].a[i]+D*(g[j].a[i]*g[j].a[i]);for(auto&d:g[j].d){P p=b-D*(d*d);if(zero(p)){bad=1;break;}v.push_back(strip(p));}} if(!bad)L.push_back(v);}
     if(L.empty()){gener++;continue;}
     bool may=1;for(auto&v:L){bool r=0;for(auto&p:v){ // roots t>T ? coefficients of p(T+s)
           ll a=p[3],b=p[2]+3*T*a,c=p[1]+2*T*p[2]+3*T*T*a,d=p[0]+T*(p[1]+T*(p[2]+T*p[3])); bool pos=a>=0&&b>=0&&c>=0&&d>0,neg=a<=0&&b<=0&&c<=0&&d<0;if(!pos&&!neg){r=1;break;}}if(!r){may=0;break;}}
     if(may)cnt[U*T]++; ALL.push_back(move(L)); } }
  // windows [w/u,(w+1)/u]: a pair stays if each of its sets A_j has an equation that may have a root there (Taylor at the midpoint); windows with too many pairs are halved
  typedef __int128 LL; int refined=0; bool closed=true;
  auto stay=[&](vector<vector<P>>&L,ll w,ll u){LL B=2*u,n=2*w+1;for(size_t j=0;j<L.size();j++){bool r=0;for(auto&p:L[j]){LL a=p[3],b=p[2]*B,c=p[1]*B*B,d=p[0]*B*B*B;LL v=d+n*(c+n*(b+n*a));auto A=[](LL x){return x<0?-x:x;};LL e=A(c+n*(2*b+3*n*a))+A(b+3*n*a)+A(a);if(A(v)<=e){r=1;swap(L[j][0],L[j][&p-&L[j][0]]);break;}}if(!r){if(j)swap(L[0],L[j]);return false;}}return true;};
  function<int(ll,ll,const vector<int>&)>win=[&](ll w,ll u,const vector<int>&ix){vector<int>k;for(int i:ix)if(stay(ALL[i],w,u))k.push_back(i);if(2*((int)k.size()+gener)<=GOAL)return (int)k.size();if(u>=8192){closed=false;return (int)k.size();}refined++;return max(win(2*w,2*u,k),win(2*w+1,2*u,k));};
  vector<int>ix(ALL.size());iota(ix.begin(),ix.end(),0);for(ll w=0;w<U*T;w++)cnt[w]=win(w,U,ix);
  int mx=*max_element(cnt.begin(),cnt.end());int at=max_element(cnt.begin(),cnt.end())-cnt.begin(); worst=max(worst,2*(mx+gener));
  printf("family %s\n good sets %zu pairs %d generic %d max per window %d (t in [%lld/64,%lld/64]) tail t>%lld: %d  => places <= %d refined %d %s\n",line.c_str(),g.size(),pairs,gener,mx,(ll)at,(ll)at+1,T,cnt[U*T],2*(mx+gener),refined,closed&&2*(cnt[U*T]+gener)<=GOAL?"closed":"NOT CLOSED");
  vector<int>q=cnt;sort(q.rbegin(),q.rend());printf(" largest windows:");for(int i=0;i<12;i++)printf(" %d",q[i]);puts("");fflush(stdout);}
 printf("WORST %d\n",worst);}

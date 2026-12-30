// exact number of places of integer line sets: points y off the line (both sides counted) such that A+y is bad for every good 5-set A of P.
// input: lines "P a b c ..." ; output summary; common curves of all good 5-sets are reported separately; the number of places may include places on common curves.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; 
struct G5{ll a[5];ll d[10];ll m[10];};
int main(int c,char**v){int show=c>1?atoi(v[1]):0;string line;map<pair<int,int>,ll>hist;ll cnt=0;int mx=0,mxc=0;
 while(getline(cin,line)){if(line[0]!='P')continue;istringstream s(line.substr(1));vector<ll>P;ll x;while(s>>x)P.push_back(x);int n=P.size();
  vector<G5>g;for(int m=0;m<(1<<n);m++)if(__builtin_popcount(m)==5){G5 h;int k=0;for(int i=0;i<n;i++)if(m>>i&1)h.a[k++]=P[i];int t=0;bool ok=1;for(int i=0;i<5&&ok;i++)for(int j=0;j<i;j++){h.d[t]=h.a[i]-h.a[j];h.m[t]=h.a[i]+h.a[j];for(int q=0;q<t;q++)if(h.d[q]==h.d[t]){ok=0;}t++;if(!ok)break;}if(ok)g.push_back(h);}
  if(g.empty()){puts("NO GOOD 5-SET");printf("%s\n",line.c_str());return 1;}
  typedef array<ll,3> C; // {0,s,0}: 2u=s ; {1,i,r}: circle centre i radius r
  auto curves=[&](const G5&h){vector<C>o;for(int t=0;t<10;t++)o.push_back({0,h.m[t],0});for(int i=0;i<5;i++)for(int t=0;t<10;t++)o.push_back({1,h.a[i],h.d[t]});return o;};
  auto has=[&](const G5&h,const C&k){if(k[0]==0){for(int t=0;t<10;t++)if(h.m[t]==k[1])return true;return false;}bool a=0,b=0;for(int i=0;i<5;i++)a|=h.a[i]==k[1];for(int t=0;t<10;t++)b|=h.d[t]==k[2];return a&&b;};
  int full=0;set<array<ll,3>>pts;
  auto inter=[&](C a,C b,ll&S,ll&Q,ll&D){ // 2u=S/D, |y|^2=Q/D
    if(a[0]==0&&b[0]==0)return false; if(a[0]&&b[0]){if(a[1]==b[1])return false; // r^2-i^2 = q-2u i
        ll e=a[2]*a[2]-a[1]*a[1],f=b[2]*b[2]-b[1]*b[1];D=b[1]-a[1];S=e-f;if(D<0)D=-D,S=-S;Q=D*e+S*a[1];}
    else{if(a[0])swap(a,b);D=1;S=a[1];Q=b[2]*b[2]-b[1]*b[1]+S*b[1];} return 4*Q*D>S*S;};
  auto place=[&](ll S,ll Q,ll D){for(auto&h:g){bool k=0;for(int t=0;t<10&&!k;t++)k=h.m[t]*D==S;for(int i=0;i<5&&!k;i++){ll w=Q-S*h.a[i]+h.a[i]*h.a[i]*D;for(int t=0;t<10;t++)if(h.d[t]*h.d[t]*D==w){k=1;break;}}if(!k)return false;}return true;};
  for(auto&k:curves(g[0])){const G5*o=0;for(auto&h:g)if(!has(h,k)){o=&h;break;}if(!o){full++;continue;}
    for(auto&k2:curves(*o)){ll S,Q,D;if(!inter(k,k2,S,Q,D))continue;if(!place(S,Q,D))continue;ll e=__gcd(__gcd(llabs(S),llabs(Q)),D);pts.insert({S/e,Q/e,D/e});}}
  int f=2*pts.size();cnt++;hist[{full,f}]++;mx=max(mx,f);mxc=max(mxc,full);if(f>=show&&show||full)printf("curves %d places %d %s\n",full,f,line.c_str());}
 printf("sets %lld max places %d max common curves %d\n",cnt,mx,mxc);for(auto&h:hist)printf("curves %d places %d : %lld sets\n",h.first.first,h.first.second,h.second);}

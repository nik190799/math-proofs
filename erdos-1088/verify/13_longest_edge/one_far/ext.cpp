// solver-free extension by one point. Point x (far) is an extra point whose colours are 40+class. usage: ext bad5.txt in.txt out.txt newclass
// in: lines "classes pattern" (points sorted by class; pattern = colours of pairs (a<b) in order b=1..,a=0..b-1). Every 4- and 5-subset of N+x with the new point is tested.
#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> V; typedef unsigned long long U;
unordered_set<U> bad; int c[12][12],cl[12]; bool nolib=false,noh=false;
static int col(int a,int b){ return c[a][b]; }
bool four(int a,int b,int d,int e){ int v[6]={col(a,b),col(a,d),col(a,e),col(b,d),col(b,e),col(d,e)}; bool r=false,all=true; for(int i=0;i<6;i++){ if(v[i]!=v[0])all=false; for(int j=0;j<i;j++) r|=v[i]==v[j]; } return r&&!all; }
bool five(int*p){ int m[64]; memset(m,-1,sizeof m); int k=0; U u=0; for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){ int x=col(p[i],p[j]); if(m[x]<0)m[x]=k++; u=u*10+m[x]; } return !bad.count(u); }
int X; // index of x
bool step(int k,int j){ // new point k, pairs k-0..k-j set, and k-x
  vector<int> o; for(int i=0;i<j;i++) o.push_back(i); o.push_back(X); int n=o.size();
  for(int s=0;s<n;s++)for(int t=s+1;t<n;t++){ if(!four(o[s],o[t],j,k)) return false; if(nolib) continue; for(int r=t+1;r<n;r++){ int p[5]={o[s],o[t],o[r],j,k}; if(!five(p)) return false; } }
  return true; }
bool full(int m){ vector<int> P; for(int i=0;i<m;i++)P.push_back(i); P.push_back(X); int n=P.size();
  auto E=[&](int z,int a,int b){ return col(z,a)==col(z,b); };
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){ int q=0; for(int z:P) if(z!=a&&z!=b) q+=E(z,a,b); if(!noh&&q>3) return false; }
  if(!noh) for(int z=0;z<m;z++){ map<int,int> h; for(int a=0;a<m;a++) if(a!=z&&++h[col(z,a)]>4) return false; }
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=a+1;d<n;d++)if(d!=b)for(int e=d+1;e<n;e++)if(e!=b){ int both=0; bool diff=false; for(int z:P) if(z!=P[a]&&z!=P[b]&&z!=P[d]&&z!=P[e]){ bool s=E(z,P[a],P[b]),t=E(z,P[d],P[e]); both+=s&&t; diff|=s!=t; }
      if(both>1&&(diff||col(P[a],P[d])!=col(P[b],P[e])||col(P[a],P[e])!=col(P[b],P[d]))) return false; }
  return true; }
V canon(int m){ map<int,vector<int>> by; for(int i=0;i<m;i++) by[cl[i]].push_back(i); vector<vector<int>> cs; for(auto&x:by) cs.push_back(x.second); int q=cs.size(); vector<int> o(q); iota(o.begin(),o.end(),0); V best;
  do{ bool ok=true; for(int i=0;i<q;i++) ok&=cs[o[i]].size()==cs[i].size(); if(!ok) continue; vector<vector<int>> w; for(int i:o) w.push_back(cs[i]);
    function<void(int)> rec=[&](int i){ if(i==q){ int p[12],n=0; for(auto&x:w)for(int t:x)p[n++]=t; int mp[64]; memset(mp,-1,sizeof mp); int k=0; V r; bool less=best.empty(); size_t t=0; for(int b=1;b<m;b++)for(int a=0;a<b;a++,t++){ int y=c[p[a]][p[b]]; if(mp[y]<0)mp[y]=k++; if(!less){ if(mp[y]>best[t])return; if(mp[y]<best[t])less=true; } r.push_back(mp[y]); } if(less)best=r; return; }
      sort(w[i].begin(),w[i].end()); do rec(i+1); while(next_permutation(w[i].begin(),w[i].end())); }; rec(0);
  }while(next_permutation(o.begin(),o.end())); return best; }
int main(int ac,char**av){ nolib=getenv("NOLIB"); noh=getenv("NOH1"); { ifstream f(av[1]); string s; while(f>>s) bad.insert(stoull(s)); } ifstream f(av[2]); int kc=atoi(av[4]); string s,t; set<pair<string,V>> out; long in=0;
  while(f>>s>>t){ in++; int k=s.size(); if(t=="-")t=""; map<char,int> sz; for(char h:s) sz[h]++; char K0='0'+kc; vector<char> tw={K0}; if(sz.count(K0)) for(auto&h:sz) if(h.first!=K0&&h.second==sz[K0]) tw.push_back(h.first);
   // canonical forms permute classes of equal size, so the new point must be tried in EVERY class of that size (missing this loses patterns)
   string s0=s; for(char alt:tw){ s=s0; if(alt!=K0){ if(getenv("BUG")) continue; for(char&h:s) h= h==K0?alt:h==alt?K0:h; } X=k+1; int q=0,NC=0; for(int i=0;i<k;i++)cl[i]=s[i]-'0'; cl[k]=kc; for(int b=1;b<k;b++)for(int a=0;a<b;a++){ int v=t[q++]-'0'; c[a][b]=c[b][a]=v; NC=max(NC,v+1); } for(int i=0;i<=k;i++) c[i][X]=c[X][i]=40+cl[i];
    int cnt=0; for(int i=0;i<k;i++)cnt+=cl[i]==kc; if(cnt>2) return 1;
    string so=s; so.push_back('0'+kc); sort(so.begin(),so.end());
    function<void(int,int)> rec=[&](int j,int nc){ if(j==k){ if(full(k+1)) out.insert({so,canon(k+1)}); return; } for(int v=0;v<=nc;v++){ c[j][k]=c[k][j]=v; if(step(k,j)) rec(j+1,max(nc,v+1)); } }; rec(0,NC); } }
  ofstream g(av[3]); for(auto&o:out){ g<<o.first<<" "; for(int v:o.second) g<<char('0'+v); if(o.second.empty()) g<<"-"; g<<"\n"; } printf("%s: in %ld out %zu\n",av[4],in,out.size()); }

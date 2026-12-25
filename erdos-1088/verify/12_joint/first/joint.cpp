// Joint clique: all points z with P+z tame (Lemma 1, then the definition), and the largest tame superset of P. 128-bit floats.
// quad precision; equality tolerance EPS on squared distances can only ADD incidences.
#include <quadmath.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <sstream>
#include <vector>
#include <string>
#include <algorithm>
using namespace std; typedef __float128 Q; Q EPS=1e-14Q; Q gapmin; int plant=0;
struct V{Q x,y;}; static inline Q d2(V a,V b){Q x=a.x-b.x,y=a.y-b.y;return x*x+y*y;}
static inline bool eq(Q a,Q b){Q d=fabsq(a-b); if(d<EPS)return true; if(d<gapmin)gapmin=d; return false;}
bool tame4(V a,V b,V c,V d){Q e[6]={d2(a,b),d2(c,d),d2(a,c),d2(b,d),d2(a,d),d2(b,c)};
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){ if(plant==1&&i%2==0&&j==i+1)continue; if(eq(e[i],e[j]))return true;} return false;}
struct C{int t;Q a,b,c;}; // t=0 line ax+by=c (unit normal); t=1 circle centre a,b, r2=c
bool same(const C&p,const C&q){if(p.t!=q.t)return false; if(p.t)return fabsq(p.a-q.a)<EPS&&fabsq(p.b-q.b)<EPS&&fabsq(p.c-q.c)<EPS;
 Q s=(p.a*q.a+p.b*q.b)>0?1:-1; return fabsq(p.a-s*q.a)<EPS&&fabsq(p.b-s*q.b)<EPS&&fabsq(p.c-s*q.c)<EPS;}
C bis(V p,V q){Q a=q.x-p.x,b=q.y-p.y,n=sqrtq(a*a+b*b);a/=n;b/=n;return {0,a,b,a*(p.x+q.x)/2+b*(p.y+q.y)/2};}
void lc(Q a,Q b,Q c,Q X,Q Y,Q r2,vector<V>&o){Q n=sqrtq(a*a+b*b); if(n<1e-20Q)return; a/=n;b/=n;c/=n;Q d=c-a*X-b*Y,h=r2-d*d; if(h<-EPS)return; if(h<EPS*1e-6Q)h=0; 
 Q s=sqrtq(h);o.push_back({X+a*d-b*s,Y+b*d+a*s}); if(s>0)o.push_back({X+a*d+b*s,Y+b*d-a*s});}
void inter(const C&p,const C&q,vector<V>&o){ if(!p.t&&!q.t){Q D=p.a*q.b-p.b*q.a; if(fabsq(D)<1e-20Q)return; o.push_back({(p.c*q.b-p.b*q.c)/D,(p.a*q.c-p.c*q.a)/D});return;}
 if(!p.t){lc(p.a,p.b,p.c,q.a,q.b,q.c,o);return;} if(!q.t){lc(q.a,q.b,q.c,p.a,p.b,p.c,o);return;}
 lc(2*(q.a-p.a),2*(q.b-p.b),p.c-q.c+q.a*q.a+q.b*q.b-p.a*p.a-p.b*p.b,p.a,p.b,p.c,o);}
int best; int full; vector<V> Z,P; vector<vector<char>> G; vector<int> cur,bestset; vector<vector<vector<char>>> *H;
void ext(vector<int>&cand){ if((int)cur.size()>best){best=cur.size();bestset=cur;} 
 for(size_t i=0;i<cand.size();i++){ if((int)(cur.size()+cand.size()-i)<=best)return; int v=cand[i]; vector<int> nc; cur.push_back(v);
  for(size_t j=i+1;j<cand.size();j++){int w=cand[j]; if(!G[v][w])continue; bool ok=true; if(full){ 
    for(size_t a=0;a+1<cur.size()&&ok;a++){ for(auto&p:P) if(!tame4(Z[cur[a]],Z[v],Z[w],p)){ok=false;break;} 
     for(size_t b=a+1;b+1<cur.size()&&ok;b++) if(!tame4(Z[cur[a]],Z[cur[b]],Z[v],Z[w]))ok=false; } }
   if(ok)nc.push_back(w);} ext(nc);cur.pop_back(); } }
int main(int ac,char**av){ if(ac>1)EPS=strtoflt128(av[1],0); if(ac>2)plant=atoi(av[2]); int show=ac>3?atoi(av[3]):0; string ln; while(getline(cin,ln)){ istringstream is(ln); string lab,s; int n; if(!(is>>lab>>n))continue; P.assign(n,{0,0}); for(auto&p:P){is>>s;p.x=strtoflt128(s.c_str(),0);is>>s;p.y=strtoflt128(s.c_str(),0);}
 gapmin=1; bool bt=true; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++)if(!tame4(P[i],P[j],P[k],P[l]))bt=false;
 vector<C> cs; vector<vector<int>> tr; auto add=[&](C c){for(size_t i=0;i<cs.size();i++)if(same(cs[i],c))return (int)i; cs.push_back(c);return (int)cs.size()-1;};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){Q a=d2(P[i],P[j]),b=d2(P[j],P[k]),c=d2(P[i],P[k]); if(eq(a,b)||eq(b,c)||eq(a,c))continue; int I[3]={i,j,k}; Q R[3]={a,b,c}; vector<int> t; 
  t.push_back(add(bis(P[i],P[j])));t.push_back(add(bis(P[j],P[k])));if(plant!=2)t.push_back(add(bis(P[i],P[k]))); for(int x:I)for(Q r:R)if(plant!=3||r!=R[1])t.push_back(add({1,P[x].x,P[x].y,r})); tr.push_back(t);}
 Z.clear(); int nfree=0; string fr; auto has=[&](int T,int c){return find(tr[T].begin(),tr[T].end(),c)!=tr[T].end();};
 vector<int> c1s=tr.empty()?vector<int>():tr[0]; sort(c1s.begin(),c1s.end()); c1s.erase(unique(c1s.begin(),c1s.end()),c1s.end());
 for(int c1:c1s){ int T=-1; for(size_t i=0;i<tr.size();i++)if(!has(i,c1)){T=i;break;} if(T<0){nfree++;continue;}
  for(int c2:tr[T]){ vector<V> o; inter(cs[c1],cs[c2],o); for(V z:o){ bool ok=true; for(V p:P)if(d2(p,z)<EPS)ok=false; for(V p:Z)if(d2(p,z)<EPS*1e-4Q)ok=false; 
    for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n&&ok;j++)for(int k=j+1;k<n&&ok;k++)if(!tame4(P[i],P[j],P[k],z))ok=false; if(getenv("NOAXIS")&&fabsq(z.x)<1e-9Q)ok=false; if(ok)Z.push_back(z);} } }
 int m=Z.size(); Q sep=1e9; G.assign(m,vector<char>(m,0)); for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){sep=min(sep,d2(Z[a],Z[b])); bool ok=true; for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n&&ok;j++)if(!tame4(P[i],P[j],Z[a],Z[b]))ok=false; G[a][b]=G[b][a]=ok;}
 vector<int> all(m); 
 vector<int> dg(m,0); for(int a=0;a<m;a++){for(int b=0;b<m;b++)dg[a]+=G[a][b]; all[a]=a;}
 best=0;full=0;cur.clear();vector<int> c0=all; ext(c0); int pc=best; best=0;full=1;bestset.clear();c0=all;ext(c0);
 int off=0; for(auto&z:Z)if(fabsq(z.y)>1e-9Q&&fabsq(z.x*z.x+z.y*z.y-1)>1e-9Q)off++;
 printf("%s Z=%d pair=%d full=%d total=%d sep=%.1e gap=%.1e free=%d tameP=%d off=%d\n",lab.c_str(),m,pc,best,n+best,(double)sqrtq(sep),(double)gapmin,nfree,(int)bt,off);
 if(show){for(int b:(show==2?all:bestset))printf("  z %.12f %.12f\n",(double)Z[b].x,(double)Z[b].y);} fflush(stdout);} }

// Points, circles and lines in 128-bit floating point (tolerance 1e-14), and random tame sets; used by test_curves.cpp. Shares no code with families.cpp.
#include <quadmath.h>
typedef __float128 R; struct C2{R x,y;}; 
static R dq(C2 a,C2 b){R u=a.x-b.x,v=a.y-b.y;return sqrtq(u*u+v*v);} static const R EPS=1e-14Q; static bool eq(R a,R b){return fabsq(a-b)<EPS;}
struct GC{int k;C2 a;R r;C2 d;}; // k0 line through a, unit direction d; k1 circle a,r
static GC bisq(C2 a,C2 b){R l=dq(a,b);return {0,{(a.x+b.x)/2,(a.y+b.y)/2},0,{-(b.y-a.y)/l,(b.x-a.x)/l}};}
static bool on(C2 z,const GC&c){ if(c.k)return eq(dq(z,c.a),c.r); return fabsq((z.x-c.a.x)*c.d.y-(z.y-c.a.y)*c.d.x)<EPS;}
static bool sameC(const GC&a,const GC&b){ if(a.k!=b.k)return false; if(a.k)return eq(a.r,b.r)&&dq(a.a,b.a)<EPS; return on(b.a,a)&&fabsq(a.d.x*b.d.y-a.d.y*b.d.x)<EPS;}
static void isec(GC a,GC b,vector<C2>&o){ if(a.k&&!b.k)swap(a,b); if(!a.k&&!b.k){R D=a.d.x*b.d.y-a.d.y*b.d.x; if(fabsq(D)<1e-13Q)return; R s=((b.a.x-a.a.x)*b.d.y-(b.a.y-a.a.y)*b.d.x)/D; o.push_back({a.a.x+s*a.d.x,a.a.y+s*a.d.y});return;}
 if(!a.k){R p=(b.a.x-a.a.x)*a.d.x+(b.a.y-a.a.y)*a.d.y; R fx=a.a.x+p*a.d.x-b.a.x,fy=a.a.y+p*a.d.y-b.a.y; R h=b.r*b.r-fx*fx-fy*fy; if(h<-1e-28Q)return; h=sqrtq(h>0?h:0); for(int e:{1,-1})o.push_back({a.a.x+(p+e*h)*a.d.x,a.a.y+(p+e*h)*a.d.y}); return;}
 R d=dq(a.a,b.a); if(d<1e-13Q)return; R u=(d*d+a.r*a.r-b.r*b.r)/2/d,h=a.r*a.r-u*u; if(h<-1e-28Q)return; h=sqrtq(h>0?h:0); R ex=(b.a.x-a.a.x)/d,ey=(b.a.y-a.a.y)/d; for(int e:{1,-1})o.push_back({a.a.x+u*ex-e*h*ey,a.a.y+u*ey+e*h*ex});}
static bool rep(C2 a,C2 b,C2 c,C2 d){R e[6]={dq(a,b),dq(a,c),dq(a,d),dq(b,c),dq(b,d),dq(c,d)}; for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(eq(e[i],e[j]))return true; return false;}
static bool iso(C2 a,C2 b,C2 c){R x=dq(a,b),y=dq(a,c),z=dq(b,c);return eq(x,y)||eq(x,z)||eq(y,z);}
static void cur(C2 a,C2 b,C2 c,vector<GC>&o){C2 v[3]={a,b,c}; for(int i=0;i<3;i++)for(int j=0;j<i;j++){o.push_back(bisq(v[i],v[j]));for(int k=0;k<3;k++)o.push_back({1,v[k],dq(v[i],v[j]),{0,0}});}}
static bool okc(C2 z,C2 a,C2 b,C2 c){vector<GC> t;cur(a,b,c,t);for(auto&g:t)if(on(z,g))return true;return false;}
struct Gen{ vector<C2> B; int nc,nh; bool axis; vector<C2> Z; vector<vector<char>> A; mt19937 rg{1};
 bool isnew(C2 z){for(auto&b:B)if(dq(z,b)<1e-9Q)return false;for(auto&w:Z)if(dq(z,w)<1e-10Q)return false;return true;}
 bool good(C2 z){ if(eq(z.x*z.x+z.y*z.y,1))return false; if(!isnew(z))return false; int n=B.size(); for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)if(!rep(z,B[i],B[j],B[k]))return false; return true;}
 void build(){ int n=B.size(); vector<GC> cs; vector<array<int,3>> tr; for(int i=1;i<n;i++)for(int j=1;j<i;j++)for(int k=1;k<j;k++)if(!iso(B[i],B[j],B[k])){tr.push_back({i,j,k});cur(B[i],B[j],B[k],cs);}
  vector<GC> u; for(auto&c:cs){bool s=false;for(auto&d:u)if(sameC(c,d)){s=true;break;}if(!s)u.push_back(c);}
  auto addp=[&](vector<C2>&p){for(auto&z:p)if(good(z))Z.push_back(z);};
  for(size_t i=0;i<u.size();i++)for(size_t j=0;j<i;j++){vector<C2>p;isec(u[i],u[j],p);addp(p);}
  // curves serving all triples: extra points
  for(auto&c:u){ bool fr=true; for(auto&t:tr){vector<GC> q;cur(B[t[0]],B[t[1]],B[t[2]],q);bool f=false;for(auto&g:q)if(sameC(g,c)){f=true;break;}if(!f){fr=false;break;}} if(!fr)continue;
   vector<C2> p; vector<R> rd; for(int i=0;i<n;i++)for(int j=0;j<i;j++)rd.push_back(dq(B[i],B[j])); for(int i=0;i<n;i++)for(R r:rd)isec(c,{1,B[i],r,{0,0}},p); for(int i=0;i<n;i++)for(int j=0;j<i;j++)isec(c,bisq(B[i],B[j]),p);
   addp(p); size_t m=Z.size(); vector<C2> Z0=Z; shuffle(Z0.begin(),Z0.end(),rg); if(Z0.size()>25)Z0.resize(25); (void)m; for(auto&z:Z0){ vector<C2> q; for(int i=0;i<n;i++)for(int j=0;j<i;j++) if(!iso(z,B[i],B[j])&&!(eq(dq(z,B[i]),dq(z,B[j])))){vector<GC> g;cur(z,B[i],B[j],g);for(auto&h:g)isec(c,h,q);break;} for(auto&w:q)if(Z.size()<400&&good(w))Z.push_back(w);} }
  int m=Z.size(); A.assign(m,vector<char>(m)); for(int i=0;i<m;i++)for(int j=0;j<i;j++){bool ok=true;for(int a=0;a<n&&ok;a++)for(int b=0;b<a;b++)if(!rep(Z[i],Z[j],B[a],B[b])){ok=false;break;}A[i][j]=A[j][i]=ok;} }
 bool caps(const vector<int>&X){ vector<C2> S=B; for(int i:X)S.push_back(Z[i]); int n=S.size(); for(int i=0;i<n;i++)for(int j=0;j<i;j++){int c=2;for(int k=0;k<n;k++)if(k!=i&&k!=j){R l=dq(S[i],S[j]);R x=(S[j].x-S[i].x)*(S[k].y-S[i].y)-(S[j].y-S[i].y)*(S[k].x-S[i].x);if(fabsq(x)<1e-13Q*l*4)c++;}if(c>3)return false;}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(j!=i){R r=dq(S[i],S[j]);vector<int> v;for(int k=0;k<n;k++)if(k!=i&&eq(dq(S[i],S[k]),r))v.push_back(k); if((int)v.size()>nc)return false; if((int)v.size()>nh)for(int s:v){int c=0;for(int k:v){R cr=(S[s].x-S[i].x)*(S[k].y-S[i].y)-(S[s].y-S[i].y)*(S[k].x-S[i].x);if(k==s||cr>1e-13Q)c++;}if(c>nh)return false;}} return true;}
 bool can(const vector<int>&X,int z){ for(int i:X)if(!A[i][z])return false; for(size_t a=0;a<X.size();a++)for(size_t b=0;b<a;b++){for(auto&p:B)if(!rep(Z[z],Z[X[a]],Z[X[b]],p))return false;for(size_t c=0;c<b;c++)if(!rep(Z[z],Z[X[a]],Z[X[b]],Z[X[c]]))return false;} auto Y=X;Y.push_back(z);return caps(Y);}
 // maximal sets: through every edge at least one, plus random ones
 vector<vector<int>> sets(size_t lim){ vector<vector<int>> o; set<vector<int>> seen; int m=Z.size(); if(!m)return o; vector<pair<int,int>> E; for(int i=0;i<m;i++){E.push_back({i,i});for(int j=0;j<i;j++)if(A[i][j])E.push_back({i,j});} shuffle(E.begin(),E.end(),rg); 
  for(size_t e=0;e<E.size()&&e<lim;e++){vector<int> X; if(!can(X,E[e].first))continue; X.push_back(E[e].first); if(E[e].second!=E[e].first){if(!can(X,E[e].second))continue;X.push_back(E[e].second);} vector<int> r;for(int i=0;i<m;i++){bool ok=true;for(int x:X)if(!A[x][i])ok=false;if(ok)r.push_back(i);} shuffle(r.begin(),r.end(),rg); for(int z:r)if(can(X,z))X.push_back(z); sort(X.begin(),X.end()); if(seen.insert(X).second)o.push_back(X);} return o;} };

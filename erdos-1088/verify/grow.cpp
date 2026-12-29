// grow.cpp: certified extension of an exact six-point shape over the plane, no assumption on lines or circles
// usage: grow IN OUT [first] [step]     IN from shapes.py. every number is a ball m +- r (m: __float128, r: double, outward); two numbers count as equal unless the balls are disjoint.
// exact input data: colours of the six (pattern), classes of equal bisectors (L) and parallel bisectors (D).
#include <bits/stdc++.h>
#include <quadmath.h>
using namespace std; typedef __float128 Q;
const double U=1.0/(1ull<<56)/(1ull<<55); /* 2^-111 >= 2 * unit roundoff 2^-113 */ const double UP=1+1e-14;
static int NB=6; /* number of points of the given shape: 6 or 7 */ static int PL=0;
struct B{Q m;double r;}; static inline double ab(Q x){return (double)fabsq(x);}
static inline B rd(Q m,double r){return {m,(r+ab(m)*U)*UP};}
static inline B operator+(const B&a,const B&b){return rd(a.m+b.m,a.r+b.r);}
static inline B operator-(const B&a,const B&b){return rd(a.m-b.m,a.r+b.r);}
static inline B operator*(const B&a,const B&b){return rd(a.m*b.m,(ab(a.m)*b.r+ab(b.m)*a.r+a.r*b.r)*UP);}
static inline bool has0(const B&a){return ab(a.m)<=a.r*UP;}            // may contain 0
static inline B operator/(const B&a,const B&b){double lo=ab(b.m)*(1-1e-14)-b.r*UP;if(!(lo>0))throw 1;Q m=a.m/b.m;return rd(m,(a.r+ab(m)*b.r+ab(m)*U*ab(b.m))/lo*UP);}
static inline B half(const B&a){return {a.m/2,a.r/2*UP};}
static B sqr(const B&a){double lo=(double)a.m*(1-1e-14)-a.r*UP;if(!(lo>0))throw 2;Q m=sqrtq(a.m);return rd(m,(a.r/sqrt(lo)+4*ab(m)*U)*UP);}
static inline bool eq(const B&a,const B&b){double x=(double)a.m,y=(double)b.m;if(fabs(x-y)>(a.r+b.r+(fabs(x)+fabs(y))*1e-15)*UP)return false;return ab(a.m-b.m)<=(a.r+b.r+(ab(a.m)+ab(b.m))*U)*UP;}   // not certainly different
struct P{B x,y;int ex=0;/*bit i: both curves pass exactly through base point i and this box holds exactly one common point of them*/int w=1;/*upper bound for the number of points of S in the box*/}; static inline B d2(const P&a,const P&b){B x=a.x-b.x,y=a.y-b.y;return x*x+y*y;}
static B hull(const B&a,const B&b){Q lo=fminq(a.m-(Q)a.r,b.m-(Q)b.r),hi=fmaxq(a.m+(Q)a.r,b.m+(Q)b.r);Q m=(lo+hi)/2;return {m,((double)(hi-m)*(1+1e-15)+(ab(lo)+ab(hi))*4*U)*UP};}
static bool inside(const B&a,const B&b){return a.m-(Q)a.r>=b.m-(Q)b.r&&a.m+(Q)a.r<=b.m+(Q)b.r;}
struct Cu{int id,t,a,b;}; // t0: bisector of points a,b (id = class of equal lines); t1: circle about point a, squared radius = colour b (id 100+16a+b): ids equal <=> curves equal
static int ix(int i,int j){return i<j?j*(j-1)/2+i:i*(i-1)/2+j;}
static vector<P> S; static vector<vector<B>> M; // distance matrix
static bool rep(int a,int b,int c,int d){const B*v[6]={&M[a][b],&M[a][c],&M[a][d],&M[b][c],&M[b][d],&M[c][d]};for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(eq(*v[i],*v[j]))return true;return false;}
// certificate: at most one point of S in the box w. For two such points z,z' let X be their bisector: it meets the box. For q1,q2 not on X with the triangle (w,q1,q2) certainly scalene, {z,z',q1,q2} has six different distances.
static function<bool(int,int,int)> COL; // exact collinearity of base points
static int cert(const P&w,int ex){int o[7],n=0;for(int i=0;i<NB;i++)if(i!=ex)o[n++]=i;B dz[7];double di=2*(w.x.r+w.y.r)*UP;for(int k=0;k<n;k++){dz[k]=d2(w,S[o[k]]);if(!((double)dz[k].m*(1-1e-14)-dz[k].r*UP>di*di*1.01))return 1000;}
 bool g[7][7];for(int a=0;a<n;a++)for(int b=0;b<n;b++){g[a][b]=false;if(a==b)continue;const B&D=M[o[a]][o[b]];g[a][b]=!eq(dz[a],dz[b])&&!eq(dz[a],D)&&!eq(dz[b],D)&&(double)D.m-D.r>di*di*1.01;}
 set<int> fail;for(int a=0;a<n;a++){bool on[7];for(int c=0;c<n;c++){if(c==a){on[c]=true;continue;}const P&A=S[o[a]],&C=S[o[c]];on[c]=has0((A.x-w.x)*(C.y-w.y)-(A.y-w.y)*(C.x-w.x));}
  bool ok=false;for(int x=0;x<n&&!ok;x++)for(int y=0;y<x;y++)if(!on[x]&&!on[y]&&g[x][y]){ok=true;break;}if(ok)continue;
  // X through a possible. Is a alone enough to spoil every scalene pair? then no bound. Otherwise X contains a second base point of on[]; these must lie on one exact line with a
  for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(x!=a&&y!=a&&g[x][y])ok=true;if(!ok)return 1000;int ms=0;for(int x=0;x<n;x++)if(on[x])ms|=1<<x;for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(on[x]&&on[y]&&x!=a&&y!=a&&!COL(o[a],o[x],o[y]))return 1000;fail.insert(ms);}
 return fail.size()+1;} // each pair of the k points is symmetric about one of these r lines, and one line pairs a point with one other only: k-1<=r
int main(int c,char**a){ifstream f(a[1]);int first=c>3?atoi(a[3]):0,step=c>4?atoi(a[4]):1;string l;ofstream O(a[2]);long ln=-1,n=0;map<string,long> H;clock_t t0=clock();double mr=0;long tight=0;
 while(getline(f,l)){ln++;if(ln<first||(ln-first)%step)continue;stringstream s(l);string p,x,y,L,D,R;s>>p;S.clear();vector<Q> v;NB=p.size()==21?7:6;for(int i=0;i<2*NB;i++){s>>x;v.push_back(strtoflt128(x.c_str(),0));}s>>R>>L>>D;double r0=atof(R.c_str());for(int i=0;i<NB;i++){auto q=[&](Q m){return m==0||m==1?B{m,0}:B{m,(r0+ab(m)*4*U)*UP};};S.push_back({q(v[2*i]),q(v[2*i+1])});}
  n++;string out;int best=0,m=0,unc=0,bad=0;
  try{M.assign(NB,vector<B>(NB,B{0,0}));auto col=[&](int i,int j){return p[ix(i,j)]<='9'?p[ix(i,j)]-'0':p[ix(i,j)]-'a'+10;};B Dc[32];bool hc[32]={};for(int i=0;i<NB;i++)for(int j=0;j<i;j++){M[i][j]=M[j][i]=d2(S[i],S[j]);if(!hc[col(i,j)]){hc[col(i,j)]=true;Dc[col(i,j)]=M[i][j];}}
   for(int i=0;i<NB;i++)for(int j=0;j<i;j++)for(int k=0;k<NB;k++)for(int h=0;h<k;h++)if((col(i,j)==col(k,h))!=eq(M[i][j],M[k][h]))throw 3; // balls and exact pattern agree
   COL=[&](int a,int b,int c){return D[ix(a,b)]==D[ix(a,c)];};
   vector<vector<Cu>> TC;for(int i=0;i<NB;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){int e[3]={col(i,j),col(i,k),col(j,k)};if(e[0]==e[1]||e[0]==e[2]||e[1]==e[2])continue;vector<Cu> z={{L[ix(i,j)]-'a',0,j,i},{L[ix(i,k)]-'a',0,k,i},{L[ix(j,k)]-'a',0,k,j}};for(int q:{i,j,k})for(int h:e){if(PL==1&&q==k&&h==e[0])continue;z.push_back({100+32*q+h,1,q,h});}TC.push_back(z);}
   if(TC.empty()){H["plane"]++;O<<p<<" plane\n";continue;}
   auto thru=[&](const Cu&q,int i){return q.t?i!=q.a&&col(i,q.a)==q.b:i!=q.a&&i!=q.b&&col(i,q.a)==col(i,q.b);};
   auto touch=[&](const Cu&A,const Cu&C,int i){auto g=[&](const Cu&q){return D[q.t?ix(i,q.a):ix(q.a,q.b)];};return g(A)==g(C);}; // both pass through i: they touch there iff the normals are parallel (exact)
   auto inter=[&](const Cu&A,const Cu&C,vector<P>&o)->bool{ // true: possible tangency
    B n[2],k;const P*z;B R;
    auto line=[&](const Cu&q,B*n,B&k){const P&a=S[q.a],&b=S[q.b];n[0]=b.x-a.x;n[1]=b.y-a.y;k=half(b.x*b.x+b.y*b.y-a.x*a.x-a.y*a.y);};
    if(!A.t&&!C.t){if(D[ix(A.a,A.b)]==D[ix(C.a,C.b)])return false; /*parallel and different, exact*/B n2[2],k2;line(A,n,k);line(C,n2,k2);B d=n[0]*n2[1]-n[1]*n2[0];o.push_back({(k*n2[1]-n[1]*k2)/d,(n[0]*k2-k*n2[0])/d});return false;}
    if(A.t&&C.t){if(A.a==C.a)return false; /*same centre, different radius*/const P&a=S[A.a],&b=S[C.a];n[0]=b.x-a.x;n[1]=b.y-a.y;k=half(b.x*b.x+b.y*b.y-a.x*a.x-a.y*a.y+Dc[A.b]-Dc[C.b]);z=&a;R=Dc[A.b];}
    else{const Cu&q=A.t?C:A,&w=A.t?A:C;line(q,n,k);z=&S[w.a];R=Dc[w.b];}
    B e=k-n[0]*z->x-n[1]*z->y,h=n[0]*n[0]+n[1]*n[1],E=R*h-e*e;if(!has0(E)&&E.m<0)return false;B fx=z->x+e*n[0]/h,fy=z->y+e*n[1]/h;if(has0(E)){double u=sqrt((ab(E.m)+E.r)*UP)*UP;B s{0,u};o.push_back({fx-s*n[1]/h,fy+s*n[0]/h});return true;}B q=sqr(E);o.push_back({fx-q*n[1]/h,fy+q*n[0]/h});o.push_back({fx+q*n[1]/h,fy-q*n[0]/h});return false;};
   vector<P> o;int fr=0;for(auto&z:TC[0]){int bk=-1;for(size_t t=1;t<TC.size()&&bk<0;t++){bool h=false;for(auto&w:TC[t])if(w.id==z.id)h=true;if(!h)bk=t;}if(bk<0)fr++;else for(auto&w:TC[bk]){size_t s0=o.size();bool tg=inter(z,w,o);{int e=0;for(int q=0;q<NB;q++)if(thru(z,q)&&thru(w,q)&&(!tg||touch(z,w,q)))e|=1<<q;if(!tg&&o.size()==s0+2)for(int q=0;q<NB;q++)if(e>>q&1&&has0(d2(o[s0],S[q]))&&has0(d2(o[s0+1],S[q])))e&=~(1<<q); /* both boxes touch the same base point: neither is known to be that point */
    for(size_t h=s0;h<o.size();h++)o[h].ex=e,o[h].w=tg?2:1;}}}
   vector<P> A;bool nb[7]={};vector<P> hb(S.begin(),S.end());S.push_back({});M.resize(NB+1,vector<B>(NB+1));for(auto&q:M)q.resize(NB+1);
   for(auto&w:o){bool near=false;for(int i=0;i<NB;i++){B d=d2(w,S[i]);if(has0(d)){near=true;if(!(w.ex>>i&1)){nb[i]=true;hb[i]={hull(hb[i].x,w.x),hull(hb[i].y,w.y)};}}M[i][NB]=M[NB][i]=d;}if(near)continue;bool ok=true;for(int i=0;i<NB&&ok;i++)for(int j=0;j<i&&ok;j++)for(int k=0;k<j;k++)if(!rep(i,j,k,NB)){ok=false;break;}if(!ok)continue;
     P u=w;bool ch=true;while(ch){ch=false;for(size_t i=0;i<A.size();i++)if(eq(u.x,A[i].x)&&eq(u.y,A[i].y)){u={hull(u.x,A[i].x),hull(u.y,A[i].y),0,u.w+A[i].w};A.erase(A.begin()+i);ch=true;break;}}A.push_back(u);}
   S.pop_back();for(int i=0;i<NB;i++)if(nb[i]&&cert(hb[i],i)>1){unc++;bad=100;out+=" base"+to_string(i);} // a second point beside a base point is possible: no bound, shown as best >= 100
   // second bound: a point of S in the box lies, for any two triples t1,t2, on a curve of t1 and a curve of t2 through the box; two different curves have there at most as many common points as boxes of inter meet it (tangent: 2)
   // equalities forced by lying on two curves: nodes 0..NB-1 = distances to the base points, NB+c = colours. false: two colours would be equal (no such point)
   auto clo=[&](const Cu&p,const Cu&q,array<int,32>&e){for(int i=0;i<32;i++)e[i]=i;auto un=[&](int a,int b){a=e[a];b=e[b];if(a==b)return false;if(a>b)swap(a,b);for(int&z:e)if(z==b)z=a;return true;};for(const Cu*z:{&p,&q})un(z->a,z->t?NB+z->b:z->b);
    bool ch=true;while(ch){ch=false;for(int i=0;i<NB;i++)for(int j=0;j<i;j++)if(e[i]==e[j])for(int a=0;a<NB;a++)for(int b=0;b<a;b++)if(L[ix(a,b)]==L[ix(i,j)]&&un(a,b))ch=true;}for(int a=0;a<25;a++)for(int b=0;b<a;b++)if(e[NB+a]==e[NB+b])return false;return true;};
   auto in=[&](const Cu&q,const array<int,32>&e){return e[q.a]==(q.t?e[NB+q.b]:e[q.b]);};
   auto cover1=[&](P&u,bool&grown){vector<vector<Cu>> Z;for(auto&t:TC){vector<Cu> z;for(auto&q:t){bool on=q.t?eq(d2(u,S[q.a]),Dc[q.b]):eq(d2(u,S[q.a]),d2(u,S[q.b]));if(on&&none_of(z.begin(),z.end(),[&](const Cu&x){return x.id==q.id;}))z.push_back(q);}if(z.empty())return 0;Z.push_back(z);}
    int b=1000;for(size_t x=0;x<Z.size()&&b>1;x++)for(size_t y=0;y<x&&b>1;y++){int k=0;vector<array<int,32>> cls;vector<pair<Cu,Cu>> pr;for(auto&p:Z[x])for(auto&q:Z[y]){if(p.id==q.id){k+=1000;continue;}array<int,32> e;if(!clo(p,q,e))continue;vector<P> o2;bool tg=inter(p,q,o2);int h=0;for(auto&w:o2)if(eq(w.x,u.x)&&eq(w.y,u.y))h++;if(!h)continue;if(tg||h>1){k+=2;continue;}for(auto&w:o2)if(eq(w.x,u.x)&&eq(w.y,u.y)&&!(inside(w.x,u.x)&&inside(w.y,u.y))){u.x=hull(u.x,w.x);u.y=hull(u.y,w.y);grown=true;}
      bool old=false;for(size_t g=0;g<pr.size()&&!old;g++)old=(in(p,cls[g])&&in(q,cls[g]))||(in(pr[g].first,e)&&in(pr[g].second,e));if(!old){pr.push_back({p,q});cls.push_back(e);k++;}}b=min(b,k);}return b;};
   auto cover=[&](P u){for(int it=0;it<50;it++){bool g=false;int b=cover1(u,g);if(!g)return b;}return 1000;}; // the box is enlarged until it contains every enclosure that is counted

   m=A.size();vector<int> W(m,1);for(int i=0;i<m;i++){mr=max(mr,max(A[i].x.r,A[i].y.r));W[i]=1;if(A[i].w>1&&(W[i]=min(A[i].w,cert(A[i],-1)))>1&&(W[i]=min(W[i],cover(A[i])))>1){unc++;out+=" pt"+to_string(i);}}
   for(auto&w:A)S.push_back(w);int N=NB+m;M.assign(N,vector<B>(N,B{0,0}));for(int i=0;i<N;i++)for(int j=0;j<i;j++)M[i][j]=M[j][i]=d2(S[i],S[j]);
   vector<vector<char>> G(m,vector<char>(m,0));for(int i=0;i<m;i++)for(int j=0;j<i;j++){bool ok=true;for(int x=0;x<NB&&ok;x++)for(int y=0;y<x;y++)if(!rep(NB+i,NB+j,x,y)){ok=false;break;}G[i][j]=G[j][i]=ok;}
   vector<int> K;function<void(vector<int>&)> rec=[&](vector<int>&C){int kw=0;for(int v:K)kw+=W[v];best=max(best,kw);for(size_t i=0;i<C.size();i++){{int r=kw;for(size_t j=i;j<C.size();j++)r+=W[C[j]];if(r<=best)return;}int v=C[i];bool ok=true;for(size_t x=0;x<K.size()&&ok;x++)for(size_t y=0;y<x&&ok;y++){for(int q=0;q<NB;q++)if(!rep(NB+v,NB+K[x],NB+K[y],q)){ok=false;break;}for(size_t z=0;z<y&&ok;z++)if(!rep(NB+v,NB+K[x],NB+K[y],NB+K[z]))ok=false;}if(!ok)continue;
     vector<int> E;for(size_t j=i+1;j<C.size();j++)if(G[v][C[j]])E.push_back(C[j]);K.push_back(v);rec(E);K.pop_back();}};
   vector<int> C(m);iota(C.begin(),C.end(),0);rec(C);best+=bad;
   string key=string(fr?"FREE ":"")+(unc?"UNCERT ":"")+"max "+to_string(NB+best);H[key]++;if(fr||unc||NB+best>=12)O<<p<<" line "<<ln<<" free "<<fr<<" addable "<<m<<" best "<<NB+best<<" uncert "<<unc<<out<<"\n";
  }catch(int e){H["PRECISION "+to_string(e)]++;O<<p<<" line "<<ln<<" precision "<<e<<"\n";}}
 printf("%s: shapes %ld, %.1f s, largest radius of an enclosure %.2g\n",a[1],n,double(clock()-t0)/CLOCKS_PER_SEC,mr);for(auto&h:H)printf("  %s : %ld\n",h.first.c_str(),h.second);}

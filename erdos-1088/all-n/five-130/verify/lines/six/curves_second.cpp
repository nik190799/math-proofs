// Second program for Lemma S7, written separately from curves.cpp: P is one of the 23 sets of sets_left.txt; if its line mirrors 9 pairs of S, then |S| <= 129.
// Places and common curves are found here once more in exact fractions. The points y of S off the line lie on the common curves or are isolated places. Every common curve is cut at the line, at its points with
// two equal distances in P+y ("crossings"), and into cells (circles by the abscissa, lines x = a by the height). Two cells "exclude" each other if for some triple T of P one of T+p+q, T+p+q' (q' the mirror
// image) is good for all p, q in them. For mirrored pairs in given cells, |S| <= 6 + (sum over the curves of min(20 or 6, 2*(points in the cells that are not excluded))) + 2*(isolated places not excluded).
// Cells next to the line and far away on a line x = a are treated by the lowest terms, not by intervals; see near(), farlow(), farline(). All coordinates are doubled.      usage: curves_second K [test N]  (K = 0,...,22)
#include <bits/stdc++.h>
#include "../seven/sha256.h"
using namespace std; typedef double D; typedef long long L; typedef unsigned U; const D INF=1e300; const int GOAL=129,NK=9;
struct I{D l,h;}; inline I w(D l,D h){return{l-fabs(l)*3e-16-1e-300,h+fabs(h)*3e-16+1e-300};} inline I ex(D x){return{x,x};}      // results of one operation are widened by more than one rounding error
inline I operator+(I a,I b){return w(a.l+b.l,a.h+b.h);} inline I operator-(I a,I b){return w(a.l-b.h,a.h-b.l);} inline I operator*(I a,I b){D p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return w(min({p,q,r,s}),max({p,q,r,s}));}
inline I sq(I a){if(a.l>=0)return w(a.l*a.l,a.h*a.h);if(a.h<=0)return w(a.h*a.h,a.l*a.l);return w(0,max(a.l*a.l,a.h*a.h));} inline I rt(I a){return w(sqrt(max(a.l,0.)),sqrt(max(a.h,0.)));}
inline bool meet(I a,I b){return a.l<=b.h&&b.l<=a.h;} inline I hull(I a,I b){return{min(a.l,b.l),max(a.h,b.h)};}
struct Fr{L n,d;}; Fr fr(L n,L d){if(d<0)n=-n,d=-d;L g=__gcd(llabs(n),d);if(!g)g=1;return{n/g,d/g};} bool operator==(Fr a,Fr b){return a.n==b.n&&a.d==b.d;} bool operator<(Fr a,Fr b){return (__int128)a.n*b.d<(__int128)b.n*a.d;}
Fr sub(Fr a,Fr b){return fr(a.n*b.d-b.n*a.d,a.d*b.d);} Fr mul(Fr a,Fr b){return fr(a.n*b.n,a.d*b.d);} I val(Fr a){D x=(D)a.n/a.d;return a.d==1?ex(x):w(x,x);}
L P[6],W; vector<L>DD; /* squares of the distances in P */ struct Tri{int t[3];U b,d;}; vector<Tri>T; U pd[6][6];      // T: triples without equal gaps, b: bits of the points, d: bits of the distances in DD
struct Cu{bool line;L a,c,r;}; bool operator==(const Cu&x,const Cu&y){return x.line==y.line&&(x.line?x.a==y.a:x.c==y.c&&x.r==y.r);}      // line 2x = a, circle about c with radius r
struct Pt{Fr x,y2;}; Fr dist(Pt p,int t){Fr u=sub(p.x,Fr{P[t],1});Fr v=mul(u,u);return fr(v.n*p.y2.d+p.y2.n*v.d,v.d*p.y2.d);} bool on(Pt p,Cu c){if(c.line)return p.x==fr(c.a,2);Fr u=sub(p.x,Fr{c.c,1}),v=mul(u,u);return fr(v.n*p.y2.d+p.y2.n*v.d,v.d*p.y2.d)==Fr{c.r*c.r,1};}
bool cross(Cu s,Cu t,Pt&o){if(s==t||(s.line&&t.line))return false;if(t.line)swap(s,t);if(s.line)o.x=fr(s.a,2);else{if(s.c==t.c)return false;o.x=fr(s.r*s.r-t.r*t.r+t.c*t.c-s.c*s.c,2*(t.c-s.c));}Fr u=sub(o.x,Fr{t.c,1}),v=mul(u,u);o.y2=sub(Fr{t.r*t.r,1},v);return o.y2.n>0;}
// a cell: box, squared distances to P, usable triples. kind 0: ordinary; 1: next to the line, 0<h<=H, |p-t|^2=L_t+b_t h, x-x0=s h, y^2=w h-k h^2; 2: y>=V on x=a
struct Cell{int cu;I x,y,d[6];U use;int x0=0;const Pt*q=0;/* the point, if pt */D H=0,u0=0,u1=0;int cut0=-1,cut1=-1;short b[6]={};signed char kind=0,s=0,w=0,k=0;bool pt=false;};
vector<Cu>C; vector<Pt>iso; struct Sp{Pt p;U eqd[6];/* distances of DD that |z-t| equals */U eqt[6];/* t' with |z-t|=|z-t'| */}; vector<vector<Sp>>sp; D V;
U usable(const Cell&c,const Sp*a,const Sp*b){U u=0;const bool line=C.size()&&c.cu>=0&&C[c.cu].line;auto strict=[&](const Sp*z,int t,int k){return z&&(z->eqd[t]>>k&1)&&!(c.cu>=0&&!line&&P[t]==C[c.cu].c);};
 for(size_t n=0;n<T.size();n++){auto&t=T[n];bool g=true;for(int i=0;i<3&&g;i++){int p=t.t[i];for(size_t k=0;k<DD.size();k++)if((t.d>>k&1)&&meet(c.d[p],ex(DD[k]))&&!strict(a,p,k)&&!strict(b,p,k)){g=false;break;}
   for(int j=0;j<i&&g;j++){int q=t.t[j];if(c.pt&&c.cu>=-1){if(a?a->eqt[p]>>q&1:false)g=false;else if(!a&&dist(*c.q,p)==dist(*c.q,q))g=false;continue;}I m{(D)(P[p]+P[q]),(D)(P[p]+P[q])};I x2=c.x+c.x;if(meet(x2,m)&&!(a&&!line&&(a->eqt[p]>>q&1))&&!(b&&!line&&(b->eqt[p]>>q&1)))g=false;}}if(g)u|=1u<<n;}return u;}
Cell point(Pt p,int cu,const Sp*z){Cell c;c.cu=cu;c.pt=true;c.q=new Pt(p);c.x=val(p.x);c.y=rt(val(p.y2));for(int t=0;t<6;t++)c.d[t]=val(dist(p,t));
 U u=0;for(size_t n=0;n<T.size();n++){auto&t=T[n];Fr e[3];bool g=true;for(int i=0;i<3;i++){e[i]=dist(p,t.t[i]);for(size_t k=0;k<DD.size();k++)if((t.d>>k&1)&&e[i]==Fr{DD[k],1})g=false;for(int j=0;j<i;j++)if(e[i]==e[j])g=false;}if(g)u|=1u<<n;}c.use=u;return c;}
Cell cell(int cu,D u0,D u1,int c0,int c1){Cell c;c.cu=cu;c.u0=u0;c.u1=u1;c.cut0=c0;c.cut1=c1;const Cu&k=C[cu];I u{u0,u1};if(k.line){c.x=ex(k.a/2.);c.y=u;I y=sq(u);for(int t=0;t<6;t++)c.d[t]=sq(c.x-ex(P[t]))+y;}
 else{c.x=u;I v=sq(u-ex(k.c));c.y=rt(ex((D)k.r*k.r)-v);for(int t=0;t<6;t++){if(P[t]==k.c)c.d[t]=ex((D)k.r*k.r);else c.d[t]=ex((D)k.r*k.r+(D)(P[t]-k.c)*(P[t]-k.c))-ex(2.*(P[t]-k.c))*(u-ex(k.c));}}
 c.use=usable(c,c0>=0?&sp[cu][c0]:0,c1>=0?&sp[cu][c1]:0);return c;}
// the cell 0 < h <= H of the curve cu at the end x0 on the line. Squares of distances in P and L_t are whole numbers.
Cell nearcell(int cu,int side,D H){Cell c;c.cu=cu;c.kind=1;c.H=H;const Cu&k=C[cu];if(k.line){c.s=0;c.w=1;c.k=0;}else{c.x0=k.c+side*k.r;c.s=-side;c.w=2*k.r;c.k=1;}
 D X=k.line?k.a/2.:c.x0;c.x=k.line?ex(X):(c.s>0?I{X,X+H}:I{X-H,X});c.y=I{0,sqrt(c.w*H)*(1+1e-15)};for(int t=0;t<6;t++){c.b[t]=k.line?1:2*side*(P[t]-k.c);D m=(X-P[t])*(X-P[t]);c.d[t]=c.b[t]>=0?w(m,m+c.b[t]*H):w(m+c.b[t]*H,m);if(!c.b[t])c.d[t]=ex(m);}
 U u=0;for(size_t n=0;n<T.size();n++){auto&t=T[n];bool g=true;for(int i=0;i<3;i++){int p=t.t[i];D m=(X-P[p])*(X-P[p]);if(!c.b[p])for(size_t q=0;q<DD.size();q++)if((t.d>>q&1)&&m==DD[q])g=false;for(int j=0;j<i;j++){int q=t.t[j];if(m==(X-P[q])*(X-P[q])&&c.b[p]==c.b[q])g=false;}}if(g)u|=1u<<n;}c.use=u;return c;}
Cell farcell(int cu){Cell c;c.cu=cu;c.kind=2;D a=C[cu].a/2.;c.x=ex(a);c.y={V,INF};for(int t=0;t<6;t++)c.d[t]={V*V,INF};U u=0;for(size_t n=0;n<T.size();n++){bool g=true;for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(P[T[n].t[i]]+P[T[n].t[j]]==C[cu].a)g=false;if(g)u|=1u<<n;}c.use=u;return c;}
U ofd(I e){U u=0;for(size_t k=0;k<DD.size();k++)if(meet(e,ex(DD[k])))u|=1u<<k;return u;} typedef vector<pair<D,D>> Set;
// {u in [0,1] : |A u^2 + B u + F| <= e}, widened
void solve(D A,D B,D F,D e,Set&o){e+=1e-9;auto g=[&](D u){return(A*u+B)*u+F;};vector<D>c{0,1};for(D s:{e,-e}){D f=F-s;if(fabs(A)<1e-12){if(fabs(B)>1e-12)c.push_back(-f/B);}else{D q=B*B-4*A*f;if(q>=0){q=sqrt(q);c.push_back((-B+q)/(2*A));c.push_back((-B-q)/(2*A));}}}
 vector<D>v;for(D x:c)if(x>=0&&x<=1)v.push_back(x);sort(v.begin(),v.end());for(size_t i=0;i+1<v.size();i++)if(fabs(g((v[i]+v[i+1])/2))<=e)o.push_back({v[i]-1e-7,v[i+1]+1e-7});for(D x:v)if(fabs(g(x))<=e*(1+1e-6)+1e-9)o.push_back({x-1e-7,x+1e-7});}
Set meetsets(const Set&a,const Set&b){Set o;for(auto&x:a)for(auto&y:b){D l=max(x.first,y.first),h=min(x.second,y.second);if(l<=h)o.push_back({l,h});}sort(o.begin(),o.end());Set r;for(auto&x:o){if(!r.empty()&&x.first<=r.back().second)r.back().second=max(r.back().second,x.second);else r.push_back(x);}return r;}
// Two points p, q next to the line with h_p = u^2 h_q, 0 < u <= 1: the u for which T+p+q (and, if mir, T+p+q') is not good for every usable T. self: both on the same arc, u < 1.
Set near(const Cell&p,const Cell&q,bool self,bool mir){ D X=C[p.cu].line?C[p.cu].a/2.:p.x0,Y=C[q.cu].line?C[q.cu].a/2.:q.x0,dl=X-Y,H=max(p.H,q.H);
 D wp=p.w,wq=q.w,rm=sqrt(wp*wq),er=H*(4+2)+rm-sqrt(max(0.,(wp-H)*(wq-H)))+1e-9;er+=er;if(!(er<.1)){puts("NOT CLOSED: cells next to the line too large");exit(1);} // error of |pq|^2/h_q against the lowest terms
 Set all{{0,1}};for(size_t n=0;n<T.size();n++)if((p.use&q.use)>>n&1){auto&t=T[n];Set bad[2];for(int sg=0;sg<2;sg++){Set&o=bad[sg];D A=2*dl*p.s+wp,B=(sg?2:-2)*rm,F=-2*dl*q.s+wq;
   for(int i:t.t)for(int j:t.t)if((X-P[i])*(X-P[i])==(Y-P[j])*(Y-P[j])){if(self&&p.b[i]==q.b[j]){if(!p.b[i])o.push_back({0,1});continue;}solve(p.b[i],0,-(D)q.b[j],0,o);}
   for(size_t k=0;k<DD.size();k++)if((t.d>>k&1)&&dl*dl==DD[k])solve(A,B,F,er,o);
   for(int i:t.t){if((X-P[i])*(X-P[i])==dl*dl)solve(A-p.b[i],B,F,er,o);if((Y-P[i])*(Y-P[i])==dl*dl)solve(A,B,F-q.b[i],er,o);}}
  Set b=mir?meetsets(bad[0],bad[1]):bad[0];all=meetsets(all,b);if(all.empty())return all;}return all;}
D m2(D a,int t){return (a-P[t])*(a-P[t]);}
// q=(a,v), v>=V; p on a line x=b with 2V*y > W^2: only |p-t|=|q-t'| is possible in T+p+q', so v^2-y^2 is a number that serves every usable T
bool farline(const Cell&q,const Cell&p,bool self){U g=p.use&q.use;if(!g)return true;D a=q.x.l,b=p.x.l;set<D>all;bool first=true;for(size_t n=0;n<T.size();n++)if(g>>n&1){set<D>s;for(int i:T[n].t)for(int j:T[n].t){D x=m2(b,i)-m2(a,j);if(self&&x==0)continue;if(first||all.count(x))s.insert(x);}all=s;first=false;if(s.empty())return false;}return true;}
// q=(a,v), v>=V; p low: |pq| and |pq'| must be |q-t|, |q-t1|, so (a-t)^2 = s-2vy, (a-t1)^2 = s+2vy with s=(a-x)^2+y^2; these two values serve every usable T
bool farlow(const Cell&q,const Cell&p){U g=p.use&q.use;if(!g)return true;D a=q.x.l;I s=sq(ex(a)-p.x)+sq(p.y);for(int i=0;i<6;i++)for(int j=0;j<6;j++){D x=m2(a,i),y=m2(a,j);if(!(x<y)||!meet(ex((x+y)/2),s)||(y-x)<4*V*p.y.l*(1-1e-12))continue;if(p.kind==1){D X=C[p.cu].line?C[p.cu].a/2.:p.x0;if(x+y!=2*(a-X)*(a-X))continue;}
  bool ok=true;for(size_t n=0;n<T.size()&&ok;n++)if(g>>n&1){bool u=false,v=false;for(int t:T[n].t){u|=m2(a,t)==x;v|=m2(a,t)==y;}ok=u&&v;}if(ok)return true;}return false;}
bool alive(const Cell&p,const Cell&q){ if(p.kind==2||q.kind==2){const Cell&f=p.kind==2?p:q,&o=p.kind==2?q:p;if(o.kind==2)return farline(f,o,f.cu==o.cu);D dm=0;for(int t=0;t<6;t++)dm=max(dm,o.d[t].h);if(o.cu>=0&&C[o.cu].line&&o.kind==0&&2*V*o.y.l>W*W*1.01&&o.y.h<=V*1.0001)return farline(f,o,false);if(V-o.y.h>sqrt(dm)*1.001+W)return farlow(f,o);return true;}
 if(p.kind==1&&q.kind==1)return !near(p,q,false,true).empty()||!near(q,p,false,true).empty();
 U g=p.use&q.use;if(!g)return true;I dx=sq(p.x-q.x),e1=dx+sq(p.y-q.y),e2=dx+sq(p.y+q.y);U r[6];for(int i=0;i<6;i++){r[i]=0;for(int j=0;j<6;j++)if(meet(p.d[i],q.d[j]))r[i]|=1u<<j;}
 U a1=0,a2=0;for(int i=0;i<6;i++){if(meet(e1,p.d[i])||meet(e1,q.d[i]))a1|=1u<<i;if(meet(e2,p.d[i])||meet(e2,q.d[i]))a2|=1u<<i;}U b1=ofd(e1),b2=ofd(e2);
 for(size_t n=0;n<T.size();n++)if(g>>n&1){auto&t=T[n];if((r[t.t[0]]|r[t.t[1]]|r[t.t[2]])&t.b)continue;if((!(a1&t.b)&&!(b1&t.d))||(!(a2&t.b)&&!(b2&t.d)))return false;}return true;}
// largest number of points of S above the line in a cell (or in the hull of cells) of one curve
int many(const Cell&c){const Cu&k=C[c.cu];const int cap=k.line?6:20;if(c.pt)return 1;
 if(c.kind==1){Set u=near(c,c,true,false);if(u.empty())return 1;for(auto&x:u)for(auto&y:u)for(auto&z:u)if(x.first*y.first<=z.second&&z.first<=x.second*y.second)return cap;return 2;}
 if(c.kind==2){D a=c.x.l;vector<const Tri*>g;for(size_t n=0;n<T.size();n++)if(c.use>>n&1)g.push_back(&T[n]);if(g.empty())return cap;auto serves=[&](auto f){for(auto t:g)if(!f(*t))return false;return true;};
  for(int i=0;i<6;i++)for(int j=0;j<6;j++){D x=m2(a,i)-m2(a,j);if(x>0&&serves([&](const Tri&t){for(int p:t.t)for(int q:t.t)if(m2(a,p)-m2(a,q)==x)return true;return false;}))return cap;}
  for(size_t q=0;q<DD.size();q++)if(serves([&](const Tri&t){return t.d>>q&1;}))return cap;for(int i=0;i<6;i++)if(serves([&](const Tri&t){for(int p:t.t)if(m2(a,p)==m2(a,i))return true;return false;}))return cap;return 1;}
 I s=w(0,(sq(I{0,c.x.h-c.x.l})+sq(I{0,c.y.h-c.y.l})).h);for(size_t n=0;n<T.size();n++)if(c.use>>n&1){auto&t=T[n];bool g=true;if(ofd(s)&t.d)continue;for(int i=0;i<3&&g;i++){if((!k.line&&P[t.t[i]]==k.c)||meet(s,c.d[t.t[i]]))g=false;for(int j=0;j<i;j++)if(meet(c.d[t.t[i]],c.d[t.t[j]]))g=false;}if(g)return 1;}return cap;}
// a small box, upper half plane: two points of S in it have a bisector that meets the line in at most one point, so a stable good T without this point is enough
bool onebox(const Cell&a,const Cell&b){if(a.kind||b.kind)return false;Cell c;c.cu=-1;c.x=hull(a.x,b.x);c.y=hull(a.y,b.y);if(c.x.h-c.x.l>.3||c.y.h-c.y.l>.3)return false;for(int t=0;t<6;t++)c.d[t]=sq(c.x-ex(P[t]))+sq(c.y);c.use=usable(c,0,0);I s=w(0,(sq(I{0,c.x.h-c.x.l})+sq(I{0,c.y.h-c.y.l})).h);
 U miss=0;for(size_t n=0;n<T.size();n++)if(c.use>>n&1){auto&t=T[n];bool g=!(ofd(s)&t.d);for(int i=0;i<3&&g;i++){if(meet(s,c.d[t.t[i]]))g=false;for(int j=0;j<i;j++)if(meet(c.d[t.t[i]],c.d[t.t[j]]))g=false;}if(g)miss|=~t.b;}return(miss&63)==63;}
// the tree of cells of a curve, built when needed
struct Nd{Cell c;int k0=-1,k1=-1;bool leaf=false;}; deque<Nd>N; vector<vector<int>>top; D size(const Cell&c){return max(c.x.h-c.x.l,c.y.h-c.y.l);}
void kids(int n){if(N[n].k0>=0||N[n].leaf)return;Cell c=N[n].c;if(c.pt||c.kind){N[n].leaf=true;return;}const Cu&k=C[c.cu];D m;if(k.line)m=c.u0>0&&c.u1>4*c.u0?sqrt(c.u0*c.u1):(c.u0+c.u1)/2;else{D a=k.c-k.r,b=k.c+k.r,l=max(c.u0-a,0.),h=max(b-c.u1,0.);if(l>0&&c.u1-a>4*l&&c.u1<k.c+1e-9)m=a+sqrt(l*(c.u1-a));else if(h>0&&b-c.u0>4*h&&c.u0>k.c-1e-9)m=b-sqrt(h*(b-c.u0));else m=(c.u0+c.u1)/2;}
 if(!(m>c.u0&&m<c.u1)){N[n].leaf=true;return;}Nd a,b;a.c=cell(c.cu,c.u0,m,c.cut0,-1);b.c=cell(c.cu,m,c.u1,-1,c.cut1);N.push_back(a);N[n].k0=N.size()-1;N.push_back(b);N[n].k1=N.size()-1;}
typedef vector<int> VI; struct Left{vector<VI>c;VI is;};      // for every curve the cells that are left; isolated places that are left
vector<Cell>IS; int bestsum(const vector<VI>&cs,int ni){int s=6+2*ni;for(size_t q=0;q<cs.size();q++){const VI&v=cs[q];const int cap=C[q].line?6:20;int n=0;for(size_t i=0;i<v.size();){size_t j=i;int sum=many(N[v[i]].c);if(!N[v[i]].c.kind){while(j+1<v.size()&&!N[v[j+1]].c.kind&&N[v[j+1]].c.u0<=N[v[j]].c.u1)j++,sum+=many(N[v[j]].c);
    if(j>i&&sum>1){Cell h=cell(q,N[v[i]].c.u0,N[v[j]].c.u1,-1,-1);sum=min(sum,many(h));}}n+=sum;i=j+1;if(n>=cap)break;}s+=min(cap,2*n);}return s;}
// the cells (down to the size tol) that no cell of the list R excludes; starts from the cells of F if given
int count(const vector<const Cell*>&R,D tol,Left&o,const Left*F=0){o.c.assign(C.size(),{});o.is.clear();for(size_t i=0;i<IS.size();i++){bool a=true;for(auto r:R)if(!alive(*r,IS[i])){a=false;break;}if(a)o.is.push_back(i);}
 for(size_t q=0;q<C.size();q++){const VI&st=F?F->c[q]:top[q];function<void(int)>go=[&](int n){for(auto r:R)if(!alive(*r,N[n].c))return;if(size(N[n].c)>tol)kids(n);if(size(N[n].c)<=tol||N[n].leaf||N[n].k0<0){o.c[q].push_back(n);return;}int a=N[n].k0,b=N[n].k1;go(a);go(b);};for(int n:st)go(n);}return bestsum(o.c,o.is.size());}
// Test: pairs p, q of points of common curves for which neither T+p+q nor T+p+q' is good, for one triple T (found with 33 digits by Newton's method from random starts): cells that contain p and q must not exclude
// each other by T alone; if p and q lie in the same cell, many() must not be 1. Points next to the line and far away on the lines x = a are included.
typedef __float128 Q; struct Z{Q x,y;}; Z at(const Cu&c,Q m){if(c.line)return{(Q)c.a/2,m};Q e=m*m;return{c.c+c.r*(e-1)/(e+1),2*c.r*m/(e+1)};} Q ab(Q a){return a<0?-a:a;} Q d2(Z a,Z b){return(a.x-b.x)*(a.x-b.x)+(a.y-b.y)*(a.y-b.y);}
int home(int cu,Z z,int deep){const Cu&k=C[cu];for(int n:top[cu]){const Cell&c=N[n].c;if(c.pt)continue;bool in;if(c.kind==1){Q h=k.line?z.y*z.y:(c.x0>k.c?k.c+k.r-z.x:z.x-(k.c-k.r));in=h<=c.H;}else if(c.kind==2)in=z.y>=V;else{Q u=k.line?z.y:z.x;in=u>=c.u0&&u<=c.u1;}if(!in)continue;
  while(deep-->0){kids(n);if(N[n].leaf)break;int a=N[n].k0;Q u=k.line?z.y:z.x;n=u<=N[a].c.u1?a:N[n].k1;}return n;}return -1;}
int test(long R){mt19937_64 g(1);auto rnd=[&](D a,D b){return uniform_real_distribution<D>(a,b)(g);};long made=0,near=0,far=0,two=0,same=0,bad=0;
 for(long i=0;i<R;i++){int a=g()%C.size(),b=g()%8?g()%C.size():a,n=g()%T.size();auto&t=T[n].t;auto start=[&](int c){return(Q)exp(C[c].line?rnd(-9,log(30*V)):rnd(-9,9));};Q m=start(a),l=start(b);int k1=g()%3,k2=g()%3,t1=t[g()%3],t2=t[g()%3],e1=g()%3,e2=g()%3;bool one=g()%2;
  auto d=[&](int e){Q z=P[t[e]]-P[t[(e+1)%3]];return z*z;};auto F=[&](Z p,Z q,Q*f){Z z{q.x,-q.y},o1{(Q)P[t1],0},o2{(Q)P[t2],0};if(one){f[0]=d2(p,o1)/d2(q,o2)-1;f[1]=0;return;}Q x=d2(p,q),y=d2(p,z);f[0]=x/(k1==0?d(e1):d2(k1==1?p:q,o1))-1;f[1]=y/(k2==0?d(e2):d2(k2==1?p:q,o2))-1;};
  const Q h=1e-16;bool ok=false;for(int it=0;it<40;it++){Q f[2],u[2],v[2];F(at(C[a],m),at(C[b],l),f);if(ab(f[0])<1e-27&&ab(f[1])<1e-27){ok=true;break;}F(at(C[a],m),at(C[b],l*(1+h)),v);v[0]=(v[0]-f[0])/h;v[1]=(v[1]-f[1])/h;Q x,y;if(one){if(v[0]==0)break;x=0;y=-f[0]/v[0];}
    else{F(at(C[a],m*(1+h)),at(C[b],l),u);u[0]=(u[0]-f[0])/h;u[1]=(u[1]-f[1])/h;Q det=u[0]*v[1]-u[1]*v[0];if(det==0)break;x=(-f[0]*v[1]+f[1]*v[0])/det;y=(-u[0]*f[1]+u[1]*f[0])/det;}if(!(ab(x)<1e9&&ab(y)<1e9))break;Q s=max(ab(x),ab(y));if(s>.5)x=x/s/2,y=y/s/2;m*=1+x;l*=1+y;if(!(m>1e-5&&m<1e5&&l>1e-5&&l<1e5))break;}
  if(!ok)continue;Z p=at(C[a],m),q=at(C[b],l);if(d2(p,q)<1e-12*(1+p.y*p.y))continue;int r=home(a,p,g()%24),s=home(b,q,g()%24);if(r<0||s<0)continue;Cell x=N[r].c,y=N[s].c;if(!((x.use&y.use)>>n&1))continue;x.use=y.use=1u<<n;made++;near+=x.kind==1||y.kind==1;far+=x.kind==2||y.kind==2;two+=!one;
  bool good=alive(x,y)&&alive(y,x);if(r==s){same++;good=good&&many(x)>1;}if(!good){bad++;if(bad<9)printf("lost: curves %d %d, triple %d, %d %d%d, p %.9f %.9g q %.9f %.9g\n",a,b,n,one,k1,k2,(D)p.x,(D)p.y,(D)q.x,(D)q.y);}}
 printf("%s: %ld pairs with two equal distances in T+p+q and in T+p+q' (next to the line %ld, far %ld, by two equations %ld, in one cell %ld), lost %ld\n",made>R/50&&!bad?"CLOSED":"NOT CLOSED",made,near,far,two,same,bad);return !(made>R/50&&!bad);}
int main(int ac,char**av){int K=ac==2||(ac==4&&!strcmp(av[2],"test"))?atoi(av[1]):-1;if(K<0||K>22){puts("NOT CLOSED: usage");return 1;}ifstream f("sets_left.txt");string l;vector<string>S;while(getline(f,l))S.push_back(l);if(S.size()!=23){puts("NOT CLOSED: number of sets");return 1;}l=S[K];for(char&c:l)if(c==',')c=' ';{stringstream s(l);for(auto&x:P){s>>x;x*=2;}W=P[5];}
 {set<L>s;for(int i=0;i<6;i++)for(int j=0;j<i;j++)s.insert((P[i]-P[j])*(P[i]-P[j]));DD.assign(s.begin(),s.end());auto id=[&](int i,int j){return 1u<<(lower_bound(DD.begin(),DD.end(),(P[i]-P[j])*(P[i]-P[j]))-DD.begin());};for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){U a=id(i,j),b=id(i,k),c=id(j,k);if(a!=b&&b!=c&&a!=c)T.push_back({{i,j,k},1u<<i|1u<<j|1u<<k,a|b|c});}}
 {vector<vector<Cu>>F;for(int m=0;m<64;m++)if(__builtin_popcount(m)==4){VI v;for(int i=0;i<6;i++)if(m>>i&1)v.push_back(i);set<L>s;for(int i:v)for(int j:v)if(i<j)s.insert(P[j]-P[i]);if(s.size()<6)continue;vector<Cu>c;for(int i:v)for(int j:v)if(i<j)c.push_back({true,P[i]+P[j],0,0});for(int i:v)for(L r:s)c.push_back({false,0,P[i],r});F.push_back(c);}
  auto in=[&](const Cu&c,const vector<Cu>&v){return find(v.begin(),v.end(),c)!=v.end();};vector<Pt>all;auto known=[&](Pt p,vector<Pt>&v){for(auto&z:v)if(z.x==p.x&&z.y2==p.y2)return true;return false;};
  for(auto&c:F[0]){const vector<Cu>*o=0;for(auto&v:F)if(!in(c,v)){o=&v;break;}if(!o){if(!in(c,C))C.push_back(c);continue;}for(auto&e:*o){Pt p;if(!cross(c,e,p))continue;bool ok=true;for(auto&v:F){bool h=false;for(auto&z:v)if(on(p,z)){h=true;break;}if(!h){ok=false;break;}}if(ok&&!known(p,all))all.push_back(p);}}
  for(auto&p:all){bool c=false;for(auto&z:C)c|=on(p,z);if(!c)iso.push_back(p);}}
 V=max((D)W*W/2+2,4.*W+2);int lines=0;for(auto&c:C)lines+=c.line;
 for(size_t q=0;q<C.size();q++){vector<Sp>s;vector<Cu>v;for(int i=0;i<6;i++){for(int j=0;j<i;j++)v.push_back({true,P[i]+P[j],0,0});for(L d:DD)v.push_back({false,0,P[i],(L)llround(sqrt((D)d))});}for(auto&z:v){Pt p;if(!cross(C[q],z,p))continue;bool k=false;for(auto&y:s)k|=y.p.x==p.x&&y.p.y2==p.y2;if(k)continue;Sp a;a.p=p;for(int t=0;t<6;t++){a.eqd[t]=a.eqt[t]=0;for(size_t d=0;d<DD.size();d++)if(dist(p,t)==Fr{DD[d],1})a.eqd[t]|=1u<<d;for(int u=0;u<6;u++)if(u!=t&&dist(p,t)==dist(p,u))a.eqt[t]|=1u<<u;}s.push_back(a);}
  bool ln=C[q].line;sort(s.begin(),s.end(),[&](const Sp&a,const Sp&b){return ln?a.p.y2<b.p.y2:a.p.x<b.p.x;});sp.push_back(s);}
 const D EP=1./1024;      // y = about 2r EP at the end of a cell next to the line
 for(size_t q=0;q<C.size();q++){VI t;auto put=[&](const Cell&c){Nd n;n.c=c;N.push_back(n);t.push_back(N.size()-1);};const Cu&k=C[q];vector<D>lo,hi;for(auto&z:sp[q]){I v=k.line?rt(val(z.p.y2)):val(z.p.x);lo.push_back(v.l);hi.push_back(v.h);}D a,b;
  if(k.line){D y=W*EP;put(nearcell(q,1,y*y*(1+1e-12)));a=y;b=V;}else{D H=2*k.r*EP*EP;put(nearcell(q,-1,H*(1+1e-9)));a=k.c-k.r+H;b=k.c+k.r-H;}int m=lo.size();D x=a;
  for(int i=0;i<m;i++){if(hi[i]<=a||lo[i]>=b||lo[i]<=x){puts("NOT CLOSED: cuts");return 1;}}
  for(int i=0;i<=m;i++){D e=i<m?hi[i]:b;put(cell(q,i?lo[i-1]:x,e,i?i-1:-1,i<m?i:-1));if(i<m){bool dup=false;for(size_t o=0;o<q;o++)dup|=on(sp[q][i].p,C[o]);if(!dup){Cell z=point(sp[q][i].p,q,&sp[q][i]);z.u0=lo[i];z.u1=hi[i];put(z);}}}
  if(k.line)put(farcell(q));else put(nearcell(q,1,2*k.r*EP*EP*(1+1e-9)));top.push_back(t);}
 for(auto&p:iso)IS.push_back(point(p,-1,0));
 if(ac==4)return test(atol(av[3]));
 // the heavy cells
 struct Hv{Cell c;int w;D tol;Left f;};vector<Hv>H;long tests=0;const D MW=1./(1<<13);auto tolof=[&](const Cell&c){return max(1./(1<<14),min(.1,size(c)));};
 for(size_t i=0;i<IS.size();i++){Left o;tests++;if(count({&IS[i]},1./(1<<14),o)>GOAL)H.push_back({IS[i],1,1./(1<<14),o});}
 for(size_t q=0;q<C.size();q++){function<void(int)>go=[&](int n){Left o;tests++;Cell c=N[n].c;D tol=c.kind?1./(1<<12):tolof(c);if(count({&c},tol,o)<=GOAL)return;if(!c.kind&&!c.pt&&size(c)>MW*(C[q].line?max(1.,c.y.l/4):1)){kids(n);if(!N[n].leaf){int a=N[n].k0,b=N[n].k1;go(a);go(b);return;}}int g=min(many(c),C[q].line?3:10);H.push_back({c,g,tol,o});};VI t=top[q];for(int n:t)go(n);}
 int n=H.size();vector<vector<char>>A(n,vector<char>(n));long ed=0,cl=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){const Cell&a=H[i].c,&b=H[j].c;bool e=alive(a,b);if(e&&a.pt&&b.pt&&a.q->x==b.q->x&&a.q->y2==b.q->y2)e=false;if(e&&onebox(a,b))e=false;
   if(e&&a.cu==b.cu&&a.cu>=0&&!a.kind&&!b.kind&&!a.pt&&!b.pt&&max(a.u1,b.u1)-min(a.u0,b.u0)<.3){Cell h=cell(a.cu,min(a.u0,b.u0),max(a.u1,b.u1),-1,-1);if(many(h)==1)e=false;}if(e){ed++;Left o;if(count({&a,&b},min(H[i].tol,H[j].tol),o,&H[i].f)<=GOAL)e=false;else cl++;}A[i][j]=A[j][i]=e;}
 int nk[3]={0,0,0};for(auto&h:H)nk[h.c.pt?2:h.c.kind?1:0]++;printf("P =");for(L x:P)printf(" %lld",x/2);printf(": common lines %d, circles %zu, isolated places above the line %zu, cells tested %ld, heavy %d (ordinary %d, next to the line or far %d, points %d), pairs not excluded %ld, with a bound above %d %ld\n",lines,C.size()-lines,iso.size(),tests,n,nk[0],nk[1],nk[2],ed,GOAL,cl);fflush(stdout);
 if(getenv("SHOW"))for(auto&h:H)printf("  curve %d kind %d pt %d w %d x[%.6f,%.6f] y[%.6f,%.6g]\n",h.c.cu,h.c.kind,h.c.pt,h.w,h.c.x.l/2,h.c.x.h/2,h.c.y.l/2,h.c.y.h/2);
 // search for cells that may hold NK pairs together
 long nodes=0;int big=0;bool found=false,over=false;VI R;auto weight=[&](const VI&a){map<int,int>m;int s=0;for(int i:a){if(H[i].c.cu<0)s++;else m[H[i].c.cu]+=H[i].w;}for(auto&x:m)s+=min(x.second,C[x.first].line?3:10);return s;};
 function<void(VI,const Left&,D)>go=[&](VI U0,const Left&F,D tol){if(found||over)return;if(++nodes>2000000){over=true;return;}int wr=weight(R);big=max(big,wr);if(wr>=NK){found=true;return;}
  while(!U0.empty()&&!found&&!over){VI z=R;z.insert(z.end(),U0.begin(),U0.end());if(weight(z)<NK)return;vector<VI>col;for(int v:U0){size_t q=0;for(;q<col.size();q++){bool g=true;for(int u:col[q])if(A[u][v]){g=false;break;}if(g)break;}if(q==col.size())col.push_back({});col[q].push_back(v);}
   int s=wr;for(auto&c:col){int m=0;for(int v:c)m=max(m,H[v].w);s+=m;}if(s<NK)return;int v=col.back()[0];U0.erase(find(U0.begin(),U0.end(),v));VI X;for(int u:U0)if(A[u][v])X.push_back(u);R.push_back(v);bool ok=true;Left o;D t2=min(tol,H[v].tol);
   if(R.size()==1)o=H[v].f;else{vector<const Cell*>c;for(int i:R)c.push_back(&H[i].c);ok=count(c,t2,o,&F)>GOAL;}if(ok)go(X,o,t2);R.pop_back();}};
 VI all(n);iota(all.begin(),all.end(),0);Left e;go(all,e,1);if(found){printf("not excluded:");for(int i:R)printf(" (curve %d, x %.5f, y %.5f, weight %d)",H[i].c.cu,H[i].c.x.l/2,H[i].c.y.l/2,H[i].w);puts("");}
 bool ok=!found&&!over;printf("%s: search nodes %ld, largest number of pairs met %d; %d mirrored pairs %s %d\n",ok?"CLOSED":"NOT CLOSED",nodes,big,NK,ok?"give |S| <=":"are not excluded for |S| >",GOAL);return !ok;}

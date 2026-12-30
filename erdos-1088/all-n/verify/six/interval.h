// Interval arithmetic with rounding mode "upward" (compile with -frounding-math -ffp-contract=off). I{n,h} is the interval [-n,h], so both ends are rounded outwards.
// struct Core: six points P of S on the line y=0 (coordinates may be intervals), a point p of S off the line and its mirror image p', also in S. bound() gives an upper bound for |S|.
#include <bits/stdc++.h>
#include <cfenv>
using namespace std; typedef double D; const D INF=numeric_limits<D>::infinity();
struct I{D n,h;}; inline I c(D x){return{-x,x};} inline I iv(D l,D h){return{-l,h};} inline D lo(I a){return -a.n;}
inline I operator+(I a,I b){return{a.n+b.n,a.h+b.h};} inline I operator-(I a){return{a.h,a.n};} inline I operator-(I a,I b){return{a.n+b.h,a.h+b.n};}
inline D nz(D x){return x!=x?0:x;}   // 0*inf = 0
inline I operator*(I a,I b){D al=-a.n,bl=-b.n; return{max(max(nz(a.n*bl),nz(a.n*b.h)),max(nz((-a.h)*bl),nz((-a.h)*b.h))),max(max(nz(al*bl),nz(al*b.h)),max(nz(a.h*bl),nz(a.h*b.h)))};}
inline I sq(I a){D al=-a.n; if(al>=0)return{a.n*al,a.h*a.h}; if(a.h<=0)return{(-a.h)*a.h,al*al}; return{0,max(al*al,a.h*a.h)};}
inline bool has0(I a){return a.n>=0&&a.h>=0;} inline bool meet(I a,I b){return a.n+b.h>=0&&a.h+b.n>=0;} // conservative (rounded up)
inline I inv(I a){D al=-a.n;return{(-1.0)/a.h,1.0/al};} // 0 not in a:  [1/h,1/l]; -(1/h) rounded up is the negated lower bound
inline I dv(I a,I b){return a*inv(b);}
inline I sqr(I a){D l=max(0.0,-a.n),h=max(0.0,a.h);D s=sqrt(l);if(s>0)s=nextafter(s,-1.0);return{-s,sqrt(h)};}
inline I hull(I a,I b){return{max(a.n,b.n),max(a.h,b.h)};} inline I cut(I a,I b){return{min(a.n,b.n),min(a.h,b.h)};} inline D wid(I a){return a.n+a.h;}
struct B{I x,y;}; // a box that contains a point
struct Cv{bool line;I a,b,r;unsigned m;bool sy;}; // line a x+b y=r, or circle with centre (a,b) and squared radius r; m: known points on the curve (bits 0-5 P, 6 p, 7 p', ...); sy: symmetric in the axis
// a point with its squared distances d to P. ax=t0, 0<=t0<6: the point runs on an open arc of a circle with centre P[t0] next to a point q of that circle, and |q-P[i]|^2=lim[i] is never attained
// for i!=t0. ax=99: it runs on an open segment of a line x=const next to a point q, and no lim[i] is attained.
struct Q{B z;I d[6];int ax=-1;D lim[6]={0,0,0,0,0,0};};
struct Core{ I P[6]; long long L[6][3]={}; /* P as exact linear forms in 1 and at most two parameters; used to recognise curves that pass through a point of P */ static const int m=6; I PD[6][6]; vector<array<int,3>>T; vector<array<int,4>>R; static const int CIR=20,LIN=7;
 I d2(const B&a,const B&b){return sq(a.x-b.x)+sq(a.y-b.y);}
 void set(){T.clear();R.clear();for(int i=0;i<m;i++)for(int j=0;j<m;j++)PD[i][j]=sq(P[i]-P[j]);
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int e=b+1;e<m;e++){if(!meet(PD[a][b],PD[b][e])&&!meet(PD[a][b],PD[a][e])&&!meet(PD[a][e],PD[b][e]))T.push_back({a,b,e});
   for(int f=e+1;f<m;f++){I u[6]={PD[a][b],PD[a][e],PD[a][f],PD[b][e],PD[b][f],PD[e][f]};bool g=1;for(int i=0;i<6&&g;i++)for(int j=0;j<i;j++)if(meet(u[i],u[j])){g=0;break;}if(g)R.push_back({a,b,e,f});}}}
 Q mk(B z){Q q;q.z=z;for(int i=0;i<m;i++)q.d[i]=sq(z.x-P[i])+sq(z.y);return q;}
 bool eqpp(const Q&q,int i,int j){ if(q.ax>=0&&q.ax<6&&q.lim[i]==q.lim[j])return false; /* on the arc |p-Pi|^2-|p-Pj|^2 is linear in x and vanishes at q */
  return has0((P[j]-P[i])*(q.z.x+q.z.x-P[i]-P[j]))&&meet(q.d[i],q.d[j]);} // may |q-Pi|=|q-Pj| ?
 bool good4(const Q&q,const array<int,3>&t){ // P_t + q surely good
  I u[3]={PD[t[0]][t[1]],PD[t[0]][t[2]],PD[t[1]][t[2]]};for(int i=0;i<3;i++){for(int j=0;j<3;j++)if(meet(q.d[t[i]],u[j])&&!(q.ax>=0&&t[i]!=q.ax&&lo(u[j])==u[j].h&&u[j].h==q.lim[t[i]]))return false;for(int j=0;j<i;j++)if(eqpp(q,t[i],t[j]))return false;}return true;}
 bool good5R(const Q&q,const array<int,4>&t){for(int i=0;i<4;i++){for(int j=0;j<4;j++)for(int k=0;k<j;k++)if(meet(q.d[t[i]],PD[t[j]][t[k]]))return false;for(int j=0;j<i;j++)if(eqpp(q,t[i],t[j]))return false;}return true;}
 // T+p+y surely good, e the squared distance |py|
 bool good5(const Q&p,const Q&y,I e,const array<int,3>&t){I u[3]={PD[t[0]][t[1]],PD[t[0]][t[2]],PD[t[1]][t[2]]};
  for(int j=0;j<3;j++){if(meet(e,u[j])||meet(e,p.d[t[j]])||meet(e,y.d[t[j]]))return false;for(int i=0;i<3;i++)if(hit(p,t[i],y.d[t[j]]))return false;}return true;}
 vector<array<int,3>>TG; // triples with T+p surely good
 bool alive(const Q&p,const Q&y){for(auto&r:R)if(good5R(y,r))return false; I dx=sq(p.z.x-y.z.x),e1=dx+sq(p.z.y-y.z.y),e2=dx+sq(p.z.y+y.z.y);
  for(auto&t:TG){if(good5(p,y,e1,t)||good5(p,y,e2,t)){if(good4(y,t))return false;}}return true;}
 struct K{vector<Cv>v;}; // the curves of a good four
 bool zero(long long a,long long b,long long e){return a==0&&b==0&&e==0;}
 // id: index in P, 6 = p, 7 = p'
 K curves(const vector<B>&q,const vector<vector<I>>&d,const vector<int>&id){K k;int n=q.size();
  for(int i=0;i<n;i++){for(int e=0;e<n;e++)for(int f=0;f<e;f++){unsigned M=0; if(i==e)M|=1u<<id[f]; if(i==f)M|=1u<<id[e];
     if(id[i]<6&&id[e]<6&&id[f]<6)for(int z=0;z<m;z++)for(int s=-1;s<2;s+=2)if(zero(L[z][0]-L[id[i]][0]-s*(L[id[e]][0]-L[id[f]][0]),L[z][1]-L[id[i]][1]-s*(L[id[e]][1]-L[id[f]][1]),L[z][2]-L[id[i]][2]-s*(L[id[e]][2]-L[id[f]][2])))M|=1u<<z;
     if(id[i]<6)for(int z=6;z<31;z+=2)if(M>>z&3)M|=3u<<z; k.v.push_back({false,q[i].x,q[i].y,d[e][f],M,id[i]<6});}
   for(int j=0;j<i;j++){unsigned M=0;if(id[i]<6&&id[j]<6)for(int z=0;z<m;z++)if(zero(2*L[z][0]-L[id[i]][0]-L[id[j]][0],2*L[z][1]-L[id[i]][1]-L[id[j]][1],2*L[z][2]-L[id[i]][2]-L[id[j]][2]))M|=1u<<z;
     k.v.push_back({true,c(2)*(q[i].x-q[j].x),c(2)*(q[i].y-q[j].y),(q[i].x-q[j].x)*(q[i].x+q[j].x)+(q[i].y-q[j].y)*(q[i].y+q[j].y),M,id[i]<6&&id[j]<6});}}return k;}
 B known[32];
 // intersections; returns false if the two curves may coincide or are too badly conditioned
 bool inter(Cv s,Cv t,vector<B>&o){ unsigned cm=s.m&t.m; bool ss=s.sy&&t.sy; if(ss&&s.line&&t.line){return !meet(s.r*t.a,t.r*s.a);} if(ss&&!s.line&&!t.line&&meet(s.a,t.a))return !meet(s.r,t.r); if(ss&&cm)return true; size_t o0=o.size(); bool r=inter0(s,t,o); if(r&&cm&&o.size()==o0+2){ if(!(cm&(cm-1))){int z=__builtin_ctz(cm);bool a=in(known[z],o[o0]),b=in(known[z],o[o0+1]);if(a&&!b)o.erase(o.begin()+o0);else if(b&&!a)o.pop_back();}else o.resize(o0);} return r;}
 bool in(const B&k,const B&b){return meet(k.x,b.x)&&meet(k.y,b.y);}
 bool inter0(Cv s,Cv t,vector<B>&o){ if(!s.line&&!t.line){I da=t.a-s.a,db=t.b-s.b;
    t={true,c(2)*da,c(2)*db,s.r-t.r+da*(t.a+s.a)+db*(t.b+s.b),0,false};
    if(has0(da)&&has0(db)&&!has0(t.r)){D mx=(sq(t.a)+sq(t.b)).h; // centres may coincide: no solution if |t.r - centre part| too large: distance test
      I k=t.r-t.a*s.a-t.b*s.b; if(lo(sq(k))>(I{0,mx}*s.r).h)return true;} }
  if(s.line&&t.line){I d=s.a*t.b-s.b*t.a;if(has0(d))return false;o.push_back({dv(s.r*t.b-s.b*t.r,d),dv(s.a*t.r-s.r*t.a,d)});return true;}
  if(s.line)swap(s,t); I n=sq(t.a)+sq(t.b); I k=t.r-t.a*s.a-t.b*s.b; I h=s.r*n-sq(k); if(h.h<0)return true; if(lo(n)<=0)return false; I in=inv(n); k=k*in; h=sqr(h)*in;
  I x=s.a+k*t.a,y=s.b+k*t.b; o.push_back({x-h*t.b,y+h*t.a});o.push_back({x+h*t.b,y-h*t.a});return true;}
 const Q*pp=nullptr; // the current p
 // one(): at most one point of S lies in the box. For two points y1,y2 of S in it, not mirror images: a good four T+y (stable on the box, all distances > diameter) makes T+y1+y2 good unless the bisector L of
 // y1y2 (it meets the box) passes through a point of T. So: for every base point a, a stable T avoiding a and all base points b for which a,b and the box may be collinear.
 // twoArc(): arc of the circle with centre P[t0] next to the point q of the line (y.ax=t0). A triple T of P without equal gaps that contains neither P[t0] nor q: at most 2 points of S on the arc.
 bool twoArc(const Q&y,int t0){if(y.ax<0||y.ax!=t0)return false;for(auto&t:T){bool f=true;for(int i=0;i<3;i++){if(t[i]==t0||y.lim[t[i]]==0)f=false;else if(wid(y.d[t[i]])>0.4||!meet(y.d[t[i]],c(y.lim[t[i]])))f=false;}if(f&&wid(y.z.y)<0.4&&wid(y.z.x)<0.4)return true;}return false;}
 // oneInf(): true only if S has no two points (a,v1),(a,v2) with v1>v2>=V. Exact integers (P doubled).
 bool oneInf(D a,D V){D W=lo(P[5]-P[0]);if(!(V>W&&2*V>W*W+1))return false; vector<array<D,3>>g;for(auto&t:T){D x=P[t[0]].h,y=P[t[1]].h,z=P[t[2]].h;if(x+y!=2*a&&x+z!=2*a&&y+z!=2*a)g.push_back({x,y,z});}
  auto some=[&](function<bool(const array<D,3>&)>bad){for(auto&t:g)if(!bad(t))return true;return false;};
  for(int i=0;i<m;i++){D t0=P[i].h;if(!some([&](const array<D,3>&t){for(D x:t)if(x==t0||x==2*a-t0)return true;return false;}))return false;}
  for(int i=0;i<m;i++)for(int j=0;j<i;j++){D dl=fabs(P[i].h-P[j].h);if(!some([&](const array<D,3>&t){return t[1]-t[0]==dl||t[2]-t[1]==dl||t[2]-t[0]==dl;}))return false;
   D e=fabs((P[i].h-a)*(P[i].h-a)-(P[j].h-a)*(P[j].h-a));if(!some([&](const array<D,3>&t){for(D x:t)for(D y:t)if(x!=y&&fabs((x-a)*(x-a)-(y-a)*(y-a))==e)return true;return false;}))return false;}
  return !g.empty();}
 // two points of S in the upper half of the box and on one curve: circle with centre P[t0] (then the bisector meets the axis only in P[t0]) or a line x=const (t0=-1, never)
 bool oneArc(const Q&y,int t0){ I small=iv(0,(sq(iv(0,wid(y.z.x)))+sq(iv(0,wid(y.z.y)))).h); for(auto&t:T){if(t[0]==t0||t[1]==t0||t[2]==t0||!good4(y,t))continue; bool f=true;for(int i=0;i<3;i++){if(meet(small,y.d[t[i]]))f=false;for(int j=0;j<i;j++)if(meet(small,PD[t[i]][t[j]])||meet(y.d[t[i]],y.d[t[j]]))f=false;} if(f)return true;} return false;}
 bool one(const Q&y,bool upper=false){ if(has0(y.z.y)&&!upper)return false; I dd=sq(iv(0,wid(y.z.x)))+sq(iv(0,wid(y.z.y))); I small=iv(0,dd.h); vector<unsigned> tr;
  for(auto&t:T){ if(!good4(y,t))continue; bool f=true;for(int i=0;i<3&&f;i++){if(meet(small,y.d[t[i]]))f=false;for(int j=0;j<i;j++)if(meet(small,PD[t[i]][t[j]])||meet(y.d[t[i]],y.d[t[j]]))f=false;} if(f)tr.push_back(1u<<t[0]|1u<<t[1]|1u<<t[2]);}
  {bool g=!tr.empty();for(int a=0;a<m&&g;a++){bool f=false;for(unsigned t:tr)if(!(t>>a&1))f=true;g=f;}if(g)return true;} if(upper)return false; // L meets the axis in at most one point
  int nb=m; vector<B> bp;for(int i=0;i<m;i++)bp.push_back({P[i],c(0)});
  if(pp){bp.push_back(pp->z);bp.push_back({pp->z.x,-pp->z.y});nb=m+2; for(int s=0;s<2;s++){I e=sq(y.z.x-pp->z.x)+(s?sq(y.z.y+pp->z.y):sq(y.z.y-pp->z.y)); if(meet(e,small))continue;
    for(int i=0;i<m;i++)for(int j=0;j<i;j++){I u[6]={PD[i][j],pp->d[i],pp->d[j],e,y.d[i],y.d[j]};bool f=true;for(int a=0;a<6&&f;a++){if(meet(small,u[a]))f=false;for(int b=0;b<a&&f;b++){if((a==2&&b==1))f=!eqpp(*pp,i,j);else if(meet(u[a],u[b]))f=false;}}
     if(f)tr.push_back(1u<<i|1u<<j|1u<<(m+s));}}}
  if(tr.empty())return false;
  for(int a=0;a<nb;a++){unsigned M=1u<<a;for(int b=0;b<nb;b++)if(b!=a){I cr=(bp[b].x-bp[a].x)*(y.z.y-bp[a].y)-(bp[b].y-bp[a].y)*(y.z.x-bp[a].x);if(has0(cr))M|=1u<<b;}
   bool f=false;for(unsigned t:tr)if(!(t&M)){f=true;break;}if(!f)return false;}
  return true;}
 static const int US=2,GMAX=1000; bool onc(Q&q,const Cv&v){if(v.line||!v.sy)return true;for(int i=0;i<m;i++)if(lo(P[i])==lo(v.a)&&P[i].h==v.a.h){if(!meet(q.d[i],v.r))return false;q.d[i]=cut(q.d[i],v.r);}return true;}
 // may |p-P[i]|^2 equal v ?  (a strict limit value is not attained)
 bool hit(const Q&p,int i,I v){return meet(p.d[i],v)&&!(p.ax>=0&&i!=p.ax&&lo(v)==v.h&&v.h==p.lim[i]);}
 // upper bound for |S| given P and the pair p,p' ; p.d exact where known
 vector<Q> ex; // further points of S (besides p) whose mirror images also lie in S
 bool aliveall(const Q&p,const Q&y){if(!alive(p,y))return false;for(size_t i=0;i<ex.size();i++){auto S=TG;TG=exT[i];bool a=alive(ex[i],y);TG=S;if(!a)return false;}return true;} vector<vector<array<int,3>>> exT;
 int bound(const Q&p,int stop=1<<30){ exT.clear();for(auto&x:ex){exT.push_back({});for(auto&t:T)if(good4(x,t))exT.back().push_back(t);} int ex2=2*ex.size(); for(int i=0;i<m;i++)known[i]={P[i],c(0)}; pp=&p; known[6]=p.z; known[7]={p.z.x,-p.z.y}; for(size_t i=0;i<ex.size();i++){known[8+2*i]=ex[i].z;known[9+2*i]={ex[i].z.x,-ex[i].z.y};} TG.clear();for(auto&t:T)if(good4(p,t))TG.push_back(t); vector<K>Ks;
  auto add=[&](int sg,const array<int,3>&t){vector<B>q;for(int i:t)q.push_back({P[i],c(0)});q.push_back({p.z.x,sg>0?p.z.y:-p.z.y});vector<vector<I>>d(4,vector<I>(4));for(int i=0;i<3;i++){for(int j=0;j<3;j++)d[i][j]=PD[t[i]][t[j]];d[3][i]=d[i][3]=p.d[t[i]];}Ks.push_back(curves(q,d,{t[0],t[1],t[2],sg>0?6:7}));};
  for(auto&t:TG){add(1,t);add(-1,t);}
  for(auto&r:R){vector<B>q;for(int i:r)q.push_back({P[i],c(0)});vector<vector<I>>d(4,vector<I>(4));for(int i=0;i<4;i++)for(int j=0;j<4;j++)d[i][j]=PD[r[i]][r[j]];Ks.push_back(curves(q,d,{r[0],r[1],r[2],r[3]}));}
  {for(size_t i=0;i<ex.size();i++)for(auto&t:exT[i])for(int sg=1;sg>-2;sg-=2){const Q&x=ex[i];vector<B>q;for(int z:t)q.push_back({P[z],c(0)});q.push_back({x.z.x,sg>0?x.z.y:-x.z.y});vector<vector<I>>d(4,vector<I>(4));for(int a=0;a<3;a++){for(int b=0;b<3;b++)d[a][b]=PD[t[a]][t[b]];d[3][a]=d[a][3]=x.d[t[a]];}Ks.push_back(curves(q,d,{t[0],t[1],t[2],8+2*(int)i+(sg<0)}));}}
  if(Ks.empty())return 9999; int best=9999; int tries=0; 
  for(size_t k0=0;k0<Ks.size()&&tries<2;k0+=max<size_t>(1,Ks.size()/2)){tries++; int full=0;bool ab=false;vector<Q>Y; 
   for(auto&cv:Ks[k0].v){ int cap=cv.line?LIN:CIR; vector<Q>by;bool have=false; int used=0;
     for(size_t w=0;w<Ks.size()&&used<US;w++){ if(w==k0)continue; vector<B>o;vector<const Cv*>od;bool ok=true;for(auto&d:Ks[w].v){if(!inter(cv,d,o)){ok=false;break;}od.resize(o.size(),&d);} if(!ok)continue; used++;
      vector<Q>s;for(size_t bi=0;bi<o.size();bi++){auto&b=o[bi]; Q q=mk(b);if(!onc(q,cv)||!onc(q,*od[bi]))continue;if(aliveall(p,q))s.push_back(q);if(have&&s.size()>=by.size())break;} if(!have||s.size()<by.size())by=s,have=true; if(by.empty())break; }
     if(!have||(int)by.size()>3*cap){full+=cap;continue;} for(auto&q:by)Y.push_back(q); if((int)Y.size()>8*GMAX)break; if(8+full>=best||(stop>=0&&8+full>stop)){ab=true;break;}}
   if(ab)continue;
   if((int)Y.size()>8*GMAX)continue;
   // clusters of overlapping boxes
   int n=Y.size();vector<int>f(n);iota(f.begin(),f.end(),0);function<int(int)>F=[&](int a){while(f[a]!=a)a=f[a]=f[f[a]];return a;};
   for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(meet(Y[i].z.x,Y[j].z.x)&&meet(Y[i].z.y,Y[j].z.y))f[F(i)]=F(j);
   map<int,pair<int,B>>cl;for(int i=0;i<n;i++){auto it=cl.find(F(i));if(it==cl.end())cl[F(i)]={1,Y[i].z};else{it->second.first++;it->second.second.x=hull(it->second.second.x,Y[i].z.x);it->second.second.y=hull(it->second.second.y,Y[i].z.y);}}
   int cnt=0;for(auto&z:cl){Q q=mk(z.second.second);cnt+=(z.second.first==1||one(q))?1:z.second.first;}
   if(8+ex2+full+cnt<best){best=8+ex2+full+cnt;} if(best<=stop)break; }
  return best; }
};

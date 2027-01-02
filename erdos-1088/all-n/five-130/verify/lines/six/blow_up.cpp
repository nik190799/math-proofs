// Types with two free ratios (two_ratios.py): at every ratio off the degenerate lines at most GOAL items hold. usage: blow_up N C   (type N=0,1,2,3, chart C=0,1,2); reads two_N.txt, six_two.txt,
// residues.txt; writes points_N_C.txt. Chart C: the coordinate number C is 1, the next two (cyclically) are x, y in [-1,1].
// An item can hold in a box only if each of its conditions has a polynomial that may vanish there (Taylor bound at the centre of the box). Boxes with more than GOAL items are cut into four; the ones
// that are left are collected in clusters. In each cluster the program chooses a centre (x0,y0): the simplest rational point, or a common zero of many polynomials if that has large denominators.
// Then it changes to the coordinates (x,y)=(x0,y0)+r(s,t) or (x0,y0)+r(t,s), s=+1 or -1, |t|<=1, r>0, divides every polynomial by the largest power of r (and of t, if t=0 is excluded),
// and repeats the search. The centres themselves are written to points_N_C.txt, except for those on a degenerate line.
// Which coefficients at a centre vanish is decided exactly. An irrational centre is one of the algebraic points of centres.txt. Every coefficient is also computed modulo 12 primes near 2^61 at which
// the number field has a root (residues.txt), together with a bound for the absolute value of its conjugates and its denominator: if all residues are 0 and the norm is smaller than the product of
// the primes, the coefficient is 0. A coefficient whose computed value is below 1e-24 must pass this test. All others are larger than 1e-9 in absolute value; this is checked, too.
#include <bits/stdc++.h>
#include <quadmath.h>
#include "../seven/sha256.h"
using namespace std; typedef double D; typedef __float128 Z; typedef __int128 ZI; typedef long long L; typedef unsigned long long U; const int N=40,RR=12;
int GOAL,TYPE,CH; const int DEPTH0=11,DEPTH=7,LEVELS=5;
struct Term{int i,j;Z c;U r[RR]={0};float b=0;}; typedef vector<Term> Po;               // c x^i y^j; r: c modulo the primes; 2^b: bound for the sum of the conjugates of all coefficients
struct Fld{int n=1;U p[RR];D lp=0;U x[RR],y[RR];D lq=0,M=0;Z X=0,Y=0;}; vector<Fld> fields; U dp[RR];      // field of degree n, primes p, lp=log2 of their product; centre (X,Y), its residues, 2^lq: common denominator, M: bound for the conjugates
struct Rat{L n,m;D v()const{return (D)n/m;}};
U mm(U a,U b,U p){return (U)((unsigned __int128)a*b%p);} U power(U a,U e,U p){U r=1;for(;e;e>>=1,a=mm(a,a,p))if(e&1)r=mm(r,a,p);return r;} U red(L a,U p){L r=a%(L)p;return r<0?r+p:r;}
Z ab(Z x){return x<0?-x:x;}
long irr=0,zero=0,zbad=0,tot=0,charts=0,degenerate=0,special=0;D gap=1e9,maxneed=0;int worst=0;vector<string>opens;ofstream pf;vector<array<int,3>>forms;
struct Dense{int n,m;vector<D>c;D at(int i,int j)const{return c[i*(m+1)+j];}};
Dense dense(const Po&p){Dense d{0,0,{}};D mx=0;for(auto&t:p)d.n=max(d.n,t.i),d.m=max(d.m,t.j),mx=max(mx,(D)ab(t.c));d.c.assign((d.n+1)*(d.m+1),0);for(auto&t:p)d.c[t.i*(d.m+1)+t.j]=(D)t.c/mx;return d;}
bool may(const Dense&p,D x,D y,D h,D k){ static D W[N][N];int n=p.n,m=p.m;for(int i=0;i<=n;i++)for(int j=0;j<=m;j++)W[i][j]=p.at(i,j);       // may p vanish for |x'-x|<=h, |y'-y|<=k
 for(int i=0;i<=n;i++)for(int a=0;a<m;a++)for(int j=m-1;j>=a;j--)W[i][j]+=y*W[i][j+1]; for(int j=0;j<=m;j++)for(int a=0;a<n;a++)for(int i=n-1;i>=a;i--)W[i][j]+=x*W[i+1][j];
 D s=0,hi=1;for(int i=0;i<=n;i++,hi*=h){D kj=hi;for(int j=0;j<=m;j++,kj*=k)if(i+j)s+=fabs(W[i][j])*kj;}return fabs(W[0][0])<=s*(1+1e-10)+1e-10;}
typedef vector<vector<int>> Item;                                                         // conditions, each a list of polynomials
Rat simplest(Rat a,Rat b){L f=a.n/a.m;if(f*a.m==a.n)return{f,1};if((ZI)(f+1)*b.m<=b.n)return{f+1,1};Rat r=simplest(Rat{b.m,b.n-f*b.m},Rat{a.m,a.n-f*a.m});return{f*r.n+r.m,r.n};}
Rat simplest(D a,D b){if(a<=0&&b>=0)return{0,1};if(b<0){Rat r=simplest(-b,-a);return{-r.n,r.m};}const L S=1LL<<40;return simplest(Rat{(L)ceil(a*S),S},Rat{(L)floor(b*S),S});}
struct Step{int d,s;Fld f;Z x,y;};                                                        // (x,y)=centre+r(s,t) (d=0) or centre+r(t,s) (d=1)
struct Chart{vector<Po>po;vector<Item>it;D x0,x1,y0,y1;bool ex=false,ey=false;string nm;int ref=0;vector<Step>st;};       // ex, ey: x=0, y=0 excluded; st: the way back to the first chart
Po shift(const Po&p,Z x,Z y,const Fld&F){ static const auto B=[]{array<array<L,40>,40>b{};for(int i=0;i<40;i++)for(int j=0;j<=i;j++)b[i][j]=(j==0||j==i)?1:b[i-1][j-1]+b[i-1][j];return b;}();     // p(x+X,y+Y)
 static Z V[N][N],S[N][N],px[N],py[N];static U R[N][N][RR],qx[N][RR],qy[N][RR];int n=0,m=0,dg=0;for(auto&t:p)n=max(n,t.i),m=max(m,t.j),dg=max(dg,t.i+t.j);for(int i=0;i<=n;i++)for(int j=0;j<=m;j++){V[i][j]=S[i][j]=0;for(int k=0;k<RR;k++)R[i][j][k]=0;}
 px[0]=py[0]=1;for(int i=1;i<N;i++)px[i]=px[i-1]*x,py[i]=py[i-1]*y;for(int k=0;k<RR;k++){qx[0][k]=qy[0][k]=1;for(int i=1;i<=max(n,m);i++)qx[i][k]=mm(qx[i-1][k],F.x[k],F.p[k]),qy[i][k]=mm(qy[i-1][k],F.y[k],F.p[k]);}
 float nb=p.empty()?0:p[0].b+dg*(F.lq+log2(1+F.M))+1e-3;
 for(auto&t:p)for(int u=0;u<=t.i;u++)for(int v=0;v<=t.j;v++){Z a=t.c*(Z)(B[t.i][u]*B[t.j][v])*px[t.i-u]*py[t.j-v];V[u][v]+=a;S[u][v]+=ab(a);U bb=(U)(B[t.i][u]*B[t.j][v]);for(int k=0;k<RR;k++){U P=F.p[k];R[u][v][k]=(R[u][v][k]+mm(mm(t.r[k],bb%P,P),mm(qx[t.i-u][k],qy[t.j-v][k],P),P))%P;}}
 Po o;for(int i=0;i<=n;i++)for(int j=0;j<=m;j++)if(S[i][j]>0){Z r=ab(V[i][j]);
  if(r<=S[i][j]*1e-24Q){zero++;D bits=F.n*nb;maxneed=max(maxneed,bits);bool z=bits<F.lp;for(int k=0;k<RR;k++)if(R[i][j][k])z=false;if(!z)zbad++;continue;}
  gap=min(gap,(D)(r/S[i][j]));Term w;w.i=i;w.j=j;w.c=V[i][j];w.b=nb;for(int k=0;k<RR;k++)w.r[k]=R[i][j][k];o.push_back(w);}return o;}
void normal(Po&p,bool ex,bool ey){int a=99,b=99;Z g=0;for(auto&t:p)a=min(a,t.i),b=min(b,t.j),g=max(g,ab(t.c));for(auto&t:p){if(ex)t.i-=a;if(ey)t.j-=b;t.c/=g;}}
Z value(const Po&p,Z x,Z y,Z&gx,Z&gy){Z r=0;gx=gy=0;Z px[N],py[N];px[0]=py[0]=1;for(int i=1;i<N;i++)px[i]=px[i-1]*x,py[i]=py[i-1]*y;for(auto&t:p){r+=t.c*px[t.i]*py[t.j];if(t.i)gx+=t.c*(Z)t.i*px[t.i-1]*py[t.j];if(t.j)gy+=t.c*(Z)t.j*px[t.i]*py[t.j-1];}return r;}
// looks for a common zero of as many polynomials as possible near (x,y): Newton's method for many pairs of them
bool newton(const vector<const Po*>&f,Z&x,Z&y,D w){vector<array<Z,2>>g;Z a,b;vector<const Po*>u;for(auto p:f){value(*p,x,y,a,b);Z n=ab(a)+ab(b);if(n==0)continue;g.push_back({a/n,b/n});u.push_back(p);}
 Z x0=x,y0=y,bx=0,by=0;int best=0,tries=0;size_t n=u.size();vector<array<Z,2>>done;w=max(w,1e-9);for(size_t e=1;e<n&&tries<5000;e++)for(size_t i=0;i+e<n&&tries<5000;i++){size_t j=i+e;if(ab(g[i][0]*g[j][1]-g[i][1]*g[j][0])<1e-3)continue;tries++;Z X=x0,Y=y0;bool ok=true;
  for(int k=0;k<9&&ok;k++){Z a1,b1,a2,b2,r1=value(*u[i],X,Y,a1,b1),r2=value(*u[j],X,Y,a2,b2),d=a1*b2-a2*b1;if(d==0){ok=false;break;}X-=(r1*b2-r2*b1)/d;Y-=(a1*r2-a2*r1)/d;if(ab(X-x0)>20*w||ab(Y-y0)>20*w)ok=false;}
  if(!ok)continue;for(auto&d:done)if(ab(d[0]-X)<1e-20Q&&ab(d[1]-Y)<1e-20Q){ok=false;break;}if(!ok)continue;done.push_back({X,Y});if(done.size()>300)break;int c=0;for(size_t t=0;t<n;t++){Z a1,b1,r=value(*u[t],X,Y,a1,b1);if(ab(r)<=(ab(a1)+ab(b1))*1e-28Q)c++;}if(c>best){best=c;bx=X;by=Y;}}
 if(best<2)return false;x=bx;y=by;return true;}
void point(const Chart&C,const Fld&F0,Z x,Z y){     // a centre, back in the coordinates of the first chart: on a degenerate line (tested exactly) or written to the file
 Fld F=F0;for(int i=(int)C.st.size()-1;i>=0;i--){auto&s=C.st[i];Z a=s.s*x,b=x*y;x=s.x+(s.d?b:a);y=s.y+(s.d?a:b);F.lq=s.f.lq+2*F.lq;F.M=s.f.M+F.M*max(1.,F.M);
  for(int k=0;k<RR;k++){U P=F.p[k],a=s.s>0?F.x[k]:(P-F.x[k])%P,b=mm(F.x[k],F.y[k],P);F.x[k]=(s.f.x[k]+(s.d?b:a))%P;F.y[k]=(s.f.y[k]+(s.d?a:b))%P;}}
 for(auto&f:forms){int c0=f[CH],c1=f[(CH+1)%3],c2=f[(CH+2)%3];if(F.n*(F.lq+log2((abs(c0)+abs(c1)+abs(c2))*max(1.,F.M))+1e-3)>=F.lp)continue;bool z=true;for(int k=0;k<RR&&z;k++){U P=F.p[k];if((red(c0,P)+(unsigned __int128)red(c1,P)*F.x[k]+(unsigned __int128)red(c2,P)*F.y[k])%P)z=false;}if(z){degenerate++;return;}}
 special++;pf<<setprecision(17)<<(D)x<<" "<<(D)y<<"\n";}
void run(const Chart&C,int lev){charts++;vector<Dense>dn;for(auto&p:C.po)dn.push_back(dense(p));vector<signed char>st(C.po.size(),-1);struct O{D x0,x1,y0,y1;int n;};vector<O>op;
 // the items that may hold in the box with centre (x,y) and half widths h,k
 auto filter=[&](const vector<Item>&in,D x,D y,D h,D k){vector<int>used;vector<Item>o;for(auto&q:in){Item r;bool ok=true;for(auto&f:q){vector<int>g;for(int z:f){if(st[z]<0){st[z]=may(dn[z],x,y,h,k);used.push_back(z);}if(st[z])g.push_back(z);}if(g.empty()){ok=false;break;}r.push_back(g);}if(ok)o.push_back(r);}for(int z:used)st[z]=-1;return o;};
 function<void(D,D,D,D,const vector<Item>&,int)>rec=[&](D x0,D x1,D y0,D y1,const vector<Item>&in,int dep){tot++;D x=(x0+x1)/2,y=(y0+y1)/2;auto o=filter(in,x,y,(x1-x0)/2*(1+1e-12),(y1-y0)/2*(1+1e-12));
  if((int)o.size()<=GOAL){worst=max(worst,(int)o.size());return;}if(dep>=(lev==0&&!C.ref?DEPTH0:DEPTH)){op.push_back({x0,x1,y0,y1,(int)o.size()});return;}rec(x0,x,y0,y,o,dep+1);rec(x,x1,y0,y,o,dep+1);rec(x0,x,y,y1,o,dep+1);rec(x,x1,y,y1,o,dep+1);};
 rec(C.x0,C.x1,C.y0,C.y1,C.it,0);if(op.empty())return;
 int n=op.size();if(n>100000){opens.push_back(C.nm+" too many open boxes");return;}
 vector<int>f(n);iota(f.begin(),f.end(),0);auto R=[&](int a){while(f[a]!=a)a=f[a]=f[f[a]];return a;};D ex=(C.x1-C.x0)*1e-9,ey=(C.y1-C.y0)*1e-9;
 {map<pair<long,long>,int>id;for(int i=0;i<n;i++)id[{lround((op[i].x0-C.x0)/(op[0].x1-op[0].x0)),lround((op[i].y0-C.y0)/(op[0].y1-op[0].y0))}]=i;for(auto&z:id)for(int a=-1;a<2;a++)for(int b=-1;b<2;b++){auto it=id.find({z.first.first+a,z.first.second+b});if(it!=id.end())f[R(z.second)]=R(it->second);}}
 map<int,O>cl;for(int i=0;i<n;i++){auto it=cl.find(R(i));if(it==cl.end())cl[R(i)]=op[i];else{auto&a=it->second;a.x0=min(a.x0,op[i].x0);a.x1=max(a.x1,op[i].x1);a.y0=min(a.y0,op[i].y0);a.y1=max(a.y1,op[i].y1);a.n=max(a.n,op[i].n);}}
 // next to a point with coordinates in {-1,-1/2,0,1/2,1} at which polynomials vanish to high order, their values are below the margin of may(): clusters within 1/32 of a cluster round such a point join it, and two or more clusters within 1/32 of such a point are joined (1/16 in some charts; in chart 1 of type 2 also within 1/32 of (2/3,1/3))
 set<int>joined;if(lev==0&&(!C.ref||TYPE>=2))for(int i=-2;i<3;i++)for(int j=-2;j<(i==2&&TYPE==2&&CH==1?4:3);j++){D X=j==3?2/3.:i/2.,Y=j==3?1/3.:j/2.,W=j<3&&((TYPE==3&&CH<2)||(TYPE==2&&CH>=1))?1/16.:1/32.;int k=-1;for(auto&z:cl){auto&c=z.second;if(c.x0-ex<=X&&X<=c.x1+ex&&c.y0-ey<=Y&&Y<=c.y1+ey)k=z.first;}
  auto in=[&](const O&c){return c.x0>=X-W&&c.x1<=X+W&&c.y0>=Y-W&&c.y1<=Y+W;};if(k<0){int m=0;for(auto&z:cl)if(in(z.second))m++,k=z.first;if(m<2)continue;joined.insert(k);}O a=cl.at(k);if(!in(a))continue;a.x0=min(a.x0,X);a.x1=max(a.x1,X);a.y0=min(a.y0,Y);a.y1=max(a.y1,Y);for(auto it=cl.begin();it!=cl.end();){if(it->first!=k&&in(it->second)){auto&c=it->second;a.x0=min(a.x0,c.x0);a.x1=max(a.x1,c.x1);a.y0=min(a.y0,c.y0);a.y1=max(a.y1,c.y1);a.n=max(a.n,c.n);joined.insert(k);it=cl.erase(it);}else ++it;}cl.at(k)=a;}
 for(auto&z:cl){auto c=z.second;D x=(c.x0+c.x1)/2,y=(c.y0+c.y1)/2,h=(c.x1-c.x0)/2+ex,k=(c.y1-c.y0)/2+ey;Rat cx=simplest(c.x0-ex,c.x1+ex),cy=simplest(c.y0-ey,c.y1+ey);char b[400];snprintf(b,400,"%s>(%lld/%lld,%lld/%lld)#%d",C.nm.c_str(),cx.n,cx.m,cy.n,cy.m,c.n);
  if(lev>=LEVELS){opens.push_back(b);continue;}
  auto near=filter(C.it,x,y,h,k);
  auto refine=[&]{Chart K=C;K.ref++;K.x0=max(C.x0,c.x0-ex);K.x1=min(C.x1,c.x1+ex);K.y0=max(C.y0,c.y0-ey);K.y1=min(C.y1,c.y1+ey);K.it=near;run(K,lev);};
  if(!joined.count(z.first)&&max(cx.m,cy.m)>1&&max(c.x1-c.x0,c.y1-c.y0)/2*(D)max(cx.m,cy.m)*max(cx.m,cy.m)>(TYPE==2&&CH>=1&&max(cx.m,cy.m)>7?0.05:0.1)&&C.ref<6){refine();continue;}        // the cluster is still too large to recognise its centre
  Z X0=(Z)cx.n/cx.m,Y0=(Z)cy.n/cy.m;bool irrational=cx.m>40||cy.m>40;
  if(irrational){set<int>use;for(auto&q:near)for(auto&g:q)use.insert(g.begin(),g.end());vector<const Po*>fp;static const Po ax{{1,0,1}},ay{{0,1,1}};if(cy.n==0&&C.ey)fp.push_back(&ay);if(cx.n==0&&C.ex)fp.push_back(&ax);for(int w:use)fp.push_back(&C.po[w]);
   X0=x;Y0=y;if(!newton(fp,X0,Y0,max(h,k))){if(C.ref<6){refine();continue;}bool g=false;for(auto&w:fields)if((C.st.empty()||(C.st.back().f.n==1&&equal(w.p,w.p+RR,C.st.back().f.p)))&&ab(w.X-x)<=20*max(h,k)+1e-5&&ab(w.Y-y)<=20*max(h,k)+1e-5){g=true;X0=w.X;Y0=w.Y;break;}      /* a point of the list next to the cluster */
    if(!g){opens.push_back(string("no centre ")+b);continue;}}if(ab(X0)<1e-25Q)X0=0;if(ab(Y0)<1e-25Q)Y0=0;
   {Rat u=simplest((D)X0-1e-11,(D)X0+1e-11),v=simplest((D)Y0-1e-11,(D)Y0+1e-11);if(u.m<=40&&v.m<=40&&ab(X0-(Z)u.n/u.m)<1e-25Q&&ab(Y0-(Z)v.n/v.m)<1e-25Q){cx=u;cy=v;X0=(Z)u.n/u.m;Y0=(Z)v.n/v.m;irrational=false;}}}      // the common zero is a simple rational point
  bool hf=!C.st.empty();Fld F;if(hf)F=C.st.back().f;else for(int i=0;i<RR;i++)F.p[i]=dp[i],F.lp+=log2((D)dp[i]);
  if(irrational){bool g=false;for(auto&w:fields)if((!hf||(F.n==1&&equal(w.p,w.p+RR,F.p)))&&ab(w.X-X0)<1e-27Q&&ab(w.Y-Y0)<1e-27Q){F=w;X0=w.X;Y0=w.Y;g=true;break;}if(!g&&C.ref<6){refine();continue;}      /* perhaps not a common zero of many polynomials */
   if(!g){char u[64],v[64];quadmath_snprintf(u,64,"%.32Qg",X0);quadmath_snprintf(v,64,"%.32Qg",Y0);opens.push_back("centre not in the list: "+string(u)+" "+v+" "+b);continue;}irr++;}
  else{L q=cx.m/__gcd(cx.m,cy.m)*cy.m;F.lq=log2((D)q);F.M=max(fabs(cx.v()),fabs(cy.v()));for(int i=0;i<RR;i++){U P=F.p[i];F.x[i]=mm(red(cx.n,P),power(red(cx.m,P),P-2,P),P);F.y[i]=mm(red(cy.n,P),power(red(cy.m,P),P-2,P),P);}}
  if(!(C.ex&&X0==0)&&!(C.ey&&Y0==0))point(C,F,X0,Y0);
  map<int,int>ren;vector<Po>sh;for(auto&q:near)for(auto&g:q)for(int&w:g){auto it=ren.find(w);if(it==ren.end()){it=ren.insert({w,(int)sh.size()}).first;Po p=C.po[w];if(!hf){D sm=0;for(auto&t:p)sm+=(D)ab(t.c);for(auto&t:p){t.b=log2(sm)+1e-3;for(int i=0;i<RR;i++)t.r[i]=red((L)t.c,F.p[i]);}}sh.push_back(shift(p,X0,Y0,F));}w=it->second;}
  D rx=max(c.x1-(D)X0,(D)X0-c.x0)*(1+1e-9)+1e-15,ry=max(c.y1-(D)Y0,(D)Y0-c.y0)*(1+1e-9)+1e-15;
  for(int d=0;d<2;d++)for(int s=-1;s<2;s+=2){bool e0=d==0?(C.ex&&X0==0):(C.ey&&Y0==0),e1=d==0?(C.ey&&Y0==0):(C.ex&&X0==0);if(e0&&s<0)continue;      // excluded coordinates are positive
   Chart K;K.nm=string(b)+(d?"y":"x")+(s>0?"+":"-");K.ex=true;K.ey=e1;K.it=near;K.x0=0;K.x1=max(rx,ry);K.y0=e1?0:-1;K.y1=1;K.st=C.st;K.st.push_back({d,s,F,X0,Y0});
   for(Po p:sh){for(auto&t:p){int i=t.i,j=t.j;if(s<0&&((d==0?i:j)&1)){t.c=-t.c;for(int a=0;a<RR;a++)t.r[a]=t.r[a]?F.p[a]-t.r[a]:0;}t.i=i+j;t.j=d==0?j:i;}sort(p.begin(),p.end(),[](const Term&a,const Term&b){return make_pair(a.i,a.j)<make_pair(b.i,b.j);});normal(p,true,e1);for(auto&t:p)if(t.i>=N||t.j>=N){puts("NOT CLOSED: degree");exit(1);}K.po.push_back(p);}
   run(K,lev+1);}}
}
int refuse(const char*w){printf("REFUSED: %s\n",w);return 1;}
int main(int ac,char**av){ if(ac!=3)return refuse("arguments");TYPE=atoi(av[1]);CH=atoi(av[2]);if(TYPE<0||TYPE>3||CH<0||CH>2)return refuse("arguments");string name=string("two_")+av[1]+".txt";
 const char*H[4]={"f4acbaa46e74411ca537ed3226de4b8258a8389bd270f5f59746acb854e450ac","daf095b5cac4a135f89b9e8b703d5002828ffc6457066cb0665b754729b00a18","fce5553f719d25c753935f7feb67b950fd0a84e1c15edc3365af52f30b771818","d4fe5afffc7d5497b5b1effe6473d942bb105f882a80ee59aabce1df3df8d67a"};
 if(sha256(name)!=H[TYPE]||sha256("six_two.txt")!="94e3ee2b3f2c2452e1ba8232b589038cecb13c444fa9d3d13bb0a29abdaedaee"||sha256("residues.txt")!="63c9b2ecfcb2afd9a6804f2c5111123cf541cf9476546b324b8e376dc5091c36")return refuse("input");
 {ifstream f("six_two.txt");string l;for(int i=0;i<=TYPE;i++)getline(f,l);stringstream q(l);int A[6][3];for(auto&r:A)for(int&x:r)q>>x;vector<array<int,3>>u;      // forms: distances, sums and differences of distances that are not identically 0
  for(int i=0;i<6;i++)for(int j=0;j<i;j++)u.push_back({A[i][0]-A[j][0],A[i][1]-A[j][1],A[i][2]-A[j][2]});forms=u;for(size_t i=0;i<u.size();i++)for(size_t j=0;j<i;j++)for(int s=-1;s<2;s+=2){array<int,3>v;for(int c=0;c<3;c++)v[c]=u[i][c]+s*u[j][c];if(v[0]||v[1]||v[2])forms.push_back(v);}}
 {ifstream g("residues.txt");string l;getline(g,l);{stringstream q(l);for(U&p:dp)q>>p;}while(getline(g,l)){stringstream q(l);string a,b;Fld f;q>>a>>b>>f.n>>f.lq>>f.M;f.X=strtoflt128(a.c_str(),0);f.Y=strtoflt128(b.c_str(),0);for(int k=0;k<RR;k++){q>>f.p[k]>>f.x[k]>>f.y[k];f.lp+=log2((D)f.p[k]);}if(!q)return refuse("residues.txt");fields.push_back(f);}}
 Chart C;C.x0=C.y0=-1;C.x1=C.y1=1;C.nm=av[2];{ifstream f(name);int np,nq;f>>np>>nq>>GOAL;for(int i=0;i<np;i++){Po p;int t;f>>t;while(t--){int e[3],c;f>>e[0]>>e[1]>>e[2]>>c;p.push_back({e[(CH+1)%3],e[(CH+2)%3],(Z)c});}C.po.push_back(p);}
  for(int i=0;i<nq;i++){int t;f>>t;Item q;while(t--){int m;f>>m;vector<int>g(m);for(int&x:g)f>>x;q.push_back(g);}C.it.push_back(q);}if(!f)return refuse(name.c_str());}
 {const int caps[4]={0,0,0,6},cls[4]={22,8,23,18};if(GOAL!=(129-6-caps[TYPE])/2-cls[TYPE])return refuse("goal");}
 pf.open(string("points_")+av[1]+"_"+av[2]+".txt");run(C,0);pf.close();{string p=string("points_")+av[1]+"_"+av[2];ofstream(p+".sum")<<sha256(p+".txt")<<" "<<special<<"\n";}
 printf("charts %ld, boxes %ld, coefficients that vanish %ld (largest bound for a norm 2^%.0f), of these not proved %ld, smallest other coefficient %.1e, irrational centres %ld, centres on degenerate lines %ld, other centres %ld\n",charts,tot,zero,maxneed,zbad,gap,irr,degenerate,special);for(auto&o:opens)printf("  open: %s\n",o.c_str());
 bool c=opens.empty()&&zbad==0&&zero>0&&gap>1e-9&&worst<=GOAL;printf("%s: type %d, chart %d, at most %d items in an accepted box, %d allowed\n",c?"CLOSED":"NOT CLOSED",TYPE,CH,worst,GOAL);return !c;}

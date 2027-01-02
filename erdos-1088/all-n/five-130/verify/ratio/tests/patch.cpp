// brute-force test of loc.cpp: random y near (1/2,h) or (0,h), all true partners z (intersections of two circles, double precision), must be in the list C; true couples must pass comp
#define main main_loc
#include "loc.cpp"
#undef main
#include <random>
struct P{D x,h;};static D cc;static D AP[5];static D ds(P a,D p){return hypot(a.x-p,a.h);}
static bool eq(D a,D b){return fabs(a-b)<3e-13;}
static bool spec(P y){D dA[4]={cc,2*cc,1-cc,1+cc};for(int i=0;i<5;i++){for(int j=0;j<i;j++)if(eq(ds(y,AP[i]),ds(y,AP[j])))return true;for(D d:dA)if(eq(ds(y,AP[i]),d))return true;if(eq(ds(y,AP[i]),1)||eq(ds(y,AP[i]),2))return true;}return false;}
static bool good(P y,P z){D d=hypot(y.x-z.x,y.h-z.h);static const int T[8][3]={{0,1,3},{0,1,4},{0,2,3},{0,2,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}};for(auto&t:T){bool ok=false;for(int a:t){if(eq(d,ds(y,AP[a]))||eq(d,ds(z,AP[a])))ok=true;for(int b:t){if(eq(ds(y,AP[a]),ds(z,AP[b])))ok=true;if(a<b&&eq(d,fabs(AP[a]-AP[b])))ok=true;}}if(!ok)return false;}return true;}
int main(int ac,char**av){setup(0);MO=atoi(av[1]);int N=atoi(av[2]);D hl=atof(av[3]),hh=atof(av[4]);int drop=ac>5?atoi(av[5]):0;XX=10;NOTRI=true;mt19937 g(5);uniform_real_distribution<D>U(0,1);long part=0,lost=0,cp=0,cplost=0,ny=0,sep=0;int big=0;
 for(int it=0;it<N;it++){cc=.00471*(U(g)<.5?U(g):1);if(cc<2e-4)continue;AP[0]=0;AP[1]=cc;AP[2]=-cc;AP[3]=1;AP[4]=-1;D xi=(U(g)*2-1)*(U(g)<.5?3:10);if(U(g)<.4)xi=floor(xi*2+.5)/2+ (U(g)<.5?0:cc*(U(g)*4-2));P y={(MO?0:.5)+cc*xi,hl*pow(hh/hl,U(g))};
  {/* put y on a curve where three relations (edge, edge, edge or D) hold together: bisection in xi */
   int a,b,s,t;do{a=g()%5;b=g()%5;s=g()%5;t=g()%5;}while(s==a||t==b);int u=g()%5,v=g()%5,dk=g()%3;D sgn=U(g)<.5?-1:1;
   auto f=[&](D X,bool&ok)->D{P p={(MO?0:.5)+cc*X,y.h};D r=ds(p,AP[a]),q=ds(p,AP[s]);D x=(r*r-q*q-AP[b]*AP[b]+AP[t]*AP[t])/(-2*(AP[b]-AP[t]));D h2=r*r-(x-AP[b])*(x-AP[b]);ok=h2>0;if(!ok)return 0;P z={x,sqrt(h2)};if(dk==0){D A=ds(p,AP[u]),B=ds(z,AP[v]);return A-B;}return hypot(p.x-z.x,p.h-sgn*sgn*z.h)-dk*cc;};
   bool fd=false;int st=g()%400;for(int k=0;k<400&&!fd;k++){int kk=(k+st)%400;D A=-10+kk*.05+.0123,B=A+.05;bool o1,o2;D fa=f(A,o1),fb=f(B,o2);if(!o1||!o2||!(fa*fb<0))continue;for(int i=0;i<80;i++){D m=(A+B)/2;bool o;D fm=f(m,o);if(!o)break;if(fm*fa>0)A=m,fa=fm;else B=m;}xi=(A+B)/2;y.x=(MO?0:.5)+cc*xi;fd=true;}if(!fd)continue;}
  if(spec(y))continue;vector<P> z;auto add=[&](P w){if(w.h<0)w.h=-w.h;if(w.h<1e-6||hypot(w.x-y.x,w.h-y.h)>.05)return;if(hypot(w.x-y.x,w.h-y.h)<1e-8)return;if(fabs((w.x-(MO?0:.5))/cc)>10)return;if(MO&&fabs(w.x+y.x)<1e-9&&fabs(w.h-y.h)<1e-9)return;if(spec(w)||!good(y,w))return;for(P&q:z)if(hypot(q.x-w.x,q.h-w.h)<1e-9)return;z.push_back(w);};
  for(int a=0;a<5;a++)for(int b=0;b<5;b++){D r=ds(y,AP[a]);for(int s=0;s<5;s++)for(int t=0;t<b;t++){if(s==a)continue;D q=ds(y,AP[s]);D x=(r*r-q*q-AP[b]*AP[b]+AP[t]*AP[t])/(-2*(AP[b]-AP[t]));D h2=r*r-(x-AP[b])*(x-AP[b]);if(h2>0)add({x,sqrt(h2)});}
    for(D d:{cc,2*cc}){D ex=AP[b]-y.x,eh=-y.h,L=hypot(ex,eh);D u=(d*d-r*r+L*L)/(2*L),v2=d*d-u*u;if(v2<0)continue;D v=sqrt(v2);for(int sg:{1,-1})add({y.x+(u*ex-sg*v*eh)/L,y.h+(u*eh+sg*v*ex)/L});}}
  if(z.empty())continue;ny++;
  auto val=[&](P w){Q q;q.x=I((w.x-(MO?0:.5))/cc-1e-9,(w.x-(MO?0:.5))/cc+1e-9);D dn=(w.x-y.x)*(w.x+y.x)+(w.h-y.h)*(w.h+y.h);dn/=MO?cc*cc:cc;q.n=I(dn-1e-5,dn+1e-5);return q;};
  D w=1e-5;setc(par(max(0.,cc-1e-9),cc+1e-9,0));SV.cut(max(0.,cc-1e-9),cc+1e-9);Y.x=par(xi-w,xi+w,1);Y.n=I(0);Y.e1=Y.e2=-1;fq(Y);cand();if(drop&&!C.empty())C.erase(C.begin()+it%C.size());
  auto find=[&](P p){Q q=val(p);vector<int> r;for(size_t i=0;i<C.size();i++)if(ov(C[i].x,q.x)&&ov(C[i].n,q.n))r.push_back(i);return r;};
  vector<vector<int>> id;for(P&p:z){part++;id.push_back(find(p));if(id.back().empty()){lost++;if(lost<5)printf("LOST c %.6g xi %.6g h %.5g z %.8g %.8g\n",cc,xi,y.h,(p.x-(MO?0:.5))/cc,p.h);}}
  int mx=0;for(size_t i=0;i<z.size();i++){int k=0;for(size_t j=0;j<z.size();j++)if(i!=j&&hypot(z[i].x-z[j].x,z[i].h-z[j].h)<=.05){if(good(z[i],z[j])){k++;cp++;bool ok=false;for(int a:id[i])for(int b:id[j])if(a==b||comp(C[a],C[b]))ok=true;if(!ok&&!id[i].empty()&&!id[j].empty())cplost++;}else if(!id[i].empty()&&!id[j].empty()){bool ok=false;for(int a:id[i])for(int b:id[j])if(a==b||comp(C[a],C[b]))ok=true;if(!ok)sep++;}}mx=max(mx,k);}big=max(big,mx+2);}
 printf("LOCTEST mode %d h %g..%g: y %ld partners %ld lost %ld; true couples %ld denied %ld; false couples separated %ld; largest y+z+neighbours %d\n",MO,hl,hh,ny,part,lost,cp,cplost,sep,big);}

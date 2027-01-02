// Soundness test of plane.h at random ratios (128-bit floating point): (a) every point y found by brute force (all intersections of curves of two good fours, A+y without good five) is among the engine's items,
// (b) for every pair of items called incompatible, some T in A makes T+y+z a good five (or y=z). Boxes of half width h round the ratio, also right at s->0, r->0. usage: golden_check charts n h seed ; SAB=1,2,3: wrong versions, must be caught
#include "../src/golden/plane.h"
#include <quadmath.h>
typedef __float128 R;
static R sqrtl_(R x){return sqrtq(x);} static R pw_(R x,int n){R r=1;while(n--)r*=x;return r;}
int main(int c,char**v){auto A=atlas(v[1]);int n=atoi(v[2]);D h=atof(v[3]);mt19937 rg(atoi(v[4]));if(getenv("SABG"))SABG=atoi(getenv("SABG"));if(getenv("SAB"))SABOTAGE=atoi(getenv("SAB"));G=60;exact=getenv("EXACT")!=0;long np=0,miss=0,ni=0,wrong=0,npair=0,bases=0;
 for(int it=0;it<n;it++){struct Gd{const char*n;int k;};static Gd gd[]={{"M7.0+",0},{"M25.0+",0},{"I0.0+",1},{"I8.1-",2},{"I13.0-",2},{"I14.0+",2},{"I16.1-",0},{"I24.1+",2},{"I26.1-",2}};Gd gq=gd[it%9];
  if(gq.k==0)g2=1,g1=1,g0=-1;else if(gq.k==1)g2=4,g1=2,g0=-1;else g2=4,g1=-2,g0=-1;s0G=(-g1+sqrt((D)(g1*g1-4*g2*g0)))/(2*g2);CH=1+rg()%3;Sys X;for(auto&q:A)if(q.nm==gq.n)X=q;X.build();auto U=[&]{D u=rg()/4294967296.0;int k=rg()%3;return k==0?u:k==1?u*.05:u*.002;};
  for(int w=0;w<6;w++){D u_=U();if(CH==1&&(rg()&1))u_=-u_;if(CH>1&&u_<1e-3)u_=1e-3;const D E0=1/1024.;D ee=E0*pow(10,-2*(rg()/4294967296.0));D a=max(CH==1?-1.:0.,u_-h),b=min(1.,u_+h),p=0,q=E0;if(w>=4&&CH>1)a=0;if(w&1)q=min(E0,ldexp(1,ilogb(ee)+1));X.B.set(a,b,p,q);
    R r=CH==1?(R)ee:(R)ee*u_,Av=CH==1?(R)ee*u_:CH==2?(R)ee:-(R)ee;R s=(-(R)g1+sqrtq((R)(g1*g1)-4*(R)g2*((R)g0-Av)))/(2*(R)g2);vector<St>in,out;for(size_t i=0;i<X.pl.size();i++)in.push_back({(int)i,0});G=1;X.test(in,out);
   // G=1 leaves after the alive test: call again with a goal that forces the classes
   {int w2=0;for(auto&e:X.E)w2+=e.wild;G=5+X.caps+2*w2+1;}X.test(in,out);bases++;
   R P[5];for(int i=0;i<5;i++){P[i]=0;for(int x=0;x<ND;x++)for(int y=0;y<ND;y++)P[i]+=(R)X.P[i].c[x][y]*pw_(s,x)*pw_(r,y);}
   auto pv=[&](const Po&o){R z=0;for(int x=0;x<ND;x++)for(int y=0;y<ND;y++)if(o.c[x][y])z+=(R)o.c[x][y]*pw_(s,x)*pw_(r,y);return z;};
   struct Q{R x,y;};auto d2=[](Q a,Q b){return (a.x-b.x)*(a.x-b.x)+(a.y-b.y)*(a.y-b.y);};
   auto good=[&](vector<Q>S,R tol){vector<R>e;for(size_t i=0;i<S.size();i++)for(size_t j=0;j<i;j++)e.push_back(sqrtl_(d2(S[i],S[j])));sort(e.begin(),e.end());for(size_t i=1;i<e.size();i++)if(e[i]-e[i-1]<=tol*e[i])return false;return e[0]>0;};
   vector<Q>a5;for(int i=0;i<5;i++)a5.push_back({P[i],0});
   vector<Q>it2;for(auto&e:X.E){R w=pv(X.pl[e.p].pW),x=pv(X.pl[e.p].pX)/w,dd=pv(X.pl[e.p].pD0)/w,y2=dd-(x-P[0])*(x-P[0]);it2.push_back({x,y2>0?sqrtl_(y2):(R)-1});}
   // (a) brute force from two fours
   vector<vector<array<R,3>>>K;vector<array<int,4>>F;for(int o=0;o<5;o++){vector<int>f;vector<Q>S;for(int i=0;i<5;i++)if(i!=o)f.push_back(i),S.push_back(a5[i]);if(!good(S,1e-24))continue;vector<array<R,3>>k;
     for(int x=0;x<4;x++)for(int y=0;y<x;y++){k.push_back({0,(P[f[x]]+P[f[y]])/2,0});for(int z=0;z<4;z++)k.push_back({1,P[f[z]],(P[f[x]]-P[f[y]])*(P[f[x]]-P[f[y]])});}K.push_back(k);F.push_back({f[0],f[1],f[2],f[3]});}
   for(size_t f=1;f<K.size();f++)for(auto&k:K[0])for(auto&l:K[f]){R x,y2;auto a=k,b=l;if(a[0]==0&&b[0]==0)continue;if(a[0]==0)swap(a,b);if(b[0]==0)x=b[1];else{if(a[1]==b[1])continue;x=(a[2]-b[2]+b[1]*b[1]-a[1]*a[1])/(2*(b[1]-a[1]));}y2=a[2]-(x-a[1])*(x-a[1]);if(y2<=1e-22*(a[2]))continue;Q y={x,sqrtl_(y2)};
     R near=1e9;bool ok=true;for(int i=0;i<5;i++)near=min(near,d2(y,a5[i]));for(auto&g:F){vector<Q>S;for(int i:g)S.push_back(a5[i]);S.push_back(y);if(good(S,1e-26)){ok=false;break;}}if(!ok)continue;
     // on a common curve?
     bool com=false;for(auto&u:X.C){bool all=true;int id=&u-&X.C[0];for(auto&z:X.RC)if(find(z.begin(),z.end(),id)==z.end())all=false;if(!all)continue;R val=u.line?fabsq(2*x-P[u.i]-P[u.j])/sqrtl_(near):fabsq(d2(y,a5[u.i])-pv(X.d2[u.d]))/pv(X.d2[u.d]);if(val<1e-20)com=true;}if(com)continue;
     np++;bool fd=false;for(auto&z:it2)if(z.y>0&&d2(z,y)<=1e-28*near)fd=true;if(!fd&&miss++<4)printf("MISSING %s CH%d s %.9g r %.4g u %.4g e %.4g y (%.12g,%.6g)\n",X.nm.c_str(),CH,(D)s,(D)r,u_,ee,(D)y.x,(D)y.y);}
   // (b)
   int m=X.E.size();for(int i=0;i<m;i++)for(int j=0;j<=i;j++)for(int sd=0;sd<2;sd++){if(i==j&&sd==0)continue;if(it2[i].y<=0||it2[j].y<=0||X.E[i].wild||X.E[j].wild)continue;if(rg()%16)continue;npair++;if(!X.incomp(X.E[i],X.E[j],sd==0))continue;ni++;Q y=it2[i],z=it2[j];if(sd)z.y=-z.y;if(!sd&&d2(y,z)<1e-40*d2(y,a5[0]))continue;
     bool ok=false;for(auto&t:X.T)if(good({a5[t[0]],a5[t[1]],a5[t[2]],y,z},1e-29))ok=true;if(!ok&&wrong++<5){R bg=0;for(auto&t:X.T){vector<Q>S={a5[t[0]],a5[t[1]],a5[t[2]],y,z};vector<R>e;for(int p=0;p<5;p++)for(int q=0;q<p;q++)e.push_back(sqrtl_(d2(S[p],S[q])));sort(e.begin(),e.end());R g=1;for(int p=1;p<10;p++)g=min(g,(e[p]-e[p-1])/e[p]);bg=max(bg,g);}R q1=bg;printf("WRONG %s s=%.9g r=%.9g y=(%.12g,%.12g) z=(%.12g,%.12g) best relative gap %.3g\n",X.nm.c_str(),(D)s,(D)r,(D)y.x,(D)y.y,(D)z.x,(D)z.y,(D)q1);}}
  }}
 printf("GOLDEN: bases %ld; brute-force places %ld, missing %ld; pairs %ld, called incompatible %ld, wrongly %ld\n",bases,np,miss,npair,ni,wrong);return miss||wrong;}

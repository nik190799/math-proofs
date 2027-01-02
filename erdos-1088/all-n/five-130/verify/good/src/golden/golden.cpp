// The 9 charts of Part A that contain a point (s0,0) with s0 a root of q = s^2+s-1, 4s^2+2s-1 or 4s^2-2s-1: the neighbourhood |q(s)| <= 1/1024, 0 < r <= 1/1024 of it, by three charts of a blow-up (aff.h). usage: golden G CHARTS OUT [chart]
#ifndef TAG
#define TAG "untagged"
#endif
#include "plane.h"
int main(int ac,char**v){G=atoi(v[1]);FILE*fo=fopen(v[3],"a");auto E_=[](const char*n,D x){return getenv(n)?atof(getenv(n)):x;};SABOTAGE=E_("SAB",0);SABG=E_("SABG",0);CAPC=E_("CAPC",1);int MD=E_("MD",7),MO=E_("MO",3);D E0=E_("E0",1/1024.);
 auto A=atlas(v[2]);struct Gd{const char*n;int k;};Gd gd[]={{"M7.0+",0},{"M25.0+",0},{"I0.0+",1},{"I8.1-",2},{"I13.0-",2},{"I14.0+",2},{"I16.1-",0},{"I24.1+",2},{"I26.1-",2}};
 for(auto&q:gd){if(ac>4&&string(v[4])!=q.n)continue;if(q.k==0)g2=1,g1=1,g0=-1;else if(q.k==1)g2=4,g1=2,g0=-1;else g2=4,g1=-2,g0=-1;s0G=(-g1+sqrt((D)(g1*g1-4*g2*g0)))/(2*g2);
  for(CH=1;CH<=3;CH++){if(getenv("CH")&&atoi(getenv("CH"))!=CH)continue;for(auto&X0:A)if(X0.nm==q.n){Sys X=X0;X.build();deep=exact=true;ELIMP=2;QUIT=0;int nopen=0,nt=0;string left;D t0=clock();
   function<void(D,D,D,D,const vector<St>&,int)>rec=[&](D a,D b,D c,D d,const vector<St>&in,int dep){if(nopen>MO)return;X.B.set(a,b,c,d);vector<St>out;nt++;elimleft=-1;int r=X.test(in,out);if(getenv("V"))printf("%s CH%d u[%g,%g] e[%g,%g] %s n %zu left %d t %.1f\n",q.n,CH,a,b,c,d,r<=G?"closed":"open",out.size(),elimleft,(clock()-t0)/1e6),fflush(stdout);if(r<=G)return;
     if(dep>=MD){nopen++;char z[200];snprintf(z,200," [u %.17g %.17g e %.17g %.17g n=%zu elimleft %d]",a,b,c,d,out.size(),elimleft);left+=z;return;}D m=(a+b)/2;rec(a,m,c,d,out,dep+1);rec(m,b,c,d,out,dep+1);};
   vector<St>all;for(size_t i=0;i<X.pl.size();i++)all.push_back({(int)i,0});int N0=CH==1?8:4;for(int i=0;i<N0;i++){D lo=CH==1?-1:0,h=(1-lo)/N0;rec(lo+i*h,lo+(i+1)*h,0,E0,all,0);}
   fprintf(fo,"%s golden %d %lld %lld %lld %.17g %s goal %d tests %d time %.2f%s %s\n",q.n,CH,g2,g1,g0,E0,nopen?"open":"closed",G,nt,(clock()-t0)/1e6,left.c_str(),TAG);fflush(fo);}}}}

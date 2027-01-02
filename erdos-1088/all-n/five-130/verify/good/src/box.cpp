// Part A: single boxes of a chart, tested with the elimination (Lemma 10). usage: box G CHARTS BOXES OUT ; BOXES: lines "chart s0 s1 r0 r1" ; one line per box: chart box s0 s1 r0 r1 closed|open ...
#ifndef TAG
#define TAG "untagged"
#endif
#include "plane.h"
int main(int ac,char**v){G=atoi(v[1]);auto A=atlas(v[2]);ifstream f(v[3]);FILE*fo=fopen(v[4],"a");string l;int MD=getenv("MD")?atoi(getenv("MD")):4;if(getenv("SAB"))SABOTAGE=atoi(getenv("SAB"));
 while(getline(f,l)){stringstream q(l);string u;D b[4];q>>u>>b[0]>>b[1]>>b[2]>>b[3];for(auto&X0:A)if(X0.nm==u){Sys X=X0;X.build();deep=exact=true;ELIMP=2;QUIT=0;int nopen=0,nt=0;string left;D t0=clock();
  function<void(D,D,D,D,const vector<St>&,int)>rec=[&](D a,D b,D c,D d,const vector<St>&in,int dep){if(nopen>3)return;X.B.set(a,b,c,d);vector<St>out;nt++;elimleft=-1;int r=X.test(in,out);if(r<=G)return;if(dep>=MD){nopen++;int w=0;for(auto&e:X.E)w+=e.wild;char z[200];snprintf(z,200," [%.17g %.17g %.17g %.17g n=%zu w=%d elimleft %d]",a,b,c,d,out.size(),w,elimleft);left+=z;return;}
    if((b-a)>=(d-c)*(1-1e-9)){D m=(a+b)/2;rec(a,m,c,d,out,dep+1);rec(m,b,c,d,out,dep+1);}else{D m=(c+d)/2;rec(a,b,c,m,out,dep+1);rec(a,b,m,d,out,dep+1);}};
  vector<St>all;for(size_t i=0;i<X.pl.size();i++)all.push_back({(int)i,0});rec(b[0],b[1],b[2],b[3],all,0);fprintf(fo,"%s box %.17g %.17g %.17g %.17g %s goal %d tests %d time %.2f%s %s\n",u.c_str(),b[0],b[1],b[2],b[3],nopen?"open":"closed",G,nt,(clock()-t0)/1e6,left.c_str(),TAG);fflush(fo);}}}

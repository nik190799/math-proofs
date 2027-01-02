// Part A: whole charts 0 < s,r <= 1. usage: chart G CHARTS OUT seconds name ... ; one line per chart: name chart closed|open goal G ... ; an open chart is followed by all its open boxes [s0 s1 r0 r1 ...], or by TIMEOUT if there are more than 12
#ifndef TAG
#define TAG "untagged"
#endif
#include "plane.h"
int main(int ac,char**av){G=atoi(av[1]);D tl=atof(av[4]);if(getenv("SAB"))SABOTAGE=atoi(getenv("SAB"));const int DEPTH=26;set<string>W(av+5,av+ac);FILE*fo=fopen(av[3],"a");if(!fo)return 2;auto now=[]{return (D)clock()/CLOCKS_PER_SEC;};auto A=atlas(av[2]);
 for(auto&X:A){if(!W.count(X.nm))continue;X.build();
  D t1=now();long tb=X.tests;int mx=0,nopen=0;long depthsum=0;string left;bool timeout=false;
  function<void(D,D,D,D,const vector<St>&,int)>rec=[&](D a,D b,D c,D d,const vector<St>&in,int dep){if(timeout||now()-t1>tl){timeout=true;return;}
   X.B.set(a,b,c,d);vector<St>out;deep=dep>=3;QUIT=dep<10?.6:dep<14?.4:0;exact=dep>=12&&(a==0||c==0);int r=X.test(in,out);if(r<=G){mx=max(mx,r);return;}if(dep>=DEPTH||(X.caps>G-6)){nopen++;if(nopen<=12){char z[300];int w=0;for(auto&e:X.E)w+=e.wild;snprintf(z,300," [%.17g %.17g %.17g %.17g n=%zu w=%d]",a,b,c,d,out.size(),w);left+=z;}if(nopen>12)timeout=true;return;}
   if((b-a)/X.S1>=(d-c)/X.R1*(1-1e-9)){D m=(a+b)/2;rec(a,m,c,d,out,dep+1);rec(m,b,c,d,out,dep+1);}else{D m=(c+d)/2;rec(a,b,c,m,out,dep+1);rec(a,b,m,d,out,dep+1);}};
  vector<St>all;for(size_t i=0;i<X.pl.size();i++)all.push_back({(int)i,0});rec(0,X.S1,0,X.R1,all,0);
  bool ok=!nopen&&!timeout;fprintf(fo,"%s chart %s goal %d tests %ld time %.2f max %d caps %d fours %zu%s%s %s\n",X.nm.c_str(),ok?"closed":"open",G,X.tests-tb,now()-t1,mx,X.caps,X.R.size(),timeout?" TIMEOUT":"",left.c_str(),TAG);fflush(fo);X=Sys();}}

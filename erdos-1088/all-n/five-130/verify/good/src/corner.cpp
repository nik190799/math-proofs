// Blow-up of a chart at a corner (s0,r0), s0 = 0 or r0 = 0: s = s0+a, r = r0+b with (a,b) = (e1 x, e2 xy) or (e1 xy, e2 x), 0 < x <= delta, 0 < y <= 1, signs e1, e2 for which the point can lie in 0 < s,r <= 1;
// if s0 = 1 (r0 = 1) also the segment s = 1 (r = 1), which belongs to the chart and is the limit y = 0. Together: the square |s-s0|, |r-r0| <= delta within 0 < s,r <= 1.
// usage: corner G CHARTS OUT chart s0 r0 delta [seconds] ; one line per part: chart corner s0 r0 delta part closed|open ...
#ifndef TAG
#define TAG "untagged"
#endif
#define ND_ 10
#include "plane.h"
static Po sub_(L c0,L c1,L c2,L sn,L sd,L rn,L rd,const Po&a,const Po&b){Po s=cst(sn*rd)+(sd*rd)*a, ss=cst(sn)+sd*a, r=cst(rn)+rd*b;return cst(c0*sd*rd)+c1*s+c2*(ss*r);}
int main(int ac,char**v){G=atoi(v[1]);string unit=v[4];L sn=atoll(v[5]),sd=1,rn=atoll(v[6]),rd=1;if((sn!=0&&sn!=1)||(rn!=0&&rn!=1)||(sn&&rn)){puts("not a corner outside the chart");return 2;}D de=atof(v[7]),tl=ac>8?atof(v[8]):600;if(getenv("SAB"))SABOTAGE=atoi(getenv("SAB"));FILE*fo=fopen(v[3],"a");ifstream f(v[2]);string l;auto now=[]{return (D)clock()/CLOCKS_PER_SEC;};int nc=0,no=0;
 while(getline(f,l)){stringstream q(l);string nm;q>>nm;if(nm!=unit)continue;L c[5][3];for(auto&x:c)for(L&y:x)q>>y;
  for(int o=0;o<2;o++)for(int e1=1;e1>=-1;e1--)for(int e2=1;e2>=-1;e2--){if(sn==0&&e1<0)continue;if(sn==sd&&e1>0)continue;if(rn==0&&e2<0)continue;if(rn==rd&&e2>0)continue;if((!e1&&sn==0)||(!e2&&rn==0))continue;if(!e1&&!e2)continue;if((!e1&&o==0)||(!e2&&o==1))continue;
   Po x=po(0,1),y=po(0,0,0,1),z;Po a=o?y:x,b=o?x:y;a=(L)e1*a;b=(L)e2*b;      // e1=0 or e2=0: the line itself
   Sys X;X.nm=unit;for(int i=0;i<5;i++)X.P[i]=sub_(c[i][0],c[i][1],c[i][2],sn,sd,rn,rd,a,b);X.S1=de;X.R1=1;X.build();bool flat=!e1||!e2;
   D t1=now();int mx=0,nopen=0;string left;bool to=false;
   function<void(D,D,D,D,const vector<St>&,int)>rec=[&](D a,D b,D c,D d,const vector<St>&in,int dep){if(to||now()-t1>tl){to=true;return;}X.B.set(a,b,c,d);vector<St>out;deep=dep>=3;exact=dep>=6&&(a==0||c==0);int r=X.test(in,out);if(r<=G){mx=max(mx,r);return;}
    if(dep>=24){nopen++;if(nopen<=6){char z[300];snprintf(z,300," [%.17g %.17g %.17g %.17g n=%zu]",a,b,c,d,out.size());left+=z;}if(nopen>6)to=true;return;}
    if(flat||(b-a)/X.S1>=(d-c)*(1-1e-9)){D m=(a+b)/2;rec(a,m,c,d,out,dep+1);rec(m,b,c,d,out,dep+1);}else{D m=(c+d)/2;rec(a,b,c,m,out,dep+1);rec(a,b,m,d,out,dep+1);}};
   vector<St>all;for(size_t i=0;i<X.pl.size();i++)all.push_back({(int)i,0});rec(0,de,0,1,all,0);bool ok=!nopen&&!to;(ok?nc:no)++;
   fprintf(fo,"%s corner %lld %lld %.17g %d%+d%+d %s goal %d tests %ld time %.2f max %d%s%s %s\n",unit.c_str(),sn,rn,de,o,e1,e2,ok?"closed":"open",G,X.tests,now()-t1,mx,to?" TIMEOUT":"",left.c_str(),TAG);fflush(fo);}}
 printf("%s closed %d open %d\n",unit.c_str(),nc,no);return no||!nc;}

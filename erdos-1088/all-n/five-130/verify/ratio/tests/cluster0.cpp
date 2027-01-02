// brute force test of k0.h (K0: |y|,|z|<=.2): random y (real coordinates), c; partners by definition in __float128; candidate list must contain each; compatible couples must not be separated; real cliques must survive clqT (GOAL=size-1)
#include <quadmath.h>
#include "k0.h"
#define L __float128
struct P{L x,h;};static L rnd(){return (rand()+.5)/(RAND_MAX+1.0);}
int main(int ac,char**v){srand(atoi(v[1]));int N=atoi(v[2]);setup(0);int sab=getenv("SK")?atoi(getenv("SK")):0;SABK=sab;long ny=0,nz=0,miss=0,pr=0,bad=0,cl=0,clost=0;int mxs=0;
 for(int it=0;it<N;it++){int ch=it%3;D p0,p1,q0,q1,e1=0;LAM0=0;L c,sc;P y;
  if(ch==0){p0=(it%2?4:30)*(D)rnd();q0=(it%2?4:30)*(D)rnd();p1=p0+.02;q1=q0+.02;if(hypot(p0,q0)<.4||hypot(p0-1,q0)<.4)continue;LAM1=.00471;c=.00471Q*rnd();if((double)c<1e-6)continue;L p=p0+(p1-p0)*rnd(),q=q0+(q1-q0)*rnd();if(it%4==0){p=.5Q*(rand()%3);if(p==1)p=0;p0=(D)p-.01;p1=(D)p+.01;if(p0<0){p0=0;}}y={p*c,q*c};sc=c;}
  else if(ch==1){p0=.02+1.5*(D)rnd();p1=p0+.01;q0=.01+.18*(D)rnd();q1=q0+.01;e1=.0252*(D)rnd();L p=p0+(p1-p0)*rnd(),q=q0+(q1-q0)*rnd();c=e1*(.2+.8*rnd())*q;if(c>.0047Q)continue;y={q*cosq(p),q*sinq(p)};sc=q;}
  else{p0=3*(D)rnd();p1=p0+.02;q0=.01+.18*(D)rnd();q1=q0+.01;e1=.0252*(D)rnd();L p=p0+(p1-p0)*rnd(),q=q0+(q1-q0)*rnd();c=e1*(.2+.8*rnd())*q;if(c>.0047Q)continue;y={p*c,q};sc=q;}
  L A[5]={0,c,-c,1,-1};const L t=1/sc;
  auto d2=[&](P a,P b){return (a.x-b.x)*(a.x-b.x)+(a.h-b.h)*(a.h-b.h);};auto eq=[](L a,L b){return fabsq(a-b)<1e-24Q*(1+fabsq(a)+fabsq(b));};
  auto rel=[&](P a,P z){L yz=d2(a,z);if(yz<1e-22Q)return false;L U[5],V[5];for(int i=0;i<5;i++)U[i]=d2(a,{A[i],0}),V[i]=d2(z,{A[i],0});for(int k=0;k<8;k++){const int*q=TT[k];bool g=false;for(int i=0;i<3&&!g;i++){if(eq(U[q[i]],yz)||eq(V[q[i]],yz))g=true;for(int j=0;j<3;j++){if(eq(U[q[i]],V[q[j]]))g=true;if(j<i){L d=A[q[i]]-A[q[j]];if(fabsq(d*d-yz)<1e-22Q*(1+U[0]))g=true;}}}if(!g)return false;}return true;};
  auto spec=[&](P z){for(int i=0;i<5;i++){L a=d2(z,{A[i],0});for(int j=0;j<i;j++)if(eq(a,d2(z,{A[j],0})))return true;for(int j=0;j<5;j++)for(int k=0;k<j;k++){L d=A[j]-A[k];if(eq(a,d*d))return true;}}return fabsq(z.h)<1e-15Q;};if(spec(y))continue;
  boxK(ch,p0,p1,q0,q1,e1);candW();ny++;vector<P> zs;L U[5];for(int i=0;i<5;i++)U[i]=d2(y,{A[i],0});auto put=[&](P z){if(!rel(y,z)||spec(z))return;if(z.x*z.x+z.h*z.h>.04Q)return;for(auto&o:zs)if(d2(o,z)<1e-20Q)return;zs.push_back(z);};
  for(int a=0;a<5;a++)for(int b=0;b<5;b++)for(int s=0;s<5;s++)for(int r=b+1;r<5;r++){L xx=(A[r]*A[r]-A[b]*A[b]-(U[s]-U[a]))/(2*(A[r]-A[b])),hh=U[a]-(xx-A[b])*(xx-A[b]);if(hh<0)continue;hh=sqrtq(hh);put({xx,hh});put({xx,-hh});}
  auto add=[&](P q,L r1,P w,L r2){L dx=w.x-q.x,dy=w.h-q.h,D2_=dx*dx+dy*dy;if(D2_<1e-20Q)return;L u=(r1-r2+D2_)/(2*D2_),g=r1/D2_-u*u;if(g<0)return;g=sqrtq(g);for(int s=-1;s<2;s+=2)put({q.x+u*dx-s*g*dy,q.h+u*dy+s*g*dx});};
  for(int a=0;a<5;a++)for(int b=0;b<5;b++)for(int i=0;i<5;i++){add(y,U[i],{A[b],0},U[a]);for(int j=0;j<i;j++)add(y,(A[i]-A[j])*(A[i]-A[j]),{A[b],0},U[a]);}
  vector<vector<int>> own;for(auto&z:zs){nz++;vector<int> o;bool wild=false;for(size_t i=0;i<LW.size();i++){auto&w=LW[i];if(w.R==99){wild=true;continue;}D X=(D)(z.x*t),H=(D)(z.h*t);auto in=[&](const I&q,D a){return a>=q.l-1e-13&&a<=q.h+1e-13;};if(!in(w.x,X)||!in(w.h,H))continue;o.push_back(i);}if(o.empty()&&!wild){miss++;if(miss<6)printf("MISS ch %d y %.8f %.8f c %.6g t %.4g z %.8f %.8f\n",ch,(D)y.x,(D)y.h,(D)c,(D)sc,(D)z.x,(D)z.h);}own.push_back(o);}
  int k=zs.size();vector<vector<char>> C(k,vector<char>(k,0));for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(rel(zs[i],zs[j])){C[i][j]=C[j][i]=1;if(own[i].empty()||own[j].empty())continue;pr++;bool ok=false;for(int a:own[i])for(int b:own[j])ok|=a==b||!incW(LW[a],LW[b]);if(!ok){bad++;if(bad<6)printf("BAD ch %d y %.8f %.8f c %.6g z %.6f %.6f ; %.6f %.6f\n",ch,(D)y.x,(D)y.h,(D)c,(D)zs[i].x,(D)zs[i].h,(D)zs[j].x,(D)zs[j].h);}}
  // a real set K={y}+clique: boundW with GOAL=|K|-1 must fail
  vector<int> best;for(int tr=0;tr<20;tr++){vector<int> o(k),s;iota(o.begin(),o.end(),0);for(int i=k-1;i>0;i--)swap(o[i],o[rand()%(i+1)]);for(int i:o){bool ok=true;for(int j:s)ok&=C[i][j];if(ok)s.push_back(i);}if(s.size()>best.size())best=s;}
  if(best.size()){int sz=1+best.size();mxs=max(mxs,sz);GOAL=sz-1;cl++;int b=boundW();if(b<=GOAL){clost++;if(clost<6)printf("LOW bound %d real %d y %.8f %.8f c %.6g\n",b,sz,(D)y.x,(D)y.h,(D)c);}GOAL=12;}}
 printf("K0 y %ld partners %ld missed %ld ; couples %ld wrongly separated %ld ; real sets %ld (largest %d) bound below them %ld\n",ny,nz,miss,pr,bad,cl,mxs,clost);}

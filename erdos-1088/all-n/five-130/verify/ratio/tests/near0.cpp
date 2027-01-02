// brute-force test of the near part for small c (Section 9): near0 seed n [chart]: random y, partners by definition in long double, real cliques must survive the count
#include "ke.h"
#define L LDB
#define Z ZPT
typedef long double L;struct Z{L x,h;};static L R01(){return (rand()+.5L)/(RAND_MAX+1.0L);}
static int MXS=0;static long NCL=0,NLOW=0;int main(int ac,char**v){srand(atoi(v[1]));int N=atoi(v[2]);setup(0);if(getenv("SK"))SABK=atoi(getenv("SK"));long ny=0,nz=0,miss=0,pr=0,bad=0;int chs=ac>3?atoi(v[3]):-1;
 for(int it=0;it<N;it++){int ch=chs>=0?chs:rand()%3;int kind=ch==0?0:ch<3?rand()%2:rand()%4;D v0=0,vv=ch<3?(kind?1:(rand()%3)*.5):1;int sgn=ch==2?(rand()%2?1:-1):rand()%4;D w=.004*R01();D p0,p1,q0,q1,e1;
  p0=ch<3?.3+2.2*R01():ch==3?-15+30*R01():-1+1.9*R01();p1=p0+(ch==3?.5:w);if(ch==0){p0=.02+1.4*R01();p1=p0+w;q0=.25+2*R01();q1=q0+w;e1=.00471*pow(10,-2*R01());}else if(ch==1||ch==3){q0=-15+30*R01();q1=q0+.5;e1=.00471*pow(10,-3*R01());}else{q0=.049*R01();q1=q0+.003;e1=.03*pow(10,-3*R01());}
  L p=p0+(p1-p0)*R01(),q=q0+(q1-q0)*R01(),e=e1*R01(),c=ch==2||ch==4?e*q:e,x,h,r3=sqrtl(3);if(c<1e-5L)continue;
  if(ch==0)x=p,h=q;else if(ch<3){L u=ch==1?q:sgn;if(!kind)x=vv+e*u,h=p;else x=(1+e*u)*cosl(p),h=(1+e*u)*sinl(p);}
  else{L X0=kind==0?0:kind==3?0:.5,H0=kind==0?1:kind==1?r3/2:kind==2?r3/6:r3/3;L a=p,b=q;if(ch==4){L t=sgn&1?-1:1;if(sgn<2)a=t,b=p;else a=p,b=t;}x=X0+e*a;h=H0+e*b;}
  if(h<.2)continue;L A[5]={0,c,-c,1,-1};boxW(ch,kind,v0,vv,p0,p1,q0,q1,e1,sgn);CAPR=0;candW();ny++;
  auto d2=[&](Z a,Z b){return (a.x-b.x)*(a.x-b.x)+(a.h-b.h)*(a.h-b.h);};Z y={x,h};
  auto rel=[&](Z a,Z z){L t2=1e-16L;L yz=d2(a,z);if(yz<1e-22L)return false;L U[5],V[5];for(int i=0;i<5;i++)U[i]=d2(a,{A[i],0}),V[i]=d2(z,{A[i],0});
   for(int k=0;k<8;k++){const int*t=TT[k];bool g=false;for(int i=0;i<3&&!g;i++){if(fabsl(U[t[i]]-yz)<t2||fabsl(V[t[i]]-yz)<t2)g=true;for(int j=0;j<3;j++){if(fabsl(U[t[i]]-V[t[j]])<t2)g=true;if(j<i){L d=A[t[i]]-A[t[j]];if(fabsl(d*d-yz)<t2)g=true;}}}if(!g)return false;}return true;};
  auto spec=[&](Z z){for(int i=0;i<5;i++){L a=d2(z,{A[i],0});for(int j=0;j<5;j++)for(int k=0;k<j;k++){L d=A[j]-A[k];if(fabsl(a-d*d)<1e-13L)return true;}for(int j=0;j<i;j++)if(fabsl(a-d2(z,{A[j],0}))<1e-13L)return true;}return fabsl(z.h)<1e-9L;};if(spec(y))continue;
  vector<Z> zs;L U[5];for(int i=0;i<5;i++)U[i]=d2(y,{A[i],0});
  for(int a=0;a<5;a++)for(int b=0;b<5;b++)for(int s=0;s<5;s++)for(int r=b+1;r<5;r++){L xx=(A[r]*A[r]-A[b]*A[b]-(U[s]-U[a]))/(2*(A[r]-A[b]));L hh=U[a]-(xx-A[b])*(xx-A[b]);if(hh<0)continue;hh=sqrtl(hh);for(int g=-1;g<2;g+=2){Z z={xx,g*hh};if(!rel(y,z)||spec(z))continue;bool d=false;for(auto&o:zs)d|=d2(o,z)<1e-20L;if(!d)zs.push_back(z);}}
  // edge (a,b) + |yz|=R
  auto add=[&](Z c1,L r1,Z c2,L r2){L dx=c2.x-c1.x,dy=c2.h-c1.h,D2_=dx*dx+dy*dy;if(D2_<1e-20L)return;L t=(r1-r2+D2_)/(2*D2_),g=r1/D2_-t*t;if(g<0)return;g=sqrtl(g);for(int s=-1;s<2;s+=2){Z z={c1.x+t*dx-s*g*dy,c1.h+t*dy+s*g*dx};if(!rel(y,z)||spec(z))continue;bool d=false;for(auto&o:zs)d|=d2(o,z)<1e-20L;if(!d)zs.push_back(z);}};
  for(int a=0;a<5;a++)for(int b=0;b<5;b++){for(int i=0;i<5;i++){add(y,U[i],{A[b],0},U[a]);for(int j=0;j<i;j++)add(y,(A[i]-A[j])*(A[i]-A[j]),{A[b],0},U[a]);}}
  vector<vector<int>> own;for(auto&z:zs){nz++;vector<int> o;bool wild=false;for(size_t i=0;i<LW.size();i++){auto&w=LW[i];if(w.R==99){wild=true;continue;}if(z.x>=w.x.l-1e-12L&&z.x<=w.x.h+1e-12L&&z.h>=w.h.l-1e-12L&&z.h<=w.h.h+1e-12L)o.push_back(i);}if(o.empty()&&!wild){miss++;if(miss<6)printf("MISS ch %d kind %d y %.6Lf %.6Lf c %.6Lg z %.6Lf %.6Lf\n",ch,kind,x,h,c,z.x,z.h);}own.push_back(o);}
  {int k=zs.size();vector<vector<char>> C(k,vector<char>(k,0));for(int i=0;i<k;i++)for(int j=0;j<i;j++)C[i][j]=C[j][i]=rel(zs[i],zs[j]);vector<int> best;for(int tr=0;tr<20;tr++){vector<int> o(k),s;iota(o.begin(),o.end(),0);for(int i=k-1;i>0;i--)swap(o[i],o[rand()%(i+1)]);for(int i:o){bool ok=true;for(int j:s)ok&=C[i][j];if(ok)s.push_back(i);}if(s.size()>best.size())best=s;}
   if(best.size()){int sz=1+best.size();MXS=max(MXS,sz);GOAL=sz-1;NCL++;CAPR=.2;int b=boundW();CAPR=0;if(b<=GOAL){NLOW++;if(NLOW<6)printf("LOW bound %d real %d ch %d kind %d y %.6Lf %.6Lf c %.6Lg\n",b,sz,ch,kind,x,h,c);}GOAL=36;candW();}}
  for(size_t i=0;i<zs.size();i++)for(size_t j=0;j<i;j++)if(rel(zs[i],zs[j])&&own[i].size()&&own[j].size()){pr++;bool ok=false;for(int a:own[i])for(int b:own[j])ok|=a!=b&&!incW(LW[a],LW[b]);bool sm=false;for(int a:own[i])for(int b:own[j])sm|=a==b;if(!ok&&!sm){bad++;if(bad<6)printf("BAD ch %d kind %d y %.6Lf %.6Lf c %.6Lg z %.6Lf %.6Lf ; %.6Lf %.6Lf\n",ch,kind,x,h,c,zs[i].x,zs[i].h,zs[j].x,zs[j].h);}}
 }
 printf("y %ld partners %ld missed %ld ; compatible couples %ld wrongly separated %ld ; real sets %ld (largest %d) bound below them %ld\n",ny,nz,miss,pr,bad,NCL,MXS,NLOW);}

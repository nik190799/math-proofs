// test of the middle part (k/ke2.h, Section 5): near seed n [chart]: random y in the charts 0, 1, 2 (plane, strips) and 5, 6 (corners), c = 1-s. All partners z by definition in long double (crossings of all pairs of curves). Every z has to be in the list of the program,
// two possible partners must not be separated, and the bound (with the caps of Lemmas 4 and 8) must not be smaller than the largest set found. SK=2, 3: damaged comparison of couples (the edge (c,c), the relations |yz|=|ya|, |za| are ignored).
#include "../k/ke2.h"
#define L LDB
#define Z ZPT
typedef long double L;struct Z{L x,h;};static L R01(){return (rand()+.5L)/(RAND_MAX+1.0L);}
static int MXS=0;static long NCL=0,NLOW=0;int main(int ac,char**v){srand(atoi(v[1]));int N=atoi(v[2]);setup(1);setenv("CQL","3000",1);if(ac>4){ifstream f(v[4]);Pt p;while(f>>p.a>>p.h>>p.r>>p.cap>>p.r1>>p.r2){if(!p.cap)p.cap=cap8(p.a,p.h,p.h,p.r);PAT.push_back(p);}}if(getenv("SK"))SABK=atoi(getenv("SK"));long ny=0,nz=0,miss=0,pr=0,bad=0;int chs=ac>3?atoi(v[3]):-1;static const D CX[7][2]={{0,.5},{0,.57735026918962576451},{0,.86602540378443864676},{.25,.43301270189221932338},{.5,.28867513459481288225},{.5,.64549722436790281420},{.5,.86602540378443864676}};
 for(int it=0;it<N;it++){static const int CHS[5]={0,1,2,5,6};int ch=chs>=0?chs:CHS[rand()%5];int kind=0;D v0=0,vv=(rand()%2)*.5;int sgn=rand()%2?1:-1;D w=.004*R01(),p0,p1,q0,q1,e1;int k7=rand()%7;if(ch>=5){v0=CX[k7][0];vv=CX[k7][1];sgn=1+rand()%4;}
  if(ch==0){p0=.02+2.4*R01();p1=p0+w;q0=.11+2*R01();q1=q0+w;e1=.01*pow(10,-1.9*R01());}else if(ch<5){p0=.11+2.2*R01();p1=p0+w;if(ch==1){q0=-9.9+19.5*R01();q1=q0+.3;e1=.01*pow(10,-1.9*R01());}else{q0=.09*R01();q1=q0+.003;e1=.02*pow(10,-1.5*R01());}}
  else if(ch==5){p0=-8+15*R01();p1=p0+.3;q0=-8+15*R01();q1=q0+.3;e1=.01*pow(10,-1.9*R01());}else{p0=-1+1.9*R01();p1=p0+.05;q0=.12*R01();q1=q0+.003;e1=.01*pow(10,-R01());}
  L p=p0+(p1-p0)*R01(),q=q0+(q1-q0)*R01(),e=e1*(.3L+.7L*R01()),s=ch==2||ch==6?e*q:e,c=1-s,x,h;if(s<5e-5L||s>.01L)continue;
  // half of the points of charts 0 and 1: an abscissa for which three edges of one couple hold together
  if(ch<2&&rand()%2){L B[5]={0,c,-c,1,-1};bool got=false;for(int tr=0;tr<500&&!got;tr++){int f[3][2];for(auto&g:f)g[0]=rand()%5,g[1]=rand()%5;if(f[0][0]==f[1][0]||f[0][0]==f[2][0]||f[1][0]==f[2][0]||f[0][1]==f[1][1]||f[0][1]==f[2][1]||f[1][1]==f[2][1])continue;
     L m[2][3];for(int i=0;i<2;i++){L a=B[f[i+1][0]],b=B[f[i+1][1]],a0=B[f[0][0]],b0=B[f[0][1]];m[i][0]=-2*(a-a0);m[i][1]=2*(b-b0);m[i][2]=-(a*a-b*b-a0*a0+b0*b0);}L D_=m[0][0]*m[1][1]-m[1][0]*m[0][1];if(fabsl(D_)<1e-12L)continue;L X=fabsl((m[0][2]*m[1][1]-m[1][2]*m[0][1])/D_);if(ch==0?X<.02L||X>2.4L||fabsl(X-.5L)<.01L:fabsl(X-vv)>9.8L*e)continue;got=true;if(ch==0)p0=X-w*R01(),p1=p0+w,p=X;else q=(X-vv)/e,q0=q-.3*R01(),q1=q0+.3;}}
  if(ch==0)x=p,h=q;else if(ch<3){L u=ch==1?q:sgn;x=vv+e*u,h=p;}
  else{L a=p,b=q;if(ch==6){L g=sgn&1?1:-1;if(sgn<3)a=g,b=p;else a=p,b=g;}x=v0+e*a;h=sqrtl(rintl(48*(L)vv*vv)/48)+e*b;}
  if(h<.11L)continue;L A[5]={0,c,-c,1,-1};boxW(ch,kind,v0,vv,p0,p1,q0,q1,e1,sgn);CAPR=0;candW();ny++;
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
   if(best.size()){int sz=1+best.size();MXS=max(MXS,sz);GOAL=sz-1;NCL++;int b=boundW();if(b<=GOAL){NLOW++;if(NLOW<6)printf("LOW bound %d real %d ch %d kind %d y %.6Lf %.6Lf c %.6Lg\n",b,sz,ch,kind,x,h,c);}GOAL=33;candW();}}
  for(size_t i=0;i<zs.size();i++)for(size_t j=0;j<i;j++)if(rel(zs[i],zs[j])&&own[i].size()&&own[j].size()){pr++;bool ok=false;for(int a:own[i])for(int b:own[j])ok|=a!=b&&!incW(LW[a],LW[b]);bool sm=false;for(int a:own[i])for(int b:own[j])sm|=a==b;if(!ok&&!sm){bad++;if(bad<6)printf("BAD ch %d kind %d y %.6Lf %.6Lf c %.6Lg z %.6Lf %.6Lf ; %.6Lf %.6Lf\n",ch,kind,x,h,c,zs[i].x,zs[i].h,zs[j].x,zs[j].h);}}
 }
 printf("y %ld partners %ld missed %ld ; compatible couples %ld wrongly separated %ld ; real sets %ld (largest %d) bound below them %ld\n",ny,nz,miss,pr,bad,NCL,MXS,NLOW);}

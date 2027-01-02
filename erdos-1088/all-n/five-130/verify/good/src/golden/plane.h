// Five points A of S on the line y=0 with two free ratios, given in a chart (s,r), 0<s<=S1, 0<r<=R1, as polynomials with integer coefficients.
// Only ratios at which distances of A that are not identically equal are different (NO ratio line). Then the good fours, good triples and their curves are symbolic.
// Bound: |S| <= 5 + (caps of the common curves: circle 20, line 6) + (classes of pairwise incompatible signed places, Lemma T), or the elimination of Lemma 10.
#pragma once
#include "aff.h"
typedef unsigned long long U; static int G=129; static int SABOTAGE=0;static double QUIT=getenv("QUIT")?atof(getenv("QUIT")):0;      // speed only: a box whose first colouring fails early is cut at once
static bool deep=false,exact=false;static int ELIMP=0;static int CAPC=0;   // CAPC: a circle about a point of A carries at most 20 points of S, a line perpendicular to l at most 6: in the elimination such a curve may be paid instead of colouring the places on it
static int elimleft=0;
static const int PI_[10][2]={{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
struct Curve{bool line;int i,j,d;Po key;};
typedef __int128 ZZ;
static ZZ zg(ZZ a,ZZ b){if(a<0)a=-a;if(b<0)b=-b;while(b){ZZ t=a%b;a=b;b=t;}return a;}
struct Fr{ZZ n=0,m=1;Fr(ZZ a=0,ZZ b=1){ZZ g=zg(a,b);if(b<0)g=-g;n=a/g;m=b/g;const ZZ T=(ZZ)1<<60;if(n>T||n<-T||m>T){puts("FRACTION");exit(1);}}bool operator==(const Fr&o)const{return n==o.n&&m==o.m;}D v()const{return (D)n/(D)m;}};
static Fr operator+(const Fr&a,const Fr&b){return Fr(a.n*b.m+b.n*a.m,a.m*b.m);} static Fr operator*(const Fr&a,const Fr&b){return Fr(a.n*b.n,a.m*b.m);} static Fr operator-(const Fr&a,const Fr&b){return a+Fr(-b.n,b.m);}
static I fI(const Fr&f){return I((D)(L)f.n)*inv(I((D)(L)f.m));}     // n,m < 2^53 is checked where it is used
static bool big(const Fr&f){const ZZ T=(ZZ)1<<20;return f.n>T||f.n<-T||f.m>T;}
static bool tooBig(const Po&p,ZZ f){for(int i=0;i<p.n;i++)for(int j=0;j<p.m;j++){ZZ x=(ZZ)p.c[i][j]*f;if(x>((ZZ)1<<50)||x<-((ZZ)1<<50))return true;}return false;}
// limit s->0 of a quotient A/B: if it is a constant f (independent of r), then A/B = f + R/(m B) with R=m A-n B divisible by a higher power of s than B
static bool limq(const Po&A,const Po&B,Fr&f,Red&R){int a=0;for(;a<B.n;a++){bool z=true;for(int j=0;j<B.m;j++)if(B.c[a][j])z=false;if(!z)break;}for(int i=0;i<a;i++)for(int j=0;j<ND;j++)if(A.c[i][j])return false;
 int j0=0;while(!B.c[a][j0])j0++;f=Fr(A.c[a][j0],B.c[a][j0]);if(big(f)||tooBig(A,f.m)||tooBig(B,f.n<0?-f.n:f.n))return false;Po r=lc((L)f.m,A,-(L)f.n,B);for(int j=0;j<ND;j++)if(r.c[a][j])return false;R=reduce(r);return true;}
struct Lim{bool ok=false;Fr x,h,Dn[5];Red rx,rh,rD[5];};
struct Place{ Lim li;Po pW,pX,pD0,pDD[5]; Red W,u[5],H,DD[5],eD[10],eL[5][10];int c1,c2;};
struct St{int p;U nz;};                                  // nz: polynomials known not to vanish in the box
struct Ev{int p;U nz,may;I iW;F u[5],Y,D[5],del[5],bi[10],xi,ze,d0[5];int rf[5];I rt;bool lim;double lo[5],hi[5];int near;unsigned tg;bool wild;};
struct Sys{ Po P[5];D S1,R1;string nm; int di[5][5],nd=0;Po d2[10];Fr L0[10];Red rL0[10];F Lr[10];Red rd2[10],rdf[11][11],rP[5][5];F Ldf[11][11],Pdf[5][5];vector<Curve>C;vector<array<int,4>>R;vector<vector<int>>RC;vector<U>FM;vector<array<int,3>>T;vector<U>TM;vector<int>TD[10];int caps=0;vector<Place>pl;
 vector<vector<int>> pairD;
 int cur(bool line,int i,int j,int d){Po k=line?P[i]+P[j]:Po();for(size_t a=0;a<C.size();a++)if(C[a].line==line&&(line?(C[a].key-k).zero():C[a].i==i&&C[a].d==d))return a;C.push_back({line,i,j,d,k});return C.size()-1;}
 bool isect(const Curve&a0,const Curve&b0,Place&p){Curve a=a0,b=b0;if(a.line&&b.line)return false;if(a.line)swap(a,b);const Po&q=P[a.i];const Po&e=d2[a.d];
  if(b.line){p.pW=cst(2);p.pX=b.key;}else{if(a.i==b.i)return false;p.pW=2*(P[b.i]-q);p.pX=e-d2[b.d]+P[b.i]*P[b.i]-q*q;}
  Po u=p.pX-q*p.pW,H=p.pW*p.pW*e-u*u;if(H.zero())return false;p.H=reduce(H);p.W=reduce(p.pW);
  for(int j=0;j<5;j++){p.u[j]=reduce(p.pX-P[j]*p.pW);Po dd=p.pW*(e+P[j]*P[j]-q*q)-2*(p.pX*(P[j]-q));if(j==0)p.pD0=dd;p.DD[j]=reduce(dd);p.pDD[j]=dd;for(int k=0;k<nd;k++)p.eL[j][k]=reduce(dd-d2[k]*p.pW);}
  for(int k=0;k<10;k++)p.eD[k]=reduce(2*p.pX-(P[PI_[k][0]]+P[PI_[k][1]])*p.pW);
  {Lim&l=p.li;l.ok=false;if(0)l.ok=limq(p.pX,p.pW,l.x,l.rx)&&limq(H,p.pW*p.pW,l.h,l.rh);for(int j=0;j<5&&l.ok;j++){Po dd=p.pW*(e+P[j]*P[j]-q*q)-2*(p.pX*(P[j]-q));l.ok=limq(dd,p.pW,l.Dn[j],l.rD[j]);}}
  return true;}
 static D val(const Red&p,D s,D r,D&a){D x=0;a=0;for(int i=0;i<p.n;i++)for(int j=0;j<p.m;j++){D t=p.c[i][j]*pow(s,i)*pow(r,j);x+=t;a+=fabs(t);}return x;}
 const Red&bitp(const Place&p,int b)const{return b<10?p.eD[b]:p.eL[(b-10)/10][(b-10)%10];}
 bool same(const Place&p,const Place&q){return (p.pX*q.pW-q.pX*p.pW).zero()&&(p.pD0*q.pW-q.pD0*p.pW).zero();}
 void build(){ // symbolic part
  for(int i=0;i<5;i++){di[i][i]=-1;for(int j=0;j<i;j++){Po z=P[i]-P[j];if(z.zero()){puts("points");exit(1);}Po q=z*z;int f=-1;for(int k=0;k<nd;k++)if((d2[k]-q).zero())f=k;if(f<0){f=nd++;d2[f]=q;rd2[f]=reduce(q);}di[i][j]=di[j][i]=f;}}
  for(int a=0;a<=nd;a++)for(int b=0;b<=nd;b++)rdf[a][b]=reduce((a<nd?d2[a]:Po())-(b<nd?d2[b]:Po()));for(int a=0;a<5;a++)for(int b=0;b<5;b++)rP[a][b]=reduce(2*(P[a]-P[b]));
  for(int k=0;k<nd;k++)if(!limq(d2[k],cst(1),L0[k],rL0[k])){puts("LIMIT");exit(1);}   // (at s=0 the points of A do not depend on r)
  for(int k=0;k<10;k++)pno[PI_[k][0]][PI_[k][1]]=pno[PI_[k][1]][PI_[k][0]]=k;
  auto pr=[&](int a,int b){for(int k=0;k<10;k++)if(PI_[k][0]==min(a,b)&&PI_[k][1]==max(a,b))return k;return -1;};
  auto mask=[&](vector<int>v){U m=0;for(size_t a=0;a<v.size();a++)for(size_t b=0;b<a;b++){m|=1ull<<pr(v[a],v[b]);for(int i:v)m|=1ull<<(10+10*i+di[v[a]][v[b]]);}return m;};
  for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int c=b+1;c<5;c++){if(di[a][b]!=di[a][c]&&di[a][b]!=di[b][c]&&di[a][c]!=di[b][c]){T.push_back({a,b,c});TM.push_back(mask({a,b,c}));}
   for(int d=c+1;d<5;d++){set<int>z{di[a][b],di[a][c],di[a][d],di[b][c],di[b][d],di[c][d]};if(z.size()==6){R.push_back({a,b,c,d});FM.push_back(mask({a,b,c,d}));}}}
  for(auto&f:R){set<int>z;for(int a:f)for(int b:f)if(a<b){z.insert(cur(true,a,b,0));for(int i:f)z.insert(cur(false,i,0,di[a][b]));}RC.push_back(vector<int>(z.begin(),z.end()));}
  if(R.empty()){puts("no good four");exit(1);}
  auto in=[&](int f,int c){return find(RC[f].begin(),RC[f].end(),c)!=RC[f].end();};
  D sx[4]={.31,.77,.13,.58},rx[4]={.41,.23,.83,.67};
  auto score=[&](const Place&p){D t=0;for(int z=0;z<4;z++){D s=s0G+2e-3*(sx[z]-.5),r=2e-3*rx[z],a;if(val(p.H,s,r,a)<0)continue;bool ok=true;for(size_t f=0;f<R.size()&&ok;f++){bool g=false;for(int b=0;b<60&&!g;b++)if(FM[f]>>b&1){const Red&q=bitp(p,b);D v=val(q,s,r,a);g=q.n==0||fabs(v)<1e-9*a;}ok=g;}t+=ok;}return t;};
  D best=1e9;for(size_t f=0;f<R.size();f++){int cp=0;D tot=0;vector<Place>v;for(int c:RC[f]){D b0=1e9;vector<Place>w;for(size_t g=0;g<R.size();g++)if(!in(g,c)){vector<Place>x;D t=0;for(int e:RC[g]){Place p;if(isect(C[c],C[e],p)){p.c1=c;p.c2=e;t+=score(p)+1e-3;x.push_back(p);}}if(t<b0)b0=t,w.swap(x);}
     if(b0>1e8){cp+=C[c].line?6:20;continue;}tot+=b0;for(auto&p:w){bool dup=false;for(auto&q:v)if(same(p,q)){dup=true;break;}if(!dup)v.push_back(p);}}
   if(tot/2+cp*10<best)best=tot/2+cp*10,pl=v,caps=cp;}
 }
 Box B;vector<Ev>E;I L2v[10];F Ld[10];int lastb=0;long tests=0;int nEv=0;vector<vector<pair<int,int>>>cls;
 bool nonzero(Ev&e,int b){U m=1ull<<b;if(e.nz&m)return true;if(e.may&m)return false;const Red&p=bitp(pl[e.p],b);bool z=p.n==0||z0(ev(p,B));if(z)e.may|=m;else e.nz|=m;return !z;}
 bool allnz(Ev&e,U m){m&=~e.nz;if(m&e.may)return false;while(m){int b=__builtin_ctzll(m);m&=m-1;if(!nonzero(e,b))return false;}return true;}
 // |yz|^2-|z P_i|^2 = |y P_i|^2 - 2 (y-P_i).(z-P_i): may it vanish? (keeps the small factor when y is close to P_i)
 bool near0(const Ev&y,const Ev&z,int i,bool same){F q=addF(mulF(y.u[i],z.u[i]),mulF(y.Y,z.Y),same?1:-1,B);q.v=q.v*I(2);return ovF(y.D[i],q,B);}
 int dd(int a,int b)const{return a==b?nd:di[a][b];}
 bool nz3(const F&a,const F&b,const F&c){F q=addF(b,c,1,B);q.v=-q.v;return !ovF(a,q,B);}      // a+b+c is not 0
 static F mulS(F a){a.v=sq(a.v);a.a*=2;a.b*=2;return a;} int pno[5][5];
 static F negF(F a){a.v=-a.v;return a;}
 // |y P_a| = |z P_b| possible? |y P_a|^2 = L(rf)+del
 bool cross1(const Ev&y,const Ev&z,int a,int b){if(y.hi[a]<z.lo[b]||z.hi[b]<y.lo[a])return false;return ovF(y.D[a],z.D[b],B)&&!nz3(Ldf[y.rf[a]][z.rf[b]],y.del[a],negF(z.del[b]))&&!(y.lim&&z.lim&&pl[y.p].li.Dn[a]==pl[z.p].li.Dn[b]&&!ovF(y.d0[a],z.d0[b],B));}
 // exact=true (boxes at s=0 or r=0): also the polynomial DD_a(y) W(z) - DD_b(z) W(y) itself, common powers of s and r divided out
 bool cross(const Ev&y,const Ev&z,int a,int b){if(!cross1(y,z,a,b))return false;if(!exact)return true;const Place&p=pl[y.p],&q=pl[z.p];Red t=reduce(p.pDD[a]*q.pW-q.pDD[b]*p.pW);return t.n==0||z0(ev(t,B));}
 F eta(const Ev&y,const Ev&z,int i,bool same){F q=addF(mulF(y.u[i],z.u[i]),mulF(y.Y,z.Y),same?1:-1,B);q.v=q.v*I(2);return addF(y.D[i],q,-1,B);}   // |yz|^2-|z P_i|^2
 F bis(const Ev&z,int j,int i){int k=pno[j][i];F f=mulF(Pdf[j][i],z.bi[k]);f.v=f.v*I(-.5);return f;}       // |z P_j|^2-|z P_i|^2
 struct Eps{bool have=false;F et,re;int j,rf;};       // |yz|^2 = |z P_j|^2+et = L(rf)+re, j nearest to y
 void mk(Eps&q,const Ev&y,const Ev&z,bool same){if(q.have)return;q.have=true;q.j=y.near;q.et=eta(y,z,q.j,same);q.rf=z.rf[q.j];q.re=addF(q.et,z.del[q.j],1,B);}
 // both places have a limit for s->0: e0 = (x-x')^2+h+h' -+ 2 sqrt(h h'), decided exactly; |yz|^2 = e0 + re
 struct LE{int st=0;Fr c,g;F re;};
 void mkl(LE&q,const Ev&y,const Ev&z,bool same){ const Lim&l=pl[y.p].li,&k=pl[z.p].li;Fr dx=l.x-k.x;q.c=dx*dx+l.h+k.h;q.g=Fr(4)*l.h*k.h;q.st=1;bool eqh=l.h==k.h;I g0=same?(eqh?I(0):y.rt-z.rt):y.rt+z.rt;
  F a=addF(y.xi,z.xi,-1,B),b=addF(y.ze,z.ze,same?-1:1,B),c=a,d=b;c.v=c.v*(fI(dx)*I(2));d.v=d.v*(g0*I(2));q.re=addF(addF(c,mulS(a),1,B),addF(d,mulS(b),1,B),1,B);}
 bool eq0(const LE&q,const Fr&E,bool same){Fr t=q.c-E;return t*t==q.g&&(same?t.n>=0:t.n<=0);}       // e0=E exactly (e0 = c - sqrt(g) on the same side, c + sqrt(g) on different sides)
 bool incomp(const Ev&y,const Ev&z,bool same){ LE le;bool ll=y.lim&&z.lim;auto lz=[&](const Fr&E,const F&r)->bool{if(!ll)return false;if(!le.st)mkl(le,y,z,same);return eq0(le,E,same)&&!ovF(le.re,r,B);};      // true: |yz|^2 is surely not E+r
 unsigned t=y.tg&z.tg;if(!t)return false;signed char cr[5][5];memset(cr,-1,sizeof cr);
  int j=y.near;F e;bool he=false;auto mke=[&]{he=true;F dx=addF(y.u[j],z.u[j],-1,B),dy=addF(y.Y,z.Y,same?-1:1,B);e=addF(mulS(dx),mulS(dy),1,B);};Eps q1,q2;
  signed char ed[10],ey[5],ez[5];memset(ed,-1,10);memset(ey,-1,5);memset(ez,-1,5);auto mirror=[&]{return !same&&ovF(y.u[j],z.u[j],B)&&ovF(y.Y,z.Y,B);};unsigned cap=31;
  auto eL=[&](int d)->bool{if(!ovF(e,Ld[d],B))return false;mk(q1,y,z,same);if(!ovF(q1.re,Ldf[d][q1.rf],B))return false;mk(q2,z,y,same);return ovF(q2.re,Ldf[d][q2.rf],B)&&!lz(L0[d],Lr[d]);};
  // may |yz| = |z P_i| ? qy: anchor near y, qz: anchor near z
  auto eD=[&](const Ev&y,const Ev&z,Eps&qy,Eps&qz,int i)->bool{if(!ovF(e,z.D[i],B)||!near0(y,z,i,same))return false;mk(qy,y,z,same);if(qy.j!=i&&!ovF(qy.et,bis(z,i,qy.j),B))return false;
    mk(qz,z,y,same);return !nz3(Ldf[qz.rf][z.rf[i]],qz.re,negF(z.del[i]))&&!lz(pl[z.p].li.Dn[i],z.d0[i]);};
  while(t){int k=__builtin_ctz(t);t&=t-1;auto&v=T[k];bool ok=true;unsigned m=0;
   for(int a=0;a<3&&ok;a++)for(int b=0;b<3;b++){auto&c=cr[v[a]][v[b]];if(c<0)c=cross(y,z,v[a],v[b]);if(c){if(a==b)m|=1u<<v[a];else{ok=false;break;}}}
   if(!ok)continue;
   if(!he)mke();
   for(int a=0;a<3&&ok&&SABOTAGE!=1;a++){int i=v[a],d=di[v[a]][v[(a+1)%3]];if(ed[d]<0)ed[d]=eL(d);if(ed[d]){ok=false;break;}if(ey[i]<0)ey[i]=eD(z,y,q2,q1,i);if(ey[i]){ok=false;break;}if(ez[i]<0)ez[i]=eD(y,z,q1,q2,i);if(ez[i])ok=false;}
   if(!ok)continue;if(!m||SABOTAGE==2)return true;cap&=m;if(!cap&&!mirror())return true;}
  return false;}
 // returns the bound for |S| (999: not proved); out: the items that are still possible, for the children
 int test(const vector<St>&in,vector<St>&out){ tests++;out.clear();E.clear();cls.clear();int wild=0;
  for(auto&x:in){Ev e;e.p=x.p;e.nz=x.nz;e.may=0;const Place&p=pl[x.p];I h=ev(p.H,B);if(neg(h))continue;bool ok=true;for(U m:FM)if(allnz(e,m)){ok=false;break;}if(!ok)continue;
   if(SABOTAGE==3&&x.p%7==0)continue;
   out.push_back({x.p,e.nz});I w=ev(p.W,B);e.wild=z0(w);if(e.wild){wild++;E.push_back(e);continue;}
   e.iW=inv(w);e.Y={sqr(h),p.H.a,p.H.b};I iw=pos(w)?e.iW:-e.iW;e.Y.v=e.Y.v*iw;e.Y.a-=2*p.W.a;e.Y.b-=2*p.W.b;E.push_back(e);}
  for(size_t i=0;i<out.size();i++)out[i].nz=E[i].nz;
  int al=G-5-caps-2*wild;int n=E.size();lastb=999;if(al<0)return 999;if(2*(n-wild)<=al)return lastb=5+caps+2*n;
  if(n>900)return 999;
  for(int k=0;k<nd;k++)Ld[k]={ev(rd2[k],B),2*rd2[k].a,2*rd2[k].b};
  auto evF=[&](const Red&q){return q.n?F{ev(q,B),2*q.a,2*q.b}:F{I(0),0,0};};for(int a=0;a<=nd;a++)for(int b=0;b<=nd;b++)Ldf[a][b]=evF(rdf[a][b]);for(int a=0;a<nd;a++){Lr[a]=evF(rL0[a]);Lr[a].v=Lr[a].v*inv(I((D)(L)L0[a].m));}for(int a=0;a<5;a++)for(int b=0;b<5;b++)Pdf[a][b]=evF(rP[a][b]);
  D ls=log((B.s0+B.s1)/2)/2,lr=log((B.r0+B.r1)/2)/2;
  for(size_t q=0;q<E.size();q++){Ev&e=E[q];if(e.wild)continue;const Place&p=pl[e.p];D bs=1e300;e.near=0;for(int j=0;j<5;j++){e.u[j]=p.u[j].n?F{ev(p.u[j],B)*e.iW,2*(p.u[j].a-p.W.a),2*(p.u[j].b-p.W.b)}:F{I(0),0,0};e.D[j]={ev(p.DD[j],B)*e.iW,2*(p.DD[j].a-p.W.a),2*(p.DD[j].b-p.W.b)};
     D v=log(max(fabs(e.D[j].v.c),1e-30))+e.D[j].a*ls+e.D[j].b*lr;if(v<bs)bs=v,e.near=j;}
   for(int j=0;j<5;j++){const F&f=e.D[j];auto pw=[](const I*S,D x0,int a,D&l,D&h){if(a==0){l=h=1;return;}const I&q=S[abs(a)];D L=max(q.l,0.),H=q.h;if(x0<=0)L=0;if(a>0){l=L;h=H;}else{l=dn(1/H);h=L>0?up(1/L):1e300;}};   // plain range of |y P_j|^2
     D a,b,c,d;pw(B.S,B.s0,f.a,a,b);pw(B.R,B.r0,f.b,c,d);e.lo[j]=max(f.v.l,0.)*a*c*(1-1e-14);D H=max(f.v.h,0.);e.hi[j]=H==0?0:(b>=1e300||d>=1e300)?1e308:H*b*d*(1+1e-14)+1e-300;}
   auto mg=[&](const F&f){return log(max(max(fabs(f.v.l),fabs(f.v.h)),1e-30))+f.a*ls+f.b*lr;};auto evW=[&](const Red&q){return q.n?F{ev(q,B)*e.iW,2*(q.a-p.W.a),2*(q.b-p.W.b)}:F{I(0),0,0};};
   for(int a=0;a<5;a++){e.rf[a]=nd;e.del[a]=e.D[a];D m=mg(e.D[a]);for(int d=0;d<nd;d++){const Red&q=p.eL[a][d];if(q.n==0){e.rf[a]=d;e.del[a]=F{I(0),0,0};break;}F f=evW(q);D w=mg(f);if(w<m)m=w,e.rf[a]=d,e.del[a]=f;}}   // |y P_a|^2 = L(rf)+del
   for(int k=0;k<10;k++)e.bi[k]=evW(p.eD[k]);
   e.lim=p.li.ok;if(e.lim){const Lim&l=p.li;auto dv=[&](F f,const Fr&q){f.v=f.v*inv(I((D)(L)q.m));return f;};e.xi=dv(evW(l.rx),l.x);for(int a=0;a<5;a++)e.d0[a]=dv(evW(l.rD[a]),l.Dn[a]);
    if(l.h.n<0)e.lim=false;else if(l.h.n==0){e.rt=I(0);e.ze=e.Y;}else{e.rt=sqr(fI(l.h));F f=l.rh.n?F{ev(l.rh,B)*sq(e.iW),2*(l.rh.a-2*p.W.a),2*(l.rh.b-2*p.W.b)}:F{I(0),0,0};f=dv(f,l.h);I yy=liftF(e.Y,min(e.Y.a,0),min(e.Y.b,0),B);if(e.Y.a<0||e.Y.b<0)e.lim=false;else{f.v=f.v*inv(yy+e.rt);e.ze=f;}}}
   e.tg=0;for(size_t k=0;k<T.size();k++)if(allnz(e,TM[k]))e.tg|=1u<<k;out[q].nz=e.nz;}
  int cap=(int)(1.6*2*(n-wild)/max(al,1))+2;
  int soft=al;for(int att=0;att<2;att++,cap*=3){if(att&&deep)soft=(int)(al*1.3);cls.clear();bool fail=false;int lq=0;for(int q=0;q<n&&!fail;q++)if(!E[q].wild)for(int sd=0;sd<2&&!fail;sd++){bool put=false;lq=q;int tr=0;
     for(size_t c=0;c<cls.size()&&!put;c++){auto&K=cls[c];if((int)K.size()>=cap)continue;if(!att&&++tr>15)break;bool ok=true;for(auto&k:K)if(!incomp(E[k.first],E[q],k.second==sd)){ok=false;break;}if(ok){K.push_back({q,sd});put=true;}}
     if(!put){cls.push_back({{q,sd}});if((int)cls.size()>soft)fail=true;}}
   if(!fail&&(int)cls.size()<=al)return lastb=5+caps+2*wild+cls.size();if(!ELIMP&&fail&&(att||lq<QUIT*n))return 999;if(!deep&&att)return 999;}
  if(deep){ // whole graph, first fit in the order of the degrees, then rounds in which whole classes are taken in another order
   vector<pair<int,int>>it;for(int q=0;q<n;q++)if(!E[q].wild)it.push_back({q,0}),it.push_back({q,1});int m=it.size();typedef bitset<1800> S;static vector<S>g;g.assign(m,S());for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(!incomp(E[it[j].first],E[it[i].first],it[i].second==it[j].second))g[i].set(j),g[j].set(i);
   vector<int>o(m);iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return g[a].count()>g[b].count();});mt19937 rg(1);
   for(int rd=0;rd<40;rd++){vector<S>c;vector<vector<int>>mem;for(int i:o){size_t q=0;for(;q<c.size();q++)if((c[q]&g[i]).none())break;if(q==c.size())c.push_back(S()),mem.push_back({});c[q].set(i);mem[q].push_back(i);}
    if((int)c.size()<=al)return lastb=5+caps+2*wild+c.size();if(ELIMP&&rd>=3)break;if(!ELIMP&&(int)c.size()>al*1.35)break;if(rd%2)shuffle(mem.begin(),mem.end(),rg);else reverse(mem.begin(),mem.end());o.clear();for(auto&x:mem)for(int i:x)o.push_back(i);}
   if(ELIMP){ // S off the common curves is a clique of g: a place whose neighbours have few colours is not in S; repeat. If all places go: |S|<=5+caps+2 wild+al at most
    S A;for(int i=0;i<m;i++)A.set(i);auto col=[&](const S&N,int goal)->int{int cn=N.count();if(cn<=goal)return cn;vector<pair<int,int>>d;for(int i=0;i<m;i++)if(N[i])d.push_back({-(int)(g[i]&N).count(),i});sort(d.begin(),d.end());vector<int>v;for(auto&x:d)v.push_back(x.second);int bst=9999;
      for(int rd=0;rd<4;rd++){vector<S>c;vector<vector<int>>mem;for(int i:v){size_t q=0;for(;q<c.size();q++)if((c[q]&g[i]).none())break;if(q==c.size())c.push_back(S()),mem.push_back({});c[q].set(i);mem[q].push_back(i);}bst=min(bst,(int)c.size());if(bst<=goal||bst>goal+10)return bst;if(rd%2)shuffle(mem.begin(),mem.end(),rg);else reverse(mem.begin(),mem.end());v.clear();for(auto&x:mem)for(int i:x)v.push_back(i);}return bst;};
    vector<S> ON;vector<int> cpn;if(CAPC){auto add=[&](int b,int cp){S x;for(int i=0;i<m;i++)if(bitp(pl[E[it[i].first].p],b).n==0)x.set(i);if((int)x.count()>cp){ON.push_back(x);cpn.push_back(cp);}};
      for(int i=0;i<5;i++)for(int d=0;d<nd;d++){int na=0;for(int t=0;t<5;t++)na+=t!=i&&di[i][t]==d;add(10+10*i+d,20-na+(SABOTAGE==4?-15:0));}for(int k=0;k<10;k++)add(k,6);}
    // sets left after paying some curves: (set, colours still allowed)
    auto pays=[&](const S&N,int goal)->vector<pair<S,int>>{vector<pair<S,int>> o{{N,goal}};if(!CAPC)return o;vector<pair<int,int>>d;for(size_t c=0;c<ON.size();c++){int q=(N&ON[c]).count();if(q>cpn[c])d.push_back({cpn[c]-q,(int)c});}sort(d.begin(),d.end());S M=N;int gl=goal;for(auto&x:d){int c=x.second;S u=M&ON[c];if((int)u.count()<=cpn[c]||col(u,cpn[c])<=cpn[c])continue;gl-=cpn[c];if(gl<0)break;M&=~ON[c];o.push_back({M,gl});}return o;};
    auto col0=col;auto colc=[&](const S&N,int goal){for(auto&q:pays(N,goal)){int c=col0(q.first,q.second);if(c<=q.second)return min(goal,c+goal-q.second);}return goal+1;};
    while(1){int rem=0;vector<pair<int,int>>d;for(int i=0;i<m;i++)if(A[i])d.push_back({(int)(g[i]&A).count(),i});sort(d.begin(),d.end());for(auto&x:d)if(colc(g[x.second]&A,al-1)<=al-1){A.reset(x.second);rem++;}elimleft=A.count();if(!elimleft||colc(A,al)<=al)return lastb=5+caps+2*wild+al;if(rem)continue;
     // extra point h=x: triples {a,b,h}, a,b in A, plain affine intervals
     if(ELIMP==2){static vector<I> px,py;static vector<array<I,5>> pd;px.assign(n,I());py.assign(n,I());pd.assign(n,{});I AX[5],AD[5][5];auto pl0=[&](const Po&p){Red q=reduce(p);return q.n?liftF(F{ev(q,B),2*q.a,2*q.b},0,0,B):I(0);};for(int a=0;a<5;a++)AX[a]=pl0(P[a]);for(int a=0;a<5;a++)for(int b=0;b<5;b++)AD[a][b]=a==b?I(0):sq(pl0(P[a]-P[b]));
      auto wide=[]{I z;z.l=-1e140;z.h=1e140;z.r=1e140;return z;};auto lf=[&](const F&f){return f.a<0||f.b<0?wide():liftF(f,0,0,B);};
      for(int q=0;q<n;q++)if(!E[q].wild){for(int j=0;j<5;j++)pd[q][j]=lf(E[q].D[j]);px[q]=lf(E[q].u[0])+AX[0];py[q]=lf(E[q].Y);}      // a place without a finite range is never separated here
      for(auto&x:d){int v=x.second;if(!A[v])continue;S N=g[v]&A;int h=it[v].first,hs=it[v].second;vector<int>vs;for(int i=0;i<m;i++)if(N[i])vs.push_back(i);auto dis=[&](int i,int j){int p=it[i].first,q=it[j].first;return sq(px[p]-px[q])+sq(it[i].second==it[j].second?py[p]-py[q]:py[p]+py[q]);};
        vector<I> dh(m,I());vector<unsigned> ok(m,0);int pa[10],pb[10];bool ba[10];for(int k=0;k<10;k++){int a=pa[k]=PI_[k][0],b=pb[k]=PI_[k][1];ba[k]=!ov(AD[a][b],pd[h][a])&&!ov(AD[a][b],pd[h][b])&&!ov(pd[h][a],pd[h][b]);}
        for(int i:vs){dh[i]=dis(i,v);auto&z=pd[it[i].first];for(int k=0;k<10;k++)if(ba[k]){int a=pa[k],b=pb[k];const I o[3]={AD[a][b],pd[h][a],pd[h][b]},w[3]={z[a],z[b],dh[i]};bool gd=!ov(w[0],w[1])&&!ov(w[0],w[2])&&!ov(w[1],w[2]);for(int e=0;e<3&&gd;e++)for(int f=0;f<3&&gd;f++)gd=!ov(w[e],o[f]);if(gd)ok[i]|=1u<<k;}}
        auto extra=[&](int i,int j){unsigned q=ok[i]&ok[j];if(!q||ov(dh[i],dh[j]))return false;auto&z=pd[it[i].first];auto&w=pd[it[j].first];I e=dis(i,j);if(ov(e,dh[i])||ov(e,dh[j]))return false;for(;q;q&=q-1){int k=__builtin_ctz(q),a=pa[k],b=pb[k];if(ov(z[a],w[a])||ov(z[b],w[b])||ov(z[a],w[b])||ov(z[b],w[a])||ov(z[a],dh[j])||ov(z[b],dh[j])||ov(dh[i],w[a])||ov(dh[i],w[b])||ov(e,z[a])||ov(e,z[b])||ov(e,w[a])||ov(e,w[b])||ov(e,AD[a][b])||ov(e,pd[h][a])||ov(e,pd[h][b]))continue;return true;}return false;};
        bool fine=false;for(auto&pq:pays(N,al-1)){const S&N1=pq.first;int go1=pq.second;if(!N1.any()){fine=true;break;}if(go1<1)break;
        vector<S>c;fine=true;for(int i:vs)if(N1[i]){size_t q=0;for(;q<c.size();q++){S r=c[q]&g[i];bool gd=true;for(int j=r._Find_first();j<m&&gd;j=r._Find_next(j))gd=extra(i,j);if(gd)break;}if(q==c.size()){c.push_back(S());if((int)c.size()>go1){fine=false;break;}}c[q].set(i);}
        if(!fine&&go1>0){ // second level: elimination inside the neighbours of h, conflict graph thinned by the extra triples
          vector<S> H(m,S());for(size_t x=0;x<vs.size();x++)for(size_t y=0;y<x;y++)if(g[vs[x]][vs[y]]&&!extra(vs[x],vs[y]))H[vs[x]].set(vs[y]),H[vs[y]].set(vs[x]);S M=N1;int go=go1;
          auto cl2=[&](const S&Q,int gl){int cn=Q.count();if(cn<=gl)return true;vector<pair<int,int>>o;for(int i:vs)if(Q[i])o.push_back({-(int)(H[i]&Q).count(),i});sort(o.begin(),o.end());vector<S>cc;for(auto&z:o){size_t q=0;for(;q<cc.size();q++)if((cc[q]&H[z.second]).none())break;if(q==cc.size()){if((int)q>=gl)return false;cc.push_back(S());}cc[q].set(z.second);}return true;};
          while(1){if(cl2(M,go)){fine=true;break;}int rm=0;vector<pair<int,int>>o;for(int i:vs)if(M[i])o.push_back({(int)(H[i]&M).count(),i});sort(o.begin(),o.end());for(auto&z:o)if(cl2(H[z.second]&M,go-1))M.reset(z.second),rm++;if(!rm)break;}}
        if(fine)break;}
        if(fine)A.reset(v),rem++;}
      elimleft=A.count();if(!elimleft||colc(A,al)<=al)return lastb=5+caps+2*wild+al;}
     if(!rem){if(getenv("DG")){printf("al %d caps %d wild %d col %d; paid curves %zu:",al,caps,wild,col0(A,al),ON.size());for(auto&q:pays(A,al))printf(" (%d left, budget %d, col %d)",(int)q.first.count(),q.second,col0(q.first,1));puts("");for(size_t c=0;c<ON.size();c++)printf(" c%zu cap%d has %d own col %d\n",c,cpn[c],(int)(A&ON[c]).count(),col0(A&ON[c],1));}break;}}}}
  return 999;}
};
static Po po(L c,L s=0,L r=0,L sr=0){Po o;o.c[0][0]=c;o.c[1][0]=s;o.c[0][1]=r;o.c[1][1]=sr;trim(o);return o;}
static vector<Sys> atlas(const char*fn){vector<Sys>v;ifstream f(fn);string l;while(getline(f,l)){stringstream q(l);Sys x;q>>x.nm;for(int i=0;i<5;i++){L a,b,c;q>>a>>b>>c;x.P[i]=po(a,b,0,c);}x.S1=x.R1=1;v.push_back(x);}return v;}

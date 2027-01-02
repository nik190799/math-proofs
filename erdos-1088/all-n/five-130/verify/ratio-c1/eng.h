// One ratio line + one mirrored pair p,p' on a curve of the first good four of A. Places, classes, couples (Lemma 2 of L5R); arithmetic from aff.h.
// Unit = [SMIN,UMAX]: edge . curve . N . i . j (SMIN, UMAX: only s>=SMIN and |u|<=UMAX are covered) ; parameters s in (0,1] (position on the half edge), u: circle p = c + rho (2u/(1+u^2), (1-u^2)/(1+u^2)), -1<u<1; bisector: height y = W (1+u)/(1-u), W = largest distance of A, -1<u<1.
#include "aff.h"
static inline bool isc(const I&a){return a.l==a.h;}
static inline I meet(const I&a,const I&b){ I o=(a.h-a.l<=b.h-b.l)?a:b; o.cut(max(a.l,b.l),min(a.h,b.h)); return o;}
struct P{I x,y;};
struct Crv{int t,i,j,k;}; // t=0 bisector ij ; t=1 circle centre i radius |jk|
int NB; P B[12]; I L2[12][12]; int LF[12][3]; int NAx; // linear forms of axis points
struct It{P y; I d[12]; unsigned long long eq; /*pair i<j possibly equal*/ unsigned long long eqL[12]; };
static int pid[12][12];
long statItems=0,statBox=0; int CAP=129;
// GEN=1: p lies on NO second special curve: distances of B=A+p+p' that are not identically equal on (ratio line, curve) are assumed different ("generic stratum"); the excluded strata are one-parameter
// families (p at the crossings of two special curves) and must be treated on their own. Identities are read off at one generic point: values that differ there are not identically equal; values that agree
// up to 1e-9 are treated as identically equal, which is the weaker assumption.
static bool GEN=false; static int gc[12][12]; static double gx[12],gy[12];

// EXACT identities on (ratio line, curve): all quantities are rational functions of (s,u) with small integer coefficients; numerators have degree < NS_ in s and < NU_ in u and are below 2^61 in absolute value on the grid,
// so an identity holds iff it holds modulo P61 at all grid nodes.
typedef unsigned long long u64; static const u64 P61=(1ull<<61)-1; static const int NS_=5,NU_=11;
static u64 mm(u64 a,u64 b){return (unsigned __int128)a*b%P61;} static u64 ad(u64 a,u64 b){u64 c=a+b;return c>=P61?c-P61:c;} static u64 sb(u64 a,u64 b){return a>=b?a-b:a+P61-b;} static u64 fi(L x){return x>=0?(u64)x:P61-(u64)(-x);}
static u64 iv_(u64 a){u64 r=1,e=P61-2;while(e){if(e&1)r=mm(r,a);a=mm(a,a);e>>=1;}return r;}
static const L*GSR=0;   // coefficients of s*r when A has two ratios
static u64 GX[5*NS_*NU_][7],GY[5*NS_*NU_][7]; static bool lsame[7][7][7][7]; static int rep[64][2],ngc=0;
static void gensample(const L*c,const L*d,int t,int ci,int cj,int ck,L W){ int N=0; for(int r=0;r<(GSR?5:1);r++)for(int a=0;a<NS_;a++)for(int b=0;b<NU_;b++,N++){u64 s=a+2,u=b+2;for(int i=0;i<5;i++)GX[N][i]=ad(ad(fi(c[i]),mm(fi(d[i]),s)),GSR?mm(fi(GSR[i]),s*(r+3)):0),GY[N][i]=0;
   if(t==1){u64 R=sb(GX[N][cj],GX[N][ck]),q=iv_(1+u*u);GX[N][5]=ad(GX[N][ci],mm(R,mm(2*u,q)));GY[N][5]=mm(R,mm(fi(1-(L)(u*u)),q));}else{GX[N][5]=mm(ad(GX[N][ci],GX[N][cj]),iv_(2));GY[N][5]=mm(mm(fi(W),1+u),iv_(fi(1-(L)u)));}GX[N][6]=GX[N][5];GY[N][6]=sb(0,GY[N][5]);}
  vector<vector<u64>>v;for(int i=0;i<7;i++)for(int j=0;j<7;j++){vector<u64>w(N);for(int n=0;n<N;n++){u64 x=sb(GX[n][i],GX[n][j]),y=sb(GY[n][i],GY[n][j]);w[n]=ad(mm(x,x),mm(y,y));}int f=find(v.begin(),v.end(),w)-v.begin();if(f==(int)v.size())v.push_back(w);gc[i][j]=f;}ngc=v.size();
  for(int f=0;f<ngc;f++){rep[f][0]=-1;for(int j=0;j<7&&rep[f][0]<0;j++)for(int i=0;i<j;i++)if(gc[i][j]==f){rep[f][0]=i;rep[f][1]=j;break;}}
  for(int i=0;i<7;i++)for(int j=0;j<7;j++)for(int k=0;k<7;k++)for(int l=0;l<7;l++){bool z=i!=j&&k!=l;for(int n=0;n<N&&z;n++){u64 a=sb(GX[n][j],GX[n][i]),b=sb(GY[n][j],GY[n][i]),e=sb(GX[n][l],GX[n][k]),f=sb(GY[n][l],GY[n][k]);if(sb(mm(a,f),mm(b,e)))z=false;
     u64 mx=sb(ad(GX[n][k],GX[n][l]),ad(GX[n][i],GX[n][j])),my=sb(ad(GY[n][k],GY[n][l]),ad(GY[n][i],GY[n][j]));if(ad(mm(mx,a),mm(my,b)))z=false;}lsame[i][j][k][l]=z;}}
struct Four{int v[4];}; vector<Four> F;
static bool goodset(int*v){ if(GEN){int L[6],c=0;for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)L[c++]=gc[v[a]][v[b]];for(int a=0;a<6;a++)for(int b=0;b<a;b++)if(L[a]==L[b])return false;return true;} I L[6];int c=0; for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)L[c++]=L2[v[a]][v[b]];
  for(int a=0;a<6;a++){if(L[a].l<=0)return false;for(int b=a+1;b<6;b++)if(ov(L[a],L[b]))return false;}return true;}
static bool REP=false;
static int crvof(const Four&f,Crv*o){int c=0;for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)o[c++]={0,f.v[a],f.v[b],0};
  for(int i=0;i<4;i++)for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){int r0[2]={f.v[a],f.v[b]};const int*r=REP?rep[gc[f.v[a]][f.v[b]]]:r0;o[c++]={1,f.v[i],r[0],r[1]};}return c;}
struct Ln{I a,b,c;}; // a x+b y=c
static Ln bis(int i,int j){I dx=B[j].x-B[i].x,dy=B[j].y-B[i].y; I c=(sq(B[j].x)-sq(B[i].x)+sq(B[j].y)-sq(B[i].y))*I(.5);
  // c via product for less width
  I c2=(dx*(B[j].x+B[i].x)+dy*(B[j].y+B[i].y))*I(.5); return {dx,dy,meet(c,c2)};}
static bool possSame(const Crv&c,const Crv&d){
  if(c.t!=d.t)return false;if(c.t==1)return c.i==d.i&&gc[c.j][c.k]==gc[d.j][d.k];return lsame[c.i][c.j][d.i][d.j];}
// intersection; returns number of boxes, -1 if unlocalised
static bool axisTangent(const Crv&c,const Crv&d){ // both symmetric about l and identically through a common axis point
  auto sym=[&](const Crv&u){return u.i<NAx&&u.j<NAx&&(u.t==0||u.k<NAx);}; if(!sym(c)||!sym(d))return false;
  int X[2][2][3];int n[2];const Crv*w[2]={&c,&d};
  for(int e=0;e<2;e++){const Crv&u=*w[e]; if(u.t==0){n[e]=1;for(int z=0;z<3;z++)X[e][0][z]=LF[u.i][z]+LF[u.j][z];}
    else{n[e]=2;for(int z=0;z<3;z++){int r=LF[u.j][z]-LF[u.k][z];X[e][0][z]=2*(LF[u.i][z]+r);X[e][1][z]=2*(LF[u.i][z]-r);}}}
  for(int a=0;a<n[0];a++)for(int b=0;b<n[1];b++)if(!memcmp(X[0][a],X[1][b],sizeof X[0][a]))return true; return false;}
static bool onC(const Crv&c,int b){return c.t==1?gc[c.i][b]==gc[c.j][c.k]:gc[c.i][b]==gc[c.j][b];}
static int isect(const Crv&c,const Crv&d,P*o){ if(axisTangent(c,d))return 0;
  int bp[7],nb=0;for(int b=0;b<NB;b++)if(onC(c,b)&&onC(d,b))bp[nb++]=b;
  if(nb>=2||(nb==1&&c.t==0&&d.t==0))return 0;      // all common points are points of B
  if(nb==1){ const Crv&k=c.t?c:d,&e=c.t?d:c;P m=B[k.i],n;if(e.t){n.x=B[e.i].x-m.x;n.y=B[e.i].y-m.y;}else{n.x=B[e.j].x-B[e.i].x;n.y=B[e.j].y-B[e.i].y;}   // the other common point: reflection of the base point in the line m + R n
    I n2=sq(n.x)+sq(n.y);if(n2.l<=0)return -1;I wx=B[bp[0]].x-m.x,wy=B[bp[0]].y-m.y;I in=inv(n2);I cr=(n.x*wy-n.y*wx)*in*I(2);o[0]={B[bp[0]].x+n.y*cr,B[bp[0]].y-n.x*cr};return 1;}
  if(c.t==0&&d.t==0){Ln p=bis(c.i,c.j),q=bis(d.i,d.j);I D=p.a*q.b-p.b*q.a; if(D.l==0&&D.h==0)return 0; if(z0(D))return -1;I r=inv(D);
    o[0]={(p.c*q.b-p.b*q.c)*r,(p.a*q.c-p.c*q.a)*r};return 1;}
  Ln l; Crv k=c; if(c.t==0){l=bis(c.i,c.j);k=d;} else if(d.t==0)l=bis(d.i,d.j);
  else { if(c.i==d.i)return 0; const P&u=B[c.i],&v=B[d.i]; // |y-u|^2=r, |y-v|^2=s : 2(v-u).y = r-s+|v|^2-|u|^2
    l.a=(v.x-u.x);l.b=(v.y-u.y);l.c=(L2[c.j][c.k]-L2[d.j][d.k]+(v.x-u.x)*(v.x+u.x)+(v.y-u.y)*(v.y+u.y))*I(.5);}
  I n2=sq(l.a)+sq(l.b); if(n2.l<=0)return -1;
  const P&m=B[k.i]; I r2=L2[k.j][k.k];
  I tt=(l.c-l.a*m.x-l.b*m.y), in=inv(n2); // foot = m + (tt/n2) n
  if(c.t==1&&d.t==1){ const P&u=B[c.i],&v=B[d.i]; tt=meet(tt,(L2[c.j][c.k]-L2[d.j][d.k]+n2)*I(.5)); }
  I h2=r2*in-sq(tt*in); if(h2.h<0)return 0; I h=sqr(h2); I t=tt*in;
  I bx=m.x+t*l.a,by=m.y+t*l.b; o[0]={bx-h*l.b,by+h*l.a};o[1]={bx+h*l.b,by-h*l.a};return 2;}
static bool fill(It&q){ for(int i=0;i<NB;i++){q.d[i]=sq(q.y.x-B[i].x)+sq(q.y.y-B[i].y);if(q.d[i].h<1e-300)return false;}
  q.eq=0;for(int i=0;i<NB;i++)for(int j=i+1;j<NB;j++)if(ov(q.d[i],q.d[j])){Ln p=bis(i,j); if(ov(p.a*q.y.x+p.b*q.y.y,p.c))q.eq|=1ull<<pid[i][j];}
  for(int i=0;i<NB;i++){q.eqL[i]=0;for(int a=0;a<NB;a++)for(int b=a+1;b<NB;b++)if(ov(q.d[i],L2[a][b]))q.eqL[i]|=1ull<<pid[a][b];}
  return true;}
vector<unsigned long long> Fm;
static bool alive(const It&q){ for(size_t f=0;f<F.size();f++){ if(q.eq&Fm[f])continue; bool ok=false;for(int a=0;a<4&&!ok;a++)if(q.eqL[F[f].v[a]]&Fm[f])ok=true; if(!ok)return false;}return true;}
struct Tr{int v[3];unsigned long long m;}; vector<Tr> TR;
static bool tgood(const It&q,const Tr&t){ if(q.eq&t.m)return false; for(int a=0;a<3;a++)if(q.eqL[t.v[a]]&t.m)return false; return true;}


int NA=5,KM=10,SAB=0;
static unsigned LM[24];static int nLM=0;static const unsigned AXM=31;
static void lines(){nLM=0;for(int i=0;i<5;i++)LM[nLM++]=1u<<i,LM[nLM++]=(1u<<i)|32,LM[nLM++]=(1u<<i)|64;unsigned m=96;for(int i=0;i<5;i++)if(ov(B[i].x,B[5].x))m|=1u<<i;LM[nLM++]=m;}
static int SABO=0;static int SAMEC=-1;  // >=0: both points on one circle about the axis point SAMEC and on the same side of l, 9: both on one line perpendicular to l, same side: then |yt|=|zt| only for t=SAMEC (never)
static int SIDE=0;   // 1: both points strictly on the same side of l; -1: strictly on different sides; 0: unknown
// true: S cannot contain two different points, one in y and one in z
static bool incomp(const It&y,const It&z,unsigned long long gy,unsigned long long gz){
  unsigned long long g=gy&gz; if(!g)return false; I e=sq(y.y.x-z.y.x)+sq(y.y.y-z.y.y);
  unsigned E[64];int ne=0;
  while(g){int k=__builtin_ctzll(g);g&=g-1;const Tr&t=TR[k];bool ok=true;unsigned m=0;
    for(int a=0;a<3&&ok;a++){ if(SABO!=1&&(ov(e,y.d[t.v[a]])||ov(e,z.d[t.v[a]])||ov(e,L2[t.v[a]][t.v[(a+1)%3]])))ok=false; for(int b=0;b<3&&ok;b++)if(ov(y.d[t.v[a]],z.d[t.v[b]])){if(a==b)m|=1u<<t.v[a];else if(SABO!=2)ok=false;}}
    if(!ok)continue; if(!m||SABO==4)return true; E[ne++]=m;}
  if(!ne)return false;
  auto hit=[&](unsigned M){for(int i=0;i<ne;i++)if(!(E[i]&M))return false;return true;};
  if(SAMEC>=0)return SAMEC==9||!hit(1u<<SAMEC);
  for(unsigned M:LM)if(hit(M))return false;
  if(SIDE!=1&&!(y.y.y.l>0&&z.y.y.l>0)&&!(y.y.y.h<0&&z.y.y.h<0)&&ov(y.y.x,z.y.x)&&ov(y.y.y,-z.y.y)&&hit(AXM))return false;   // the bisector is l only if z is the mirror image of y
  return true;}

// the equalities of a place on c and d: partition of the 7 distances |q b_i| and the distances of B; equal partitions = the same set of (at most two) points
typedef array<signed char,7> KeyA; struct Key{array<signed char,24> k; bool operator<(const Key&o)const{return k<o.k;}};
static Key curKey(const Crv&c,const Crv&d){int f[64];int ng=0;for(int i=0;i<NB;i++)for(int j=0;j<NB;j++)ng=max(ng,gc[i][j]+1);if(NB+ng>24){puts("KEY");exit(1);}for(int i=0;i<24;i++)f[i]=i;
  auto un=[&](int a,int b){int x=f[a],y=f[b];if(x==y)return;int lo=min(x,y),hi=max(x,y);for(int i=0;i<24;i++)if(f[i]==hi)f[i]=lo;};
  for(const Crv*u:{&c,&d}){if(u->t==0)un(u->i,u->j);else un(u->i,NB+gc[u->j][u->k]);}
  Key k;for(int i=0;i<24;i++)k.k[i]=f[i];return k;}   // f is canonical: every element is mapped to the least element of its class

static bool thruP(const Crv&c){if(c.t==1)return gc[c.i][5]==gc[c.j][c.k];return gc[c.i][5]==gc[c.j][5];}
static bool symA(const Crv&c){return c.i<5&&(c.t==1||c.j<5);}       // symmetric about l
// ---- per unit (symbolic): good fours F, good triples TR, two lists of places
struct De{Crv c,d;int w;}; struct LsT{int fix=0;vector<De> v;}; static LsT PLP,PLS; static int trp[64]; static int fbase[7][64];
static void setF(){int c=0;for(int i=0;i<NB;i++)for(int j=i+1;j<NB;j++)pid[i][j]=pid[j][i]=c++;F.clear();Fm.clear();TR.clear();
  for(int a=0;a<NB;a++)for(int b=a+1;b<NB;b++)for(int c=b+1;c<NB;c++){Tr t={{a,b,c},(1ull<<pid[a][b])|(1ull<<pid[a][c])|(1ull<<pid[b][c])};if(gc[a][b]!=gc[a][c]&&gc[a][b]!=gc[b][c]&&gc[a][c]!=gc[b][c])TR.push_back(t);
    for(int d=c+1;d<NB;d++){Four f={{a,b,c,d}};if(goodset(f.v)){F.push_back(f);unsigned long long m=0;for(int x=0;x<4;x++)for(int y=x+1;y<4;y++)m|=1ull<<pid[f.v[x]][f.v[y]];Fm.push_back(m);}}}
  for(size_t i=0;i<TR.size();i++){int w[3];for(int z=0;z<3;z++)w[z]=TR[i].v[z]==5?6:TR[i].v[z]==6?5:TR[i].v[z];sort(w,w+3);trp[i]=-1;for(size_t j=0;j<TR.size();j++)if(!memcmp(TR[j].v,w,sizeof w))trp[i]=j;if(trp[i]<0&&NB==7){puts("TRP");exit(1);}}}
static void setL2(){for(int i=0;i<NB;i++)for(int j=i+1;j<NB;j++){if(i==5)L2[5][6]=L2[6][5]=sq(B[5].y)*I(4);else if(j==6)L2[i][6]=L2[6][i]=L2[i][5];else L2[i][j]=L2[j][i]=sq(B[i].x-B[j].x)+sq(B[i].y-B[j].y);}}
static void gbase(unsigned long long*gb){for(int t=0;t<NB;t++){gb[t]=0;for(size_t k=0;k<TR.size();k++){const int*v=TR[k].v;if(v[0]==t||v[1]==t||v[2]==t)continue;int f[4]={v[0],v[1],v[2],t};if(goodset(f))gb[t]|=1ull<<k;}}}
static unsigned long long GB[7];
// boxes: function that sets B for a sample point
static void buildList(LsT&L,bool upper,int smp,function<void(int)> setB){ int nf=F.size();double bestS=1e18;vector<int> cand;if(upper){for(int f=0;f<nf;f++)if(F[f].v[3]<5)cand.push_back(f);}else{cand.push_back(0);cand.push_back(nf-1);if(nf>4)cand.push_back(nf/2),cand.push_back(nf/3);}
  sort(cand.begin(),cand.end());cand.erase(unique(cand.begin(),cand.end()),cand.end());
  struct Op{vector<De>v;double sc;};
  for(int R:cand){Crv cs[30];int nc=crvof(F[R],cs);double tot=0;LsT N;set<Key> seen;
    for(int a=0;a<nc;a++){if(cs[a].t==0&&cs[a].i==5&&cs[a].j==6)continue;bool dup=false;for(int b=0;b<a;b++)dup|=possSame(cs[a],cs[b]);if(dup)continue;bool thr=thruP(cs[a]);
      vector<Op> op;for(int f=0;f<nf;f++){if(f==R)continue;Crv ds[30];crvof(F[f],ds);bool sm=false;for(int b=0;b<30&&!sm;b++)sm=possSame(cs[a],ds[b]);if(sm)continue;Op o;o.sc=0;vector<Key> vk;
        for(int b=0;b<30;b++){if(ds[b].t==0&&ds[b].i==5&&ds[b].j==6)continue;bool du=false;for(int e=0;e<b&&!du;e++)du=possSame(ds[e],ds[b]);if(du)continue;if(thr&&symA(cs[a])&&symA(ds[b])&&thruP(ds[b]))continue;
          Key ky=curKey(cs[a],ds[b]);if(seen.count(ky)||find_if(vk.begin(),vk.end(),[&](const Key&x){return x.k==ky.k;})!=vk.end())continue;vk.push_back(ky);
          int w=cs[a].t==0&&ds[b].t==0?1:upper&&symA(cs[a])&&symA(ds[b])?1:2;o.v.push_back({cs[a],ds[b],w});}
        op.push_back(o);}
      if(op.empty()){if(upper)N.fix+=(cs[a].t?10:3)-(thr?1:0);else if(!cs[a].t)N.fix+=6;else{int in=0;for(int t=0;t<NB;t++)in+=onC(cs[a],t);N.fix+=20-in;}continue;}
      for(int z=0;z<smp;z++){setB(z);for(auto&o:op)for(auto&d:o.v){P q[2];int n=isect(d.c,d.d,q);if(n<0){o.sc+=1;continue;}for(int e=0;e<n;e++){It t;t.y=q[e];if(upper&&t.y.y.h<=0)continue;if(!fill(t)||!alive(t))continue;o.sc+=1;}}}
      size_t bi=0;for(size_t i=1;i<op.size();i++)if(op[i].sc+1e-3*op[i].v.size()<op[bi].sc+1e-3*op[bi].v.size())bi=i;
      tot+=op[bi].sc;for(auto&d:op[bi].v)N.v.push_back(d),seen.insert(curKey(d.c,d.d));}
    tot+=smp*N.fix*(upper?1:.6);if(tot<bestS)bestS=tot,L=N;}}
struct Lv{I x,y;bool any;};static vector<Lv>*LIVE=0;   // where S can still have points (upper half; any=true: a whole line x=const)
struct Li{short id;signed char r;};       // r=0,1: root; 2: not localised
static vector<char> tmpc;
static int colour(vector<It>&all,bool upper,int tot,int goal){ int n=all.size(); if(tot+n<=goal)return tot+n;if(n>2000)return 999;
  static vector<unsigned long long> g,gm;static vector<It> am;g.assign(n,0);gm.assign(n,0);if(upper)am.resize(n);
  for(int i=0;i<n;i++){for(size_t k=0;k<TR.size();k++)if(tgood(all[i],TR[k])){g[i]|=1ull<<k;if(upper)gm[i]|=1ull<<trp[k];}if(upper){am[i]=all[i];am[i].y.y=-all[i].y.y;swap(am[i].d[5],am[i].d[6]);}}
  if(!upper||n>160){vector<vector<int>>cl;for(int i=0;i<n;i++){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(!(incomp(all[i],all[j],g[i],g[j])||(upper&&SAB!=1&&incomp(all[i],am[j],g[i],gm[j])))){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put){cl.push_back({i});if(tot+(int)cl.size()>goal)return 999;}}return tot+cl.size();}
  static vector<char>M;M.assign(n*n,0);vector<int>o(n),dg(n,0);iota(o.begin(),o.end(),0);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=incomp(all[i],all[j],g[i],g[j])||(SAB!=1&&incomp(all[i],am[j],g[i],gm[j]));M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}
  stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});
  for(int rd=0;rd<8;rd++){vector<vector<int>>cl;for(int i:o){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(!M[i*n+j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}
    if((int)cl.size()+tot<=goal)return cl.size()+tot;if((int)cl.size()+tot>goal+4)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}
  return 999;}
static long nT[2],nO[2],nI[2];static double tT[2];static bool earlyout=true;static vector<It> lastAll;
// all places of the list L that are still possible; bound (999: not proved)
static int bound(const LsT&L,bool upper,const vector<Li>&in,vector<Li>&out,int goal){ out.clear();static vector<It> all;all.clear();int wild=0,base=upper?1:NB==6?7:NB;   // NB=6: the mirror image of y is not in the lists (buildList skips curves meeting in y,y' only) and is paid here
 static bool have=false;
  size_t i=0;while(i<in.size()){int id=in[i].id;bool r[2]={false,false};for(;i<in.size()&&in[i].id==id;i++){if(in[i].r==2)r[0]=r[1]=true;else r[(int)in[i].r]=true;}
    const De&d=L.v[id];P q[2];int n=isect(d.c,d.d,q);if(n<0){wild+=d.w;out.push_back({(short)id,2});continue;}
    for(int e=0;e<n;e++){if(!r[e])continue;It t;t.y=q[e];if(upper&&t.y.y.h<=0)continue;if(!fill(t)||!alive(t))continue;if(SAB==3&&id%7==0)continue;
      bool bad=false;unsigned long long gq=0;for(size_t k=0;k<TR.size();k++)if(tgood(t,TR[k]))gq|=1ull<<k;for(int b=0;b<NB&&!bad;b++){It z;z.y=B[b];for(int x=0;x<NB;x++)z.d[x]=x==b?I(0):L2[x][b];bad=incomp(t,z,gq,GB[b]);}if(bad)continue;
      if(LIVE){bool lv=false;I ay=t.y.y;if(ay.h<0)ay=-ay;else if(ay.l<0){D w=max(-ay.l,ay.h);I z;z.c=w/2;z.r=w/2*(1+RE);z.fin();z.cut(0,w);ay=z;}auto nov=[](const I&a,const I&b){return a.l<=b.h&&b.l<=a.h;};for(auto&q:*LIVE)if(nov(q.x,t.y.x)&&(q.any||nov(q.y,ay))){lv=true;break;}if(!lv)continue;}   // S has no point there (earlier round)
      all.push_back(t);out.push_back({(short)id,(signed char)e});}}
  nI[!upper]+=all.size();lastAll=all;if(base+L.fix+wild>goal)return 999;return colour(all,upper,base+L.fix+wild,goal);}
static vector<Li> allOf(const LsT&L){vector<Li>o;for(size_t i=0;i<L.v.size();i++)o.push_back({(short)i,2});return o;}
static Po AP[5]; static vector<array<int,4>> AR; static int di[5][5]; static Red RA[5];
static bool genprune(){for(auto&f:AR){bool ok=false;for(int a=0;a<4;a++){for(int b=0;b<a;b++)if(gc[5][f[a]]==gc[5][f[b]])ok=true;for(int b=0;b<4;b++)for(int c=0;c<b;c++)if(gc[5][f[a]]==gc[f[b]][f[c]])ok=true;}if(!ok)return true;}return false;}
static bool prune(){ // is there a good four of A with which p surely makes a good five? then p is not in S
  P&p=B[5]; I d[5];for(int i=0;i<5;i++)d[i]=sq(p.x-B[i].x)+sq(p.y); for(auto&f:AR){bool may=false;for(int a=0;a<4&&!may;a++){for(int b=0;b<a&&!may;b++)if(ov(d[f[a]],d[f[b]]))may=true;for(int b=0;b<4&&!may;b++)for(int c=0;c<b&&!may;c++)if(ov(d[f[a]],L2[f[b]][f[c]]))may=true;}if(!may)return true;}return false;}

// later rounds: S\A lies in the live items (both sides) and on the paid lines; count those that can live with A+y (NB=6)
static int boundLive(int goal){static vector<It> all;all.clear();int tot=7;for(auto&q:*LIVE){if(q.any){tot+=6;continue;}for(int sd=1;sd>=-1;sd-=2){It t;t.y={q.x,sd>0?q.y:-q.y};if(!fill(t)||!alive(t))continue;
    unsigned long long gq=0;for(size_t k=0;k<TR.size();k++)if(tgood(t,TR[k]))gq|=1ull<<k;bool bad=false;for(int b=0;b<NB&&!bad;b++){It z;z.y=B[b];for(int x=0;x<NB;x++)z.d[x]=x==b?I(0):L2[x][b];bad=incomp(t,z,gq,GB[b]);}if(!bad)all.push_back(t);}}
  if(tot>goal)return 999;return colour(all,false,tot,goal);}

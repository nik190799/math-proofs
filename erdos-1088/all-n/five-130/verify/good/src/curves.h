// Points B_0..B_4 = A on l and, at B_5, a generic point of a special curve (B_6: its mirror image); good sets, special curves, and which equalities between distances hold identically in s and in the point of the curve.
// Exact identities: all quantities are rational functions of (s,u) with small integer coefficients; the numerators have degree < NS_ in s and < NU_ in u and are below 2^61 in absolute value on the grid, so an identity
// holds if it holds modulo P61 at all grid nodes (u: parameter of the curve: circle x = c + 2 rho u/(1+u^2), y = rho (1-u^2)/(1+u^2); line y = W (1+u)/(1-u)).
#include "aff.h"
struct P{I x,y;};
struct Crv{int t,i,j,k;};   // t=0: the line x = (B_i+B_j)/2; t=1: the circle about B_i with radius |B_j B_k|
static int NB; static P B[12]; static I L2[12][12]; static int LF[12][3]; static int NAx,NA=5; static int pid[12][12]; static int CAP=129;   // CAP: the goal
static int gc[12][12];   // gc[i][j]: number of the distance |B_i B_j|; equal numbers: identically equal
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
struct Four{int v[4];}; static vector<Four> F;
static bool goodset(int*v){int L[6],c=0;for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)L[c++]=gc[v[a]][v[b]];for(int a=0;a<6;a++)for(int b=0;b<a;b++)if(L[a]==L[b])return false;return true;}
static bool REP=false;   // true: a radius is given by the first pair of points with this distance
static int crvof(const Four&f,Crv*o){int c=0;for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)o[c++]={0,f.v[a],f.v[b],0};
  for(int i=0;i<4;i++)for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){int r0[2]={f.v[a],f.v[b]};const int*r=REP?rep[gc[f.v[a]][f.v[b]]]:r0;o[c++]={1,f.v[i],r[0],r[1]};}return c;}
static bool possSame(const Crv&c,const Crv&d){
  if(c.t!=d.t)return false;if(c.t==1)return c.i==d.i&&gc[c.j][c.k]==gc[d.j][d.k];return lsame[c.i][c.j][d.i][d.j];}
static vector<unsigned long long> Fm;   // pairs of points in a good four, as bits
struct Tr{int v[3];unsigned long long m;}; static vector<Tr> TR;   // good triples
static void setF(){int c=0;for(int i=0;i<NB;i++)for(int j=i+1;j<NB;j++)pid[i][j]=pid[j][i]=c++;F.clear();Fm.clear();TR.clear();
  for(int a=0;a<NB;a++)for(int b=a+1;b<NB;b++)for(int c=b+1;c<NB;c++){Tr t={{a,b,c},(1ull<<pid[a][b])|(1ull<<pid[a][c])|(1ull<<pid[b][c])};if(gc[a][b]!=gc[a][c]&&gc[a][b]!=gc[b][c]&&gc[a][c]!=gc[b][c])TR.push_back(t);
    for(int d=c+1;d<NB;d++){Four f={{a,b,c,d}};if(goodset(f.v)){F.push_back(f);unsigned long long m=0;for(int x=0;x<4;x++)for(int y=x+1;y<4;y++)m|=1ull<<pid[f.v[x]][f.v[y]];Fm.push_back(m);}}}}
static vector<array<int,4>> AR;   // the good fours of A
// does a generic point B_5 form a good five with a good four of A?
static bool genprune(){for(auto&f:AR){bool ok=false;for(int a=0;a<4;a++){for(int b=0;b<a;b++)if(gc[5][f[a]]==gc[5][f[b]])ok=true;for(int b=0;b<4;b++)for(int c=0;c<b;c++)if(gc[5][f[a]]==gc[f[b]][f[c]])ok=true;}if(!ok)return true;}return false;}

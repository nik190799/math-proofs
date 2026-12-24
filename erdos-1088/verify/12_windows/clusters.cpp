// S points in K: cells = discs, t in [t0-w,t0+w]. argv: 30|60 target w levels
#include <bits/stdc++.h>
using namespace std; typedef double D; const D PAD=1e-10;
struct Cell{int l,q;D u,h;D x,y,r;D d[5];int w;};
D px[5],py[5],rb[5]; // B: 0..3 = p_k, 4=O
D bb[5][5],bbr=0; D cn[4]; D W;
int ca[12],cc[12],cap_[12]; 
const int LA[12]={0,0,0,3,3,3,1,1,1,2,2,2},LN[12]={1,2,3,1,2,3,1,2,3,1,2,3},CAP[12]={3,3,3,3,3,3,2,3,4,2,3,4};
D bbe(int i,int j){return (i==4||j==4)?0:3*W;} // chord drift |d/dt 2 sin(nt/2)|<=n
bool geo(Cell&c){int a=LA[c.l],n=LN[c.l];D u=c.u,s=1+u*u;D C=(1-u*u)/s,S=2*u/s;
 for(int i=0;i<c.q;i++){D t=C;C=-S;S=t;}
 c.x=px[a]+cn[n]*C;c.y=py[a]+cn[n]*S;D um=max(0.0,u-c.h);
 c.r=cn[n]*2*c.h/(1+um*um)+(rb[a]+n*W)+PAD;
 for(int i=0;i<5;i++)c.d[i]=hypot(c.x-px[i],c.y-py[i]);
 return true;}
// interval eq
inline bool eq(D a,D ra,D b,D rb_){return fabs(a-b)<=ra+rb_+PAD;}
bool single(const Cell&c){int a=LA[c.l],n=LN[c.l];
 if(c.d[4]+c.r<0.05)return false;
 if(a==0||a==3)return true;
 // z on (a,n); triple {0,1,3} for a=1, other triple {0,2,3}; and mirrored
 int T[3]={0,a==1?2:1,3};
 auto R=[&](int i){return c.r+rb[i];};
 // bisectors other than axis
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){if(T[i]==0&&T[j]==3)continue; if(eq(c.d[T[i]],R(T[i]),c.d[T[j]],R(T[j])))return true;}
 for(int i=0;i<3;i++)for(int m=1;m<=3;m++)if(eq(c.d[T[i]],R(T[i]),cn[m],m*W))return true;
 return false;}
int P[10][2];
bool compat(const Cell&a,const Cell&b){
 D zz=hypot(a.x-b.x,a.y-b.y),rz=a.r+b.r;
 int forced=0;if(LA[a.l]==LA[b.l]){ if(LN[a.l]==LN[b.l])forced=1<<LA[a.l]; }
 D ra[5],rb2[5];for(int i=0;i<5;i++){ra[i]=a.r+rb[i];rb2[i]=b.r+rb[i];}
 int A[5],B[5];for(int i=0;i<5;i++){A[i]=LA[a.l]==i;B[i]=LA[b.l]==i;}
 // tighter radius on own circle
 D ad[5],bd[5];for(int i=0;i<5;i++){ad[i]=a.d[i];bd[i]=b.d[i];if(A[i]){ad[i]=cn[LN[a.l]];ra[i]=LN[a.l]*W;}if(B[i]){bd[i]=cn[LN[b.l]];rb2[i]=LN[b.l]*W;}}
 int Epos=0;for(int i=0;i<5;i++)if(eq(ad[i],ra[i],bd[i],rb2[i]))Epos|=1<<i;
 if(forced&~Epos)return false;
 int bad[10],nb=0;
 for(int k=0;k<10;k++){int x=P[k][0],y=P[k][1];D e=bb[x][y],re=bbe(x,y);bool O=(y==4),ax=(x==0&&y==3);
  bool ok=false;
  if(!ax&&!O&&(eq(ad[x],ra[x],ad[y],ra[y])||eq(bd[x],rb2[x],bd[y],rb2[y])))ok=true;
  if(O&&(eq(ad[x],ra[x],ad[y],ra[y])||eq(bd[x],rb2[x],bd[y],rb2[y])))ok=true;
  if(!ok&&(eq(ad[x],ra[x],bd[y],rb2[y])||eq(ad[y],ra[y],bd[x],rb2[x])))ok=true;
  if(!ok&&(eq(ad[x],ra[x],e,re)||eq(bd[x],rb2[x],e,re)))ok=true;
  if(!ok&&!O&&(eq(ad[y],ra[y],e,re)||eq(bd[y],rb2[y],e,re)))ok=true; // |zO|=1 is impossible
  if(!ok&&(eq(zz,rz,e,re)||eq(zz,rz,ad[x],ra[x])||eq(zz,rz,ad[y],ra[y])||eq(zz,rz,bd[x],rb2[x])||eq(zz,rz,bd[y],rb2[y])))ok=true;
  if(!ok)bad[nb++]=(1<<x)|(1<<y);}
 for(int E=0;E<32;E++){if((E&~Epos)||(forced&~E)||__builtin_popcount(E)>2)continue;
  bool g=true;for(int k=0;k<nb;k++)if(!(bad[k]&E)){g=false;break;}
  if(!g)continue;
  if(__builtin_popcount(E)==2){int i=__builtin_ctz(E),j=31-__builtin_clz(E);
    // mirror of a in line xi xj near b
    D dx=px[j]-px[i],dy=py[j]-py[i],L=hypot(dx,dy);dx/=L;dy/=L;D vx=a.x-px[i],vy=a.y-py[i];D pr=vx*dx+vy*dy;
    D mx=px[i]+2*pr*dx-vx,my=py[i]+2*pr*dy-vy;
    // line drift: |mirror error| <= 2*(drift at foot); foot within |v| of xi; slope error (rb_i+rb_j)/L
    D fd=rb[i]+(hypot(vx,vy)+a.r)*2*(rb[i]+rb[j])/L;
    if(hypot(mx-b.x,my-b.y)>a.r+b.r+2*fd+PAD)continue;}
  return true;}
 return false;}
int main(int c,char**v){int T0=atoi(v[1]);int target=atoi(v[2]);W=atof(v[3]);int lev=atoi(v[4]);
 D s2=sqrt(2.),s3=sqrt(3.),s6=sqrt(6.);
 if(T0==30){D a=(s6+s2)/4,b=(s6-s2)/4;D X[5]={s2/2,a,a,s2/2,0},Y[5]={-s2/2,-b,b,s2/2,0};copy(X,X+5,px);copy(Y,Y+5,py);cn[1]=(s6-s2)/2;cn[2]=1;cn[3]=s2;}
 else{D X[5]={0,s3/2,s3/2,0,0},Y[5]={-1,-.5,.5,1,0};copy(X,X+5,px);copy(Y,Y+5,py);cn[1]=1;cn[2]=s3;cn[3]=2;}
 rb[0]=rb[3]=1.5*W;rb[1]=rb[2]=.5*W;rb[4]=0;
 int k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){P[k][0]=i;P[k++][1]=j;}
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)bb[i][j]=hypot(px[i]-px[j],py[i]-py[j]);
 vector<Cell>C;int N0=32;for(int l=0;l<12;l++)for(int q=0;q<4;q++)for(int i=0;i<N0;i++){Cell z;z.l=l;z.q=q;z.h=.5/N0;z.u=(2*i+1)*z.h;C.push_back(z);}
 for(int L=0;L<lev;L++){
  vector<Cell>G;for(auto z:C){geo(z);if(single(z))G.push_back(z);}
  size_t n0=G.size();
  int n;vector<vector<uint64_t>>A;int round=0;
  n=G.size();size_t w=(n+63)/64;A.assign(n,vector<uint64_t>(w));
  for(int i=0;i<n;i++)for(int j=i;j<n;j++)if(compat(G[i],G[j])){A[i][j/64]|=1ull<<(j%64);A[j][i/64]|=1ull<<(i%64);}
  vector<char>al(n,1);vector<vector<uint64_t>>M(12,vector<uint64_t>(w)),SM=M;
  vector<uint64_t>self(w);
  for(int i=0;i<n;i++){M[G[i].l][i/64]|=1ull<<(i%64);G[i].w=(A[i][i/64]>>(i%64)&1);if(G[i].w)self[i/64]|=1ull<<(i%64);}
  vector<array<int,2>>rg(12);for(int l=0;l<12;l++){int a=n,b=-1;for(int i=0;i<n;i++)if(G[i].l==l){a=min(a,i);b=max(b,i);}rg[l]={a/64,b/64};if(b<0)rg[l]={0,-1};}
  auto bound=[&](const uint64_t*x,const uint64_t*y){int t=0;for(int l=0;l<12;l++){int cnt=0;for(int k=rg[l][0];k<=rg[l][1]&&cnt<CAP[l];k++){uint64_t m=x[k]&y[k]&M[l][k];if(m&self[k])cnt=CAP[l];cnt+=__builtin_popcountll(m);}t+=min(cnt,CAP[l]);}return t;};
  bool ch=true;size_t ne=0;while(ch&&round<30){ch=false;round++;ne=0;
   for(int i=0;i<n;i++)if(al[i]){
     // the common nbhd of i and j must hold target points incl. i and j themselves (i in N(j)); i counted only if self; add
     if(bound(A[i].data(),A[i].data())+(G[i].w?0:1)<target){al[i]=0;ch=true;for(int j=0;j<n;j++)A[j][i/64]&=~(1ull<<(i%64));fill(A[i].begin(),A[i].end(),0);continue;}
     for(int j=i;j<n;j++)if(A[i][j/64]>>(j%64)&1){ne++;int b=bound(A[i].data(),A[j].data())+(i==j?0:(G[i].w?0:1)+(G[j].w?0:1));
       if(i!=j&&b<target){A[i][j/64]&=~(1ull<<(j%64));A[j][i/64]&=~(1ull<<(i%64));ch=true;}}
   }}
  vector<Cell>K;vector<int>id;for(int i=0;i<n;i++)if(al[i]){K.push_back(G[i]);id.push_back(i);}
  int sf=0;for(auto&z:K)sf+=z.w;
  printf("level %d h=%.3g in %zu single %zu survive %zu self %d edges %zu rounds %d\n",L,C.empty()?0:C[0].h,C.size(),n0,K.size(),sf,ne,round);fflush(stdout);
  if(L==lev-1||K.empty()){FILE*f=fopen(v[5],"w");for(size_t a=0;a<K.size();a++){auto&z=K[a];fprintf(f,"%d %d %.12g %.12g %.12g %.3g %d",z.l,z.q,z.u,z.x,z.y,z.r,z.w);for(size_t b=0;b<K.size();b++)if(b!=a&&(A[id[a]][id[b]/64]>>(id[b]%64)&1))fprintf(f," %zu",b);fprintf(f,"\n");}fclose(f);break;}
  C.clear();for(auto z:K){z.h/=2;Cell y=z;y.u-=z.h;C.push_back(y);y=z;y.u+=z.h;C.push_back(y);}
 }}

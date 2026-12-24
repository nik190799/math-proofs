// Checks of clusters.cpp: true compatible pairs (from pairs.py or random_sets.py) must not be rejected.
// usage: test_pairs T < pairs ; cells = discs, random windows of half width 0.3 to 3e-7 about t = T degrees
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

int main(int c,char**v){ // stdin: sets "n x y ..." exact at t0; argv: T0(deg)
 D t0=atof(v[1])*M_PI/180;int k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){P[k][0]=i;P[k++][1]=j;}
 mt19937 g(5);uniform_real_distribution<D> U(0,1);int n;long pairs=0,bad=0,bs=0,sg=0;
 while(cin>>n){vector<array<D,2>>Z(n);for(auto&z:Z)cin>>z[0]>>z[1];
  for(int rep=0;rep<6;rep++){D W0=pow(10,-1-6*U(g))*.3;W=W0;D t=t0+(2*U(g)-1)*W0;if(rep==0)t=t0;
   for(int i=0;i<4;i++){px[i]=cos((i-1.5)*t);py[i]=sin((i-1.5)*t);}px[4]=py[4]=0;for(int m=1;m<4;m++)cn[m]=2*sin(m*t/2);
   rb[0]=rb[3]=1.5*W;rb[1]=rb[2]=.5*W;rb[4]=0;for(int i=0;i<5;i++)for(int j=0;j<5;j++)bb[i][j]=hypot(px[i]-px[j],py[i]-py[j]);
   vector<vector<Cell>>C(n);
   for(int a=0;a<n;a++)for(int l=0;l<12;l++){D x0=cos((LA[l]-1.5)*t0),y0=sin((LA[l]-1.5)*t0),R=2*sin(LN[l]*t0/2);
     if(fabs(hypot(Z[a][0]-x0,Z[a][1]-y0)-R)>3e-9)continue;D f=atan2(Z[a][1]-y0,Z[a][0]-x0);if(f<0)f+=2*M_PI;int q=min(3,(int)(f/(M_PI/2)));D u=tan((f-q*M_PI/2)/2);
     Cell z;z.l=l;z.q=q;z.h=.5*pow(2,-14*U(g));z.u=u+(2*U(g)-1)*z.h;if(z.u<0||z.u>1)z.u=u;geo(z);
     if(hypot(z.x-Z[a][0],z.y-Z[a][1])>z.r+1e-9)printf("COVER ERR\n");sg++;if(!single(z)){bs++;}C[a].push_back(z);}
   for(int a=0;a<n;a++)for(int b=0;b<a;b++)for(auto&x:C[a])for(auto&y:C[b]){pairs++;if(!compat(x,y)||!compat(y,x))bad++;}}}
 printf("singles %ld rejected %ld, pairs %ld rejected %ld\n",sg,bs,pairs,bad);}

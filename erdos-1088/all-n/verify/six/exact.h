// Six points P of S on the line y=0, given as polynomials in one variable s with integer coefficients (128 bits; an overflow counts as "may vanish").
// All statements hold for every s with 0<s<=EPS (for constant polynomials: exactly). build() finds all places above the line and all curves common to all good fours;
// test() bounds |S| by 6 + (capacity of the common curves) + (number of classes of pairwise incompatible places).
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef __int128 Z; const int GOAL=139;
static bool OV; static long overflows=0; static D EPS=1;
inline Z mu(Z a,Z b){Z r;if(__builtin_mul_overflow(a,b,&r))OV=true;return r;} inline Z ad(Z a,Z b){Z r;if(__builtin_add_overflow(a,b,&r))OV=true;return r;}
struct Po{int n=0;Z c[14];};                       // n = number of coefficients, the last one is not 0
void trim(Po&a){while(a.n&&a.c[a.n-1]==0)a.n--;}
Po operator*(const Po&a,const Po&b){Po r;if(!a.n||!b.n)return r;r.n=a.n+b.n-1;if(r.n>14)abort();for(int i=0;i<r.n;i++)r.c[i]=0;for(int i=0;i<a.n;i++)if(a.c[i])for(int j=0;j<b.n;j++)r.c[i+j]=ad(r.c[i+j],mu(a.c[i],b.c[j]));return r;}
Po lin(const Po&a,Z x,const Po&b){Po r;r.n=max(a.n,b.n);for(int i=0;i<r.n;i++)r.c[i]=ad(i<a.n?a.c[i]:(Z)0,mu(x,i<b.n?b.c[i]:(Z)0));trim(r);return r;}   // a+x*b
Po operator+(const Po&a,const Po&b){return lin(a,1,b);} Po operator-(const Po&a,const Po&b){return lin(a,-1,b);} Po scale(Z x,const Po&a){return lin(Po(),x,a);}
// sign on (0,EPS]: +1, -1, 0 = may vanish somewhere, 2 = identically zero. The lowest nonzero coefficient must dominate the sum of the others.
int sign(const Po&a){int v=0;while(v<a.n&&a.c[v]==0)v++;if(v==a.n)return 2;D s=0,e=1;for(int j=v+1;j<a.n;j++){e*=EPS;s+=fabs((D)a.c[j])*e;}if(s*(1+1e-9)<fabs((D)a.c[v]))return a.c[v]>0?1:-1;return 0;}
bool may0(const Po&a){int s=sign(a);return s==0||s==2;}
bool may(function<Po()>f){OV=false;Po p=f();if(OV)overflows++;return OV||may0(p);}         // may the polynomial vanish; true if an overflow occurred
Z gc(Z a,Z b){while(b){Z t=a%b;a=b;b=t;}return a<0?-a:a;} Z content(const Po&a){Z g=0;for(int i=0;i<a.n;i++)g=gc(g,a.c[i]);return g;}
struct Curve{bool line;int i,j,d;};                // line: bisector of P_i P_j; circle: centre P_i, radius = distance number d
struct Place{Po W,X,H,DD[6];bool td[6][15],pp[6][6];};     // abscissa X/W, (height)^2 = H/W^2, |p-P_j|^2 = DD[j]/W, W>0; td, pp: may |p-P_i| equal distance k, |p-P_j|
typedef bitset<1024> Set;
struct Six{ Po P[6]; int nd=0; Po dl[15],d2[15]; int di[6][6]; vector<array<int,3>>T; vector<array<int,4>>R; vector<Place>pl; int caps=0,bound=0; string why;
 bool same(const Curve&a,const Curve&b){if(a.line!=b.line)return false;if(a.line)return (P[a.i]+P[a.j]-P[b.i]-P[b.j]).n==0;return a.i==b.i&&a.d==b.d;}
 vector<Curve> curves(const array<int,4>&r){vector<Curve>v;auto add=[&](Curve c){for(auto&x:v)if(same(x,c))return;v.push_back(c);};
  for(int a=0;a<4;a++)for(int b=0;b<a;b++)add({true,r[a],r[b],0});for(int e:r)for(int a=0;a<4;a++)for(int b=0;b<a;b++)add({false,e,0,di[r[a]][r[b]]});return v;}
 // the intersection above the line of two curves: 1 found, 0 there is none, -1 undecided
 int intersect(Curve a,Curve b,Place&p){ if(a.line&&b.line)return may0(P[a.i]+P[a.j]-P[b.i]-P[b.j])?-1:0; if(a.line)swap(a,b); const Po&q=P[a.i];const Po&e=d2[a.d];
  if(b.line){p.W=Po();p.W.n=1;p.W.c[0]=2;p.X=P[b.i]+P[b.j];}
  else{if(a.i==b.i)return may0(e-d2[b.d])?-1:0;const Po&r=P[b.i];Po w=scale(2,r-q);if(may0(w))return -1;p.W=w;p.X=e-d2[b.d]+r*r-q*q;}
  while(p.W.n>1&&p.W.c[0]==0&&(p.X.n==0||p.X.c[0]==0)){for(int i=1;i<p.W.n;i++)p.W.c[i-1]=p.W.c[i];p.W.n--;if(p.X.n){for(int i=1;i<p.X.n;i++)p.X.c[i-1]=p.X.c[i];p.X.n--;}}   // divide by s
  Z g=gc(content(p.W),content(p.X));if(g>1){for(int i=0;i<p.W.n;i++)p.W.c[i]/=g;for(int i=0;i<p.X.n;i++)p.X.c[i]/=g;} if(sign(p.W)==-1){p.W=scale(-1,p.W);p.X=scale(-1,p.X);}
  if(p.W.n==2&&p.X.n>=2){ // if the linear polynomial W divides X, divide
   Po q2,r=p.X;q2.n=r.n-1;bool ok=true,old=OV;OV=false;for(int i=0;i<q2.n;i++)q2.c[i]=0;for(int i=r.n-1;i>=1&&ok;i--){if(r.c[i]%p.W.c[1]){ok=false;break;}Z f=r.c[i]/p.W.c[1];q2.c[i-1]=f;r.c[i]=0;r.c[i-1]=ad(r.c[i-1],-mu(f,p.W.c[0]));if(OV)ok=false;}
   OV=old;if(ok&&r.c[0]==0){trim(q2);p.X=q2;p.W=Po();p.W.n=1;p.W.c[0]=1;}}
  Po u=p.X-q*p.W;p.H=p.W*p.W*e-u*u;int h=sign(p.H);if(h==-1||h==2)return 0;
  for(int j=0;j<6;j++)p.DD[j]=p.W*(e+P[j]*P[j]-q*q)-scale(2,p.X*(P[j]-q)); return 1;}
 bool build(){T.clear();R.clear();pl.clear();caps=nd=0;why="";
  for(int i=0;i<6;i++)for(int j=0;j<i;j++){Po z=P[i]-P[j];int s=sign(z);if(s==0||s==2){why="points";return false;}if(s<0)z=scale(-1,z);int f=-1;for(int k=0;k<nd;k++)if((dl[k]-z).n==0)f=k;if(f<0){dl[f=nd++]=z;d2[f]=z*z;}di[i][j]=di[j][i]=f;}
  for(int a=0;a<nd;a++)for(int b=0;b<a;b++)if(may0(dl[a]-dl[b])){why="distances";return false;}
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int e=b+1;e<6;e++){if(di[a][b]!=di[b][e]&&di[a][b]!=di[a][e]&&di[a][e]!=di[b][e])T.push_back({a,b,e});
   for(int f=e+1;f<6;f++){set<int>s{di[a][b],di[a][e],di[a][f],di[b][e],di[b][f],di[e][f]};if(s.size()==6)R.push_back({a,b,e,f});}}
  vector<vector<Curve>>C;for(auto&r:R)C.push_back(curves(r));if(C.empty()){why="no good four";return false;} size_t b0=0;for(size_t i=0;i<C.size();i++)if(C[i].size()<C[b0].size())b0=i;
  for(auto&c:C[b0]){int w=-1;for(size_t i=0;i<C.size();i++){bool h=false;for(auto&x:C[i])if(same(x,c))h=true;if(!h&&(w<0||C[i].size()<C[w].size()))w=i;}
   if(w<0){caps+=c.line?6:20;continue;}          // a curve common to all good fours
   for(auto&e:C[w]){Place p;OV=false;int r=intersect(c,e,p);if(r==0&&!OV)continue;if(r<0||OV){why="intersection";return false;}
    bool ok=true;for(auto&cc:C){bool f=false;for(auto&x:cc)if(may([&]{return x.line?scale(2,p.X)-(P[x.i]+P[x.j])*p.W:p.DD[x.i]-d2[x.d]*p.W;})){f=true;break;}if(!f){ok=false;break;}}if(!ok)continue;
    bool dup=false;for(auto&q:pl){OV=false;if((q.X*p.W-p.X*q.W).n==0&&(q.DD[0]*p.W-p.DD[0]*q.W).n==0&&!OV){dup=true;break;}}if(!dup)pl.push_back(p);}}
  if(pl.size()>1000){why="too many places";return false;}
  for(auto&p:pl)for(int i=0;i<6;i++){for(int k=0;k<nd;k++)p.td[i][k]=may([&]{return p.DD[i]-d2[k]*p.W;});for(int j=0;j<6;j++)p.pp[i][j]=may([&]{return p.DD[i]-p.DD[j];});}
  return true;}
 bool goodfour(const Place&p,const array<int,3>&t){for(int a=0;a<3;a++){for(int k:{di[t[0]][t[1]],di[t[0]][t[2]],di[t[1]][t[2]]})if(p.td[t[a]][k])return false;for(int b=0;b<a;b++)if(p.pp[t[a]][t[b]])return false;}return true;}
 // bit 0: p and y may occur together, bit 1: p and the mirror image y' may
 int together(const Place&p,const Place&y,const vector<char>&gp,const vector<char>&gy){ int res=3; signed char eq[6][6],e[27];memset(eq,-1,sizeof eq);memset(e,-1,sizeof e);
  OV=false;Po u=p.X*y.W-y.X*p.W,W11=p.W*p.W,W22=y.W*y.W,base=u*u+p.H*W22+y.H*W11,Q4=scale(4,p.H*y.H*(W11*W22));bool bad=OV;  // W11*W22*|py|^2 = base - sqrt(Q4), with |py'| the sign is +
  auto E=[&](int k)->int{ // may |py| (bit 0), |py'| (bit 1) be equal to: k<15 a distance of P, 15+j |p-P_j|, 21+j |y-P_j|
   if(e[k]>=0)return e[k];if(bad){overflows++;return e[k]=3;}
   OV=false;Po M=base-(k<15?d2[k]*W11*W22:k<21?p.DD[k-15]*p.W*W22:y.DD[k-21]*y.W*W11),G=M*M-Q4;if(OV){overflows++;return e[k]=3;}int s=sign(G);if(s==1||s==-1)return e[k]=0;int m=sign(M);return e[k]=m==1?1:m==-1?2:3;};
  for(size_t z=0;z<T.size();z++)if(gp[z]&&gy[z]){auto&t=T[z];bool ok=true;
   for(int a=0;a<3&&ok;a++)for(int b=0;b<3;b++){auto&x=eq[t[a]][t[b]];if(x<0)x=may([&]{return p.DD[t[a]]*y.W-y.DD[t[b]]*p.W;});if(x){ok=false;break;}}if(!ok)continue;
   int m=0;for(int k:{di[t[0]][t[1]],di[t[0]][t[2]],di[t[1]][t[2]],15+t[0],15+t[1],15+t[2],21+t[0],21+t[1],21+t[2]}){m|=E(k);if(m==3)break;}res&=m;if(!res)return 0;}
  return res;}
 // The points of S off the common curves are pairwise compatible signed places (place, side). Greedy classes of pairwise incompatible signed places: each holds at most one point of S.
 int classes(){int n=pl.size();vector<vector<char>>g(n,vector<char>(T.size()));for(int i=0;i<n;i++)for(size_t z=0;z<T.size();z++)g[i][z]=goodfour(pl[i],T[z]);
  vector<Set>A(n),B(n);for(int i=0;i<n;i++){B[i].set(i);for(int j=0;j<i;j++){int m=together(pl[i],pl[j],g[i],g[j]);if(m&1)A[i].set(j),A[j].set(i);if(m&2)B[i].set(j),B[j].set(i);}}
  // first fit; if the bound is still above GOAL, up to 200 more rounds in which whole classes are taken in another order (this never gives more classes)
  struct C{Set u,l;vector<int>m;};vector<C>col;vector<int>ord(2*n);iota(ord.begin(),ord.end(),0);unsigned rnd=1;size_t best=1<<30;
  for(int round=0;round<200;round++){col.clear();for(int e:ord){int i=e/2,s=e%2;size_t q=0;for(;q<col.size();q++){auto&x=s?col[q].l:col[q].u;auto&y=s?col[q].u:col[q].l;if((x&A[i]).none()&&(y&B[i]).none())break;}if(q==col.size())col.push_back({});(s?col[q].l:col[q].u).set(i);col[q].m.push_back(e);}
   best=min(best,col.size());if(6+caps+(int)best<=GOAL||6+caps>GOAL)break;for(size_t q=col.size();q>1;q--){rnd=rnd*1103515245u+12345u;swap(col[q-1],col[(rnd>>16)%q]);}ord.clear();for(auto&c:col)for(int e:c.m)ord.push_back(e);}
  return best;}
 bool test(){bound=6+caps+2*(int)pl.size();if(bound>GOAL)bound=6+caps+classes();if(bound>GOAL)why="bound";return bound<=GOAL;}
};

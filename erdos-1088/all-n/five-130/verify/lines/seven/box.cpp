// ratios a:b:1, 0<a<b<1, on none of the treated lines: bound the number of extra places (pairs) by bisection.
// A pair can occur in a box only if each of its conditions has a polynomial that may vanish in the box (Taylor bound at the centre).
// The squares of radius 1/256 round the 9 corners are covered by the charts of blow.py. usage: box charts.txt ROW     (row 0 = the triangle 0<a<b<1, rows 1 to 31 = the charts)
#include <bits/stdc++.h>
#include "sha256.h"
using namespace std; typedef double D; const int N=8; struct P{D c[N][N];}; vector<P> po; vector<vector<vector<int>>> pr; const int GOAL=(129-7)/2-16,MD=18; long nb=0; int worst=0;
vector<int> st; vector<D> open_; 
bool may(const P&p,D x,D y,D h,D k){ // half widths h,k
  static D B[N][N]; if(!B[0][0])for(int u=0;u<N;u++)for(int v=0;v<=u;v++)B[u][v]=(v==0||v==u)?1:B[u-1][v-1]+B[u-1][v];
  D X[N],Y[N],H[N],K[N]; X[0]=Y[0]=H[0]=K[0]=1; for(int i=1;i<N;i++)X[i]=X[i-1]*x,Y[i]=Y[i-1]*y,H[i]=H[i-1]*h,K[i]=K[i-1]*k;
  D s=0,c0=0; for(int i=0;i<N;i++)for(int j=0;j<N;j++){D t=0;for(int u=i;u<N;u++)for(int v=j;v<N;v++)if(p.c[u][v]!=0)t+=p.c[u][v]*B[u][i]*B[v][j]*X[u-i]*Y[v-j]; if(i+j)s+=fabs(t)*H[i]*K[j];else c0=fabs(t);}
  return c0<=s+1e-10; }
struct Q{int id;vector<vector<int>> c;};
bool chart=false; const D R0=0.00390625; const D CX[9]={0,0,0,1/3.,.5,.5,1,1/3.,1/3.},CY[9]={0,.5,1,1/3.,.5,1,1,2/3.,1}; // the 9 corners
void rec(D x,D y,D h,D hk,const vector<Q>&in,int dep){
  if(!chart){ if(x-h>=y+h)return; for(int i=0;i<9;i++)if(fabs(x-CX[i])+h<=R0*.999&&fabs(y-CY[i])+h<=R0*.999)return; } nb++;
  vector<int> touched; vector<Q> o; for(auto&q:in){Q r;r.id=q.id;bool ok=true;for(auto&F:q.c){vector<int>g;for(int f:F){if(st[f]<0){st[f]=may(po[f],x,y,h,hk);touched.push_back(f);}if(st[f])g.push_back(f);}if(g.empty()){ok=false;break;}r.c.push_back(g);}if(ok)o.push_back(r);}
  for(int f:touched)st[f]=-1;
  if((int)o.size()<=GOAL){worst=max(worst,(int)o.size());return;}
  if(dep>=MD){open_.push_back(x);open_.push_back(y);printf("open %.7f %.7f h %.1e n %zu\n",x,y,h,o.size());return;}
  for(int i=-1;i<2;i+=2)for(int j=-1;j<2;j+=2)rec(x+i*h/2,y+j*hk/2,h/2,hk/2,o,dep+1); }
int refuse(const char*w){printf("REFUSED: %s\n",w);return 1;}
int main(int n,char**v){ if(n!=3)return refuse("arguments"); int row=atoi(v[2]); struct L{string f,h;D a,b,c,d;}; vector<L> l;
  if(sha256(v[1])!="0bc6b551b853155a0f931e5dc9928203b9322fc98638b860483d6faba4b8c82c")return refuse("list of charts");
  {ifstream f(v[1]);L z;while(f>>z.f>>z.a>>z.b>>z.c>>z.d>>z.h)l.push_back(z);} if(l.size()!=32||row<0||row>31)return refuse("row"); L z=l[row]; chart=row>0;
  if(sha256(z.f)!=z.h)return refuse("not the file that symmetric.py or blow.py writes");
  ifstream f(z.f);int np,nq;f>>np>>nq;D top=0;for(int i=0;i<np;i++){P p;memset(&p,0,sizeof p);int t;f>>t;D s=0;while(t--){int a,b,d,c;f>>a>>b>>d>>c;if(a>=N||b>=N)return refuse("degree");p.c[a][b]+=c;s+=abs(c);}if(s>1400){for(auto&r:p.c)for(D&z:r)z/=s;s=1;}/* larger sums (chart_8*) are scaled to 1 */top=max(top,s);po.push_back(p);}
  vector<Q> all;for(int i=0;i<nq;i++){int t;f>>t;Q q;q.id=i;while(t--){int m;f>>m;vector<int>g(m);for(int&x:g)f>>x;q.c.push_back(g);}all.push_back(q);} st.assign(np,-1);
  if(np!=15720||nq!=715||!f||top>1400)return refuse("counts");
  rec((z.a+z.b)/2,(z.c+z.d)/2,(z.b-z.a)/2,(z.d-z.c)/2,all,0);
  printf("%s: row %d %s, boxes %ld, most pairs in an accepted box %d, open boxes %zu\n",open_.empty()?"CLOSED":"NOT CLOSED",row,z.f.c_str(),nb,worst,open_.size()/2);return !open_.empty();}

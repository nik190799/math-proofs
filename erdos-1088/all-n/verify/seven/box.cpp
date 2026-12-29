// ratios a:b:1, 0<a<b<1, on none of the treated lines: bound the number of extra places (pairs) by bisection.
// A pair can occur in a box only if each of its conditions has a polynomial that may vanish in the box (Taylor bound at the centre).
#include <bits/stdc++.h>
using namespace std; typedef double D; const int N=8; struct P{D c[N][N];}; vector<P> po; vector<vector<vector<int>>> pr; int GOAL,MD; long nb=0; int worst=0;
vector<int> st; vector<D> open_; 
bool may(const P&p,D x,D y,D h,D k){ // half widths h,k
  static D B[N][N]; if(!B[0][0])for(int u=0;u<N;u++)for(int v=0;v<=u;v++)B[u][v]=(v==0||v==u)?1:B[u-1][v-1]+B[u-1][v];
  D X[N],Y[N],H[N],K[N]; X[0]=Y[0]=H[0]=K[0]=1; for(int i=1;i<N;i++)X[i]=X[i-1]*x,Y[i]=Y[i-1]*y,H[i]=H[i-1]*h,K[i]=K[i-1]*k;
  D s=0,c0=0; for(int i=0;i<N;i++)for(int j=0;j<N;j++){D t=0;for(int u=i;u<N;u++)for(int v=j;v<N;v++)if(p.c[u][v]!=0)t+=p.c[u][v]*B[u][i]*B[v][j]*X[u-i]*Y[v-j]; if(i+j)s+=fabs(t)*H[i]*K[j];else c0=fabs(t);}
  return c0<=s+1e-10; }
struct Q{int id;vector<vector<int>> c;};
bool chart=false; const D R0=0.00390625; const D CX[7]={0,0,0,1/3.,.5,.5,1},CY[7]={0,.5,1,1/3.,.5,1,1};
void rec(D x,D y,D h,D hk,const vector<Q>&in,int dep){
  if(!chart){ if(x-h>=y+h)return; for(int i=0;i<7;i++)if(fabs(x-CX[i])+h<=R0*.999&&fabs(y-CY[i])+h<=R0*.999)return; } nb++;
  vector<int> touched; vector<Q> o; for(auto&q:in){Q r;r.id=q.id;bool ok=true;for(auto&F:q.c){vector<int>g;for(int f:F){if(st[f]<0){st[f]=may(po[f],x,y,h,hk);touched.push_back(f);}if(st[f])g.push_back(f);}if(g.empty()){ok=false;break;}r.c.push_back(g);}if(ok)o.push_back(r);}
  for(int f:touched)st[f]=-1;
  if((int)o.size()<=GOAL){worst=max(worst,(int)o.size());return;}
  if(dep>=MD){open_.push_back(x);open_.push_back(y);printf("open %.7f %.7f h %.1e n %zu\n",x,y,h,o.size());return;}
  for(int i=-1;i<2;i+=2)for(int j=-1;j<2;j+=2)rec(x+i*h/2,y+j*hk/2,h/2,hk/2,o,dep+1); }
int main(int n,char**v){GOAL=atoi(v[1]);MD=atoi(v[2]);ifstream f(n>3?v[3]:"curves.txt");int np,nq;f>>np>>nq;for(int i=0;i<np;i++){P p;memset(&p,0,sizeof p);int t;f>>t;while(t--){int a,b,d,c;f>>a>>b>>d>>c;if(a>=N||b>=N)return 1;p.c[a][b]+=c;}po.push_back(p);}
  vector<Q> all;for(int i=0;i<nq;i++){int t;f>>t;Q q;q.id=i;while(t--){int m;f>>m;vector<int>g(m);for(int&x:g)f>>x;q.c.push_back(g);}all.push_back(q);} st.assign(np,-1);
  if(np!=15720||nq!=715||GOAL!=71||!f){puts("REFUSED");return 1;}
  if(n>3){chart=true;D a=atof(v[4]),b=atof(v[5]),c=atof(v[6]),d=atof(v[7]);rec((a+b)/2,(c+d)/2,(b-a)/2,(d-c)/2,all,0);} else rec(.5,.5,.5,.5,all,0); printf("boxes %ld largest accepted %d open boxes %zu %s\n",nb,worst,open_.size()/2,open_.empty()?"CLOSED":"NOT CLOSED");return !open_.empty();}

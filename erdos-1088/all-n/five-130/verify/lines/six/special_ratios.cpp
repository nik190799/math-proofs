// Types with two free ratios, at the special ratios that blow_up.cpp writes to points_N_C.txt (with the SHA-256 sum of the file in points_N_C.sum) (none of them on a degenerate line). usage: special_ratios N
// The ratio is replaced by a box of half width 1e-14. All places above the line are found with intervals, and |S| is bounded by 6 + (capacity of the common curves) + (number of classes of
// pairwise incompatible signed places), as in exact.h.
#include "interval.h"
#include "../seven/sha256.h"
typedef bitset<1024> Set; const int GOAL=129;
struct Places:Core{ vector<Q>pl; int caps;                 // pl: boxes, each of which holds at most one point of S above the line
 bool find(){
  vector<K>Ks;for(auto&r:R){vector<B>q;for(int i:r)q.push_back({P[i],c(0)});vector<vector<I>>d(4,vector<I>(4));for(int i=0;i<4;i++)for(int j=0;j<4;j++)d[i][j]=PD[r[i]][r[j]];Ks.push_back(curves(q,d,{r[0],r[1],r[2],r[3]}));}
  if(Ks.size()<2)return false;for(int i=0;i<m;i++)known[i]={P[i],c(0)};vector<Q>Y;caps=0;
  for(auto&cv:Ks[0].v){vector<Q>by;bool have=false;int used=0;for(size_t w=1;w<Ks.size()&&used<4;w++){vector<B>o;bool ok=true;for(auto&d:Ks[w].v)if(!inter(cv,d,o)){ok=false;break;}if(!ok)continue;used++;
     vector<Q>s;for(auto&b:o){if(b.y.h<0)continue;Q q=mk(b);bool al=true;for(auto&r:R)if(good5R(q,r)){al=false;break;}if(al)s.push_back(q);}if(!have||s.size()<by.size())by=s,have=true;}
    if(!have){caps+=cv.line?6:CIR;continue;}for(auto&q:by)Y.push_back(q);if(Y.size()>4000)return false;}
  int n=Y.size();vector<int>f(n);iota(f.begin(),f.end(),0);auto F=[&](int a){while(f[a]!=a)a=f[a]=f[f[a]];return a;};
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(meet(Y[i].z.x,Y[j].z.x)&&meet(Y[i].z.y,Y[j].z.y))f[F(i)]=F(j);
  map<int,vector<int>>cl;for(int i=0;i<n;i++)cl[F(i)].push_back(i);pp=nullptr;auto single=[&](const Q&q){return one(q)||one(q,true);};
  for(auto&z:cl){vector<B>g;for(int i:z.second){bool put=false;for(auto&b:g){B u={hull(b.x,Y[i].z.x),hull(b.y,Y[i].z.y)};if(single(mk(u))){b=u;put=true;break;}}if(!put)g.push_back(Y[i].z);}for(auto&b:g)pl.push_back(mk(b));if(pl.size()>1000)return false;}
  return true;}
 int bound(){int n=pl.size();vector<vector<array<int,3>>>G(n);for(int i=0;i<n;i++)for(auto&t:T)if(good4(pl[i],t))G[i].push_back(t);vector<Set>U(n),V(n);
  for(int i=0;i<n;i++){V[i].set(i);for(int j=0;j<i;j++){bool a=true,b=true;const Q&p=pl[i],&y=pl[j];I dx=sq(p.z.x-y.z.x),e1=dx+sq(p.z.y-y.z.y),e2=dx+sq(p.z.y+y.z.y);for(auto&t:G[i])if(good4(y,t)){if(good5(p,y,e1,t))a=false;if(good5(p,y,e2,t))b=false;}if(a)U[i].set(j),U[j].set(i);if(b)V[i].set(j),V[j].set(i);}}
  struct C{Set u,l;};vector<C>col;for(int i=0;i<n;i++)for(int s=0;s<2;s++){size_t q=0;for(;q<col.size();q++){auto&x=s?col[q].l:col[q].u;auto&y=s?col[q].u:col[q].l;if((x&U[i]).none()&&(y&V[i]).none())break;}if(q==col.size())col.push_back({});(s?col[q].l:col[q].u).set(i);}
  return 6+caps+col.size();}
};
int main(int ac,char**av){ if(ac!=2||sha256("six_two.txt")!="94e3ee2b3f2c2452e1ba8232b589038cecb13c444fa9d3d13bb0a29abdaedaee"){puts("REFUSED: input");return 1;} int N=atoi(av[1]);if(N<0||N>3){puts("REFUSED: type");return 1;}
 fesetround(FE_UPWARD);string l;long long A[6][3];{ifstream f("six_two.txt");for(int i=0;i<=N;i++)getline(f,l);stringstream q(l);for(auto&r:A)for(auto&x:r)q>>x;} int n=0,ok=0,top=0,want=0;
 for(int ch=0;ch<3;ch++){string nm="points_"+to_string(N)+"_"+to_string(ch),sum;ifstream f(nm+".txt"),g(nm+".sum");int here=0,m0=n;if(!f||!(g>>sum>>here)||sum!=sha256(nm+".txt")){puts("REFUSED: points");return 1;}D x,y;while(f>>x>>y){Places K;const D h=1e-14;I X[3];X[ch]=c(1);X[(ch+1)%3]=iv(x-h,x+h);X[(ch+2)%3]=iv(y-h,y+h);
   auto form=[&](const long long*a,const long long*b){I r=c(0);for(int k=0;k<3;k++)r=r+c(a[k]-b[k])*X[k];return r;};const long long o[3]={0,0,0};
   for(int i=0;i<6;i++){for(int k=0;k<3;k++)K.L[i][k]=A[i][k];K.P[i]=form(A[i],o);}K.set();for(int i=0;i<6;i++)for(int j=0;j<6;j++)K.PD[i][j]=sq(form(A[i],A[j]));
   n++;int b=K.find()?K.bound():9999;if(b<=GOAL)ok++,top=max(top,b);else printf("open: chart %d (%.12f,%.12f) bound %d\n",ch,x,y,b);}want+=here;if(n-m0!=here){puts("REFUSED: number of points");return 1;}}
 bool c=n==ok&&n==want;printf("%s: type %d, special ratios %d, with |S| <= %d proved %d\n",c?"CLOSED":"NOT CLOSED",N,n,top,ok);return !c;}

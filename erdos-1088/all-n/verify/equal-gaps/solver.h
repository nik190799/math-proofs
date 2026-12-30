// Branching search for n<=3 points above the axis (one from each mirrored pair) with given boxes and types: is there a way to spoil EVERY five (n' outside points, any signs, + points of P)
// by an equality that the boxes allow, consistent with exact linear algebra in (x_m,u_m)?  Distances between outside points are symbols e[m][l][sign]; each symbol has one value.
#include "linear.h"
typedef array<U,9> R9; // up to 4 points: x0,u0,...,x3,u3,const
struct Sys{int n=0;R9 r[8];int pv[8];R9 red(R9 v)const{for(int k=0;k<n;k++)if(v[pv[k]]){U f=v[pv[k]];for(int c=0;c<9;c++)if(r[k][c])v[c]=sub(v[c],mul(f,r[k][c]));}return v;}
 int add(const R9&w){R9 v=red(w);int c=0;while(c<8&&!v[c])c++;if(c==8)return v[8]?-1:0;U f=inv(v[c]);for(auto&x:v)x=mul(x,f);for(int k=0;k<n;k++)if(r[k][c]){U g=r[k][c];for(int d=0;d<9;d++)r[k][d]=sub(r[k][d],mul(g,v[d]));}r[n]=v;pv[n++]=c;return 1;}
 int st(const R9&w)const{R9 v=red(w);for(int c=0;c<8;c++)if(v[c])return 0;return v[8]?-1:1;}}; // 1 identity, -1 contradiction, 0 open
// rational a/b with |a|,b<2^30 from its residue modulo 2^61-1; false if there is none (see far_solver.h)
static bool rat(U v,D&x){__int128 r0=PR,r1=v,t0=0,t1=1;while(r1>=(1LL<<30)){__int128 q=r0/r1,t=r0-q*r1;r0=r1;r1=t;t=t0-q*t1;t0=t1;t1=t;}if(t1==0||t1>=(1LL<<30)||t1<=-(1LL<<30))return false;x=(D)(long)r1/(D)(long)t1;return true;}
static R9 dif(const R9&a,const R9&b){R9 c;for(int i=0;i<9;i++)c[i]=sub(a[i],b[i]);return c;}
struct St{Sys S;R9 val[12];bool has[12];int uf[12];};
struct Solver{int n;const Nd*N[4];R9 L[4][6],K2[6];I E[12];int id[4][4];vector<R9>forbid1;vector<array<R9,2>>forbid2;long nodes=0,lim=20000;bool hit=false;
 // term: 0..5 -> const k ; 10+m*6+i -> L_i(p_m); 100+e
 struct Five{int o[4],sg[4],no;int P[4],np;};vector<array<int,10>>F;
 I iv(int t){return t<10?I{(D)t,(D)t}:t<100?N[(t-10)/6]->d[(t-10)%6]:E[t-100];}
 R9 lin(int t){return t<10?K2[t]:L[(t-10)/6][(t-10)%6];}
 bool init(vector<const Nd*>v){n=v.size();for(int m=0;m<n;m++)N[m]=v[m];auto Z=R9{};for(int k=0;k<6;k++){K2[k]=Z;K2[k][8]=k*k;}
  for(int m=0;m<n;m++)for(int i=0;i<6;i++){R9 a=Z;a[2*m]=md(-2*i);a[2*m+1]=1;a[8]=i*i;L[m][i]=a;}
  int e=0;for(int m=0;m<n;m++)for(int l=0;l<m;l++){id[m][l]=id[l][m]=e;for(int s=0;s<2;s++)E[2*e+s]=dist(N[m]->b,N[l]->b,s?-1:1);e++;}
  St s;for(int i=0;i<12;i++)s.has[i]=false,s.uf[i]=i;
  for(int m=0;m<n;m++){for(int c=0;c<39;c++){auto&v=CV[c];R9 a=v.c?dif(L[m][v.i],K2[v.k]):R9{};if(!v.c){a[2*m]=2;a[8]=md(-v.i);}if(N[m]->t>>c&1){if(s.S.add(a)<0)return false;}else if(N[m]->A>>c&1)forbid1.push_back(a);}
   if(N[m]->ax!=-99){R9 a=Z,b=Z;a[2*m]=2;a[8]=md(-N[m]->ax);b[2*m+1]=4;b[8]=md(-(long)N[m]->ax*N[m]->ax);forbid2.push_back({a,b});}
   for(int l=0;l<m;l++){R9 a=Z,b=Z;a[2*m]=1;a[2*l]=PR-1;b[2*m+1]=1;b[2*l+1]=PR-1;forbid2.push_back({a,b});}}
  // all fives with >=2 outside points (all n' <= n)
  for(int o=1;o<(1<<n);o++){int c=__builtin_popcount(o);if(c<2)continue;vector<int>O;for(int m=0;m<n;m++)if(o>>m&1)O.push_back(m);for(int sg=0;sg<(1<<(c-1));sg++)for(int a=0;a<64;a++)if(__builtin_popcount(a)==5-c){vector<int>T;for(int i=0;i<6;i++)if(a>>i&1)T.push_back(i);array<int,10>f;int k=0;
    for(size_t i=0;i<T.size();i++)for(size_t j=0;j<i;j++)f[k++]=T[i]-T[j];for(int m:O)for(int i:T)f[k++]=10+6*m+i;for(int i=0;i<c;i++)for(int j=0;j<i;j++)f[k++]=100+2*id[O[i]][O[j]]+(((sg>>i)^(sg>>j))&1);
    bool ap=false;for(int i=0;i<10;i++)for(int j=0;j<i;j++)if(f[i]<10&&f[i]==f[j])ap=true;if(!ap)F.push_back(f);}}
  if(!cons(s))return false;return go(s);}
 int fd(St&s,int e){while(s.uf[e]!=e)e=s.uf[e];return e;}
 bool cons(St&s){for(auto&a:forbid1)if(s.S.st(a)==1)return false;for(auto&a:forbid2)if(s.S.st(a[0])==1&&s.S.st(a[1])==1)return false;
  for(int m=0;m<n;m++)for(int w=0;w<2;w++){R9 a{};a[2*m+w]=1;R9 v=s.S.red(a);bool z=true;for(int k=0;k<8;k++)if(v[k])z=false;D x;if(!z||!rat(v[8],x))continue;     // x_m or u_m is determined: does the value fit to the box?
   auto&B=N[m]->b;I r{B.x0,B.x1};if(w){I X=sqi(B.x0,B.x1),Y=sqi(B.y0,B.y1);r={X.l+Y.l,X.h+Y.h};}if(x<r.l-1e-7*(1+fabs(r.l))||x>r.h+1e-7*(1+fabs(r.h)))return false;}
  for(int e=0;e<n*(n-1);e+=2){int a=fd(s,e),b=fd(s,e+1);if(a==b)return false;if(s.has[a]&&s.has[b]&&s.S.st(dif(s.val[a],s.val[b]))==1)return false;}return true;}
 // status of equality t1=t2: 1 holds, -1 impossible, 0 may be imposed
 int stat(St&s,int a,int b){if(!meet(iv(a),iv(b)))return-1;if(a<100&&b<100)return s.S.st(dif(lin(a),lin(b)));if(a>=100&&b>=100){int x=fd(s,a-100),y=fd(s,b-100);if(x==y)return 1;if(s.has[x]&&s.has[y])return s.S.st(dif(s.val[x],s.val[y]));return 0;}if(a<100)swap(a,b);int x=fd(s,a-100);if(!s.has[x])return 0;return s.S.st(dif(s.val[x],lin(b)));}
 bool impose(St&s,int a,int b){if(a<100&&b<100)return s.S.add(dif(lin(a),lin(b)))>=0&&cons(s);if(a>=100&&b>=100){int x=fd(s,a-100),y=fd(s,b-100);if(s.has[x]&&s.has[y]){if(s.S.add(dif(s.val[x],s.val[y]))<0)return false;s.uf[x]=y;}else{if(s.has[x])swap(x,y);s.uf[x]=y;}return cons(s);}
  if(a<100)swap(a,b);int x=fd(s,a-100);if(s.has[x]){if(s.S.add(dif(s.val[x],lin(b)))<0)return false;}else s.has[x]=true,s.val[x]=lin(b);return cons(s);}
 bool go(St&s){if(++nodes>lim){hit=true;return true;}vector<pair<int,int>>bst;bool any=false;
  for(auto&f:F){vector<pair<int,int>>c;bool ok=false;for(int i=0;i<10&&!ok;i++)for(int j=0;j<i;j++){int t=stat(s,f[i],f[j]);if(t==1){ok=true;break;}if(t==0)c.push_back({f[i],f[j]});}if(ok)continue;if(c.empty())return false;if(!any||c.size()<bst.size())bst=c,any=true;if(bst.size()==1)break;}
  if(!any)return true;for(auto&c:bst){St t=s;if(!impose(t,c.first,c.second))continue;if(go(t))return true;}return false;}};
static long sc=0,sno=0,shit=0;
static bool solv(vector<const Nd*>v,long lim=20000)      // false: impossible. A search that reaches the limit counts as possible.
{Solver S;S.lim=lim;bool r=S.init(v);sc++;if(!r)sno++;if(S.hit)shit++;return r;}

// Search for up to three FAR points above the axis: p=(5/2+r cos th, r sin th), r>=17.5, box = (s=1/r, th). Same search as in solver.h; "may this equality hold" is decided from
//  g_i=|p-i|-r (bounded, interval), the differences del[m][l]=r_m-r_l (interval, tightened by every imposed equality) and the angle between the points.
#include "linear.h"
typedef array<U,9> R9;
struct Sys{int n=0;R9 r[8];int pv[8];R9 red(R9 v)const{for(int k=0;k<n;k++)if(v[pv[k]]){U f=v[pv[k]];for(int c=0;c<9;c++)if(r[k][c])v[c]=sub(v[c],mul(f,r[k][c]));}return v;}
 int add(const R9&w){R9 v=red(w);int c=0;while(c<8&&!v[c])c++;if(c==8)return v[8]?-1:0;U f=inv(v[c]);for(auto&x:v)x=mul(x,f);for(int k=0;k<n;k++)if(r[k][c]){U g=r[k][c];for(int d=0;d<9;d++)r[k][d]=sub(r[k][d],mul(g,v[d]));}r[n]=v;pv[n++]=c;return 1;}
 int st(const R9&w)const{R9 v=red(w);for(int c=0;c<8;c++)if(v[c])return 0;return v[8]?-1:1;}};
static R9 dif(const R9&a,const R9&b){R9 c;for(int i=0;i<9;i++)c[i]=sub(a[i],b[i]);return c;}
// rational a/b with |a|,b<2^30 from its residue modulo p=2^61-1; false if there is none. The values asked for here are x_p and x_p+-x_q; by Hadamard's inequality in the coordinates x-5/2,
// |p-(5/2,0)|^2 (rows of norm at most 8) their numerators and denominators are below 2^23, so the answer is unique and right.
static bool rat(U v,D&x){__int128 r0=PR,r1=v,t0=0,t1=1;while(r1>=(1LL<<30)){__int128 q=r0/r1,t=r0-q*r1;r0=r1;r1=t;t=t0-q*t1;t0=t1;t1=t;}if(t1==0||t1>=(1LL<<30)||t1<=-(1LL<<30))return false;x=(D)(long)r1/(D)(long)t1;return true;}
static const D BIG=1e30,EP=1e-9;
struct FN{D s0,s1,t0,t1,r0,r1;/* r1=BIG if s0=0 */I g[6];U A=0,t=0;string nm;};
static I mulI(I a,I b){D v[4]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};return{*min_element(v,v+4),*max_element(v,v+4)};}
static void ffin(FN&n){n.r0=1/n.s1;n.r1=n.s0>0?1/n.s0:BIG;I c{cos(n.t1)-EP,cos(n.t0)+EP},s{n.s0,n.s1};n.A=0;
 for(int i=0;i<6;i++){D t=i-2.5;I sc=mulI(s,c);I nu=mulI({2,2},c);nu={-max(t*nu.l,t*nu.h)+n.s0*t*t,-min(t*nu.l,t*nu.h)+n.s1*t*t};D a=1-max(2*t*sc.l,2*t*sc.h)+n.s0*n.s0*t*t,b=1-min(2*t*sc.l,2*t*sc.h)+n.s1*n.s1*t*t;I dn{1+sqrt(max(0.,a)),1+sqrt(b)};I q=mulI(nu,{1/dn.h,1/dn.l});n.g[i]={q.l-EP,q.h+EP};}
 I x=mulI(c,{n.r0,n.r1});for(int m=1;m<10;m++)if(x.l<=m/2.-2.5+EP&&x.h>=m/2.-2.5-EP)n.A|=1ULL<<(30+m-1);}
struct FSt{Sys S;R9 val[12];bool has[12];int uf[12],vt[12];D dl[4][4],dh[4][4],ll[4][4],lh[4][4];/* r_m-r_l, r_l/r_m */ vector<pair<int,int>>rec;};
struct FSolver{int n;const FN*N[4];R9 L[4][6],K2[6];int id[4][4],ea[12],eb[12];D S0[12],S1[12];vector<R9>forbid1;vector<array<R9,2>>forbid2;long nodes=0,lim=20000;bool hit=false;vector<array<int,10>>F;
 R9 lin(int t){return t<10?K2[t]:L[(t-10)/6][(t-10)%6];}
 bool init(vector<const FN*>v){n=v.size();for(int m=0;m<n;m++)N[m]=v[m];auto Z=R9{};for(int k=0;k<6;k++){K2[k]=Z;K2[k][8]=k*k;}
  for(int m=0;m<n;m++)for(int i=0;i<6;i++){R9 a=Z;a[2*m]=md(-2*i);a[2*m+1]=1;a[8]=i*i;L[m][i]=a;}
  FSt s;for(int i=0;i<12;i++)s.has[i]=false,s.uf[i]=i;
  int e=0;for(int m=0;m<n;m++)for(int l=0;l<m;l++){id[m][l]=id[l][m]=e;for(int q=0;q<2;q++){ea[2*e+q]=m;eb[2*e+q]=l;D a,b;if(q){a=N[m]->t0+N[l]->t0;b=N[m]->t1+N[l]->t1;}else{a=max(max(N[m]->t0-N[l]->t1,N[l]->t0-N[m]->t1),0.);b=max(N[m]->t1-N[l]->t0,N[l]->t1-N[m]->t0);}
     // sin^2(angle/2), angle in [0,2pi]
     D x=sin(a/2),y=sin(b/2);S0[2*e+q]=max(0.,min(x*x,y*y)-1e-12);S1[2*e+q]=(a<=M_PI&&b>=M_PI)?1:max(x*x,y*y)+1e-12;}e++;}
  for(int m=0;m<n;m++)for(int l=0;l<n;l++)s.ll[m][l]=m==l?1:N[l]->r0*N[m]->s0*(1-EP),s.lh[m][l]=m==l?1:min(BIG,N[l]->r1*N[m]->s1)*(1+EP);
  for(int m=0;m<n;m++)for(int l=0;l<n;l++)s.dl[m][l]=m==l?0:max(-BIG,N[m]->r0-N[l]->r1)-EP,s.dh[m][l]=m==l?0:min(BIG,N[m]->r1-N[l]->r0)+EP;
  for(int m=0;m<n;m++){for(int c=30;c<39;c++){auto&v=CV[c];R9 a=Z;a[2*m]=2;a[8]=md(-v.i);if(N[m]->t>>c&1){if(s.S.add(a)<0)return false;}else if(N[m]->A>>c&1)forbid1.push_back(a);}
   for(int l=0;l<m;l++){R9 a=Z,b=Z;a[2*m]=1;a[2*l]=PR-1;b[2*m+1]=1;b[2*l+1]=PR-1;forbid2.push_back({a,b});}}
  for(int o=1;o<(1<<n);o++){int c=__builtin_popcount(o);if(c<2)continue;vector<int>O;for(int m=0;m<n;m++)if(o>>m&1)O.push_back(m);for(int sg=0;sg<(1<<(c-1));sg++)for(int a=0;a<64;a++)if(__builtin_popcount(a)==5-c){vector<int>T;for(int i=0;i<6;i++)if(a>>i&1)T.push_back(i);array<int,10>f;int k=0;
    for(size_t i=0;i<T.size();i++)for(size_t j=0;j<i;j++)f[k++]=T[i]-T[j];for(int m:O)for(int i:T)f[k++]=10+6*m+i;for(int i=0;i<c;i++)for(int j=0;j<i;j++)f[k++]=100+2*id[O[i]][O[j]]+(((sg>>i)^(sg>>j))&1);
    bool ap=false;for(int i=0;i<10;i++)for(int j=0;j<i;j++)if(f[i]<10&&f[i]==f[j])ap=true;if(!ap)F.push_back(f);}}
  st0=s;if(!cons(s))return false;return go(s);}
 FSt st0;void start(FSt&s){s=st0;}
 int fd(FSt&s,int e){while(s.uf[e]!=e)e=s.uf[e];return e;}
 bool cons(FSt&s){for(auto&a:forbid1)if(s.S.st(a)==1)return false;for(auto&a:forbid2)if(s.S.st(a[0])==1&&s.S.st(a[1])==1)return false;
  for(int e=0;e<n*(n-1);e+=2){int a=fd(s,e),b=fd(s,e+1);if(a==b)return false;if(s.has[a]&&s.has[b]&&s.S.st(dif(s.val[a],s.val[b]))==1)return false;}
  // propagate differences, then re-check every imposed equality
  for(int it=0;it<2;it++){for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&i!=k&&j!=k){s.dl[i][j]=max(s.dl[i][j],s.dl[i][k]+s.dl[k][j]);s.dh[i][j]=min(s.dh[i][j],s.dh[i][k]+s.dh[k][j]);s.ll[i][j]=max(s.ll[i][j],s.ll[i][k]*s.ll[k][j]*(1-EP));s.lh[i][j]=min(s.lh[i][j],s.lh[i][k]*s.lh[k][j]*(1+EP));}
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){I mu=mulI({s.dl[i][j],s.dh[i][j]},{N[i]->s0,N[i]->s1});s.ll[i][j]=max(s.ll[i][j],1-mu.h-EP*(1+fabs(mu.h)));s.lh[i][j]=min(s.lh[i][j],1-mu.l+EP*(1+fabs(mu.l)));
     if(s.ll[i][j]>0)s.lh[j][i]=min(s.lh[j][i],1/s.ll[i][j]*(1+EP));if(s.lh[i][j]>0)s.ll[j][i]=max(s.ll[j][i],1/s.lh[i][j]*(1-EP));if(s.ll[i][j]>s.lh[i][j]*(1+EP))return false;}}
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(s.dl[i][j]>s.dh[i][j]+1e-7)return false;
  for(int m=0;m<n;m++){I c{cos(N[m]->t1)-EP,cos(N[m]->t0)+EP};R9 a{};a[2*m]=1;D x;R9 v=s.S.red(a);if(!v[0]&&!v[1]&&!v[2]&&!v[3]&&!v[4]&&!v[5]&&!v[6]&&!v[7]){if(rat(v[8],x)){I w=mulI(c,{N[m]->r0,N[m]->r1});x-=2.5;if(x<w.l-1e-7||x>w.h+1e-7)return false;}continue;}
   for(int l=0;l<m;l++)for(int sg=-1;sg<2;sg+=2){R9 b=a;b[2*l]=sg>0?1:PR-1;v=s.S.red(b);bool z=true;for(int k=0;k<8;k++)if(v[k])z=false;if(!z||!rat(v[8],x))continue;if(sg>0)x-=5; // r_m cos_m + sg r_l cos_l = x
     I mu=mulI({s.dl[m][l],s.dh[m][l]},{N[m]->s0,N[m]->s1});mu.h=min(mu.h,1.);if(mu.l<-1e6)continue;I cl{cos(N[l]->t1)-EP,cos(N[l]->t0)+EP};I w=mulI({1-mu.h-EP,1-mu.l+EP},cl);if(sg<0)w={-w.h,-w.l};w={w.l+c.l-1e-7,w.h+c.h+1e-7};I rr=mulI({x,x},{N[m]->s0,N[m]->s1});if(!meet(w,rr))return false;}}
  for(auto&r:s.rec)if(!pos(s,r.first,r.second))return false;return true;}
 // (e/r_m)^2 as an interval, m an end of the symbol e
 I ratio(FSt&s,int e,int m){int l=ea[e]==m?eb[e]:ea[e];D dl=s.dl[m][l],dh=s.dh[m][l];I mu=mulI({dl,dh},{N[m]->s0,N[m]->s1});mu.h=min(mu.h,1-s.ll[m][l]);mu.l=max(mu.l,1-s.lh[m][l]);mu.h=max(mu.h,mu.l);
  auto f=[&](D u,D S){return u*u+4*(1-u)*S;};D u=min(max(2*S0[e],mu.l),mu.h);D lo=f(u,S0[e]),hi=max(f(mu.l,S1[e]),f(mu.h,S1[e]));return{lo-1e-9*(1+fabs(lo)),hi+1e-9*(1+fabs(hi))};}
 // |p-q|=|p-i| <=> r_q/r_p = 2(c+h)/(1-h^2), c=cos(angle), h=g_i(p)/r_q  (exact identity: (r_p+g)^2=r_p^2+r_q^2-2c r_p r_q)
 I lamI(int e,int p,int i){int q=ea[e]==p?eb[e]:ea[e];I h=mulI(N[p]->g[i],{N[q]->s0,N[q]->s1});D a=max(fabs(h.l),fabs(h.h));I c{1-2*S1[e]+h.l-EP,1-2*S0[e]+h.h+EP};I w=mulI(c,{2.,2/(1-a*a)});return{w.l-EP,w.h+EP};}
 bool pos(FSt&s,int a,int b){if(a>b)swap(a,b);if(a<10&&b<10)return a==b;if(a<10&&b<100)return false; // |p-i|>=15>5
  if(a>=10&&b<100){int m=(a-10)/6,i=(a-10)%6,l=(b-10)/6,j=(b-10)%6;I x=N[m]->g[i],y=N[l]->g[j];if(m==l)return meet(x,y);D lo=y.l-x.h,hi=y.h-x.l;return lo<=s.dh[m][l]+EP&&hi>=s.dl[m][l]-EP;}
  int e=b-100,m=ea[e],l=eb[e];
  if(a<10){if(s.dl[m][l]>a+EP||s.dh[m][l]<-a-EP)return false;return 4*N[m]->r0*N[l]->r0*S0[e]<=a*a+1e-6;}
  if(a<100){int p=(a-10)/6,i=(a-10)%6;I g=N[p]->g[i];I w=mulI(g,{N[p]->s0,N[p]->s1});I v{(1+w.l)*(1+w.l)-EP,(1+w.h)*(1+w.h)+EP};if(p!=m&&p!=l){// |q-r|=|p-i|, third point: use r_p through differences
     // compare with r_m: (r_p+g)/r_m = 1+(g-del[m][p])/r_m
     D dl=s.dl[m][p],dh=s.dh[m][p];I z=mulI({g.l-dh,g.h-dl},{N[m]->s0,N[m]->s1});z={max(0.,1+z.l),max(0.,1+z.h)};return meet(ratio(s,e,m),{z.l*z.l-EP*(1+z.l*z.l),z.h*z.h*(1+EP)+EP});}
   I z=lamI(e,p,i);return z.h>0&&z.l<=s.lh[p][p==m?l:m]*(1+EP)&&z.h>=s.ll[p][p==m?l:m]*(1-EP)&&meet(ratio(s,e,p),v);}
  int f=a-100;for(int p:{m,l})if(p==ea[f]||p==eb[f])if(!meet(ratio(s,e,p),ratio(s,f,p)))return false;return true;}
 void tight(FSt&s,int a,int b){if(a>b)swap(a,b);if(a>=10&&a<100&&b>=100){int e=b-100,p=(a-10)/6;if(p==ea[e]||p==eb[e]){int q=ea[e]==p?eb[e]:ea[e];I w=lamI(e,p,(a-10)%6);s.ll[p][q]=max(s.ll[p][q],w.l);s.lh[p][q]=min(s.lh[p][q],w.h);}return;}
  if(a<10&&b>=100){int m=ea[b-100],l=eb[b-100];s.dl[m][l]=max(s.dl[m][l],-(D)a);s.dh[m][l]=min(s.dh[m][l],(D)a);s.dl[l][m]=max(s.dl[l][m],-(D)a);s.dh[l][m]=min(s.dh[l][m],(D)a);}
  if(a>=10&&b<100){int m=(a-10)/6,i=(a-10)%6,l=(b-10)/6,j=(b-10)%6;if(m==l)return;I x=N[m]->g[i],y=N[l]->g[j];D lo=y.l-x.h,hi=y.h-x.l;s.dl[m][l]=max(s.dl[m][l],lo);s.dh[m][l]=min(s.dh[m][l],hi);s.dl[l][m]=max(s.dl[l][m],-hi);s.dh[l][m]=min(s.dh[l][m],-lo);}}
 // vt[x] = the term (k or L_i(p_m)) that is the value of the class x: an equality with a symbol that has a value is an equality of two terms
 int stat(FSt&s,int a,int b){if(!pos(s,a,b))return-1;if(a<100&&b<100)return s.S.st(dif(lin(a),lin(b)));if(a>=100&&b>=100){int x=fd(s,a-100),y=fd(s,b-100);if(x==y)return 1;if(s.has[x]&&s.has[y])return stat(s,s.vt[x],s.vt[y]);if(s.has[x]&&!pos(s,s.vt[x],b))return-1;if(s.has[y]&&!pos(s,s.vt[y],a))return-1;return 0;}if(a<100)swap(a,b);int x=fd(s,a-100);if(!s.has[x])return 0;return stat(s,s.vt[x],b);}
 bool impose(FSt&s,int a,int b){tight(s,a,b);s.rec.push_back({a,b});if(a<100&&b<100)return s.S.add(dif(lin(a),lin(b)))>=0&&cons(s);if(a>=100&&b>=100){int x=fd(s,a-100),y=fd(s,b-100);if(s.has[x]&&s.has[y]){s.uf[x]=y;return impose(s,s.vt[x],s.vt[y]);}
   if(s.has[x])swap(x,y);if(s.has[y]){for(int e=0;e<n*(n-1);e++)if(fd(s,e)==x){tight(s,s.vt[y],100+e);s.rec.push_back({s.vt[y],100+e});}}s.uf[x]=y;return cons(s);}
  if(a<100)swap(a,b);int x=fd(s,a-100);if(s.has[x])return impose(s,s.vt[x],b);s.has[x]=true;s.val[x]=lin(b);s.vt[x]=b;for(int e=0;e<n*(n-1);e++)if(e!=a-100&&fd(s,e)==x){tight(s,b,100+e);s.rec.push_back({b,100+e});}return cons(s);}
 bool go(FSt&s){if(++nodes>lim){hit=true;return true;}vector<pair<int,int>>bst;bool any=false;
  for(auto&f:F){vector<pair<int,int>>c;bool ok=false;for(int i=0;i<10&&!ok;i++)for(int j=0;j<i;j++){int t=stat(s,f[i],f[j]);if(t==1){ok=true;break;}if(t==0)c.push_back({f[i],f[j]});}if(ok)continue;if(c.empty())return false;if(!any||c.size()<bst.size())bst=c,any=true;if(bst.size()==1)break;}
  if(!any)return true;for(auto&c:bst){FSt t=s;if(!impose(t,c.first,c.second))continue;if(go(t))return true;}return false;}};
static long sc=0,sno=0,shit=0;
static bool fsolv(vector<const FN*>v,long lim=20000){FSolver S;S.lim=lim;bool r=S.init(v);sc++;if(!r)sno++;if(S.hit)shit++;return r;}

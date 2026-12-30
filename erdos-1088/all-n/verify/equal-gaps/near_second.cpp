// P = {0,...,5}. Second program for the bound 9 of near.cpp; it uses neither linear.h nor solver.h. Result: no 10 pairs in the open places (y<20).
// usage: near_second K   (K=0,...,3: the sets whose last node has a number K, K+4, K+8, ...)
// Exact part: coordinates X=2x-5, W=4|p-(5/2,0)|^2, elimination without fractions in integers (no prime). Pair test: branching over the first triple that is not covered; determined points must lie
// in their boxes. Triple test: fives of three points and two points of P with ten disjoint intervals of distances, then one linear system in which the six numbers 4|pq|^2 are unknowns too.
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef __int128 Z; typedef unsigned long long U;
struct I{D l,h;}; static bool mt(I a,I b){return a.l<=b.h&&b.l<=a.h;}
static const D E=1e-9;
static I hy(D xl,D xh,D yl,D yh){D ax=max(0.,max(xl,-xh)),ay=max(0.,max(yl,-yh));return{sqrt(ax*ax+ay*ay)-E,sqrt(pow(max(-xl,xh),2)+pow(max(-yl,yh),2))+E};}
static vector<array<int,3>> T; 
// special curves: (i,k): |p-i|=k id 5*i+k-1 ; x=m/2: id 30+m-1
struct Nd{D x0,x1,y0,y1;I d[6];U A,t;int ax;string nm;bool strip;};
typedef array<Z,5> R; // X_p, W_p, X_q, W_q, rhs with X=2x-5, W=4|p-(5/2,0)|^2 : 4|p-i|^2 = W - 2 a X + a^2, a=2i-5
static Z gc(Z a,Z b){if(a<0)a=-a;if(b<0)b=-b;while(b){Z t=a%b;a=b;b=t;}return a;}
static void nrm(R&r){Z g=0;for(Z z:r)g=gc(g,z);if(g>1)for(auto&z:r)z/=g;}
static R curve(int c,int w){R r{};if(c<30){int a=2*(c/5)-5,k=c%5+1;r[2*w]=-2*a;r[2*w+1]=1;r[4]=4*k*k-a*a;}else{r[2*w]=1;r[4]=(c-29)-5;}return r;}
static R ceq(int i,int j){int a=2*i-5,b=2*j-5;R r{-2*a,1,2*b,-1,b*b-a*a};return r;}
struct S{int n=0;R r[4];int p[4];R red(R v)const{for(int k=0;k<n;k++)if(v[p[k]]!=0){Z f=v[p[k]],g=r[k][p[k]];for(int c=0;c<5;c++)v[c]=v[c]*g-f*r[k][c];nrm(v);}return v;}
 int st(const R&w)const{R v=red(w);for(int c=0;c<4;c++)if(v[c]!=0)return 0;return v[4]!=0?-1:1;}
 int add(const R&w){R v=red(w);int c=0;while(c<4&&v[c]==0)c++;if(c==4)return v[4]!=0?-1:1;for(int k=0;k<n;k++)if(r[k][c]!=0){Z f=r[k][c],g=v[c];for(int d=0;d<5;d++)r[k][d]=r[k][d]*g-f*v[d];nrm(r[k]);}nrm(v);r[n]=v;p[n++]=c;return 0;}
 bool val(int c,D&x)const{for(int k=0;k<n;k++)if(p[k]==c){for(int d=0;d<4;d++)if(d!=c&&r[k][d]!=0)return false;x=(D)r[k][4]/(D)r[k][c];return true;}return false;}};
static bool boxok(const S&s,const Nd&n,int w){D X,W;bool a=s.val(2*w,X),b=s.val(2*w+1,W);if(a){D x=(X+5)/2;if(x<n.x0-1e-7||x>n.x1+1e-7)return false;}
 if(b){D r=sqrt(max(0.,W))/2;I h=hy(n.x0-2.5,n.x1-2.5,n.y0,n.y1);if(r<h.l-1e-7||r>h.h+1e-7)return false;}
 if(a&&b&&W-X*X<1e-9)return false; // on the axis
 return true;}
static int cov(int c){int m=0;for(int t=0;t<14;t++){auto&q=T[t];for(int a=0;a<3;a++)for(int b=0;b<a;b++){int i=q[b],j=q[a];if(c<30){int k=c%5+1;if((q[0]==c/5||q[1]==c/5||q[2]==c/5)&&j-i==k)m|=1<<t;}else if(i+j==c-29)m|=1<<t;}}return m;}
static int CV[39],CK[6],CD[6],CP[6][6];
static bool rec(const S&s,const Nd&p,const Nd&q,U C,int need){
 R e1{1,0,-1,0,0},e2{0,1,0,-1,0};if(s.st(e1)==1&&s.st(e2)==1)return false;
 for(int c=0;c<39;c++){if((p.A&~p.t)>>c&1)if(s.st(curve(c,0))==1)return false;if((q.A&~q.t)>>c&1)if(s.st(curve(c,1))==1)return false;}
 if(!boxok(s,p,0)||!boxok(s,q,1))return false;
 if(!need)return true;int t=__builtin_ctz(need);for(int i:T[t])for(int j:T[t])if(C>>(6*i+j)&1){S z=s;if(z.add(ceq(i,j))<0)continue;if(rec(z,p,q,C,need&~CP[i][j]))return true;}return false;}
static I ds(const Nd&a,const Nd&b,int s){return s>0?hy(a.x0-b.x1,a.x1-b.x0,a.y0-b.y1,a.y1-b.y0):hy(a.x0-b.x1,a.x1-b.x0,a.y0+b.y0,a.y1+b.y1);}
static bool pairok(const Nd&p,const Nd&q){int base=0;for(int c=0;c<39;c++)if((p.t|q.t)>>c&1)base|=CV[c];
 int D1=0,D2=0;vector<int>w;I e=ds(p,q,1),f=ds(p,q,-1);auto put=[&](I v,int m){bool a=mt(e,v),b=mt(f,v);if(a&&b)w.push_back(m);else if(a)D1|=m;else if(b)D2|=m;};
 for(int k=1;k<6;k++)put({(D)k,(D)k},CD[k]);for(int i=0;i<6;i++)put(p.d[i],CK[i]),put(q.d[i],CK[i]);
 U C=0;int cc=0;for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(mt(p.d[i],q.d[j]))C|=1ULL<<(6*i+j),cc|=CP[i][j];
 S s;for(int c=0;c<39;c++){if(p.t>>c&1)if(s.add(curve(c,0))<0)return false;if(q.t>>c&1)if(s.add(curve(c,1))<0)return false;}
 set<int>done;for(int m=0;m<(1<<w.size());m++){int a=base|D1,b=base|D2;for(size_t i=0;i<w.size();i++)(m>>i&1?a:b)|=w[i];int need=16383&~(a&b);if(need&~cc)continue;if(!done.insert(need).second)continue;if(rec(s,p,q,C,need))return true;}return false;}
// may the two distances of the five coincide? points: outside 0..m-1 with signs, P points
static bool good(const Nd*const*N,int m,int sg,const int*P,int np){I d[10];int k=0;for(int i=0;i<np;i++)for(int j=0;j<i;j++){D v=abs(P[i]-P[j]);d[k++]={v,v};}int k0=k;
 for(int i=0;i<m;i++)for(int j=0;j<i;j++)d[k++]=ds(*N[i],*N[j],((sg>>i^sg>>j)&1)?-1:1);int k1=k;for(int i=0;i<m;i++)for(int j=0;j<np;j++)d[k++]=N[i]->d[P[j]];
 for(int a=0;a<10;a++)for(int b=0;b<a;b++){if(a<k0){if(d[a].l==d[b].l)return false;continue;}
  if(a>=k1&&b<k0){int i=(a-k1)/np,j=(a-k1)%np;int kk=(int)d[b].l;if(N[i]->t>>(5*P[j]+kk-1)&1)return false;continue;} // exact by type
  if(a>=k1&&b>=k1&&(a-k1)/np==(b-k1)/np){int i=(a-k1)/np,x=P[(a-k1)%np],y=P[(b-k1)%np];if(N[i]->t>>(29+x+y)&1)return false;continue;}
  if(mt(d[a],d[b]))return false;}
 return true;}
static bool tri(const Nd&a,const Nd&b,const Nd&c){const Nd*N[3]={&a,&b,&c};for(int sg=0;sg<4;sg++)for(int i=0;i<6;i++)for(int j=0;j<i;j++){int P[2]={i,j};if(good(N,3,sg,P,2))return false;}return true;}
static bool quad(const Nd&a,const Nd&b,const Nd&c,const Nd&d){const Nd*N[4]={&a,&b,&c,&d};for(int sg=0;sg<8;sg++)for(int i=0;i<6;i++){int P[1]={i};if(good(N,4,sg,P,1))return false;}return true;}

// ---- exact joint test for 3 points: ONE linear system in (X,W) of each point and the six numbers 4|pq|^2 as extra unknowns (12 unknowns), fraction-free, no prime
typedef long long L; typedef array<L,13> RW; static long J=0,JR=0,JL=0;
static L gl(L a,L b){a=llabs(a);b=llabs(b);while(b){L t=a%b;a=b;b=t;}return a;}
struct SS{int n=0;RW r[12];int p[12];
 static void cmb(RW&v,L g,L f,const RW&w){L d=gl(g,f);g/=d;f/=d;Z t[13];Z q=0;for(int c=0;c<13;c++){t[c]=(Z)v[c]*g-(Z)f*w[c];if(t[c]){q=q?gc(q,t[c]):(t[c]<0?-t[c]:t[c]);}}if(!q)q=1;for(int c=0;c<13;c++){t[c]/=q;if(t[c]>(Z)4e18||t[c]<-(Z)4e18)abort();v[c]=(L)t[c];}}
 RW red(RW v)const{for(int k=0;k<n;k++)if(v[p[k]])cmb(v,r[k][p[k]],v[p[k]],r[k]);return v;}
 int st(const RW&w)const{RW v=red(w);for(int c=0;c<12;c++)if(v[c])return 0;return v[12]?-1:1;}
 int add(const RW&w){RW v=red(w);int c=0;while(c<12&&!v[c])c++;if(c==12)return v[12]?-1:1;for(int k=0;k<n;k++)if(r[k][c])cmb(r[k],v[c],r[k][c],v);r[n]=v;p[n++]=c;return 0;}
 bool val(int c,D&x)const{for(int k=0;k<n;k++)if(p[k]==c){for(int d=0;d<12;d++)if(d!=c&&r[k][d])return false;x=(D)r[k][12]/(D)r[k][c];return true;}return false;}};
struct Joint{const Nd*N[3];I iv[40];RW lf[40];bool has[40]={};vector<vector<RW>>F;vector<RW>forb;long nodes=0; // terms: 0..4 k=1..5, 5+6m+i, 23+2e+s
 static RW dif(const RW&a,const RW&b){RW c;for(int i=0;i<13;i++)c[i]=a[i]-b[i];c[12]=-c[12];return c;} // forms: value=lin+const -> row lin=rhs
 I se[6];
 bool fine(const SS&s){for(auto&f:forb)if(s.st(f)==1)return false;
  for(int m=0;m<3;m++){D X,W;bool a=s.val(2*m,X),b=s.val(2*m+1,W);if(a){D x=(X+5)/2;if(x<N[m]->x0-1e-7||x>N[m]->x1+1e-7)return false;}if(b){D r=sqrt(max(0.,W))/2;I h=hy(N[m]->x0-2.5,N[m]->x1-2.5,N[m]->y0,N[m]->y1);if(r<h.l-1e-7||r>h.h+1e-7)return false;}if(a&&b&&W-X*X<1e-9)return false;
   for(int l=0;l<m;l++){RW x{},w{};x[2*m]=1;x[2*l]=-1;w[2*m+1]=1;w[2*l+1]=-1;if(s.st(x)==1&&s.st(w)==1)return false;}}
  for(int e=0;e<6;e++){D v;if(s.val(6+e,v)){D r=sqrt(max(0.,v))/2;if(r<se[e].l-1e-7||r>se[e].h+1e-7)return false;}}
  for(int e=0;e<6;e+=2){RW x{};x[6+e]=1;x[7+e]=-1;if(s.st(x)==1)return false;}return true;}
 bool go(const SS&s){if(++nodes>5000){JL++;return true;}vector<RW>b;bool any=false;for(auto&f:F){vector<RW>c;bool ok=false;for(auto&w:f){int t=s.st(w);if(t==1){ok=true;break;}if(!t)c.push_back(w);}if(ok)continue;if(c.empty())return false;if(!any||c.size()<b.size())b=c,any=true;if(b.size()==1)break;}
  if(!any)return true;for(auto&w:b){SS z=s;if(z.add(w)<0||!fine(z))continue;if(go(z))return true;}return false;}
 bool run(const Nd&a,const Nd&b,const Nd&c){J++;N[0]=&a;N[1]=&b;N[2]=&c;for(int k=1;k<6;k++){RW z{};z[12]=4*k*k;lf[k-1]=z;iv[k-1]={(D)k,(D)k};}
  for(int m=0;m<3;m++)for(int i=0;i<6;i++){int q=2*i-5;RW z{};z[2*m]=-2*q;z[2*m+1]=1;z[12]=q*q;lf[5+6*m+i]=z;iv[5+6*m+i]=N[m]->d[i];}
  int pr[3][2]={{0,1},{0,2},{1,2}};for(int e=0;e<3;e++)for(int s=0;s<2;s++){RW z{};z[6+2*e+s]=1;lf[23+2*e+s]=z;se[2*e+s]=iv[23+2*e+s]=ds(*N[pr[e][0]],*N[pr[e][1]],s?-1:1);}
  SS s;for(int m=0;m<3;m++)for(int c=0;c<39;c++){R q=curve(c,0);RW z{};z[2*m]=(L)q[0];z[2*m+1]=(L)q[1];z[12]=(L)q[4];if(N[m]->t>>c&1){if(s.add(z)<0)return false;}else if(N[m]->A>>c&1)forb.push_back(z);}
  auto five=[&](vector<int>t){vector<RW>c;for(size_t i=0;i<t.size();i++)for(size_t j=0;j<i;j++){if(t[i]==t[j])return true;if(t[i]<5&&t[j]<5)continue;if(mt(iv[t[i]],iv[t[j]]))c.push_back(dif(lf[t[i]],lf[t[j]]));}if(c.empty())return false;F.push_back(c);return true;};
  for(int e=0;e<3;e++)for(int g=0;g<2;g++)for(auto&q:T){vector<int>t{q[1]-q[0]-1,q[2]-q[1]-1,q[2]-q[0]-1,23+2*e+g};for(int i:q)for(int m:pr[e])t.push_back(5+6*m+i);if(!five(t))return false;}
  for(int g=0;g<4;g++)for(int i=0;i<6;i++)for(int j=0;j<i;j++){int s1=g&1,s2=g>>1;vector<int>t{i-j-1,23+s1,25+s2,27+(s1^s2)};for(int m=0;m<3;m++)t.push_back(5+6*m+i),t.push_back(5+6*m+j);if(!five(t))return false;}
  if(!fine(s))return false;return go(s);}};
static bool jt(const Nd&a,const Nd&b,const Nd&c){Joint*j=new Joint;bool r=j->run(a,b,c);delete j;if(!r)JR++;return r;}
static void fin(Nd&n){n.A=0;for(int i=0;i<6;i++)n.d[i]=hy(n.x0-i,n.x1-i,n.y0,n.y1);for(int c=0;c<39;c++){bool h;if(c<30){int k=c%5+1;h=n.d[c/5].l<=k&&n.d[c/5].h>=k;}else{D m=(c-29)/2.;h=n.x0-E<=m&&m<=n.x1+E;}if(h)n.A|=1ULL<<c;}}
int main(int ac,char**av){const int part=ac==2?atoi(av[1]):-1;if(part<0||part>3){puts("REFUSED: arguments");return 1;}const D SH=.02;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<6;c++)if(b-a!=c-b)T.push_back({a,b,c});
 for(int c=0;c<39;c++)CV[c]=cov(c);for(int t=0;t<14;t++)for(int i:T[t]){CK[i]|=1<<t;for(int j:T[t]){CP[i][j]|=1<<t;if(j>i)CD[j-i]|=1<<t;}}
 struct Bx{D a,b,c,d;};vector<Bx>B;for(int f=0;f<6;f++){ifstream in("plane_"+to_string(f)+".txt");D a,b,c,d;while(in>>a>>b>>c>>d){if(!(a<2.51&&b<2.51)){a-=2e-5;b+=2e-5;c=max(0.,c-2e-5);d+=2e-5;B.push_back({a,b,c,d});B.push_back({5-b,5-a,c,d});}}}
 printf("boxes with images %zu\n",B.size());for(bool ch=true;ch;){ch=false;for(size_t i=0;i<B.size()&&!ch;i++)for(size_t j=0;j<i&&!ch;j++){D g=.01;if(B[i].a<B[j].b+g&&B[j].a<B[i].b+g&&B[i].c<B[j].d+g&&B[j].c<B[i].d+g){B[j]={min(B[i].a,B[j].a),max(B[i].b,B[j].b),min(B[i].c,B[j].c),max(B[i].d,B[j].d)};B.erase(B.begin()+i);ch=true;}}}
 printf("merged %zu\n",B.size());vector<Nd>V;auto put=[&](Nd n){fin(n);char b[120];auto ad=[&](Nd m,U t,const char*s){m.t=t;sprintf(b,"[%.4f %.4f|%.4f %.4f]%s",m.x0,m.x1,m.y0,m.y1,s);m.nm=b;V.push_back(m);};ad(n,0,"-");vector<int>c;for(int e=0;e<39;e++)if(n.A>>e&1)c.push_back(e);
  for(int e:c)ad(n,1ULL<<e,("c"+to_string(e)).c_str());set<U>seen;for(int e:c)for(int f:c)if(f>e){S s;s.add(curve(e,0));if(s.add(curve(f,0))<0||s.n<2)continue;D X,W;s.val(0,X);s.val(1,W);D x=(X+5)/2,y2=(W-X*X)/4;if(y2<1e-12)continue;D y=sqrt(y2);if(x<n.x0-1e-8||x>n.x1+1e-8||y<n.y0-1e-8||y>n.y1+1e-8)continue;
   U t=0;for(int g=0;g<39;g++)if(s.st(curve(g,0))==1)t|=1ULL<<g;if(!seen.insert(t).second)continue;Nd m=n;m.x0=m.x1=x;m.y0=m.y1=y;fin(m);if(t&~m.A)abort();ad(m,t,"EX");}};
 for(auto&b:B){Nd n;n.strip=false;n.x0=b.a;n.x1=b.b;n.y0=b.c;n.y1=b.d;put(n);}
 int nd=V.size();for(D y=0;y<20.0;y+=SH){Nd n;n.strip=true;D w=y<8.01?.00197:.0005;n.x0=2.5-w;n.x1=2.5+w;n.y0=y;n.y1=y+SH;put(n);}
 int n=V.size();vector<vector<char>>A(n,vector<char>(n));long e=0,sl=0;for(int i=0;i<n;i++)for(int j=0;j<=i;j++){bool ex=__builtin_popcountll(V[i].t)>1;if(i==j&&ex)continue;if(pairok(V[i],V[j])){A[i][j]=A[j][i]=1;i==j?sl++:e++;if(i==j)printf("self %s\n",V[i].nm.c_str());}}
 printf("nodes %d (off strip %d) edges %ld selfloops %ld\n",n,nd,e,sl);fflush(stdout);
 vector<int>id;for(int i=0;i<n;i++)for(int k=0;k<(A[i][i]?3:1);k++)id.push_back(i);int N=id.size();
 vector<signed char>dummy;unordered_map<U,bool>TM;auto tr=[&](int a,int b,int c){int k[3]={a,b,c};sort(k,k+3);U z=((U)k[0]<<40)|((U)k[1]<<20)|k[2];auto it=TM.find(z);if(it!=TM.end())return it->second;return TM[z]=tri(V[a],V[b],V[c])&&jt(V[a],V[b],V[c]);};
 size_t best=9;vector<int>bR,Rr;long nodes=0;
 function<void(vector<int>&)>go=[&](vector<int>&C){nodes++;if(Rr.size()>best){best=Rr.size();bR=Rr;}
  vector<vector<int>>col;for(int v:C){size_t q=0;for(;q<col.size();q++){bool f=true;for(int u:col[q])if(A[id[u]][id[v]]&&(Rr.empty()||tr(id[Rr.back()],id[u],id[v]))){f=false;break;}if(f)break;}if(q==col.size())col.push_back({});col[q].push_back(v);}
  vector<pair<int,int>>o;for(size_t q=0;q<col.size();q++)for(int v:col[q])o.push_back({(int)q+1,v});
  for(int k=o.size()-1;k>=0;k--){if(Rr.size()+o[k].first<=best)return;int v=o[k].second;vector<int>D2;for(int q=0;q<k;q++){int u=o[q].second;if(!A[id[u]][id[v]])continue;bool f=true;for(size_t a=0;a<Rr.size()&&f;a++){if(!tr(id[Rr[a]],id[u],id[v]))f=false;for(size_t b=0;b<a&&f;b++)if(!quad(V[id[Rr[a]]],V[id[Rr[b]]],V[id[u]],V[id[v]]))f=false;}if(f)D2.push_back(u);}Rr.push_back(v);go(D2);Rr.pop_back();}};
 for(int v=part;v<N;v+=4){vector<int>D2;for(int u=0;u<v;u++)if(A[id[u]][id[v]])D2.push_back(u);Rr={v};go(D2);Rr.clear();}
 printf("search nodes %ld; joint systems %ld, refuted %ld, limit reached %ld\n",nodes,J,JR,JL);
 bool ok=B.size()==128&&n==2604&&best==9&&nodes>n/4;printf("%s: part %d, 10 mirrored pairs in the open places are %s\n",ok?"CLOSED":"NOT CLOSED",part,best>9?"not excluded":"impossible");return !ok;}

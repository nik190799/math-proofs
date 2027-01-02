// Second program for near.cpp, written separately: at most 8 mirrored pairs of P={0,...,5} lie in the open places that plane.cpp leaves. Reads plane_0.txt ... plane_5.txt.
// usage: near_second       near_second test SECONDS  compares the pairs and triples that are treated as impossible with pairs and triples found numerically
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef unsigned long long U; typedef unsigned __int128 UU; typedef vector<int> VI;
const U PR=2305843009213693921ULL; U mu(U a,U b){return (UU)a*b%PR;} U pw(U a,U e){U r=1;for(;e;e>>=1,a=mu(a,a))if(e&1)r=mu(r,a);return r;} U md(long a){a%=(long)PR;return a<0?a+PR:a;}
const D EPS=1e-9; struct I{D a,b;}; I operator+(I x,I y){return{x.a+y.a,x.b+y.b};} I operator-(I x,I y){return{x.a-y.b,x.b-y.a};} I operator*(I x,I y){D v[4]={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b};return{*min_element(v,v+4),*max_element(v,v+4)};}
I sq(I x){D a=x.a*x.a,b=x.b*x.b;if(x.a<=0&&x.b>=0)return{0,max(a,b)};return{min(a,b),max(a,b)};} I sc(I x,D c){return c>0?I{x.a*c,x.b*c}:I{x.b*c,x.a*c};} bool meet(I x,I y){return x.a<=y.b+EPS&&y.a<=x.b+EPS;} bool has0(I x){return x.a<=EPS&&x.b>=-EPS;} I num(D v){return{v,v};}
I rt(I x){return{sqrt(max(0.,x.a)),sqrt(max(0.,x.b))};}
struct T3{int a,b,c;int dist;};vector<T3>TR; int cov_i[6],cov_k[6],cov_ij[6][6],cov_m[10]; // masks over 14 triples
struct Crv{int kind,i,k;};vector<Crv>CV; int cvcov[39]; // kind0: |p-i|=k ; kind1: 2x=k
struct Node{I x,y;U ty;I d[6];int cov;string nm;int box;}; vector<Node>V;
// linear system: rows over mod PR and double, unknowns x1,u1,x2,u2,x3,u3, const; row: sum a v + c =0
struct Sys{int n;vector<array<U,7>>r;vector<array<D,7>>f;VI pv; bool bad=false;};
void rednc(const Sys&S,array<U,7>&a,array<D,7>&g){for(size_t k=0;k<S.r.size();k++){U c=a[S.pv[k]];if(!c)continue;D h=g[S.pv[k]];for(int j=0;j<7;j++){a[j]=(a[j]+PR-mu(c,S.r[k][j]))%PR;g[j]-=h*S.f[k][j];}}}
typedef array<long,7> Row;
// returns 0 independent added,1 implied,2 contradiction
int test(const Sys&S,const Row&w,bool add,Sys*O=0){array<U,7>a;array<D,7>g;for(int j=0;j<7;j++)a[j]=md(w[j]),g[j]=w[j];rednc(S,a,g);int p=-1;D b=0;for(int j=0;j<6;j++)if(a[j]){if(fabs(g[j])>b)b=fabs(g[j]),p=j;}
 if(p<0)return a[6]?2:1;if(add){U iv=pw(a[p],PR-2);D z=g[p];for(int j=0;j<7;j++){a[j]=mu(a[j],iv);g[j]=a[j]?g[j]/z:0;}g[p]=1;for(size_t k=0;k<O->r.size();k++){U c=O->r[k][p];if(!c)continue;D h=O->f[k][p];for(int j=0;j<7;j++){O->r[k][j]=(O->r[k][j]+PR-mu(c,a[j]))%PR;O->f[k][j]-=h*g[j];if(!O->r[k][j])O->f[k][j]=0;}}O->r.push_back(a);O->f.push_back(g);O->pv.push_back(p);}return 0;}
void add(Sys&S,const Row&w){if(test(S,w,true,&S)==2)S.bad=true;}
Row rc(int p,int c){Row r{};if(CV[c].kind){r[2*p]=2;r[6]=-CV[c].k;}else{int i=CV[c].i,k=CV[c].k;r[2*p]=-2*i;r[2*p+1]=1;r[6]=i*i-k*k;}return r;}
Row eqC(int p,int i,int q,int j){Row r{};r[2*p]=-2*i;r[2*p+1]=1;r[2*q]=2*j;r[2*q+1]=-1;r[6]=i*i-j*j;return r;}
// value of a linear form if determined
bool det(const Sys&S,int var,D&v,U&m){array<U,7>a{};array<D,7>g{};a[var]=1;g[var]=1;rednc(S,a,g);for(int j=0;j<6;j++)if(a[j])return false;v=g[6];m=a[6];return true;}
struct Bx{I x,y;};
// geometry of one point under S; false if impossible
bool tight(const Sys&S,int p,const Node&N,Bx&B){B={N.x,N.y};D x,u;U mx,mz;bool hx=det(S,2*p,x,mx),hu=det(S,2*p+1,u,mz);if(hx){if(x<N.x.a-EPS||x>N.x.b+EPS)return false;B.x={x-EPS,x+EPS};}
 if(hx&&hu){if(mu(mx,mx)==mz)return false;/*on the axis*/}
 if(hu){I y2=I{u-1e-8,u+1e-8}-sq(B.x);if(y2.b<-1e-7)return false;I y=rt(y2);if(!meet(y,N.y))return false;B.y={max(y.a,N.y.a)-EPS,min(y.b,N.y.b)+EPS};if(B.y.a<0)B.y.a=0;}return true;}
bool same(const Sys&S,int p,int q){Row a{},b{};a[2*p]=1;a[2*q]=-1;b[2*p+1]=1;b[2*q+1]=-1;return test(S,a,0)==1&&test(S,b,0)==1;}
bool typeok(const Sys&S,int p,U ty){for(int c=0;c<39;c++)if(!(ty>>c&1)){if(test(S,rc(p,c),0)==1)return false;}return true;}
struct Opt{vector<array<int,2>>e;U im;vector<array<int,2>>st;}; // st: bit masks (17 entries) of the exact classes of |pq| and |pq'|
I dv(const Bx&b,int i){return rt(sq(b.x-num(i))+sq(b.y));}
bool geo(const Bx&A,const Bx&B,const VI&s,const VI&t){ // s,t: classes of entries: 0..4 = k-1 , 5..10 p_i, 11..16 q_i ; |pq|=s,|pq'|=t
 I dx=sq(A.x-B.x),pq=rt(dx+sq(A.y-B.y)),pr=rt(dx+sq(A.y+B.y)),yy=sc(A.y*B.y,2);
 auto one=[&](const VI&c,I d,int sg){for(int e:c){if(e<5){if(!meet(d,num(e+1)))return false;}else{bool P=e<11;int i=P?e-5:e-11;const Bx&M=P?A:B,&N=P?B:A;if(!meet(d,dv(M,i)))return false; // (xm-xn)^2+yn^2 +- 2ymyn = (xm-i)^2
    I l=sc(M.x*(N.x-num(i)),-2)+sq(N.x)-num(i*i)+sc(M.y*N.y,2*sg)+sq(N.y); I l2=(N.x-num(i))*(N.x+num(i)-sc(M.x,2))+N.y*(N.y+sc(M.y,2*sg)); if(!has0(l)||!has0(l2))return false;}}return true;};
 if(!one(s,pq,-1)||!one(t,pr,1))return false;
 I four=sc(A.y*B.y,4);
 auto parts=[&](int e,I&c,int&w){if(e<5){c=num((e+1)*(e+1));w=0;}else if(e<11){c=sq(A.x-num(e-5));w=1;}else{c=sq(B.x-num(e-11));w=2;}};
 for(int e:s)for(int f:t){I c,d;int w,z;parts(e,c,w);parts(f,d,z);I yp=sq(A.y),yq=sq(B.y);auto Y=[&](int w){return w==0?num(0):w==1?yp:yq;};
  I df;if(w==z&&w){const Bx&M=w==1?A:B;int i=w==1?e-5:e-11,j=w==1?f-5:f-11;df=sc(M.x,2*(i-j)?2*(i-j):1e-300)+num(j*j-i*i);}else df=(d+Y(z))-(c+Y(w));if(!meet(df,four))return false;
  D hp=1-((w==1)+(z==1))/2.,hq=1-((w==2)+(z==2))/2.;I l=dx+(hp?sc(yp,hp):num(0))+(hq?sc(yq,hq):num(0)),r=sc(c+d,.5);if(!meet(l,r))return false;
  if(w==0&&z==0&&e>=f)return false;}
 return true;}
const int ALL=(1<<14)-1; long flats=0;
vector<Opt> options(const Node&a,const Node&b){vector<Opt>res;int M0=a.cov|b.cov;
 {I dx=sq(a.x-b.x);}
 bool adm[6][6];VI lst;for(int i=0;i<6;i++)for(int j=0;j<6;j++){adm[i][j]=meet(a.d[i],b.d[j]);if(adm[i][j])lst.push_back(i*6+j);}
 // quick test with intervals
 {I dx=sq(a.x-b.x);I z[2]={rt(dx+sq(a.y-b.y)),rt(dx+sq(a.y+b.y))};int mm=M0;for(int e:lst)mm|=cov_ij[e/6][e%6];for(int s=0;s<2;s++){int m=mm;for(int k=1;k<6;k++)if(meet(z[s],num(k)))m|=cov_k[k];for(int i=0;i<6;i++)if(meet(z[s],a.d[i])||meet(z[s],b.d[i]))m|=cov_i[i];if(m!=ALL)return res;}}
 Sys S;S.n=2;for(int c=0;c<39;c++){if(a.ty>>c&1)add(S,rc(0,c));if(b.ty>>c&1)add(S,rc(1,c));}if(S.bad)return res;set<U>seen;
 function<void(const Sys&,vector<array<int,2>>)>go=[&](const Sys&S,vector<array<int,2>>E){U im=0;for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(test(S,eqC(0,i,1,j),0)==1){if(!adm[i][j])return;im|=1ULL<<(i*6+j);}
  if(!seen.insert(im).second)return;flats++;if(same(S,0,1)||!typeok(S,0,a.ty)||!typeok(S,1,b.ty))return;Bx A,B;if(!tight(S,0,a,A)||!tight(S,1,b,B))return;
  int M=M0;int f[17];for(int i=0;i<17;i++)f[i]=i;auto F=[&](int x){while(f[x]!=x)x=f[x];return x;};for(int z=0;z<36;z++)if(im>>z&1)M|=cov_ij[z/6][z%6],f[F(5+z/6)]=F(11+z%6);
  for(int w=0;w<2;w++){U ty=w?b.ty:a.ty;int o=w?11:5;for(int c=0;c<39;c++)if(ty>>c&1){if(CV[c].kind){for(int i=0;i<6;i++){int j=CV[c].k-i;if(j>i&&j<6)f[F(o+i)]=F(o+j);}}else f[F(o+CV[c].i)]=F(CV[c].k-1);}}
  map<int,VI>cl;for(int i=0;i<17;i++)cl[F(i)].push_back(i);vector<VI>C{{}};for(auto&z:cl)C.push_back(z.second);auto cv=[&](const VI&c){int m=M;for(int e:c)m|=e<5?cov_k[e+1]:cov_i[(e-5)%6];return m;};
  VI sf;Opt O;O.e=E;O.im=im;for(size_t q=0;q<C.size();q++)if(cv(C[q])==ALL)sf.push_back(q);for(int s:sf)for(int t:sf)if((s==0||s!=t)&&geo(A,B,C[s],C[t])){int x=0,y=0;for(int e:C[s])x|=1<<e;for(int e:C[t])y|=1<<e;O.st.push_back({x,y});}
  if(!O.st.empty())res.push_back(O);
  for(int z:lst)if(!(im>>z&1)){Sys N=S;add(N,eqC(0,z/6,1,z%6));if(N.bad)continue;auto E2=E;E2.push_back({z/6,z%6});go(N,E2);}};
 go(S,{});return res;}
map<long,vector<Opt>>OP; int n;
const vector<Opt>&opt(int a,int b){return OP[(long)a*n+b];} // a<b
I dd(const Bx&a,const Bx&b,int s){return rt(sq(a.x-b.x)+sq(s>0?a.y-b.y:a.y+b.y));}

VI bits(int m){VI r;for(int e=0;e<17;e++)if(m>>e&1)r.push_back(e);return r;}
long combos=0;
bool tri0(int a,int b,int c){const Node*N[3]={&V[a],&V[b],&V[c]};const vector<Opt>*L[3]={&opt(a,b),&opt(a,c),&opt(b,c)};const int PP[3][2]={{0,1},{0,2},{1,2}};
 Sys S;S.n=3;for(int p=0;p<3;p++)for(int c=0;c<39;c++)if(N[p]->ty>>c&1)add(S,rc(p,c));
 for(auto&o:*L[0]){Sys A=S;for(auto&e:o.e)add(A,eqC(0,e[0],1,e[1]));if(A.bad)continue;for(auto&o2:*L[1]){Sys B=A;for(auto&e:o2.e)add(B,eqC(0,e[0],2,e[1]));if(B.bad)continue;for(auto&o3:*L[2]){Sys C=B;for(auto&e:o3.e)add(C,eqC(1,e[0],2,e[1]));if(C.bad)continue;
  const Opt*o_[3]={&o,&o2,&o3};Bx X[3];bool ok=true;for(int p=0;p<3&&ok;p++)if(!typeok(C,p,N[p]->ty)||!tight(C,p,*N[p],X[p]))ok=false;if(!ok)continue;
  for(int w=0;w<3&&ok;w++){int p=PP[w][0],q=PP[w][1];if(same(C,p,q))ok=false;for(int i=0;i<6&&ok;i++)for(int j=0;j<6&&ok;j++)if(!(o_[w]->im>>(i*6+j)&1)&&test(C,eqC(p,i,q,j),0)==1)ok=false;}if(!ok)continue;
  // values: 0..4 numbers, 5+6p+i : |p-i|; classes from the types and the three flats
  int f[23];for(int i=0;i<23;i++)f[i]=i;auto F=[&](int x){while(f[x]!=x)x=f[x];return x;};
  for(int p=0;p<3;p++){U ty=N[p]->ty;int of=5+6*p;for(int c=0;c<39;c++)if(ty>>c&1){if(CV[c].kind){for(int i=0;i<6;i++){int j=CV[c].k-i;if(j>i&&j<6)f[F(of+i)]=F(of+j);}}else f[F(of+CV[c].i)]=F(CV[c].k-1);}}
  for(int w=0;w<3;w++)for(int z=0;z<36;z++)if(o_[w]->im>>z&1)f[F(5+6*PP[w][0]+z/6)]=F(5+6*PP[w][1]+z%6);
  vector<array<int,2>>K[3];for(int w=0;w<3;w++){for(auto&st:o_[w]->st)if(geo(X[PP[w][0]],X[PP[w][1]],bits(st[0]),bits(st[1])))K[w].push_back(st);}
  auto cls=[&](int w,int m){if(!m)return -1;int e=__builtin_ctz(m);return e<5?F(e):e<11?F(5+6*PP[w][0]+e-5):F(5+6*PP[w][1]+e-11);};
  I d[3][6];for(int p=0;p<3;p++)for(int i=0;i<6;i++)d[p][i]=dv(X[p],i);
  for(auto&x:K[0])for(auto&y:K[1])for(auto&z:K[2]){combos++;const array<int,2>*T[3]={&x,&y,&z};bool all=true;
   for(int g=0;g<4&&all;g++){int s[3]={0,g&1,g>>1};I o[3];int k[3];for(int w=0;w<3;w++){int r=s[PP[w][0]]^s[PP[w][1]];o[w]=dd(X[PP[w][0]],X[PP[w][1]],r?-1:1);k[w]=cls(w,(*T[w])[r]);
      if(k[w]>=0){for(int e=0;e<23;e++)if(F(e)==k[w]){I h=e<5?num(e+1):d[(e-5)/6][(e-5)%6];if(!meet(o[w],h)){all=false;break;}o[w]={max(o[w].a,h.a)-EPS,min(o[w].b,h.b)+EPS};}}}
     if(!all)break;
     bool oo=false;for(int w=0;w<3;w++)for(int v=0;v<w;v++){if(k[w]>=0&&k[v]>=0){if(k[w]==k[v])oo=true;}else if(meet(o[w],o[v])){
        // one is "none": equality allowed only if the other value is no entry of the pair
        int a=k[w]<0?w:v,b2=k[w]<0?v:w;bool no=false;if(k[b2]>=0){for(int e=0;e<23;e++)if(F(e)==k[b2]&&(e<5||(e-5)/6==PP[a][0]||(e-5)/6==PP[a][1]))no=true;}if(!no)oo=true;}}
     if(oo)continue;
     for(int i=0;i<6&&all;i++)for(int j=i+1;j<6;j++){VI v{F(j-i-1)};for(int p=0;p<3;p++)v.push_back(F(5+6*p+i)),v.push_back(F(5+6*p+j));int kn=0;for(int w=0;w<3;w++)if(k[w]>=0)v.push_back(k[w]);sort(v.begin(),v.end());bool eq=unique(v.begin(),v.end())!=v.end();
       if(!eq)for(int w=0;w<3&&!eq;w++)if(k[w]<0){int r=3-PP[w][0]-PP[w][1];/* the third point's distances are no entries of the pair */if(meet(o[w],d[r][i])||meet(o[w],d[r][j]))eq=true;}
       else if(k[w]>=0){/* value known exactly */}
       if(!eq){all=false;break;}}}
   if(all)return true;}
 }}}return false;}
unordered_map<long,bool>TM;bool tri(int a,int b,int c){int v[3]={a,b,c};sort(v,v+3);long k=((long)v[0]*n+v[1])*n+v[2];auto it=TM.find(k);if(it!=TM.end())return it->second;return TM[k]=tri0(v[0],v[1],v[2]);}
// 4 or 5 outside points
bool good45(const VI&O){int c=O.size();int w=1;for(int i=0;i<c;i++)w*=3;for(int z=0;z<w;z++){vector<pair<int,int>>L;int q=z;for(int i=0;i<c;i++,q/=3){if(q%3!=1)L.push_back({O[i],1});if(q%3)L.push_back({O[i],-1});}int l=L.size();if(!(l==5||(l==4&&c==4)))continue;for(int t=0;t<(l==5?1:6);t++){vector<I>e;for(int i=0;i<l;i++){for(int j=0;j<i;j++)e.push_back(dd({V[L[i].first].x,V[L[i].first].y},{V[L[j].first].x,V[L[j].first].y},L[i].second*L[j].second));if(l==4)e.push_back(V[L[i].first].d[t]);}bool g=true;for(int i=0;i<10&&g;i++)for(int j=0;j<i;j++)if(meet(e[i],e[j])){g=false;break;}if(g)return true;}}return false;}
int main(int ac,char**av){
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<6;c++)if(b-a!=c-b)TR.push_back({a,b,c,0});assert(TR.size()==14);
 for(int t=0;t<14;t++){int v[3]={TR[t].a,TR[t].b,TR[t].c};for(int i:v)for(int j:v){cov_ij[i][j]|=1<<t;if(i<j)cov_k[j-i]|=1<<t,cov_m[i+j]|=1<<t;}for(int i:v)cov_i[i]|=1<<t;}
 for(int i=0;i<6;i++)for(int k=1;k<6;k++)CV.push_back({0,i,k});for(int m=1;m<10;m++)CV.push_back({1,0,m});
 for(int c=0;c<39;c++){cvcov[c]=0;if(CV[c].kind)cvcov[c]=cov_m[CV[c].k];else for(int t=0;t<14;t++){int v[3]={TR[t].a,TR[t].b,TR[t].c};bool h=false,g=false;for(int i:v){if(i==CV[c].i)h=true;for(int j:v)if(j-i==CV[c].k)g=true;}if(h&&g)cvcov[c]|=1<<t;}}
 vector<Bx>B;string dir=".";for(int k=0;k<6;k++){ifstream f(dir+"/plane_"+to_string(k)+".txt");D a,b,c,d;while(f>>a>>b>>c>>d){if(a<=2.5&&b<2.504)continue;Bx x{{a-1e-5,b+1e-5},{max(0.,c-1e-5),d+1e-5}};B.push_back(x);B.push_back({{5-x.x.b,5-x.x.a},x.y});}}
 for(bool ch=true;ch;){ch=false;for(size_t i=0;i<B.size()&&!ch;i++)for(size_t j=0;j<i;j++){D g=.005;if(B[i].x.a<B[j].x.b+g&&B[j].x.a<B[i].x.b+g&&B[i].y.a<B[j].y.b+g&&B[j].y.a<B[i].y.b+g){B[j]={{min(B[i].x.a,B[j].x.a),max(B[i].x.b,B[j].x.b)},{min(B[i].y.a,B[j].y.a),max(B[i].y.b,B[j].y.b)}};B.erase(B.begin()+i);ch=true;break;}}}
 int pl=B.size();D h=.02;for(int s=0;s<1000;s++){D y=s*h;D w=y<7.9999?.00343:.0005;if(s==399)w=.00343;B.push_back({{2.5-w,2.5+w},{max(0.,y-1e-7),y+h+1e-7}});}
 auto inbox=[&](const Bx&b,D x,D y){return x>=b.x.a-EPS&&x<=b.x.b+EPS&&y>=b.y.a-EPS&&y<=b.y.b+EPS;};
 for(size_t q=0;q<B.size();q++){auto b=B[q];VI cs;for(int c=0;c<39;c++){if(CV[c].kind){if(CV[c].k/2.>=b.x.a-EPS&&CV[c].k/2.<=b.x.b+EPS)cs.push_back(c);}else{I d=dv(b,CV[c].i);if(meet(d,num(CV[c].k)))cs.push_back(c);}}
  auto put=[&](U ty,I x,I y,string t){Node N;N.x=x;N.y=y;N.ty=ty;N.cov=0;for(int c=0;c<39;c++)if(ty>>c&1)N.cov|=cvcov[c];for(int i=0;i<6;i++){N.d[i]=dv({x,y},i);for(int c=0;c<30;c++)if((ty>>c&1)&&CV[c].i==i)N.d[i]=num(CV[c].k);}N.box=q;char s[200];snprintf(s,200,"%s(%.4f..%.4f,%.4f..%.4f)",t.c_str(),x.a,x.b,y.a,y.b);N.nm=s;V.push_back(N);};
  put(0,b.x,b.y,"free");for(int c:cs){char t[20];snprintf(t,20,CV[c].kind?"x=%d/2":"c%d,%d",CV[c].kind?CV[c].k:CV[c].i,CV[c].k);I x=b.x,y=b.y;if(CV[c].kind)x=num(CV[c].k/2.);put(1ULL<<c,x,y,t);}
  set<U>ex;for(int c:cs)for(int e:cs)if(c<e){Sys S;add(S,rc(0,c));add(S,rc(0,e));if(S.bad||S.r.size()<2)continue;D x,u;U m,w;det(S,0,x,m);det(S,1,u,w);if(mu(m,m)==w||u-x*x<-1e-9)continue;D y=sqrt(max(0.,u-x*x));if(!inbox(b,x,y))continue;U ty=0;for(int f=0;f<39;f++)if(test(S,rc(0,f),0)==1)ty|=1ULL<<f;if(ex.insert(ty).second)put(ty,{x-1e-12,x+1e-12},{y-1e-12,y+1e-12},"EXACT");}}
 n=V.size();printf("boxes %zu (+%d strip), nodes %d\n",(size_t)pl,(int)B.size()-pl,n);fflush(stdout);
 // self loops: clone
 vector<VI>A(n);vector<vector<bool>>G(n,vector<bool>(n,false));long e=0,self=0;for(int i=0;i<n;i++){for(int j=i;j<n;j++){if(i==j&&__builtin_popcountll(V[i].ty)>1)continue;auto o=options(V[i],V[j]);if(o.empty())continue;if(i==j){self++;printf("self %s options %zu\n",V[i].nm.c_str(),o.size());continue;}OP[(long)i*n+j]=o;G[i][j]=G[j][i]=true;e++;}}
 printf("edges %ld, self %ld, flats %ld\n",e,self,flats);fflush(stdout);
 if(ac==3&&string(av[1])=="test"){
 mt19937_64 rg(1);uniform_real_distribution<D>U01(0,1);typedef array<D,2>PT;
 auto dis=[&](PT a,PT b){return hypot(a[0]-b[0],a[1]-b[1]);};auto good=[&](vector<PT>v){vector<D>e;for(int i=0;i<5;i++)for(int j=0;j<i;j++)e.push_back(dis(v[i],v[j]));sort(e.begin(),e.end());for(int i=1;i<10;i++)if(e[i]-e[i-1]<1e-10)return false;return true;};
 auto pairc=[&](PT p,PT q){for(int s=1;s>-2;s-=2)for(auto&t:TR)if(good({p,{q[0],s*q[1]},{(D)t.a,0},{(D)t.b,0},{(D)t.c,0}}))return false;return true;};
 auto tripc=[&](PT p,PT q,PT r){for(int s=1;s>-2;s-=2)for(int u=1;u>-2;u-=2)for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(good({p,{q[0],s*q[1]},{r[0],u*r[1]},{(D)i,0},{(D)j,0}}))return false;return true;};
 auto at=[&](const Node&N,D t,PT&p){if(!N.ty){return false;}if(__builtin_popcountll(N.ty)>1){p={(N.x.a+N.x.b)/2,(N.y.a+N.y.b)/2};return true;}int c=__builtin_ctzll(N.ty);D y=N.y.a+t*(N.y.b-N.y.a);if(y<=1e-9)return false;if(CV[c].kind){p={CV[c].k/2.,y};return true;}
   D m=(N.x.a+N.x.b)/2,k=CV[c].k,i=CV[c].i;if(N.y.b-N.y.a>N.x.b-N.x.a){if(y>k)return false;D w=sqrt(k*k-y*y);p={i+(m>i?w:-w),y};}else{D x=N.x.a+t*(N.x.b-N.x.a);if(fabs(x-i)>k)return false;p={x,sqrt(k*k-(x-i)*(x-i))};}return p[0]>=N.x.a&&p[0]<=N.x.b&&p[1]>=N.y.a&&p[1]<=N.y.b&&p[1]>1e-9;};
 auto tyex=[&](const Node&N,PT p){for(int c=0;c<39;c++){D v=CV[c].kind?2*p[0]-CV[c].k:dis(p,{(D)CV[c].i,0})-CV[c].k;if((fabs(v)<1e-9)!=(bool)(N.ty>>c&1))return false;}return true;};
 long np=0,nt=0,bp=0,bt=0;double t0=clock();int runs=0;
 while((clock()-t0)/CLOCKS_PER_SEC<atof(av[2])){int a=rg()%n;if(runs%2)a=rg()%(n/8);PT p;if(!at(V[a],U01(rg),p)||!tyex(V[a],p))continue;runs++;vector<pair<int,PT>>W;
  for(int b=0;b<n;b++){if(b==a||!V[b].ty)continue;const Node&N=V[b];vector<D>ts;if(__builtin_popcountll(N.ty)>1)ts={.5};else{
    vector<function<D(PT)>>f;for(int i=0;i<6;i++)for(int j=0;j<6;j++){D c=dis(p,{(D)i,0});if(c>N.d[j].a-1e-9&&c<N.d[j].b+1e-9)f.push_back([=](PT q){return hypot(q[0]-j,q[1])-c;});}
    if(f.empty())continue;for(auto&g:f){D l=0,h=1;PT x,y;int M=4;for(int z=0;z<M;z++){l=z/(D)M+1e-6;h=(z+1)/(D)M;if(!at(N,l,x)||!at(N,h,y))continue;D u=g(x),v=g(y);if(u*v>0)continue;for(int it=0;it<60;it++){D m=(l+h)/2;if(!at(N,m,x))break;if(g(x)*u>0)l=m;else h=m;}ts.push_back((l+h)/2);}}}
    for(D t:ts){PT q;if(!at(N,t,q)||!tyex(N,q)||dis(p,q)<1e-7)continue;if(pairc(p,q)){np++;W.push_back({b,q});if(!G[a][b]){bp++;if(bp<10)printf("MISSING EDGE %s (%.9f,%.9f) %s (%.9f,%.9f)\n",V[a].nm.c_str(),p[0],p[1],N.nm.c_str(),q[0],q[1]);}}}}
  for(size_t i=0;i<W.size();i++)for(size_t j=0;j<i;j++){if(W[i].first==W[j].first||!G[a][W[i].first]||!G[a][W[j].first])continue;PT q=W[i].second,r=W[j].second;if(dis(q,r)<1e-7||!pairc(q,r)||!tripc(p,q,r))continue;if(!G[W[i].first][W[j].first]){bp++;if(bp<10)printf("MISSING2 %s (%.9f %.9f) %s (%.9f %.9f)\n",V[W[i].first].nm.c_str(),q[0],q[1],V[W[j].first].nm.c_str(),r[0],r[1]);continue;}nt++;int v[3]={a,W[i].first,W[j].first};sort(v,v+3);if(!tri0(v[0],v[1],v[2])){bt++;if(bt<10)printf("TRIPLE WRONGLY EXCLUDED %s | %s | %s\n",V[v[0]].nm.c_str(),V[v[1]].nm.c_str(),V[v[2]].nm.c_str());}}}
 printf("planted runs %d pairs %ld missing %ld triples %ld wrongly excluded %ld\n",runs,np,bp,nt,bt);bool c=np>100000&&nt>100000&&!bp&&!bt;printf("%s: tests\n",c?"CLOSED":"NOT CLOSED");return !c;}
 size_t target=9;size_t best=0;long cnt=0;VI R,bR;map<VI,bool>QM;auto many=[&](int v){int r=R.size();for(int m=0;m<(1<<r);m++){int c=__builtin_popcount(m);if(c<3||c>4)continue;VI O{v};for(int i=0;i<r;i++)if(m>>i&1)O.push_back(R[i]);sort(O.begin(),O.end());auto it=QM.find(O);if(it==QM.end())it=QM.insert({O,good45(O)}).first;if(it->second)return false;}return true;};
 function<void(const VI&)>go=[&](const VI&C){cnt++;if(R.size()>best){best=R.size();bR=R;printf("found %zu:",best);for(int v:R)printf(" %s",V[v].nm.c_str());puts("");fflush(stdout);}
  // lines x=m/2 hold at most 3 upper points
  vector<VI>col;for(int v:C){size_t q=0;for(;q<col.size();q++){bool f=true;for(int u:col[q])if(G[u][v]){f=false;break;}if(f)break;}if(q==col.size())col.push_back({});col[q].push_back(v);}
  vector<pair<int,int>>o;for(size_t q=0;q<col.size();q++)for(int v:col[q])o.push_back({(int)q+1,v});
  for(int k=(int)o.size()-1;k>=0;k--){if(R.size()+o[k].first<target)return;int v=o[k].second;if(!many(v))continue;VI N;for(int q=0;q<k;q++){int u=o[q].second;if(!G[u][v])continue;bool f=true;for(int r:R)if(!tri(r,u,v)){f=false;break;}if(f)N.push_back(u);}R.push_back(v);if(R.size()+N.size()>=target||R.size()>best)go(N);R.pop_back();}};
 // root: degeneracy-like order
 VI ord(n);iota(ord.begin(),ord.end(),0);stable_sort(ord.begin(),ord.end(),[&](int a,int b){auto d=[&](int x){return count(G[x].begin(),G[x].end(),true);};return d(a)>d(b);});
 vector<long>dg(n);for(int i=0;i<n;i++)dg[i]=count(G[i].begin(),G[i].end(),true);
 for(int k=n-1;k>=0;k--){int v=ord[k];VI N;for(int q=0;q<k;q++)if(G[ord[q]][v])N.push_back(ord[q]);if(N.size()+1<target)continue;R={v};go(N);R.clear();}
 printf("largest set met %zu, search nodes %ld, triples %zu, larger sets %zu\n",best,cnt,TM.size(),QM.size());bool c=best<target&&n==2694;printf("%s: no %zu mirrored pairs in the open places\n",c?"CLOSED":"NOT CLOSED",target);return !c;}

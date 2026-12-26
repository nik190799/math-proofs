// special_positions.cpp: positions of c, d with sets that obey the rules, in given boxes.  Written from Sections 10.1 and 10.2 of the paper; shares no code with edge_search.cpp.
// special_positions SEED SECONDS MODE < "chart i0 i1 j0 j1 k0 k1" : for random closed boxes, positions of (c,d) in the box are searched by random steps and by Newton steps that make
// Points of a set are at least .001 apart: distances are compared with tolerance 1e-9, and for closer points different distances could be taken for equal ones.
// near equalities of distances exact; for each position all candidate points are computed and a large set obeying the rules is built. Output: histogram, best, lines E for the replay.
#include <bits/stdc++.h>
using namespace std; typedef double D; struct Q{D x,y;}; const D T=1e-9;
static mt19937_64 G; static D U(D a,D b){return uniform_real_distribution<D>(a,b)(G);}
static D d(Q p,Q q){return hypot(p.x-q.x,p.y-q.y);} static bool eq(D a,D b){return fabs(a-b)<T;}
int CH; Q B[4]; D bd[4][4]; const D ETA=.0555, RHO=1/24.;
static void place(const D*v){B[0]={0,0};B[1]={1,0};D r=v[0];
 if(CH==4){B[2]={r*cos(v[1]),r*sin(v[1])};B[3]={B[2].x+r*cos(v[2]),B[2].y+r*sin(v[2])};}
 if(CH==1){B[2]={r*cos(v[1]+v[2]),r*sin(v[1]+v[2])};B[3]={r*cos(v[1]-v[2]),r*sin(v[1]-v[2])};}
 if(CH==2){B[2]={r*cos(v[1]),r*sin(v[1])};B[3]={1-r*cos(v[2]),r*sin(v[2])};}
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)bd[i][j]=d(B[i],B[j]);}
static bool inY(D u,D v){return !eq(u,v)&&!eq(u,1)&&!eq(v,1);}
static bool inF(Q p){D u=d(p,B[0]),v=d(p,B[1]);return u>RHO&&v>RHO&&inY(u,v);}
static bool ruleF(Q p,Q q){ // (R1)/(R2)
 D e=d(p,q),a=d(p,B[0]),b=d(p,B[1]),c=d(q,B[0]),f=d(q,B[1]);bool co=eq(e,a)||eq(e,b)||eq(e,c)||eq(e,f);
 if(CH==4)return !(co&&e<bd[0][2]-T); if(co)return false; bool sh=eq(a,c)||eq(a,f)||eq(b,c)||eq(b,f);
 if(e>bd[2][3]+T)return !sh&&eq(e,1); return sh||eq(e,1);}
static bool rep(Q p,Q q,Q r,Q s){D v[6]={d(p,q),d(p,r),d(p,s),d(q,r),d(q,s),d(r,s)};for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(eq(v[i],v[j]))return true;return false;}
static D far(int X){return max(bd[X][0],bd[X][1]);}
static bool small(Q x,Q y,Q z,D f){D a=d(x,y),b=d(y,z),c=d(x,z);return !eq(a,b)&&!eq(b,c)&&!eq(a,c)&&11.0001*max(a,max(b,c))<f;}
static bool pointok(Q p){for(int i=0;i<4;i++)if(d(p,B[i])>1+1e-12||d(p,B[i])<1e-3)return false;
 for(int o=0;o<4;o++){int q[3],n=0;for(int i=0;i<4;i++)if(i!=o)q[n++]=i;if(!rep(B[q[0]],B[q[1]],B[q[2]],p))return false;}
 if(inF(p)&&(!ruleF(p,B[2])||!ruleF(p,B[3])))return false;
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(small(B[i],B[j],p,max(far(i),far(j))))return false; return true;}
static bool pairok(Q p,Q q,bool fp,bool fq){D e=d(p,q);if(e>1+1e-12||e<1e-3)return false;for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(!rep(B[i],B[j],p,q))return false;
 if(fp&&fq&&!ruleF(p,q))return false;for(int i=0;i<4;i++)if(small(B[i],p,q,far(i)))return false;return true;}
struct C{int t;Q p;D r;Q q;}; // t 0 circle, 1 bisector of p,q
static void meet(const C&a,const C&b,vector<Q>&o){
 if(a.t&&b.t){D ax=a.q.x-a.p.x,ay=a.q.y-a.p.y,bx=b.q.x-b.p.x,by=b.q.y-b.p.y,de=ax*by-ay*bx;if(fabs(de)<1e-9)return;D s=ax*(a.p.x+a.q.x)/2+ay*(a.p.y+a.q.y)/2,t=bx*(b.p.x+b.q.x)/2+by*(b.p.y+b.q.y)/2;o.push_back({(s*by-t*ay)/de,(ax*t-bx*s)/de});return;}
 if(a.t){meet(b,a,o);return;} Q f;D ux,uy;
 if(b.t){D nx=b.q.x-b.p.x,ny=b.q.y-b.p.y,l=hypot(nx,ny);if(l<1e-9)return;nx/=l;ny/=l;D h=((b.p.x+b.q.x)/2-a.p.x)*nx+((b.p.y+b.q.y)/2-a.p.y)*ny;f={a.p.x+h*nx,a.p.y+h*ny};ux=-ny;uy=nx;}
 else{D l=d(a.p,b.p);if(l<1e-9)return;D h=(a.r*a.r-b.r*b.r+l*l)/(2*l),nx=(b.p.x-a.p.x)/l,ny=(b.p.y-a.p.y)/l;f={a.p.x+h*nx,a.p.y+h*ny};ux=-ny;uy=nx;}
 D g=d(f,a.p),s2=a.r*a.r-g*g;if(s2<-1e-11)return;D s=sqrt(max(0.,s2));o.push_back({f.x+s*ux,f.y+s*uy});if(s>1e-7)o.push_back({f.x-s*ux,f.y-s*uy});}
static void curves(const vector<Q>&t,vector<C>&o){for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)o.push_back({1,t[i],0,t[j]});for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=j+1;k<3;k++)o.push_back({0,t[i],d(t[j],t[k]),{0,0}});}
static bool samec(const C&a,const C&b){if(a.t!=b.t)return false;if(!a.t)return d(a.p,b.p)<T&&eq(a.r,b.r);D ax=a.q.x-a.p.x,ay=a.q.y-a.p.y,l=hypot(ax,ay);auto h=[&](Q z){return ((z.x-(a.p.x+a.q.x)/2)*ax+(z.y-(a.p.y+a.q.y)/2)*ay)/l;};Q m{(b.p.x+b.q.x)/2,(b.p.y+b.q.y)/2},w{m.x-(b.q.y-b.p.y),m.y+b.q.x-b.p.x};return fabs(h(m))<T&&fabs(h(w))<T;}
const D h3=sqrt(3.)/2,s5=sqrt(5.); vector<vector<Q>> PT;vector<D>PR;vector<int>PC;
static void pats(){auto add=[&](vector<Q>v,D r,int c){for(int s=0;s<4;s++){auto w=v;w.push_back({0,0});w.push_back({1,0});for(auto&p:w){if(s&1)p.y=-p.y;if(s&2)p.x=1-p.x;}PT.push_back(w);PR.push_back(r);PC.push_back(c);}};
 D g=(1+s5)/2,R=1/(2*sin(2*M_PI/5));vector<Q>V;D cy=-R*cos(2*M_PI/5)*-1; Q O{.5,sqrt(R*R-.25)}; // regular pentagon with diagonal ab: centre above ab
 for(int k=0;k<5;k++){D t=M_PI/2*3+k*2*M_PI/5;V.push_back({O.x+R*cos(t),O.y+R*sin(t)});} // vertex 0 below ab
 vector<Q>o3,all;for(auto&p:V)if(d(p,{0,0})>1e-6&&d(p,{1,0})>1e-6)o3.push_back(p); assert(o3.size()==3); auto P=o3;P.push_back(O);add(P,.015,10);
 for(auto&p:V)P.push_back({O.x-(p.x-O.x)/(g*g),O.y-(p.y-O.y)/(g*g)});assert(P.size()==9);add(P,.01,11);
 D k=1/(2*sqrt(3.));add({{.5,0},{.5,k},{.5,-k}},.0235,12);add({{.5,0},{.25,h3/2},{.25,-h3/2},{.75,h3/2},{.75,-h3/2}},.0235,13);add({{.5,0},{.25,h3/2},{.75,h3/2},{.5,h3}},.0235,13);
 add({{.2,0},{.4,0},{.6,0},{.8,0}},.0235,10);add({{1/3.,0},{2/3.,0}},.0235,10);D u=(3-2*h3)/4,w=(2*h3-1)/4;add({{.5,0},{.5,.5},{.5,-.5},{u,w},{u,-w},{1-u,w},{1-u,-w}},.0235,12);
 D q=1-h3;add({{.5,q},{.5,-q},{q,.5},{q,-.5},{.5,h3},{h3,.5},{1.5-h3,h3-.5},{1.5-h3,.5-h3}},.01,12);}
int UNI=1;
static bool discrule(Q M,const vector<Q>&s){int n=0;for(auto&p:s)n+=d(p,M)<=ETA;if(n>5)return false;if(n<4)return true;for(int X=0;X<4;X++)for(auto&q:s){D z=d(B[X],M),w=d(q,M),t=d(B[X],q);if(z>3*ETA&&w>3*ETA&&t>2*ETA&&fabs(z-w)>2*ETA&&fabs(z-t)>ETA&&fabs(w-t)>ETA)return false;}return true;}
static bool globalok(const vector<Q>&s){ // caps for a set that contains a,b,c,d as its first four members
 for(int i=0;i<4;i++)for(int j=0;j<i;j++){int k=0;for(auto&p:s)k+=eq(d(p,B[i]),d(p,B[j]));if(k>3)return false;}
 int e=0;for(size_t i=2;i<s.size();i++)e+=eq(d(s[i],B[0]),1)||eq(d(s[i],B[1]),1);if(e>2)return false;
 for(int X=0;X<4;X++)for(int i=0;i<4;i++)for(int j=0;j<i;j++){D r=bd[i][j];int k=0;for(auto&p:s)k+=eq(d(p,B[X]),r);if(k>(X<2||r>1/sqrt(3.)?3:4))return false;}
 if(UNI)for(size_t k=0;k<PT.size();k++){int c=0;for(auto&p:s)for(auto&z:PT[k])if(d(p,z)<=PR[k]){c++;break;}if(c>PC[k])return false;}
 static const D FX[13][2]={{.5,0},{.5,.2887},{.5,-.2887},{.5,.19},{.5,-.19},{.5,.1},{.5,-.1},{.5,.134},{.5,-.134},{.5,.866},{.5,-.866},{0,0},{1,0}};
 for(auto&f:FX)if(!discrule({f[0],f[1]},s))return false;for(auto&p:s)if(!discrule(p,s))return false;
 for(size_t i=0;i<s.size();i++)for(size_t j=0;j<i;j++)if(d(s[i],s[j])<2*ETA&&!discrule({(s[i].x+s[j].x)/2,(s[i].y+s[j].y)/2},s))return false;return true;}
static int ncand; static vector<Q> bestset(int iters){ // empty if the base is not in question
 vector<Q> S(B,B+4); if(!inF(B[2])||!inF(B[3]))return {};for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(bd[i][j]>1+1e-12)return {};
 if(CH!=4&&(bd[2][3]<=.0454||!ruleF(B[2],B[3])))return {};if(CH==4&&!ruleF(B[2],B[3]))return {};if(!globalok(S))return {};
 vector<C>a[4];vector<Q>c;auto put=[&](Q p){if(c.size()>=600||!pointok(p))return;for(auto&q:c)if(d(p,q)<1e-7)return;c.push_back(p);};
 curves({B[0],B[1],B[2]},a[0]);curves({B[0],B[1],B[3]},a[1]);vector<C>sh;vector<Q>o;for(auto&x:a[0])for(auto&y:a[1]){if(samec(x,y)){sh.push_back(x);continue;}o.clear();meet(x,y,o);for(auto&p:o)put(p);}
 size_t n0=c.size();for(auto&x:sh){for(size_t i=0;i<n0&&i<60;i++){vector<C>y;y.push_back({1,c[i],0,B[0]});for(int X=1;X<4;X++)y.push_back({1,c[i],0,B[X]});for(int X=0;X<4;X++){for(int Y=0;Y<4;Y++)if(X!=Y)y.push_back({0,B[X],d(c[i],B[Y]),{0,0}}),y.push_back({0,c[i],bd[X][Y],{0,0}});y.push_back({0,c[i],d(c[i],B[X]),{0,0}});}
   for(auto&z:y)if(!samec(x,z)){o.clear();meet(x,z,o);for(auto&p:o)put(p);}}
  for(int X=0;X<4;X++)for(int Y=0;Y<4;Y++)for(int i=0;i<2;i++){ } }
 int n=c.size();ncand=n;vector<char>F(n);for(int i=0;i<n;i++)F[i]=inF(c[i]);typedef bitset<600> BS;vector<BS>A(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pairok(c[i],c[j],F[i],F[j]))A[i][j]=A[j][i]=1;
 vector<int>best,cur;auto good=[&](const vector<int>&v){auto s=S;for(int i:v)s.push_back(c[i]);return globalok(s);};
 for(int it=0;it<iters&&n;it++){ // perturb: drop up to 3 members and add greedily by degree with noise
  if(it%25==0)cur.clear();else if(it%25==1)cur=best;vector<int>v=cur;int dr=G()%4;while(dr--&&!v.empty())v.erase(v.begin()+G()%v.size());if(G()%2&&!v.empty()){} else if(n){int z=G()%n;vector<int>w;for(int i:v)if(A[z][i])w.push_back(i);w.push_back(z);if(find(v.begin(),v.end(),z)==v.end())v=w;if(!good(v)){v=cur;}}
  BS s;s.set();for(int i:v)s&=A[i];vector<pair<D,int>>l;for(int i=0;i<n;i++)if(s[i])l.push_back({-(D)(A[i]&s).count()*U(.5,1),i});sort(l.begin(),l.end());
  for(auto&z:l)if(s[z.second]){v.push_back(z.second);if(good(v))s&=A[z.second];else v.pop_back();}
  if(v.size()+1>=cur.size())cur=v;if(v.size()>best.size())best=v;}
 vector<Q>r=S;for(int i:best)r.push_back(c[i]);return r;}
// near equalities: squared distance functions of the base (and of |pX| at intersection points) made equal by Newton with numerical derivatives
static vector<D> feats(const D*v,int which){place(v);vector<D>f;for(int i=0;i<4;i++)for(int j=0;j<i;j++)f.push_back(bd[i][j]);
 if(which>=0){vector<C>x,y;curves({B[0],B[1],B[2]},x);curves({B[0],B[1],B[3]},y);int k=which%288;vector<Q>o;meet(x[k/2/12],y[k/2%12],o);if((int)o.size()>k%2){Q p=o[k%2];for(int X=0;X<4;X++)f.push_back(d(p,B[X]));for(int X=0;X<4;X++){}}else return {};}
 return f;}
int main(int ac,char**av){G.seed(atoi(av[1]));D sec=atof(av[2]);int mode=atoi(av[3]);if(getenv("NOUNI"))UNI=0;pats();struct Bx{int c;long a[6];};vector<Bx>L;Bx b;while(scanf("%d %ld %ld %ld %ld %ld %ld",&b.c,b.a,b.a+1,b.a+2,b.a+3,b.a+4,b.a+5)==7)L.push_back(b);
 map<int,int>H;long pos=0,bx=0;int top=0;D t0=clock();while((clock()-t0)/CLOCKS_PER_SEC<sec){const Bx&z=L[G()%L.size()];CH=z.c;bx++;D l[3],h[3];for(int i=0;i<3;i++)l[i]=z.a[2*i]/1048576.,h[i]=z.a[2*i+1]/1048576.;int mb=0;vector<Q>bs;D bv[3];
  for(int tr=0;tr<60;tr++){D v[3];for(int i=0;i<3;i++)v[i]=U(l[i],h[i]);if(tr>30&&mb>0)for(int i=0;i<3;i++)v[i]=bv[i]+(h[i]-l[i])*U(-.02,.02);
   int ne=G()%4;vector<array<int,4>>E; // equations: feature a of set w1 = feature b of set w2
   D wd=max({h[0]-l[0],h[1]-l[1],h[2]-l[2]});for(int k=0;k<ne;k++)for(int q=0;q<60;q++){int w1=G()%3?(int)(G()%288):-1,w2=-1;auto f=feats(v,w1);if(f.empty())continue;auto g=f;int i=G()%f.size(),j=G()%g.size();if(G()%3==0){w2=G()%288;g=feats(v,w2);if(g.empty())continue;j=G()%g.size();}
      D r=fabs(f[i]-g[j]);if(r<1e-12||r>1.5*wd)continue;E.push_back({w1,i,w2==-1?w1:w2,j});break;}
   bool ok=true;if(!E.empty()){auto R=[&](const D*x,vector<D>&o){o.clear();for(auto&e:E){auto f=feats(x,e[0]),g=feats(x,e[2]);if(f.empty()||g.empty())return false;o.push_back(f[e[1]]-g[e[3]]);}return true;};
    vector<D>r,s;for(int it=0;it<8&&ok;it++){if(!R(v,r)){ok=false;break;}int m=r.size();D J[3][3];for(int i=0;i<3;i++){D x[3]={v[0],v[1],v[2]};x[i]+=1e-6;D y[3]={v[0],v[1],v[2]};y[i]-=1e-6;vector<D>s2;if(!R(x,s)||!R(y,s2)){ok=false;break;}for(int k=0;k<m;k++)J[k][i]=(s[k]-s2[k])/2e-6;}
      if(!ok)break;D M[3][4];for(int i=0;i<m;i++){for(int j=0;j<m;j++){M[i][j]=0;for(int k=0;k<3;k++)M[i][j]+=J[i][k]*J[j][k];}M[i][m]=r[i];}
      for(int i=0;i<m&&ok;i++){int p=i;for(int k=i;k<m;k++)if(fabs(M[k][i])>fabs(M[p][i]))p=k;if(fabs(M[p][i])<1e-10){ok=false;break;}swap(M[i],M[p]);for(int k=0;k<m;k++)if(k!=i){D q=M[k][i]/M[i][i];for(int j=i;j<=m;j++)M[k][j]-=q*M[i][j];}}
      if(ok)for(int i=0;i<3;i++)for(int k=0;k<m;k++)v[i]-=J[k][i]*M[k][m]/M[k][k];} if(ok&&R(v,r))for(D x:r)ok&=fabs(x)<1e-11;}
   if(!ok)continue;for(int i=0;i<3;i++)ok&=v[i]>=l[i]&&v[i]<=h[i];if(!ok)continue;place(v);auto s=bestset(30);if(s.empty())continue;if((int)s.size()-4>=8)s=bestset(400);pos++;int m=s.size()-4;if(m>mb)mb=m,bs=s,memcpy(bv,v,sizeof v);
  }
  H[mb]++;if(mb>=12||(mode&&mb>=mode)||mb>top){top=max(top,mb);if(mode||mb>=9||mb==top){printf("E %d %d %.15f %.15f %.15f box %ld %ld %ld %ld %ld %ld",CH,mb,bv[0],bv[1],bv[2],z.a[0],z.a[1],z.a[2],z.a[3],z.a[4],z.a[5]);if(mb>=12){printf(" ALERT");for(auto&p:bs)printf(" (%.6f,%.6f)",p.x,p.y);}puts("");fflush(stdout);}}}
 printf("boxes %ld positions %ld largest set per box:",bx,pos);for(auto&x:H)printf(" %d:%d",x.first,x.second);puts("");}

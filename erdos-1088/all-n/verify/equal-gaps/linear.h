// P = {0,...,5} on the x-axis. For a point p=(x,y) let u=x^2+y^2; then |p-i|^2 = u-2ix+i^2 is linear in (x,u). A "triple" is one of the 14 three-point subsets of P with three different distances.
// If p,p',q,q' lie in S (dash: mirror image), then for every triple T neither T+p+q nor T+p+q' is good. So each of them has one of the following equalities:
//   A: p lies on one of the 39 special curves |p-i|=k (k=1,...,5) and |p-i|=|p-j|;   B: the same for q;   C: |p-i|=|q-j|;   D: |pq| (or |pq'|) is one of 1,...,5, |p-i|, |q-i|.
// A, B, C are linear equations in (x_p,u_p,x_q,u_q) with integer coefficients. |pq| has one value only, |pq'| has one value only, and |pq|<|pq'|.
// Ranks are computed modulo the prime 2^61-1. This is exact: all rows have norm at most 26.97, one row of an axis test at most 400.1, so by Hadamard's inequality all minors of up to seven rows
// are below 2^38 in absolute value.
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef unsigned long long U; typedef __int128 LL;
static const U PR=(1ULL<<61)-1;
static U mul(U a,U b){return (U)((unsigned __int128)a*b%PR);} static U sub(U a,U b){return a>=b?a-b:a+PR-b;} static U inv(U a){U r=1,e=PR-2;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
typedef array<U,5> Row; static U md(long a){return a<0?PR+a:a;}
static vector<array<int,3>> NAP; static int CK[6],CD[7],CP[6][6]; // masks of triples: containing i / containing a distance k / containing i and j
struct Cur{bool c;int i,k;}; // special curves: c: |p-i|=k; otherwise the line x=i/2
 static vector<Cur> CV; static vector<int> CVcov; static vector<Row> eqs; static vector<int> ecov;
static void init(){for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<6;c++)if(a+c!=2*b)NAP.push_back({a,b,c});
 for(int i=0;i<6;i++)for(int k=1;k<6;k++)CV.push_back({true,i,k});for(int m=1;m<10;m++)CV.push_back({false,m,0});
 for(size_t t=0;t<NAP.size();t++){auto&T=NAP[t];for(int i:T){CK[i]|=1<<t;for(int j:T){CP[i][j]|=1<<t;if(j>i)CD[j-i]|=1<<t;}}}
 for(auto&c:CV){int m=0;for(size_t t=0;t<NAP.size();t++){auto&T=NAP[t];bool h=false;for(int a:T)for(int b:T)if(b>a){if(c.c){if((a==c.i||b==c.i||T[0]==c.i||T[1]==c.i||T[2]==c.i)&&b-a==c.k)h=true;}else if(a+b==c.i)h=true;}if(h)m|=1<<t;}CVcov.push_back(m);}
 for(int w=0;w<2;w++)for(size_t e=0;e<CV.size();e++){auto&c=CV[e];long a=c.c?-2*c.i:2,b=c.c?1:0,r=c.c?c.k*c.k-c.i*c.i:c.i;Row R{0,0,0,0,md(r)};R[2*w]=md(a);R[2*w+1]=md(b);eqs.push_back(R);ecov.push_back(CVcov[e]);}
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){eqs.push_back({md(-2*i),md(1),md(2*j),md(-1),md(j*j-i*i)});ecov.push_back(CP[i][j]);}}
struct RR{int n=0;Row r[4];int pv[4];Row red(Row v)const{for(int k=0;k<n;k++)if(v[pv[k]]){U f=v[pv[k]];for(int c=0;c<5;c++)v[c]=sub(v[c],mul(f,r[k][c]));}return v;}
 int add(Row v){v=red(v);int c=0;while(c<4&&!v[c])c++;if(c==4)return v[4]?-1:0;U f=inv(v[c]);for(auto&x:v)x=mul(x,f);for(int k=0;k<n;k++)if(r[k][c]){U g=r[k][c];for(int d=0;d<5;d++)r[k][d]=sub(r[k][d],mul(g,v[d]));}r[n]=v;pv[n++]=c;return 1;}
 bool impl(const Row&v)const{Row w=red(v);for(U x:w)if(x)return false;return true;}};
static const int FULL=(1<<14)-1;   // set of all 14 triples
static int AXP=-99,AXQ=-99;
// axis: a point of S off l is never the axis point (c,0) itself: ax = doubled c (or -99), flats forcing p (or q) there are rejected
static bool onax(const RR&R,int w,int c2){if(c2==-99)return false;U h=inv(2);Row a{0,0,0,0,0},b{0,0,0,0,0};a[2*w]=2;a[4]=md(c2);b[2*w+1]=4;b[4]=md((long)c2*c2);return R.impl(a)&&R.impl(b);}
// p lies on exactly the special curves tp, where the curves Ap meet its box, q on exactly tq. Is there a set of equations C, closed under implication, whose triples together with those of
// tp, tq and D1 [D2] are all 14? Solutions with p=q, with p or q on a further special curve or on the axis are not allowed.
static map<tuple<U,U,U,U,U,int,int,int,int>,bool> TC; static long tcalls=0,tyes=0;
static bool typrec(const RR&R,U A,U B,U tp,U tq,const vector<int>&E,int base,int D1,int D2,set<vector<int>>&seen){
 static const Row e1={1,0,PR-1,0,0},e2={0,1,0,PR-1,0}; if(R.impl(e1)&&R.impl(e2))return false; if(onax(R,0,AXP)||onax(R,1,AXQ))return false;
 for(int i=0;i<39;i++){if((A&~tp)>>i&1)if(R.impl(eqs[i]))return false;if((B&~tq)>>i&1)if(R.impl(eqs[39+i]))return false;}
 vector<int>cl;int cov=base;for(int e:E)if(R.impl(eqs[e])){cl.push_back(e);cov|=ecov[e];}
 if(!seen.insert(cl).second)return false;if((cov|D1)==FULL&&(cov|D2)==FULL)return true;if(R.n==4)return false;
 for(int e:E)if(!binary_search(cl.begin(),cl.end(),e)){RR S=R;if(S.add(eqs[e])!=1)continue;if(typrec(S,A,B,tp,tq,E,base,D1,D2,seen))return true;}return false;}
static bool typok(U A,U B,U tp,U tq,U C,int D1,int D2){int base=0;for(int i=0;i<39;i++){if(tp>>i&1)base|=ecov[i];if(tq>>i&1)base|=ecov[i];}int c=base;vector<int>E;for(int i=0;i<36;i++)if(C>>i&1)E.push_back(78+i),c|=ecov[78+i];if((c|D1)!=FULL||(c|D2)!=FULL)return false;
 D1|=base;D2|=base;auto k=make_tuple(A,B,tp,tq,C,D1,D2,AXP,AXQ);auto it=TC.find(k);if(it!=TC.end())return it->second;tcalls++;RR R;for(int i=0;i<39;i++){if(tp>>i&1)if(R.add(eqs[i])<0)return TC[k]=false;if(tq>>i&1)if(R.add(eqs[39+i])<0)return TC[k]=false;}
 set<vector<int>>s;bool r=typrec(R,A,B,tp,tq,E,base,D1,D2,s);tyes+=r;return TC[k]=r;}
// intervals (doubles, widened by 1e-9; the rounding errors are far smaller for coordinates below 100)
struct I{D l,h;}; static bool meet(I a,I b){return a.l<=b.h&&b.l<=a.h;}
struct Bx{D x0,x1,y0,y1;};
static I hyp(D xl,D xh,D yl,D yh){auto mn=[](D a,D b){return a>0?a:b<0?-b:0.;};auto mx=[](D a,D b){return max(fabs(a),fabs(b));};return{hypot(mn(xl,xh),mn(yl,yh))-1e-9,hypot(mx(xl,xh),mx(yl,yh))+1e-9};}
static I dist(const Bx&a,const Bx&b,int s){return s>0?hyp(a.x0-b.x1,a.x1-b.x0,a.y0-b.y1,a.y1-b.y0):hyp(a.x0-b.x1,a.x1-b.x0,a.y0+b.y0,a.y1+b.y1);}
struct Nd{Bx b;I d[6];U A;string nm;int cl,ax=-99;U t=0;bool ex=false;/* the box is one intersection point of special curves */ int on[6]={0,0,0,0,0,0};/* mask of k with |p-i|=k exactly */ };
static void fin(Nd&n){if(n.b.y0<.2){D c=round(n.b.x0+n.b.x1);if(c/2>=n.b.x0-1e-9&&c/2<=n.b.x1+1e-9)n.ax=(int)c;}n.A=0;for(int i=0;i<6;i++)n.d[i]=hyp(n.b.x0-i,n.b.x1-i,n.b.y0,n.b.y1);for(int e=0;e<39;e++){auto&c=CV[e];bool h=c.c?(n.d[c.i].l<=c.k&&n.d[c.i].h>=c.k):(n.b.x0-1e-9<=c.i/2.&&n.b.x1+1e-9>=c.i/2.);if(h)n.A|=1ULL<<e;}}
// each equation |pq|=k, |pq|=|p-i|, |pq|=|q-i| can hold for at most one of q, q' (|pq|<|pq'|): try all distributions
static vector<pair<int,int>> dopt(const Nd&p,const Nd&q,I e,I f){int a=0,b=0;vector<int>w;auto put=[&](I v,int m){bool x=meet(e,v),y=meet(f,v);if(x&&y)w.push_back(m);else if(x)a|=m;else if(y)b|=m;};
 for(int k=1;k<6;k++)put({(D)k,(D)k},CD[k]);for(int i=0;i<6;i++)put(p.d[i],CK[i]),put(q.d[i],CK[i]);
 set<pair<int,int>>S;for(int m=0;m<(1<<w.size());m++){int x=a,y=b;for(size_t i=0;i<w.size();i++)(m>>i&1?x:y)|=w[i];S.insert({x,y});}
 vector<pair<int,int>>O;for(auto&s:S){bool dom=false;for(auto&t:S)if(t!=s&&(s.first&~t.first)==0&&(s.second&~t.second)==0)dom=true;if(!dom)O.push_back(s);}return O;}
// The same, sharper: let |pq| be one of the terms k, |p-i|, |q-i| (number a) and |pq'| another one (number b). Then (x_p-x_q)^2+y_p^2+y_q^2=(a^2+b^2)/2 and 4 y_p y_q=b^2-a^2, where the squares of
// y_p or y_q that occur on both sides are cancelled before the intervals are compared. For every such pair of terms the masks of all terms that fit to it are put together.
static I sqi(D l,D h){D m=l>0?l:h<0?-h:0.,M=max(fabs(l),fabs(h));return{m*m,M*M};}
static vector<pair<int,int>> dopt2(const Nd&p,const Nd&q,I e,I f){struct Tm{int w,mask;I x,v;};/* w: 0 number, 1 |p-i|, 2 |q-i|; x: its square without y^2 */vector<Tm>V;
 for(int k=1;k<6;k++)V.push_back({0,CD[k],{(D)k*k,(D)k*k},{(D)k,(D)k}});for(int i=0;i<6;i++)V.push_back({1,CK[i],sqi(p.b.x0-i,p.b.x1-i),p.d[i]}),V.push_back({2,CK[i],sqi(q.b.x0-i,q.b.x1-i),q.d[i]});
 I yp=sqi(p.b.y0,p.b.y1),yq=sqi(q.b.y0,q.b.y1),dx=sqi(p.b.x0-q.b.x1,p.b.x1-q.b.x0),pr{4*p.b.y0*q.b.y0,4*p.b.y1*q.b.y1};auto add=[](I a,D c,I b){return c>=0?I{a.l+c*b.l,a.h+c*b.h}:I{a.l+c*b.h,a.h+c*b.l};};
 const int n=V.size();vector<char>E(n),F(n);for(int i=0;i<n;i++)E[i]=meet(e,V[i].v),F[i]=meet(f,V[i].v);auto fit=[&](int a,int b){if(a==b||!E[a]||!F[b])return false;auto&A=V[a],&B=V[b];D np=(A.w==1)+(B.w==1),nq=(A.w==2)+(B.w==2);
  I s=add(add({(A.x.l+B.x.l)/2,(A.x.h+B.x.h)/2},np/2-1,yp),nq/2-1,yq);s.l-=1e-9*(1+yp.h+yq.h);s.h+=1e-9*(1+yp.h+yq.h);if(!meet(s,dx))return false;
  I d=add(add({B.x.l-A.x.h,B.x.h-A.x.l},(B.w==1)-(A.w==1),yp),(B.w==2)-(A.w==2),yq);d.l-=1e-9*(1+yp.h+yq.h);d.h+=1e-9*(1+yp.h+yq.h);return meet(d,pr);};
 set<pair<int,int>>S;int a=0,b=0;for(int i=0;i<n;i++){if(E[i])a|=V[i].mask;if(F[i])b|=V[i].mask;}S.insert({a,0});S.insert({0,b});
 vector<vector<char>>G(n,vector<char>(n));for(int i=0;i<n;i++)for(int j=0;j<n;j++)G[i][j]=fit(i,j);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(G[i][j]){int x=0,y=0;for(int k=0;k<n;k++){if(G[k][j])x|=V[k].mask;if(G[i][k])y|=V[k].mask;}S.insert({x,y});}
 vector<pair<int,int>>O;for(auto&s:S){bool dom=false;for(auto&t:S)if(t!=s&&(s.first&~t.first)==0&&(s.second&~t.second)==0)dom=true;if(!dom)O.push_back(s);}return O;}
static U ceq(const Nd&p,const Nd&q){U C=0;for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(meet(p.d[i],q.d[j]))C|=1ULL<<(6*i+j);return C;}
static bool pairok(const Nd&p,const Nd&q){U C=ceq(p,q);AXP=p.ax;AXQ=q.ax;for(auto&o:dopt2(p,q,dist(p.b,q.b,1),dist(p.b,q.b,-1)))if(typok(p.A,q.A,p.t,q.t,C,o.first,o.second))return true;return false;}
static bool eqpp(const Nd&n,int a,int b){return n.t>>(30+a+b-1)&1;} // |p-a|=|p-b| iff p is on x=(a+b)/2
// three outside points and P_a,P_b : false if surely good for some a,b and signs
static bool tripok(const Nd&p,const Nd&q,const Nd&r){const Nd*N[3]={&p,&q,&r};
 for(int sg=0;sg<4;sg++){I e[3]={dist(p.b,q.b,sg&1?-1:1),dist(p.b,r.b,sg&2?-1:1),dist(q.b,r.b,((sg&1)^(sg>>1))?-1:1)};if(meet(e[0],e[1])||meet(e[0],e[2])||meet(e[1],e[2]))continue;
  // points a in P unusable alone: |n-a| meets an outside distance, or two outside points equidistant from a
  bool bad[6];for(int a=0;a<6;a++){bool b=false;for(int i=0;i<3&&!b;i++){for(int j=0;j<3;j++)if(meet(N[i]->d[a],e[j]))b=true;for(int j=0;j<i;j++)if(meet(N[i]->d[a],N[j]->d[a]))b=true;}bad[a]=b;}
  for(int a=0;a<6;a++)if(!bad[a])for(int b=0;b<a;b++)if(!bad[b]){I k{(D)(a-b),(D)(a-b)};bool g=true;for(int j=0;j<3&&g;j++)if(meet(e[j],k)||(N[j]->on[a]>>(a-b)&1)||(N[j]->on[b]>>(a-b)&1))g=false;for(int i=0;i<3&&g;i++)for(int j=0;j<3;j++)if(i==j?eqpp(*N[i],a,b):meet(N[i]->d[a],N[j]->d[b])){g=false;break;}if(g)return false;}}
 return true;}

// all vertices (box,type): no curve, exactly one curve, or a special point in the box (then the box shrinks to it)
static void types(const Nd&n,vector<Nd>&V){auto set=[&](Nd m,U t){m.t=t;for(int e=0;e<30;e++)if(t>>e&1)m.on[CV[e].i]|=1<<CV[e].k;return m;};V.push_back(set(n,0));V.back().nm+="-";vector<int>c;for(int e=0;e<39;e++)if(n.A>>e&1)c.push_back(e);
 for(int e:c){Nd m=set(n,1ULL<<e);char b[40];if(CV[e].c)sprintf(b,"c%d,%d",CV[e].i,CV[e].k);else sprintf(b,"x%.1f",CV[e].i/2.);m.nm+=b;V.push_back(m);}
 std::set<pair<long,long>>S;for(int a:c)for(int b:c)if(b>a){D A1=CV[a].c?-2*CV[a].i:2,B1=CV[a].c,R1=CV[a].c?CV[a].k*CV[a].k-CV[a].i*CV[a].i:CV[a].i,A2=CV[b].c?-2*CV[b].i:2,B2=CV[b].c,R2=CV[b].c?CV[b].k*CV[b].k-CV[b].i*CV[b].i:CV[b].i,d=A1*B2-A2*B1;if(d==0)continue;D x=(R1*B2-R2*B1)/d,u=(A1*R2-A2*R1)/d,y2=u-x*x;if(y2<1e-9)continue;D y=sqrt(y2),g=1e-9;if(x<n.b.x0-g||x>n.b.x1+g||y<n.b.y0-g||y>n.b.y1+g)continue;if(!S.insert({lround(x*1e7),lround(y*1e7)}).second)continue;
  U t=0;for(int e=0;e<39;e++){auto&v=CV[e];if(fabs((v.c?-2*v.i:2)*x+(v.c?1:0)*u-(v.c?v.k*v.k-v.i*v.i:v.i))<1e-9)t|=1ULL<<e;}Nd m=n;m.b={x,x,y,y};m.ax=-99;fin(m);m=set(m,t);m.ex=true;char bb[60];sprintf(bb,"EXACT(%.4f,%.4f)",x,y);m.nm=bb;V.push_back(m);}}

// S 6-free with a set P of integers on the axis. Input (special.py): P, the special circles 'c i r' and lines 'l 2u', isolated places 'z S Q D' (2u=S/D,|z|^2=Q/D).
// x in S on a special circle (i,d), above the axis: x = i + sg*d(1-t^2)/(1+t^2), height 2dt/(1+t^2), 0<t<=1.
// For every window of t an upper bound for the number of points y of S off the axis on special circles and lines or isolated. Intervals, outward rounding.
// Windows whose bound exceeds LIM stay open. Second pass: x in an open window, and y on circles is counted only if its box meets the union of the open arcs (or mirror images).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef double d;
struct I{d a,b;}; // |x|*2^-52 is at least one unit in the last place of x, so these are at most / at least the neighbouring doubles
static inline d dn(d x){return x-(fabs(x)*0x1p-52+1e-300);} static inline d up(d x){return x+(fabs(x)*0x1p-52+1e-300);}
static inline I operator+(I x,I y){return{dn(x.a+y.a),up(x.b+y.b)};} static inline I operator-(I x,I y){return{dn(x.a-y.b),up(x.b-y.a)};}
static inline I operator*(I x,I y){d p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return{dn(min({p,q,r,s})),up(max({p,q,r,s}))};}
static inline I inv(I y){if(y.a<=0&&y.b>=0){puts("DIV0");exit(1);}return{dn(1/y.b),up(1/y.a)};}
static inline I rt(I x){return{x.a<=0?0:max(0.,dn(sqrt(x.a))),x.b<=0?0:up(sqrt(x.b))};}
static inline I C(d n){return{n,n};} static inline I neg(I x){return{-x.b,-x.a};} static inline I sq(I x){I r=x*x;if(r.a<0)r.a=0;return r;}
static inline I cap(I x,I y){return{max(x.a,y.a),min(x.b,y.b)};} static inline bool sep(I x,I y){return x.b<y.a||y.b<x.a;}
int n=0; vector<int>PP; vector<array<int,2>>CI; vector<int>LI; struct ZZ{ll S,Q,D;}; vector<ZZ>IS; bool P2=false,SYM=false; bool RF=false; int ACC=3; int RL=3; vector<int>PV; struct Bx{d a,b,h1,h2;}; vector<Bx>OB; vector<array<int,4>>T; vector<array<int,6>>TD; int LIM=420,NT0=5; int ci,cd,sg; ll nw,op; int best; vector<array<d,3>>opens;
struct Y{I u,v;ll un=0,ud=0;}; // ud>0: abscissa exactly un/ud
static bool inO(const Y&y){d lo=y.v.a<=0&&y.v.b>=0?0:min(fabs(y.v.a),fabs(y.v.b)),hi=max(fabs(y.v.a),fabs(y.v.b));
  for(auto&o:OB){if(hi<o.h1||lo>o.h2)continue;if(!(y.u.b<o.a||y.u.a>o.b))return true;if(SYM&&!(n-1-y.u.a<o.a-1e-9||n-1-y.u.b>o.b+1e-9))return true;}return false;}
int cnt(d a,d b,bool show=false){ I t={a,b},o=C(1),q=sq(t),w=inv(o+q); I dev=C(2*cd)*(q*w); // 1-cos = 2t^2/(1+t^2); X = i+sg*(d - dev)
  I X=sg>0?C(ci+cd)-dev:C(ci-cd)+dev, H=C(2*cd)*(t*w); bool near=up(2*(n-1)*dev.b)<1; // |x-q|^2=(p-q)^2 -+ 2(i-q) dev, p=i+sg*d
  I dx[40];for(int p=0;p<n;p++)dx[p]=C((ci+sg*cd-p)*(ci+sg*cd-p))+C(-2*sg*(ci-p))*neg(neg(dev))*C(-1)*C(-1); 
  for(int p=0;p<n;p++){I e=C(cd*cd+(ci-p)*(ci-p))+C(2*(ci-p))*(X-C(ci));dx[p]=cap(dx[p],e);dx[p].a=max(dx[p].a,0.);}
  static vector<int>ok;ok.clear();
  for(size_t k=0;k<T.size();k++){bool g=1;for(int m=0;m<4&&g;m++){int p=T[k][m];if(p==ci){for(int z:TD[k])if(z==cd)g=0;}
      if(!near){for(int l=0;l<m&&g;l++)g=sep(dx[p],dx[T[k][l]]);if(p!=ci)for(int z=0;z<6&&g;z++)g=sep(dx[p],C(TD[k][z]*TD[k][z]));}}if(g)ok.push_back(k);}
  if(ok.empty())return 9999; I xx=sq(X)+sq(H);
  auto alive=[&](const Y&y,int i2){ I dy[40];bool dint[40];for(int p=0;p<n;p++)dy[p]={-1,-1}; I xy=sq(X-y.u)+sq(H-y.v);
    for(size_t oi=0;oi<ok.size();oi++){int k=ok[oi];auto&t4=T[k];bool g=1;for(int m=0;m<6&&g;m++)g=sep(xy,C(TD[k][m]*TD[k][m]));
      for(int m=0;m<4&&g;m++){int p=t4[m];if(dy[p].a<0){dy[p]=sq(y.u-C(p))+sq(y.v);dint[p]=near&&i2>=0&&y.ud&&(2*(i2-p)*(y.un-i2*y.ud))%y.ud==0;}g=sep(dx[p],xy)&&sep(dy[p],xy);for(int z=0;z<6&&g;z++)g=sep(dy[p],C(TD[k][z]*TD[k][z]));for(int z=0;z<4&&g;z++)g=sep(dy[p],dx[t4[z]])||(dint[p]&&t4[z]!=ci); /* near the axis |x-q|^2 is no integer for q!=i */for(int l=0;l<m&&g;l++)g=sep(dy[p],dy[t4[l]]);}
      if(g){if(oi)swap(ok[oi],ok[oi/2]);return false;}}return true;};
  int tot=0; vector<Y>Q; vector<int>ok0=ok;
  if(!RF)PV.assign(CI.size(),0); for(size_t ic=0;ic<CI.size();ic++){auto&cc=CI[ic]; int i2=cc[0],d2=cc[1]; if(RF&&PV[ic]<=RL){tot+=PV[ic];continue;} int bst=RF?PV[ic]:34,tried=0; d D2=d2*d2;
    for(size_t oi=0;oi<ok0.size()&&tried<NT0&&bst>ACC;oi++){int k=ok0[oi];auto&t4=T[k];bool has=0,h=0;for(int p:t4)has|=p==i2; if(has){for(int z:TD[k])h|=z==d2;for(int p:t4)h|=!sep(dx[p],C(D2))&&!(near&&p!=ci);if(h)continue;}
      Q.clear();bool bad=0;set<pair<ll,ll>>seen; I U0=C(i2);
      auto addu=[&](I u,ll un=0,ll ud=0){if(ud){ll g=__gcd(llabs(un),llabs(ud));un/=g;ud/=g;if(ud<0)un=-un,ud=-ud;if(!seen.insert({un,ud}).second)return;}I h=C(D2)-sq(u-U0);if(h.b<=0)return;I v=rt(h);Q.push_back({u,v,un,ud});Q.push_back({u,neg(v),un,ud});};
      auto r1=[&](int q,I r){addu((C(D2-i2*i2+q*q)-r)*inv(C(2*(q-i2))));};
      for(int p:t4)if(p!=i2){for(int z:t4)r1(p,dx[z]);for(int z:TD[k]){int den=2*(p-i2),num=d2*d2-i2*i2+p*p-z*z;if((num-i2*den)*(num-i2*den)>=d2*d2*den*den)continue; /* exact: on the axis or no point */ addu(C(num)*inv(C(den)),num,den);}} for(int m=0;m<4;m++)for(int l=0;l<m;l++)if(abs(t4[m]+t4[l]-2*i2)<2*d2)addu(C((t4[m]+t4[l])/2.),t4[m]+t4[l],2);
      // line y.v=w: y = c + s v/|v|^2 +- perp, s=(w-c.v), distance^2 = s^2/|v|^2
      auto lin=[&](I vx,I vy,I w){I s=w-vx*U0;I m=sq(vx)+sq(vy);if(m.a<=1e-12){ // centre close to x: no intersection if |s| > d2 |v|
          d as=max({0.,s.a,-s.b});if(dn(as*as)>up(D2*m.b))return;bad=1;return;}
        I im=inv(m),dd=sq(s)*im;I h=C(D2)-dd;if(h.b<=0)return;I r=rt(h*im);I bu=U0+s*im*vx,bv=s*im*vy;I pu=r*vy,pv=r*vx; I R={i2-(d)d2,i2+(d)d2},R2={-(d)d2,(d)d2};
        Q.push_back({cap(bu-pu,R),cap(bv+pv,R2)});Q.push_back({cap(bu+pu,R),cap(bv-pv,R2)});};
      for(int p:t4)lin(C(2)*(X-C(p)),C(2)*H,xx-C(p*p));
      I vx=C(2)*(X-U0),vy=C(2)*H,w0=xx+C(D2-i2*i2);for(int p:t4)lin(vx,vy,w0-dx[p]);for(int z:TD[k])lin(vx,vy,w0-C(z*z));
      if(bad)continue; tried++; int c=0;for(auto&y:Q){if(y.u.a>y.u.b||y.v.a>y.v.b)continue;if(P2&&!inO(y))continue;if(alive(y,i2)&&++c>=bst)break;} bst=min(bst,c);}
    tot+=bst; PV[ic]=bst; if(show&&bst)printf(" (%d,%d):%d",i2,d2,bst); if(!show&&(tot>LIM+150||tot>LIM&&b-a>0.005))return 99999;}
  // the bisectors u=c/2: at most |P| points of S each
  for(int c2:LI){ int bst=(int)PP.size(),tried=0; I u=C(c2/2.);
    for(size_t oi=0;oi<ok0.size()&&tried<NT0&&bst>ACC;oi++){int k=ok0[oi];auto&t4=T[k];bool h=0;for(int m=0;m<4;m++)for(int l=0;l<m;l++)h|=t4[m]+t4[l]==c2;if(h)continue; tried++; Q.clear();
      set<ll>seen;auto addv=[&](I r,bool ex,ll r4){ // v^2=r ; ex: 4r integer
        if(ex){if(r4<=0||!seen.insert(r4).second)return;} if(r.b<=0)return;I v=rt(r);Q.push_back({u,v,ex?c2:0,ex?2:0});Q.push_back({u,neg(v),ex?c2:0,ex?2:0});};
      for(int p:t4){I e=C((2*p-c2)*(2*p-c2)/4.);for(int z:t4)addv(dx[z]-e,false,0);for(int z:TD[k])addv(C(z*z)-e,true,4*z*z-(2*p-c2)*(2*p-c2));}
      bool bad=0;for(int p:t4){I vy=C(2)*H;if(vy.a<=1e-9){Q.push_back({u,{-1e100,1e100}});continue;}Q.push_back({u,(xx-C(p*p)-C(2)*(X-C(p))*u)*inv(vy)});}
      if(bad)continue; auto cr=[&](I r){I h=r-sq(u-X);if(h.b<=0)return;I v=rt(h);Q.push_back({u,H+v});Q.push_back({u,H-v});};for(int p:t4)cr(dx[p]);for(int z:TD[k])cr(C(z*z));
      int c=0;for(auto&y:Q)if(alive(y,-1-0*c2)&&++c>=bst)break; bst=min(bst,c);}
    tot+=bst;if(show&&bst)printf(" L%d:%d",c2,bst);}
  int zc=0;for(auto&z:IS)for(int sy=0;sy<2;sy++){I D=inv(C(z.D)),u=C(z.S)*inv(C(2*z.D)),v=rt(C(4*z.Q*z.D-z.S*z.S)*inv(C(4.*z.D*z.D)));if(sy)v=neg(v);if(alive(Y{u,v,0,0},-1))zc++;} tot+=zc;if(show)printf(" iso:%d",zc);
  if(show)puts(""); return tot;}
int NL=5,NH=25;
void go(d a,d b,int dep){NT0=NL;int c=cnt(a,b);if(c>LIM&&b-a<0.005&&c<LIM+150){NT0=NH;RF=true;ACC=1;c=min(c,cnt(a,b));RF=false;ACC=3;}if(c<=LIM){nw++;best=max(best,c);return;}if(dep==0){op++;opens.push_back({a,b,(d)cnt(a,b)});return;}d m=(a+b)/2;go(a,m,dep-1);go(m,b,dep-1);}
int main(int ac,char**av){LIM=atoi(av[1]);int dep=atoi(av[2]);if(ac>3)NL=atoi(av[3]); string line; vector<array<d,5>>G; bool given=false; vector<array<int,2>>CA;
  while(getline(cin,line)){istringstream f(line.substr(1));if(line[0]=='P'){int x;while(f>>x)PP.push_back(x);n=PP.back()+1;}else if(line[0]=='c'){int i,r;f>>i>>r;CI.push_back({i,r});}else if(line[0]=='l'){int c;f>>c;LI.push_back(c);}
    else if(line[0]=='z'){ZZ z;f>>z.S>>z.Q>>z.D;IS.push_back(z);}else if(line[0]=='S')SYM=true;else if(line[0]=='O'){given=true;istringstream h(line.substr(5));array<d,5>q;for(auto&x:q)h>>x;G.push_back(q);}}
  int m0=PP.size();for(int m=0;m<1<<m0;m++)if(__builtin_popcount(m)==4){array<int,4>a;int k=0;for(int i=0;i<m0;i++)if(m>>i&1)a[k++]=PP[i];array<int,6>e;k=0;set<int>s;for(int i=0;i<4;i++)for(int j=0;j<i;j++){e[k++]=a[i]-a[j];s.insert(a[i]-a[j]);}if(s.size()==6){T.push_back(a);TD.push_back(e);}}
  nw=op=best=0; int id=0,from=ac>4?atoi(av[4]):0,to=ac>5?atoi(av[5]):1<<30; if(!given)for(auto&c:CI)for(sg=1;sg>=-1;sg-=2){ci=c[0];cd=c[1];if(SYM&&(2*ci>n-1||(2*ci==n-1&&sg<0)))continue;id++;if(id<=from||id>to)continue;opens.clear();ll w0=nw;auto t0=clock();go(0,1,dep);if(getenv("SHOW")){printf("circle %d %d %d windows %lld open %zu %.1fs\n",ci,cd,sg,nw-w0,opens.size(),(clock()-t0)/1e6);fflush(stdout);}for(auto&o:opens){G.push_back({(d)ci,(d)cd,(d)sg,o[0],o[1]});if(getenv("SHOW"))printf("OPEN %d %d %d %.17g %.17g count %g\n",ci,cd,sg,o[0],o[1],o[2]);}}
  if(!given&&(from||to<1000))return 0; // with OPEN lines in the input: only the second pass, for x in the arcs number from+1..to (y in the union of all arcs)
  printf("P");for(int x:PP)printf(" %d",x);printf(" : circles %zu lines %zu isolated %zu; windows %lld max %d open %zu",CI.size(),LI.size(),2*IS.size(),nw,best,G.size());
  for(auto&g:G){d t1=g[3],t2=g[4];auto X=[&](d t){return g[0]+g[2]*g[1]*(1-t*t)/(1+t*t);};d x1=X(t1),x2=X(t2);OB.push_back({min(x1,x2)-1e-9,max(x1,x2)+1e-9,2*g[1]*t1/(1+t1*t1)-1e-9,2*g[1]*t2/(1+t2*t2)+1e-9});}
  P2=true;NT0=200;LIM=1<<30;int mx=0,L0=atoi(av[1]);ACC=1; // open windows are halved further, up to 8 times
  function<int(d,d,int)>sub=[&](d a,d b,int dep){LIM=1<<30;int c=cnt(a,b);if(c<=L0||dep==0)return c;d m=(a+b)/2;return max(sub(a,m,dep-1),sub(m,b,dep-1));};
  for(size_t gi=0;gi<G.size();gi++){if(given&&((int)gi<from||(int)gi>=to))continue;auto&g=G[gi];ci=g[0];cd=g[1];sg=g[2];int c=sub(g[3],g[4],8);if(c>L0)printf("\nSECOND PASS %d %d %d t %.10g %.10g count %d",ci,cd,sg,g[3],g[4],c);mx=max(mx,c);} printf(" ; second pass max %d\n",mx); return mx<=L0?0:2;}

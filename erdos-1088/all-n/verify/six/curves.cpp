// Sets of integers P with six points, where many circles or lines are common to all good fours (curves_input.txt): if the line of P mirrors 9 pairs of S, then |S| <= 139.
// Every common curve is cut into short pieces. A piece (or isolated place) is "heavy" if the bound for |S|, given a mirrored pair {p,p'} with p in it, is not <= 139. So all mirrored pairs lie in heavy
// pieces. Each heavy piece has a weight, an upper bound for the number of mirrored pairs in it; a graph says which pieces may occur together. The search shows that no admissible set of
// pieces has weight 9. usage: curves K     (K = 0,...,21, the number of the set) ; writes arcs_K.txt, the ratios that remain possible for two arcs next to the line and the pairs of far pieces
// that remain possible, which test_arcs.py reads
#include "interval.h"
#include "../seven/sha256.h"
const int GOAL=139,NK=9; const D MW=4e-5;   // MW: smallest pieces
// w: weight, g: number of the curve; ar=1, 2: arc next to the point x0 of the line on a circle (centre c, radius r; parameter h=|x-x0|), or on a line x=x0 (h=y^2), 0<h<=H
struct Nd{Q q;int w,g;string nm;int ar=0;D x0=0,c=0,r=0,H=0;int whole=-1;/* pieces with the same number >=0 come from one piece with at most one point of S */};
int main(int ac,char**av){ if(ac!=2||sha256("curves_input.txt")!="b18a4173f1f8c59668ffed612268eebdf4d238813d2b5582242f59309a2ff394"){puts("REFUSED: input");return 1;}
 const int which=atoi(av[1]);if(which<0||which>21){puts("REFUSED: number of the set");return 1;} fesetround(FE_UPWARD);ifstream in("curves_input.txt");ofstream arcs("arcs_"+to_string(which)+".txt");string s;Core K;vector<pair<int,int>>C;vector<int>Ln;vector<array<D,4>>Is;string nm;int proved=0,nt=0;
 while(getline(in,s)){stringstream q(s);string t;q>>t;
  if(t=="P"){C.clear();Ln.clear();Is.clear();nm="";for(int i=0;i<6;i++){int x;q>>x;K.P[i]=c(x);K.L[i][0]=x;nm+=(i?",":"")+to_string(x/2);}K.set();}
  if(t=="C"){int a,b;q>>a>>b;C.push_back({a,b});} if(t=="L"){int a;q>>a;Ln.push_back(a);} if(t=="I"){array<D,4>a;q>>a[0]>>a[1]>>a[2]>>a[3];Is.push_back(a);}
  if(t!="E"||nt++!=which)continue; long boxes=0;vector<Nd>H;char buf[300];int ng=0;map<int,int>cap;
  for(auto&a:Is){Q p;I h=dv(c(a[0]),c(a[1])),y2=dv(c(a[2]),c(a[3]));p.z={h,sqr(y2)};for(int i=0;i<6;i++)p.d[i]=sq(h-K.P[i])+y2;int b=K.bound(p,GOAL);if(b>GOAL){snprintf(buf,300,"ISO(%.5f,%.5f):%d",a[0]/a[1]/2,sqrt(a[2]/a[3])/2,b);H.push_back({p,1,ng++,buf});cap[ng-1]=1;}}
  // split a small arc off the axis at the points p0 of the curve where a distance to P equals a distance in P or two distances to P are equal (points whose coordinates are not exact doubles are left out; then the piece stays whole)
  auto split=[&](const Q&p,string N,int t0,int g)->bool{ D a=0,d2=0;if(t0>=0){a=K.P[t0].h;d2=stod(N.substr(N.find(';')+1))*2;d2*=d2;}
   set<pair<D,D>>sp;D xl=lo(p.z.x),xh=p.z.x.h,yl=lo(p.z.y),yh=p.z.y.h; auto addp=[&](D x,D y2){if(x>=xl&&x<=xh&&sqrt(y2)>=yl*(1-1e-15)&&sqrt(y2)<=yh*(1+1e-15))sp.insert({x,y2});};
   for(int i=0;i<6;i++){D q=K.P[i].h;for(int k=0;k<6;k++)for(int l=0;l<k;l++){D e=K.PD[k][l].h; if(t0<0){D x=xl,y2=e-(x-q)*(x-q);if(y2>0)addp(x,y2);}else if(q!=a){D num=d2-e+q*q-a*a,den=2*(q-a),x=num/den;if(x*den==num&&fmod(x*1024,1)==0){D y2=d2-(x-a)*(x-a);if(y2>0)addp(x,y2);}}}
    if(t0>=0)for(int k=0;k<i;k++){D x=(q+K.P[k].h)/2;D y2=d2-(x-a)*(x-a);if(y2>0)addp(x,y2);}}
   if(sp.size()!=1)return false; const size_t from=H.size();const bool single=K.oneArc(p,t0); auto[x0,Y0]=*sp.begin(); Q z;z.z={c(x0),sqr(c(Y0))};for(int i=0;i<6;i++)z.d[i]=sq(c(x0)-K.P[i])+c(Y0); int b=K.bound(z,GOAL);snprintf(buf,300,"%s:P0(%.6g,%.6g)w1",N.c_str(),x0/2,sqrt(Y0)/2);if(b>GOAL)H.push_back({z,1,g,buf});
   for(int s=-1;s<2;s+=2){ // half arcs, cut into pieces towards p0
    vector<pair<D,D>>st;if(t0>=0)st.push_back(s>0?make_pair(x0,xh):make_pair(xl,x0));else{D y0=sqrt(Y0);st.push_back(s>0?make_pair(nextafter(y0,0.),yh):make_pair(yl,nextafter(y0,INF)));}
    Q h;if(st[0].second<=st[0].first)continue; I r=iv(st[0].first,st[0].second);
    if(t0>=0){h.z.x=r;h.z.y=sqr(c(d2)-sq(r-c(a)));h=K.mk(h.z);for(int i=0;i<6;i++){I zz=K.P[i]-c(a);h.d[i]=c(d2)+sq(zz)-c(2)*zz*(r-c(a));}h.ax=t0;}else{h.z={c(x0),r};h=K.mk(h.z);h.ax=99;}
    for(int i=0;i<6;i++)h.lim[i]=(x0-K.P[i].h)*(x0-K.P[i].h)+Y0; if(K.bound(h,GOAL)<=GOAL)continue; int w=K.oneArc(h,t0)?1:t0<0?3:10;snprintf(buf,300,"%s:half%+d(%.6g,%.6g)w%d",N.c_str(),s,x0/2,sqrt(Y0)/2,w);H.push_back({h,w,g,buf});}
   if(single)for(size_t i=from;i<H.size();i++)H[i].whole=from;return true;};
  auto proc=[&](function<Q(D,D)>mkp,string N,int t0,int g){vector<pair<D,D>>st,O;for(int i=0;i<64;i++)st.push_back({i/64.,(i+1)/64.});
   while(!st.empty()){auto[a,b]=st.back();st.pop_back();boxes++;Q p=mkp(a,b);if(K.bound(p,GOAL)<=GOAL)continue;if(b-a<MW&&!(t0<0&&b==1&&b-a>1e-4)){O.push_back({a,b});continue;}D m=a+(b-a)*0.5;st.push_back({a,m});st.push_back({m,b});}
   sort(O.begin(),O.end());for(size_t i=0;i<O.size();){size_t j=i;while(j+1<O.size()&&O[j+1].first<=O[j].second)j++;Q p=mkp(O[i].first,O[j].second);
     if(lo(p.z.y)>0.01&&p.z.y.h<1e6&&split(p,N,t0,g)){i=j+1;continue;}
     int w=(K.oneArc(p,t0)||(t0<0&&K.oneInf(p.z.x.h,lo(p.z.y))))?1:K.twoArc(p,t0)?2:t0<0?3:10;snprintf(buf,300,"%s:x%.6g,y[%.6g,%.3g]w%d",N.c_str(),p.z.x.h/2,lo(p.z.y)/2,p.z.y.h/2,w);Nd nd{p,w,g,buf};if(lo(p.z.y)<=0&&p.z.y.h<0.1){if(t0>=0){D cc=K.P[t0].h,r=stod(N.substr(N.find(';')+1))*2;bool pl=N.back()=='+';nd.ar=1;nd.c=cc;nd.r=r;nd.x0=pl?cc+r:cc-r;nd.H=max(fabs(p.z.x.h-nd.x0),fabs(lo(p.z.x)-nd.x0))*(1+1e-12);}else{nd.ar=2;nd.x0=p.z.x.h;nd.H=sq(p.z.y).h;}}H.push_back(nd);i=j+1;}};
  for(auto&cc:C){int g=ng++;cap[g]=10;for(int sg=-1;sg<2;sg+=2){int a=cc.first,d=cc.second;auto f=[&](D u0,D u1){I u=iv(u0,u1);I q0=inv(c(1)+sq(c(u0))),q1=inv(c(1)+sq(c(u1)));I q=hull(q0,q1);Q p;I e=c(2)*q-c(1);p.z.x=sg>0?c(a)+c(d)*e:c(a)-c(d)*e;
     p.z.y=hull(c(2*d)*c(u0)*q0,c(2*d)*c(u1)*q1);p=K.mk(p.z);
     for(int i=0;i<6;i++){I z=K.P[i]-c(a);p.d[i]=c((D)d*d)+sq(z)-c(2)*z*(p.z.x-c(a));}if(u0==0&&u1<0.02)for(int i=0;i<6;i++){D q=sg>0?a+d:a-d;p.lim[i]=(q-K.P[i].h)*(q-K.P[i].h);if(lo(K.P[i])==a)p.ax=i;}return p;};
    snprintf(buf,300,"C(%.1f;%.1f)%c",a/2.,d/2.,sg>0?'+':'-');int t0=-1;for(int i=0;i<6;i++)if(lo(K.P[i])==a)t0=i;if(t0<0)exit(9);proc(f,buf,t0,g);}}
  for(int a:Ln){int g=ng++;cap[g]=3;auto f=[&](D u0,D u1){Q p;D W=lo(K.P[5]-K.P[0]);p.z.x=c(a);D l=u0*W/(1-u0*(1-1e-15));l=nextafter(l,-1.);if(l<0)l=0;D h=u1>=1?1e300:u1*W/(1-u1);h=nextafter(h,INF);p.z.y=iv(max(0.0,l*(1-1e-14)),h*(1+1e-14));p=K.mk(p.z);if(u0==0&&p.z.y.h<0.1){p.ax=99;for(int i=0;i<6;i++)p.lim[i]=((D)a-K.P[i].h)*((D)a-K.P[i].h);} /* y>0: the limit values are never attained */ return p;};snprintf(buf,300,"L(%.1f)",a/2.);proc(f,buf,-1,g);}
  int n=H.size();vector<vector<char>>A(n,vector<char>(n));for(int i=0;i<n;i++){K.ex.clear();K.TG.clear();for(auto&t:K.T)if(K.good4(H[i].q,t))K.TG.push_back(t);for(int j=0;j<n;j++)A[i][j]=i!=j&&K.alive(H[i].q,H[j].q);}for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!A[j][i])A[i][j]=0;
  {auto ptn=[&](const Nd&z){return z.nm.find("ISO")==0||z.nm.find(":P0(")!=string::npos;};for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&ptn(H[i])&&ptn(H[j])&&meet(H[i].q.z.x,H[j].q.z.x)&&meet(H[i].q.z.y,H[j].q.z.y))A[i][j]=0;} // the same exact point listed twice
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(H[i].whole>=0&&H[i].whole==H[j].whole)A[i][j]=0;
  // two pieces in a common small box that holds at most one point of S above the line (interval.h, one()): different pairs cannot lie in them
  {K.pp=nullptr;K.ex.clear();long k=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(A[i][j]){B h={hull(H[i].q.z.x,H[j].q.z.x),hull(H[i].q.z.y,H[j].q.z.y)};if(wid(h.x)>0.5||wid(h.y)>0.5)continue;Q q=K.mk(h);if(K.one(q)||K.one(q,true))A[i][j]=A[j][i]=0,k++;}printf("pairs of pieces in a box for one point %ld\n",k);}
  // two arcs next to points of the line: the squared distances to P are exactly linear in the parameter h of the arc; the ratio h_p/h_q runs over [0,1], then h_q/h_p does. Returns the possible ratios.
  auto ratio=[&](int a,int b)->vector<array<D,3>>{vector<array<D,3>>res;bool self=a==b;K.ex.clear();for(int ch=0;ch<(self?1:2);ch++){const Nd&A=ch?H[b]:H[a],&Bn=ch?H[a]:H[b]; vector<array<int,3>>G;for(auto&t:K.T)if(K.good4(A.q,t)&&K.good4(Bn.q,t))G.push_back(t);
    auto beta=[&](const Nd&z,int k){if(z.ar==2)return 1.0;D s=z.x0>z.c?1:-1;return (z.x0-s*z.r-K.P[k].h)*(-s)*2;}; // d/dh |p-P_k|^2 : |p-P_k|^2=r^2+(P_k-c)^2-2(P_k-c)(x-c), x=x0-s h => +2 s (P_k-c)
    D Hm=max(A.H,Bn.H),dl=fabs(A.x0-Bn.x0),sg=A.x0>Bn.x0?1:-1; I sm=iv(0,Hm);
    auto okrho=[&](I rho){ auto sh=[&](const Nd&z,I u){return z.ar==2?c(0):c(z.x0>z.c?-1:1)*u;};auto ww=[&](const Nd&z,I u){return z.ar==2?u:c(2*z.r)*u-sq(u)*sm;};I one1=c(1);I dd=sh(A,rho)-sh(Bn,one1),wp=ww(A,rho),wq=ww(Bn,one1);I cr=c(2)*sqr(wp*wq);I b0=c(2*sg*dl)*dd+sq(dd)*sm+wp+wq;I e[2]={b0-cr,b0+cr};
     auto LL=[&](const Nd&z,int k){return fabs(z.x0-K.P[k].h);};
     for(auto&t:G){bool ok=true;for(int i=0;i<3&&ok;i++)for(int j=0;j<3;j++)if(LL(A,t[i])==LL(Bn,t[j])&&!(self&&beta(A,t[i])==beta(Bn,t[j])&&beta(A,t[i])!=0)&&has0(c(beta(A,t[i]))*rho-c(beta(Bn,t[j])))){ok=false;break;}if(!ok)continue;
      for(int s=0;s<2;s++){bool f=true;for(int i=0;i<3&&f;i++)for(int j=0;j<i;j++)if(lo(K.PD[t[i]][t[j]])==dl*dl&&has0(e[s])){f=false;break;}for(int i=0;i<3&&f;i++){if(LL(A,t[i])==dl&&has0(e[s]-c(beta(A,t[i]))*rho))f=false;if(LL(Bn,t[i])==dl&&has0(e[s]-c(beta(Bn,t[i]))))f=false;}if(f)return false;}}return true;}; // false = excluded
    vector<pair<D,D>>st{{0,1}},O;while(!st.empty()){auto[x,y]=st.back();st.pop_back();if(!okrho(iv(x,y)))continue;if(y-x<1./16384){O.push_back({x,y});continue;}D m=(x+y)/2;st.push_back({x,m});st.push_back({m,y});}sort(O.begin(),O.end());for(size_t i=0;i<O.size();){size_t j=i;while(j+1<O.size()&&O[j+1].first<=O[j].second)j++;res.push_back({(D)ch,O[i].first,O[j].second});i=j+1;}}return res;};
  {int e0=0,e1=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(A[i][j]&&H[i].ar&&H[j].ar){e0++;auto r=ratio(i,j);if(r.empty()){A[i][j]=A[j][i]=0;}else e1++;arcs<<H[i].nm<<" | "<<H[j].nm<<" :";for(auto&z:r){snprintf(buf,300," %s[%.5f,%.5f]",z[0]?"1/":"",z[1],z[2]);arcs<<buf;}arcs<<"\n";}if(e0)printf("pairs of arcs next to the line %d, with a possible ratio %d\n",e0,e1);}
  // two or three points of S (upper half) on the SAME arc next to an axis point: ratio h_p/h_q in (0,1) (1 is p=q, excluded exactly)
  {int s0=0,s1=0;for(int i=0;i<n;i++)if(H[i].ar&&H[i].w>1){s0++;auto r=ratio(i,i);int w=H[i].w;if(r.empty())w=1;else{bool three=false;for(auto&x:r)for(auto&y:r)for(auto&z:r)if(x[1]*y[1]<=z[2]*(1+1e-12)&&z[1]<=x[2]*y[2]*(1+1e-12))three=true;if(!three)w=min(w,2);}
    if(w<H[i].w){H[i].w=w;s1++;H[i].nm+="->"+to_string(w);}}if(s0)printf("arcs with weight above 1: %d, reduced %d\n",s0,s1);}
  // two arcs far up on lines x=a, or one of them and another piece: exact case analysis
  {D W=lo(K.P[5]-K.P[0]);auto isfar=[&](const Nd&z){return z.q.z.y.h>1e200&&z.nm[0]=='L'&&lo(z.q.z.y)>4*W&&3.4*lo(z.q.z.y)>W*W;};auto good=[&](const Nd&z){vector<char>g;for(auto&t:K.T)g.push_back(K.good4(z.q,t));return g;};int k0=0,k1=0;
   auto farfar=[&](const Nd&p,const Nd&q)->bool{ // may they occur together?
    auto g=good(p),h=good(q);vector<array<int,3>>G;for(size_t i=0;i<K.T.size();i++)if(g[i]&&h[i])G.push_back(K.T[i]);if(G.empty())return true;D a=p.q.z.x.h,b=q.q.z.x.h,dl=fabs(a-b);auto m=[&](D a,int i){return (a-K.P[i].h)*(a-K.P[i].h);};auto D2=[&](const array<int,3>&t,int s){return s==0?K.PD[t[0]][t[1]].h:s==1?K.PD[t[0]][t[2]].h:K.PD[t[1]][t[2]].h;};
    auto all=[&](function<bool(const array<int,3>&)>f){for(auto&t:G)if(!f(t))return false;return true;};
    for(int i=0;i<6;i++)for(int j=0;j<6;j++){D x=m(b,j)-m(a,i);if(dl==0&&x==0)continue;if(all([&](const array<int,3>&t){for(int u:t)for(int v:t)if(m(b,v)-m(a,u)==x)return true;if(x==0)for(int s=0;s<3;s++)if(D2(t,s)==dl*dl)return true;return false;}))return true;}
    for(int i=0;i<6;i++)for(int j=0;j<i;j++){D d=K.PD[i][j].h;if(all([&](const array<int,3>&t){for(int s=0;s<3;s++)if(D2(t,s)==d)return true;return false;}))return true;}
    for(int i=0;i<6;i++){if(all([&](const array<int,3>&t){for(int u:t)if(m(b,u)==m(b,i))return true;return false;}))return true;if(all([&](const array<int,3>&t){for(int u:t)if(m(a,u)==m(a,i))return true;return false;}))return true;}
    return false;};
   auto farnear=[&](const Nd&q,const Nd&p)->bool{auto g=good(p),h=good(q);vector<array<int,3>>G;for(size_t i=0;i<K.T.size();i++)if(g[i]&&h[i])G.push_back(K.T[i]);if(G.empty())return true;D a=q.q.z.x.h,V=lo(q.q.z.y);I s=sq(c(a)-p.q.z.x)+sq(p.q.z.y);D mx=0;for(int i=0;i<6;i++)mx=max(mx,(a-K.P[i].h)*(a-K.P[i].h));if(!(V-p.q.z.y.h>2*W)||p.q.z.y.h>W)return true;D y0=lo(p.q.z.y);
     if(y0>0&&s.h<2*V*y0*(1-1e-12)&&lo(s)+2*V*y0*(1-1e-12)>mx)return false; if(!p.ar)return true; D m0=(a-p.x0)*(a-p.x0);auto m=[&](int i){return (a-K.P[i].h)*(a-K.P[i].h);};
     for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(m(i)<m(j)&&m(i)+m(j)==2*m0){bool ok=true;for(auto&t:G){bool u=false,v=false;for(int z:t){if(m(z)==m(i))u=true;if(m(z)==m(j))v=true;}if(!(u&&v)){ok=false;break;}}if(ok)return true;}return false;};
   for(int i=0;i<n;i++)if(isfar(H[i])){bool z=farfar(H[i],H[i]);arcs<<"far "<<H[i].nm<<" | "<<H[i].nm<<" : "<<z<<"\n";if(!z&&H[i].w>1){H[i].w=1;k1++;}}
   for(int i=0;i<n;i++)if(isfar(H[i]))for(int j=0;j<n;j++)if(i!=j&&A[i][j]&&(j<i||!isfar(H[j]))){k0++;bool ff=isfar(H[j]),z=ff?farfar(H[i],H[j]):farnear(H[i],H[j]);if(ff)arcs<<"far "<<H[i].nm<<" | "<<H[j].nm<<" : "<<z<<"\n";if(!z)A[i][j]=A[j][i]=0,k1++;}
   if(k0)printf("pairs with a far piece %d, exclusions and reduced weights %d\n",k0,k1);}
  auto wt=[&](const vector<int>&a,const vector<int>&b){map<int,int>z;for(int i:a)z[H[i].g]+=H[i].w;for(int i:b)z[H[i].g]+=H[i].w;int s=0;for(auto&x:z)s+=min(x.second,cap[x.first]);return s;};
  long nodes=0;int found=0;vector<int>R,wit;int maxw=0; bool over=false;
  function<void(vector<int>)>go=[&](vector<int>U){if(found||over)return;if(++nodes>300000){over=true;return;}
   if(R.size()<2){}else if(R.size()<=12){K.ex.clear();for(size_t i=0;i+1<R.size();i++)K.ex.push_back(H[R[i]].q);int b=K.bound(H[R.back()].q,GOAL);K.ex.clear();if(b<=GOAL)return;} maxw=max(maxw,wt(R,{}));if(wt(R,{})>=NK){found=1;wit=R;return;}
   while(!U.empty()&&!found){if(wt(R,U)<NK)return; // greedy colouring with weights
     vector<vector<int>>col;for(int v:U){size_t q=0;for(;q<col.size();q++){bool f=true;for(int u:col[q])if(A[u][v])f=false;if(f)break;}if(q==col.size())col.push_back({});col[q].push_back(v);}int s=wt(R,{});for(auto&z:col){int m=0;for(int v:z)m=max(m,H[v].w);s+=m;}if(s<NK)return;
     int v=col.back()[0];vector<int>U2;for(int u:U)if(A[u][v])U2.push_back(u);R.push_back(v);go(U2);R.pop_back();U.erase(find(U.begin(),U.end(),v));}};
  vector<int>U(n);iota(U.begin(),U.end(),0);go(U);bool ok=!found&&!over;proved=ok;printf("P = %s: heavy pieces %d of %ld, search nodes %ld, largest weight met %d%s\n",nm.c_str(),n,boxes,nodes,maxw,over?", search cut off":"");if(found){printf("not excluded:");for(int i:wit)printf(" %s",H[i].nm.c_str());puts("");}}
 bool c=nt==22&&proved==1;printf("%s: %d mirrored pairs %s %d\n",c?"CLOSED":"NOT CLOSED",NK,c?"give |S| <=":"are not excluded for |S| >",GOAL);return !c;}

// 0,1,2,3 and 0,1,2,4. Free curves cut into cells by angle, closed intervals, outward padding.
// Points of finite list computed as tiny cells. usage: circles 3|4 N. Prints the cells that may hold two points and the largest clique (branch and bound).
#include <bits/stdc++.h>
using namespace std; typedef double D; const D PAD=1e-11;
struct I{D a,b;}; I mk(D a,D b){return{min(a,b),max(a,b)};}
I operator+(I x,I y){return{x.a+y.a-PAD,x.b+y.b+PAD};} I operator-(I x,I y){return{x.a-y.b-PAD,x.b-y.a+PAD};}
I operator*(D c,I x){return c>=0?I{c*x.a-PAD,c*x.b+PAD}:I{c*x.b-PAD,c*x.a+PAD};}
I sq(I x){D l=x.a>0?x.a:(x.b<0?-x.b:0),h=max(fabs(x.a),fabs(x.b));return{l*l-PAD,h*h+PAD};}
bool meet(I x,I y){return x.a<=y.b&&y.a<=x.b;}
struct C{int circ;D c,r;int sg;D f0,f1;I u,h;I d[4];bool e0,e1;bool oa[4],ob[4];};   // angle interval [f0,f1] in [0,pi]
// Optional third argument, for testing only: "drop" leaves out one circle and "noF" one exclusion; both must make the program fail. Runs of the proof give none.
int main(int ac,char**av){int L=atoi(av[1]),N=atoi(av[2]); double NEARD=ac>6?1./atof(av[6]):0;string pl=ac>3?av[3]:"";D pi=acos(-1.0);
 D P[4]={0,1,2,(D)L};vector<pair<D,D>>K; if(L==3)for(D c:{0.,3.})for(D r:{1.,2.,3.})K.push_back({c,r}); else for(D c:{1.,4.})for(D r:{1.,3.})K.push_back({c,r});
 if(pl=="drop")K.pop_back();
 vector<C>V;
 for(size_t k=0;k<K.size();k++)for(int sg:{1,-1})for(int i=0;i<N;i++){C c;c.circ=k;c.c=K[k].first;c.r=K[k].second;c.sg=sg;c.f0=pi*i/N;c.f1=pi*(i+1)/N;
  c.u=mk(c.c+c.r*cos(c.f1)-PAD,c.c+c.r*cos(c.f0)+PAD);c.u={c.c+c.r*cos(c.f1)-PAD,c.c+c.r*cos(c.f0)+PAD};
  D s0=sin(c.f0),s1=sin(c.f1),lo=min(s0,s1),hi=(c.f0<=pi/2&&c.f1>=pi/2)?1:max(s0,s1);I H={c.r*lo-PAD,c.r*hi+PAD};c.h=sg>0?H:I{-H.b,-H.a};
  for(int p=0;p<4;p++){ // |z-p|^2=r^2+(c-p)^2+2 r (c-p) cos f
   D q=c.c-P[p];if(q==0)c.d[p]={c.r*c.r,c.r*c.r};else{D x=c.r*c.r+q*q+2*c.r*q*cos(c.f0),y=c.r*c.r+q*q+2*c.r*q*cos(c.f1);c.d[p]={min(x,y)-PAD,max(x,y)+PAD};}}
  c.e0=i==0;c.e1=i==N-1;
  for(int p=0;p<4;p++){c.oa[p]=c.ob[p]=false;D q=c.c-P[p];if(q==0)continue; // value on l is an exact integer and is not attained
   if(c.e0){D v=(c.c+c.r-P[p])*(c.c+c.r-P[p]);if(q>0){c.d[p].b=v;c.ob[p]=true;}else{c.d[p].a=v;c.oa[p]=true;}}
   if(c.e1){D v=(c.c-c.r-P[p])*(c.c-c.r-P[p]);if(q>0){c.d[p].a=v;c.oa[p]=true;}else{c.d[p].b=v;c.ob[p]=true;}}}
  {double q=NEARD; if(q>0&&(2*c.r*sin(c.f1/2)<=q*(1-1e-9)||2*c.r*sin((pi-c.f0)/2)<=q*(1-1e-9)))continue;}
  V.push_back(c);}
 // finite list
 {int T1[3]={0,1,3},T2[3]={0,2,3},T3[3]={1,2,3};int*X=L==3?T1:T1,*Y=L==3?T2:T3;
  auto at=[&](int*T){vector<array<D,3>>o; // (type,p|m,g2): M u=m ; C
   for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)o.push_back({0,(P[T[a]]+P[T[b]])/2,0});
   for(int c=0;c<3;c++)for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)o.push_back({1,P[T[c]],(P[T[a]]-P[T[b]])*(P[T[a]]-P[T[b]])});return o;};
  set<pair<long long,long long>>seen;D ax=L==3?1.5:2.5;int cnt=0;
  for(auto a0:at(X))for(auto b:at(Y)){auto a=a0;D u,s;if(a[0]==0&&b[0]==0)continue;if(a[0]==1&&b[0]==0)swap(a,b);
   if(a[0]==0){u=a[1];s=2*b[1]*u-b[1]*b[1]+b[2];}else{if(a[1]==b[1])continue;u=((a[1]*a[1]-a[2])-(b[1]*b[1]-b[2]))/(2*(a[1]-b[1]));s=2*a[1]*u-a[1]*a[1]+a[2];}
   D h2=s-u*u;if(h2<1e-9||fabs(u-ax)<1e-12)continue;bool on=false;for(auto&k:K)if(fabs(s-2*k.first*u+k.first*k.first-k.second*k.second)<1e-9)on=true;if(on)continue;
   if(!seen.insert({llround(u*1e8),llround(s*1e8)}).second)continue;cnt++;
   for(int sg:{1,-1}){C c;c.circ=-1-cnt;c.c=u;c.r=0;c.sg=sg;c.f0=c.f1=0;D h=sg*sqrt(h2);c.u={u-PAD,u+PAD};c.h={h-PAD,h+PAD};for(int p=0;p<4;p++){D q=s-2*P[p]*u+P[p]*P[p];c.d[p]={q-PAD,q+PAD};}c.e0=c.e1=false;for(int p=0;p<4;p++)c.oa[p]=c.ob[p]=false;V.push_back(c);}}
  fprintf(stderr,"finite (u,s): %d\n",cnt);}
{D ax=L==3?1.5:2.5;int M=ac>5?atoi(av[5]):1000;bool noax=pl=="noaxis";for(int sg:{1,-1})for(int i=0;i<=M&&!noax;i++){C c;c.circ=1000;c.c=ax;c.r=0;c.sg=sg;c.f0=30.*i/M;c.f1=i==M?1e100:30.*(i+1)/M;
   c.u={ax-PAD,ax+PAD};c.h=sg>0?I{c.f0-PAD,c.f1+PAD}:I{-c.f1-PAD,-c.f0+PAD};for(int p=0;p<4;p++){D k=(ax-P[p])*(ax-P[p]);c.d[p]={c.f0*c.f0*(1-1e-15)+k-PAD,c.f1*c.f1*(1+1e-15)+k+PAD};c.oa[p]=c.ob[p]=false;}c.e0=c.e1=false;V.push_back(c);if(i==M&&L==3)V.push_back(c);}}
 auto isax=[&](const C&a){return a.circ==1000;}; D AXX=L==3?1.5:2.5;
 auto mulI=[&](I x,I y){D v[4]={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b};D l=*min_element(v,v+4),h=*max_element(v,v+4);D e=1e-14*max(fabs(l),fabs(h))+PAD;return I{l-e,h+e};};
 // |zz'|^2=|z-p|^2 for z on the axis u=ax: h'^2+u'^2 -2ax u' + 2 ax p - p^2 - 2 h h' = 0
 auto eqZ=[&](const C&a,const C&b,int p,I F){ if(!meet(F,a.d[p]))return false; if(!isax(a))return true; I g=b.circ==1000?I{b.f0*b.f0*(1-1e-15),b.f1*b.f1*(1+1e-15)}:sq(b.h); D k=2*AXX*P[p]-P[p]*P[p];
   I w=sq(b.u-I{AXX,AXX}); D c=k-AXX*AXX; I hh=mulI(a.h,b.h); I T={g.a+w.a+c-2*hh.b,g.b+w.b+c-2*hh.a}; D e=1e-14*(max(fabs(T.a),fabs(T.b)))+PAD; if(a.circ==1000&&b.circ==1000&&(a.f1>1e50||b.f1>1e50))return true; return T.a-e<=0&&T.b+e>=0;};
 auto zz=[&](const C&a,const C&b,bool self)->I{ if(a.circ==1000&&b.circ==1000&&a.sg==b.sg){D lo=max(0.,max(a.f0,b.f0)-min(a.f1,b.f1)),hi=max(a.f1,b.f1)-min(a.f0,b.f0);return I{lo*lo*(1-1e-14)-PAD,hi*hi*(1+1e-14)+PAD};} if(a.circ>=0&&a.circ<1000&&a.circ==b.circ){ // chord 4r^2 sin^2(dphi/2), dphi range
    D lo,hi;if(self){lo=0;hi=a.f1-a.f0;}else if(a.sg==b.sg){lo=max(a.f0,b.f0)-min(a.f1,b.f1);hi=max(a.f1,b.f1)-min(a.f0,b.f0);lo=max(lo,0.);}
    else{lo=a.f0+b.f0;hi=a.f1+b.f1;} auto F=[&](D x){D q=sin(x/2);return 4*a.r*a.r*q*q;};D x=F(lo),y=F(hi);D m=max(x,y);if(lo<=pi&&hi>=pi)m=4*a.r*a.r;return{min(x,y)-1e-10,m+1e-10};}
   return sq(a.u-b.u)+sq(a.h-b.h);};
 // strict separation at open end cells: |z-p|^2 linear in cos f; value at end is excluded, so 'touch only at an excluded end' is a miss.
 auto lin=[&](const C&a,int p,D&A,D&B){D q=a.c-P[p];A=a.r*a.r+q*q;B=2*a.r*q;}; // A+B cos f
 auto eqconst=[&](const C&a,int p,D g){ if(!meet(a.d[p],{g,g}))return false; if(a.circ<0||a.circ==1000)return true; D A,B;lin(a,p,A,B);if(B==0)return A==g; D c=(g-A)/B; // need cos f=c, integer data
   if(a.e0&&c>=1)return false;if(a.e1&&c<=-1)return false;return true;};
 auto eqsame=[&](const C&a,int p,int q){ if(a.circ==1000)return fabs(AXX-P[p])==fabs(AXX-P[q]); if(!meet(a.d[p],a.d[q]))return false; if(a.circ<0)return true;D A,B,A2,B2;lin(a,p,A,B);lin(a,q,A2,B2);if(B==B2)return A==A2;D c=(A2-A)/(B-B2);
   if(a.e0&&c>=1)return false;if(a.e1&&c<=-1)return false;return true;};
 auto compat=[&](const C&a,const C&b,bool self,int*why=0){ if(L==4&&a.circ==1000&&b.circ==1000&&a.f0>=30&&b.f0>=30)return !self&&a.sg!=b.sg;I F=zz(a,b,self);int opts=15; /* |zi|=|z'i| for two different i forces z'=z or z'=mirror image of z in the line */ auto crs=[&](int)->bool{return false;}; bool sm[4]={0,0,0,0}; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){D g=(P[i]-P[j])*(P[i]-P[j]);
    if(eqsame(a,i,j)||eqsame(b,i,j)||eqconst(a,i,g)||eqconst(a,j,g)||eqconst(b,i,g)||eqconst(b,j,g))continue;
    bool ok=false; auto cross=[&](int p,int q){ if(p==q&&a.circ==1000&&b.circ==1000&&a.sg==b.sg)return false; if(p==q&&a.circ>=0&&a.circ==b.circ&&a.sg==b.sg){D A,B;lin(a,p,A,B);return B==0;} 
      if(!meet(a.d[p],b.d[q]))return false; if(pl=="closed")return true;
      if(a.d[p].a==b.d[q].b&&(a.oa[p]||b.ob[q]))return false; if(b.d[q].a==a.d[p].b&&(b.oa[q]||a.ob[p]))return false; return true;};
    bool ci=cross(i,i),cj=cross(j,j);  if(cross(i,j)||cross(j,i))continue;
    I G={g,g};if(eqZ(a,b,i,F)||eqZ(a,b,j,F)||eqZ(b,a,i,F)||eqZ(b,a,j,F)||(pl!="noF"&&meet(F,G)))continue;
    if((ci||cj)&&pl!="noone"){opts&=(ci?1<<i:0)|(cj?1<<j:0);continue;} if(ci||cj)continue; return false;}if(!opts){for(int k=0;k<4;k++){ if(a.circ==1000&&b.circ==1000&&a.sg==b.sg)sm[k]=false; else if(a.circ>=0&&a.circ==b.circ&&a.sg==b.sg)sm[k]=false; else sm[k]=meet(a.d[k],b.d[k]);}} if(!opts&&(a.sg==b.sg||!(sm[0]&&sm[1]&&sm[2]&&sm[3])))return false; return true;};
 set<array<int,8>> ARC; {ifstream F(L==3?"arcs3.txt":"arcs4.txt"); array<int,8> q; while(F>>q[0]>>q[1]>>q[2]>>q[3]>>q[4]>>q[5]>>q[6]>>q[7])ARC.insert(q);}
 auto nearw=[&](const C&c){ if(c.circ<0||c.circ==1000)return 0; if(2*c.r*sin(c.f1/2)<=1/7.*(1-1e-9))return 1; if(2*c.r*sin((pi-c.f0)/2)<=1/7.*(1-1e-9))return -1; return 0;};
 int n=V.size();printf("L=%d N=%d nodes %d\n",L,N,n);
 for(auto&c:V)if(c.circ>=0&&compat(c,c,true)&&c.sg>0)printf("  cell may hold 2 points: %d circle(%g,%g) angle %.4f-%.4g\n",c.circ,c.c,c.r,c.f0,c.f1);
 vector<vector<char>>A(n,vector<char>(n,0));long m=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(compat(V[i],V[j],false)){ C&a=V[i],&b=V[j]; int x=nearw(a),y=nearw(b); if(x&&y&&pl!="nonear"){array<int,8> q={(int)a.c,(int)a.r,x,a.sg,(int)b.c,(int)b.r,y,b.sg},q2={(int)b.c,(int)b.r,y,b.sg,(int)a.c,(int)a.r,x,a.sg}; if(!ARC.count(q)&&!ARC.count(q2))continue;} A[i][j]=A[j][i]=1,m++;}
 printf("edges %ld\n",m);
 if(ac>4&&string(av[4])!="-"){ // coverage: file of 'u h u2 h2', count pairs with no edge between any cells holding them
  ifstream F(av[4]);D u,h,u2,h2;long tot=0,miss=0;auto find=[&](D x,D y){vector<int>o;for(int i=0;i<n;i++){C&c=V[i];if(c.circ>=0&&fabs(hypot(x-c.c,y)-c.r)>1e-9)continue;if(x>c.u.a-1e-9&&x<c.u.b+1e-9&&y>c.h.a-1e-9&&y<c.h.b+1e-9)o.push_back(i);}return o;};
  while(F>>u>>h>>u2>>h2){tot++;auto a=find(u,h),b=find(u2,h2);bool ok=false;for(int i:a)for(int j:b)if(i==j||A[i][j])ok=true;miss+=!ok;}
  printf("COVER pairs %ld missed %ld\n",tot,miss);return 0;}
 // largest set of pairwise joined cells in which moreover no 4-set {z1,z2,z3,p}, {z1,z2,z3,z4} is excluded by the enclosures
 int KK=ac>7?atoi(av[7]):0; bool hyp=pl!="nohyp"; int W=(n+63)/64; typedef vector<uint64_t> B;
 vector<B> N1(n,B(W,0)); for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A[i][j])N1[i][j/64]|=1ull<<(j%64);
 vector<int> best(KK),cur; vector<vector<I>> ZR; long calls=0; bool up=false;
 auto two=[&](const I*v,int m){for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(meet(v[i],v[j]))return true;return false;};
 vector<I> Q0(n),H0(n); vector<char> far(n); for(int i=0;i<n;i++){C&c=V[i]; far[i]=c.circ==1000&&c.f0>=30; H0[i]=c.h; if(far[i])continue; I w=sq(c.u-I{AXX,AXX}),g=sq(c.h); Q0[i]=I{w.a+g.a-AXX*AXX-PAD,w.b+g.b-AXX*AXX+PAD};} I QP[4]; for(int p=0;p<4;p++){D q=P[p]*P[p]-2*AXX*P[p];QP[p]={q,q};}
 // z=(AXX,h), |h|>=30, w,w' at distance < 15 from the line's centre: |zw|=|zw'| iff q(w)-q(w')=2h(h_w-h_w'), q=s-2 AXX u ; and |zw| is larger than every distance between bounded points
 auto qeq=[&](I q,I g,I q2,I g2,int sg){ I d=q-q2,e=g-g2; if(sg<0)e=I{-e.b,-e.a}; /* need d=2|h|e, |h|>=30 */ D lo=e.a>0?60*e.a:-1e300, hi=e.b<0?60*e.b:1e300; return d.b+1e-9>=lo&&d.a-1e-9<=hi;};
 auto trip=[&](int f,int a,int b,int p,I ab){ const I Z0={0,0}; if(meet(V[a].d[p],V[b].d[p])||meet(ab,V[a].d[p])||meet(ab,V[b].d[p]))return true; int sg=V[f].sg; return qeq(Q0[a],H0[a],Q0[b],H0[b],sg)||qeq(Q0[a],H0[a],QP[p],Z0,sg)||qeq(Q0[b],H0[b],QP[p],Z0,sg);};
 auto quad=[&](int f,int a,int b,int c,I ab,I ac,I bc){ if(meet(ab,ac)||meet(ab,bc)||meet(ac,bc))return true; int sg=V[f].sg; return qeq(Q0[a],H0[a],Q0[b],H0[b],sg)||qeq(Q0[a],H0[a],Q0[c],H0[c],sg)||qeq(Q0[b],H0[b],Q0[c],H0[c],sg);};
 function<void(vector<int>&)> rec=[&](vector<int>&C){ calls++; if(C.empty()){ if(cur.size()>best.size()){best=cur;up=true;} return;}
   vector<B> cl; vector<vector<int>> M; for(int x:C){size_t c=0;for(;c<cl.size();c++)if(!(cl[c][x>>6]>>(x&63)&1))break; if(c==cl.size()){cl.push_back(B(W,0));M.push_back({});} for(int t=0;t<W;t++)cl[c][t]|=N1[x][t]; M[c].push_back(x);}
   vector<int> o,cc; for(size_t c=0;c<M.size();c++)for(int x:M[c]){o.push_back(x);cc.push_back(c+1);}
   for(int k=o.size()-1;k>=0;k--){ if(cur.size()+cc[k]<=best.size())return; int v=o[k]; vector<I> row(n); vector<int> Q; int nax=V[v].circ==1000; for(int u:cur)nax+=V[u].circ==1000; if(nax>4)continue; for(int t=0;t<k;t++){int w=o[t]; if(!(N1[v][w>>6]>>(w&63)&1))continue; if(nax>=4&&V[w].circ==1000)continue; row[w]=zz(V[v],V[w],false); bool ok=true;
      if(hyp){ for(size_t q=0;q<cur.size()&&ok;q++){ int u=cur[q]; I uv=ZR[q][v],uw=ZR[q][w]; for(int p=0;p<4&&ok;p++){I t6[6]={V[u].d[p],V[v].d[p],V[w].d[p],uv,uw,row[w]}; ok=two(t6,6); if(ok&&far[u]+far[v]+far[w]==1)ok=far[u]?trip(u,v,w,p,row[w]):far[v]?trip(v,u,w,p,uw):trip(w,u,v,p,uv);}
         for(size_t r=0;r<q&&ok;r++){ int x=cur[r]; I t6[6]={ZR[r][u],ZR[r][v],ZR[r][w],uv,uw,row[w]}; ok=two(t6,6); if(ok&&far[x]+far[u]+far[v]+far[w]==1)ok=far[x]?quad(x,u,v,w,uv,uw,row[w]):far[u]?quad(u,x,v,w,ZR[r][v],ZR[r][w],row[w]):far[v]?quad(v,x,u,w,ZR[r][u],ZR[r][w],uw):quad(w,x,u,v,ZR[r][u],ZR[r][v],uv);} } }
      if(ok)Q.push_back(w);}
     cur.push_back(v);ZR.push_back(row);rec(Q);cur.pop_back();ZR.pop_back(); } };
 vector<int> deg(n),C0(n); for(int i=0;i<n;i++)for(int j=0;j<n;j++)deg[i]+=A[i][j]; iota(C0.begin(),C0.end(),0); sort(C0.begin(),C0.end(),[&](int a,int b){return deg[a]>deg[b];}); rec(C0);
 printf("RESULT at most %zu further points (calls %ld)\n",best.size(),calls); if(up)for(int v:best){C&c=V[v];printf("   (%g,%g) sg%d angle %.4f u %.4f h %.4g\n",c.c,c.r,c.sg,c.f0,(c.u.a+c.u.b)/2,(c.h.a+c.h.b)/2);}
}

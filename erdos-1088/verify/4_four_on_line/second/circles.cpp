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
int main(int ac,char**av){int L=atoi(av[1]),N=atoi(av[2]);string pl=ac>3?av[3]:"";D pi=acos(-1.0);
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
 auto zz=[&](const C&a,const C&b,bool self)->I{ if(a.circ>=0&&a.circ==b.circ){ // chord 4r^2 sin^2(dphi/2), dphi range
    D lo,hi;if(self){lo=0;hi=a.f1-a.f0;}else if(a.sg==b.sg){lo=max(a.f0,b.f0)-min(a.f1,b.f1);hi=max(a.f1,b.f1)-min(a.f0,b.f0);lo=max(lo,0.);}
    else{lo=a.f0+b.f0;hi=a.f1+b.f1;} auto F=[&](D x){D q=sin(x/2);return 4*a.r*a.r*q*q;};D x=F(lo),y=F(hi);D m=max(x,y);if(lo<=pi&&hi>=pi)m=4*a.r*a.r;return{min(x,y)-1e-10,m+1e-10};}
   return sq(a.u-b.u)+sq(a.h-b.h);};
 // strict separation at open end cells: |z-p|^2 linear in cos f; value at end is excluded, so 'touch only at an excluded end' is a miss.
 auto lin=[&](const C&a,int p,D&A,D&B){D q=a.c-P[p];A=a.r*a.r+q*q;B=2*a.r*q;}; // A+B cos f
 auto eqconst=[&](const C&a,int p,D g){ if(!meet(a.d[p],{g,g}))return false; if(a.circ<0)return true; D A,B;lin(a,p,A,B);if(B==0)return A==g; D c=(g-A)/B; // need cos f=c, integer data
   if(a.e0&&c>=1)return false;if(a.e1&&c<=-1)return false;return true;};
 auto eqsame=[&](const C&a,int p,int q){ if(!meet(a.d[p],a.d[q]))return false; if(a.circ<0)return true;D A,B,A2,B2;lin(a,p,A,B);lin(a,q,A2,B2);if(B==B2)return A==A2;D c=(A2-A)/(B-B2);
   if(a.e0&&c>=1)return false;if(a.e1&&c<=-1)return false;return true;};
 auto compat=[&](const C&a,const C&b,bool self,int*why=0){I F=zz(a,b,self);for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){D g=(P[i]-P[j])*(P[i]-P[j]);
    if(eqsame(a,i,j)||eqsame(b,i,j)||eqconst(a,i,g)||eqconst(a,j,g)||eqconst(b,i,g)||eqconst(b,j,g))continue;
    bool ok=false; auto cross=[&](int p,int q){ if(p==q&&a.circ>=0&&a.circ==b.circ&&a.sg==b.sg){D A,B;lin(a,p,A,B);return B==0;} 
      if(!meet(a.d[p],b.d[q]))return false; if(pl=="closed")return true;
      if(a.d[p].a==b.d[q].b&&(a.oa[p]||b.ob[q]))return false; if(b.d[q].a==a.d[p].b&&(b.oa[q]||a.ob[p]))return false; return true;};
    if(cross(i,i)||cross(j,j)||cross(i,j)||cross(j,i))continue;
    I G={g,g};if(meet(F,a.d[i])||meet(F,a.d[j])||meet(F,b.d[i])||meet(F,b.d[j])||(pl!="noF"&&meet(F,G)))continue;
    if(why)*why=i*10+j;return false;}return true;};
 int n=V.size();printf("L=%d N=%d nodes %d\n",L,N,n);
 for(auto&c:V)if(c.circ>=0&&compat(c,c,true)&&c.sg>0)printf("  cell may hold 2 points: circle(%g,%g) angle %.4f-%.4f\n",c.c,c.r,c.f0,c.f1);
 vector<vector<char>>A(n,vector<char>(n,0));long m=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(compat(V[i],V[j],false))A[i][j]=A[j][i]=1,m++;
 printf("edges %ld\n",m);
 if(ac>4){ // coverage: file of 'u h u2 h2', count pairs with no edge between any cells holding them
  ifstream F(av[4]);D u,h,u2,h2;long tot=0,miss=0;auto find=[&](D x,D y){vector<int>o;for(int i=0;i<n;i++){C&c=V[i];if(c.circ>=0&&fabs(hypot(x-c.c,y)-c.r)>1e-9)continue;if(x>c.u.a-1e-9&&x<c.u.b+1e-9&&y>c.h.a-1e-9&&y<c.h.b+1e-9)o.push_back(i);}return o;};
  while(F>>u>>h>>u2>>h2){tot++;auto a=find(u,h),b=find(u2,h2);bool ok=false;for(int i:a)for(int j:b)if(i==j||A[i][j])ok=true;miss+=!ok;}
  printf("COVER pairs %ld missed %ld\n",tot,miss);return 0;}
 // max clique: bitset colour bound
 typedef vector<uint64_t>B;int W=(n+63)/64;vector<int>ord;{ // degeneracy order
  vector<int>deg(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)deg[i]+=A[i][j];vector<char>u(n);for(int k=0;k<n;k++){int b=-1;for(int i=0;i<n;i++)if(!u[i]&&(b<0||deg[i]<deg[b]))b=i;u[b]=1;ord.push_back(b);for(int j=0;j<n;j++)deg[j]-=A[b][j];}reverse(ord.begin(),ord.end());}
 vector<B>N1(n,B(W,0));for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A[ord[i]][ord[j]])N1[i][j/64]|=1ull<<(j%64);
 vector<int>best,cur;long calls=0;
 function<void(B)>ex=[&](B Pp){calls++;vector<int>o,c;B Q=Pp;int col=0;for(;;){bool any=false;for(auto x:Q)if(x){any=true;break;}if(!any)break;col++;B R=Q;for(int w=0;w<W;w++)while(R[w]){int v=w*64+__builtin_ctzll(R[w]);R[w]&=R[w]-1;Q[v/64]&=~(1ull<<(v%64));o.push_back(v);c.push_back(col);for(int x=w;x<W;x++)R[x]&=~N1[v][x];}}
  for(int k=o.size()-1;k>=0;k--){if(cur.size()+c[k]<=best.size())return;int v=o[k];cur.push_back(v);B Np(W);bool any=false;for(int w=0;w<W;w++){Np[w]=Pp[w]&N1[v][w];any|=Np[w]!=0;}if(any)ex(Np);else if(cur.size()>best.size())best=cur;cur.pop_back();Pp[v/64]&=~(1ull<<(v%64));}};
 B all(W,0);for(int i=0;i<n;i++)all[i/64]|=1ull<<(i%64);ex(all);printf("MAX CLIQUE %zu (calls %ld)\n",best.size(),calls);
 for(int v:best){C&c=V[ord[v]];printf("   (%g,%g) sg%d angle %.4f u %.4f h %.4f\n",c.c,c.r,c.sg,(c.f0+c.f1)/2,(c.u.a+c.u.b)/2,(c.h.a+c.h.b)/2);}
}

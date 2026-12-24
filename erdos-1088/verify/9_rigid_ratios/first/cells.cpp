// Cell search for four points at angles T*t about O, T = 0,1,2,3 or 0,1,2,4.  usage: cells 0,1,2,3 K maxdepth [t0 t1]   (t in radians)
// Shows: at most K points of S off the free axis, other than O and the four points, at distance >= DEL (environment) from O.
// Units: chord c1=2sin(t/2)=1. z on circle (a,n): z=p_a+R_n e^{i(a t+s)}. Affine forms in (t, s, s') + error radius.
#include <bits/stdc++.h>
using namespace std;
const double PAD=1e-7, PI=acos(-1.0);   // padding of every comparison; see Section 11 of the paper for the size of rounding errors
struct A{double c,t,u,v,e; double rad()const{return fabs(t)+fabs(u)+fabs(v)+e;}};
A operator+(A x,A y){return{x.c+y.c,x.t+y.t,x.u+y.u,x.v+y.v,x.e+y.e};}
A operator-(A x,A y){return{x.c-y.c,x.t-y.t,x.u-y.u,x.v-y.v,x.e+y.e};}
A operator*(double k,A x){return{k*x.c,k*x.t,k*x.u,k*x.v,fabs(k)*x.e};}
A operator*(A x,A y){return{x.c*y.c,x.c*y.t+y.c*x.t,x.c*y.u+y.c*x.u,x.c*y.v+y.c*x.v,fabs(x.c)*y.e+fabs(y.c)*x.e+x.rad()*y.rad()};}
A K(double k){return{k,0,0,0,0};}
A Cos(A x){double r=x.rad();double s=-sin(x.c);A o=s*x;o.c=cos(x.c);o.e+=r*r/2;return o;}
A Sin(A x){double r=x.rad();double s=cos(x.c);A o=s*x;o.c=sin(x.c);o.e+=r*r/2;return o;}
A sw(A x){swap(x.u,x.v);return x;}
inline bool z0(const A&x){return fabs(x.c)<=x.rad()+PAD;}       // may vanish
inline bool eq(const A&x,const A&y){return fabs(x.c-y.c)<=fabs(x.t-y.t)+fabs(x.u-y.u)+fabs(x.v-y.v)+x.e+y.e+PAD;}
double DEL=0;int T[4],L; int idx(int k){for(int i=0;i<4;i++)if(T[i]==k)return i;return -1;}
struct Cur{int a,n;int kind;}; // a = lattice index of centre; kind 0 free; 1 needs nonfree atom of triple B; 2 needs bisector of triple A
vector<Cur> cur; vector<array<int,3>> sc; 
struct At{int bis,a,b;}; // bis: |z-Ta|=|z-Tb| ; else |z-Ta|=R_b
vector<At> atoms(array<int,3> tr){vector<At> r;int g[3]={tr[1]-tr[0],tr[2]-tr[1],tr[2]-tr[0]};
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)r.push_back({1,tr[i],tr[j]});
 for(int i=0;i<3;i++)for(int k=0;k<3;k++)r.push_back({0,tr[i],g[k]});return r;}
bool same(At x,At y){return x.bis==y.bis&&x.a==y.a&&x.b==y.b;}
vector<At> nfA,nfB;
struct Glob{A t,R[5],R2[5],c1,c12,one2,px[5],py[5];double t0,t1;};
Glob mk(double t0,double t1){Glob g;g.t0=t0;g.t1=t1;double m=(t0+t1)/2,h=max(t1-m,m-t0)*(1+1e-12)+1e-15;g.t={m,h,0,0,0};
 g.R[0]=K(0);for(int n=1;n<=4;n++){A r=K(0);for(int j=0;j<n;j++)r=r+Cos((j-(n-1)/2.0)*g.t);g.R[n]=r;} 
 for(int n=0;n<5;n++)g.R2[n]=g.R[n]*g.R[n];
 g.c1=2*Sin(0.5*g.t);g.c12=g.c1*g.c1;
 A x=K(0),y=K(0);for(int k=0;k<5;k++){g.px[k]=x;g.py[k]=y;x=x+Cos((k+.5)*g.t);y=y+Sin((k+.5)*g.t);}return g;}
struct V{int c;long i;double s0,s1;A x,y,d[4],g,O2,h[10];bool unit;bool bad[4][5];int w;vector<char>ok;};
// directions (in s) from centre a: to lattice j : s=(j-a)t/2 + (j<a?pi:0) ; O: s=pi/2 (mod pi)
bool hasmod(double lo,double hi,double p){ // [lo,hi] contains p mod pi, padded
 lo-=PAD;hi+=PAD;double k=ceil((lo-p)/PI);return p+k*PI<=hi;}
bool has2(double lo,double hi,double p){lo-=PAD;hi+=PAD;double k=ceil((lo-p)/(2*PI));return p+k*2*PI<=hi;}
const int PQ[10][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,4},{1,4},{2,4},{3,4}}; // 4 = O
bool build(V&v,const Glob&G){Cur C=cur[v.c];double m=(v.s0+v.s1)/2,h=(v.s1-v.s0)/2*(1+1e-12)+1e-15;A s={m,0,h,0,0};
 A th=C.a*1.0*G.t+s;A R=G.R[C.n];v.x=G.px[C.a]+R*Cos(th);v.y=G.py[C.a]+R*Sin(th);
 auto dist=[&](int k)->A{ if(k==C.a)return G.R2[C.n];int q=abs(k-C.a);double sg=k<C.a?-1:1;A cs=Cos(s-((k-C.a)/2.0)*G.t);return G.R2[C.n]+G.R2[q]-(2*sg)*(R*G.R[q]*cs);};
 for(int j=0;j<4;j++)v.d[j]=dist(T[j]);
 v.g=G.c1*G.R2[C.n]-2*(R*Sin(s)); v.O2=K(1)+G.c1*v.g;
 if(v.O2.c+v.O2.rad()<DEL*DEL-PAD)return false; // DEL>0: drop points within DEL of O (counted separately)
 for(int q=0;q<10;q++){int i=PQ[q][0],j=PQ[q][1];A psi=j==4?(1.0*T[i])*G.t-K(PI/2):((T[i]+T[j])/2.0)*G.t; 
   v.h[q]=Cos(psi)*(v.y-G.py[T[i]])-Sin(psi)*(v.x-G.px[T[i]]);}
 v.unit=false;memset(v.bad,0,sizeof v.bad);
 double lt=min(G.t0,G.t1),ht=max(G.t0,G.t1);
 for(int e=-1;e<=1;e+=2){int j=C.a+e*C.n;double p0=e*C.n*(e>0?lt:ht)/2,p1=e*C.n*(e>0?ht:lt)/2;double off=e<0?PI:0;
   // lattice point j on the circle, s in [p0,p1]+off
   bool in=has2(v.s0-p1-off,v.s1-p0-off,0);
   if(in){int b=idx(j);if(b<0)v.unit=true;else for(int k=0;k<4;k++)if(T[k]!=C.a&&k!=b){
     // |z-Tk|=|j Tk| only at p_j or its mirror in line a-Tk : excluded if hull of cell and p_j avoids axis direction
     double sh0=(T[k]-C.a)*lt/2,sh1=(T[k]-C.a)*ht/2;if(sh0>sh1)swap(sh0,sh1);
     // s and s_j both in window W=[s0-w,s1+w]; mean of s and s_j must avoid axis mod pi
     double w=(p1-p0);if(!hasmod(v.s0-w-sh1,v.s1+w-sh0,0))v.bad[k][abs(T[k]-j)]=true;}}}
 auto may=[&](At a){if(a.bis)return eq(v.d[idx(a.a)],v.d[idx(a.b)]);return eq(v.d[idx(a.a)],G.R2[a.b]);};
 if(C.kind==0)return true;
 if(C.kind==1){for(At a:nfB)if(may(a))return true;return false;}
 for(At a:nfA)if(a.bis&&may(a))return true;return false;}
inline bool dR(const V&v,int k,int n,const Glob&G){return !v.bad[k][n]&&eq(v.d[k],G.R2[n]);}
int compat(const V&v,const V&w,const Glob&G){ // 0 no; 1 yes; for one cell with itself: 2 = only as mirror pairs in ONE line through the centre, 4 = other
 // distinct points z in v, z' in w may coexist
 A d2[4];for(int j=0;j<4;j++)d2[j]=sw(w.d[j]);A g2=sw(w.g),O22=sw(w.O2);
 A dx=v.x-sw(w.x),dy=v.y-sw(w.y);A dz=dx*dx+dy*dy;bool sc_=v.c==w.c;Cur C=cur[v.c];
 if(sc_){A R=G.R2[C.n];A sn; double m1=(v.s0+v.s1)/2,h1=(v.s1-v.s0)/2+1e-15,m2=(w.s0+w.s1)/2,h2=(w.s1-w.s0)/2+1e-15;A a={(m1-m2)/2,0,h1/2,-h2/2,0};sn=Sin(a);dz=4*(R*(sn*sn));}
 bool E[5];double lt=G.t0,ht=G.t1;
 for(int j=0;j<4;j++){if(sc_){if(T[j]==C.a)E[j]=true;else{double x=(T[j]-C.a)*lt/2,y=(T[j]-C.a)*ht/2;if(x>y)swap(x,y);
    E[j]=hasmod((v.s0+w.s0)/2-y,(v.s1+w.s1)/2-x,0);}}else E[j]=eq(v.d[j],d2[j]);}
 E[4]=sc_?hasmod((v.s0+w.s0)/2,(v.s1+w.s1)/2,PI/2):eq(v.g,g2);
 // need: pairs (x,y) lacking a non-E coincidence
 int need[10],nn=0;
 bool zv[4],zw[4];for(int j=0;j<4;j++){zv[j]=eq(dz,v.d[j]);zw[j]=eq(dz,d2[j]);}
 bool o1=eq(dz,G.c12),dum;(void)o1;(void)dum;
 A dzO=G.c12*dz;bool zO=eq(dzO,K(1))||eq(dzO,v.O2)||eq(dzO,O22);
 for(int q=0;q<10;q++){int i=PQ[q][0],j=PQ[q][1];bool ok;
  if(j<4){int n=abs(T[i]-T[j]);
   ok=zv[i]||zv[j]||zw[i]||zw[j]||eq(dz,G.R2[n])||eq(v.d[i],v.d[j])||eq(d2[i],d2[j])||eq(v.d[i],d2[j])||eq(v.d[j],d2[i])
     ||dR(v,i,n,G)||dR(v,j,n,G)||dR(w,i,n,G)||dR(w,j,n,G);
  }else{ok=v.unit||w.unit||zO||zv[i]||zw[i];
   if(!ok){A a=G.c12*v.d[i],b=G.c12*d2[i];ok=eq(a,K(1))||eq(b,K(1))||eq(a,v.O2)||eq(a,O22)||eq(b,v.O2)||eq(b,O22);}}
  if(!ok)need[nn++]=q;}
 auto hit=[&](int x,int y){for(int k=0;k<nn;k++){int i=PQ[need[k]][0],j=PQ[need[k]][1];if(i!=x&&i!=y&&j!=x&&j!=y)return false;}return true;};
 if(nn==0)return 4;
 int ca=sc_?idx(C.a):-1;
 for(int x=0;x<5;x++)if(E[x]&&(!sc_||x==ca)&&hit(x,x))return 4;
 int lines=0;for(int q=0;q<10;q++){int x=PQ[q][0],y=PQ[q][1];if(!E[x]||!E[y]||(sc_&&x!=ca&&y!=ca)||!hit(x,y))continue;
   if(sc_){lines++;continue;} // mean rule already is the mirror test
   A h1=v.h[q],h2=sw(w.h[q]);if(!z0(h1+h2))continue; // mirror images: h=-h'
   if(!eq(dz,4*(h1*h1)))continue; return 1;}
 return lines==0?0:lines==1?2:4;}
// hand cap (Section 8.3, method for Claim C14, (iii)): cell on circle (a,2) containing p_j, |j-a|=2, with p_{j-1},p_{j+1} in the base: at most 2 further points
int capw(const V&v,const Glob&G){Cur C=cur[v.c];if(C.n!=2||G.t0<0.3||v.s1-v.s0>0.05||G.t1-G.t0>0.05)return 4;
 for(int e=-1;e<=1;e+=2){int j=C.a+2*e;if(idx(j)<0||idx(j-1)<0||idx(j+1)<0)continue;double off=e<0?PI:0;
  double x=e*G.t0,y=e*G.t1;if(x>y)swap(x,y);if(has2(v.s0-y-off,v.s1-x-off,0))return 2;}return 4;}
typedef vector<uint64_t> B;
struct Iv{double a,b;};
struct Dist{int n=0;vector<Iv> z;vector<array<Iv,5>> b;Iv bb[5][5];}; // squared distances (units c1): between cells, cells to base (4=O), base-base
Iv iv(const A&x){double r=x.rad()+PAD;return{x.c-r,x.c+r};}
bool sep(const Iv*d){for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(d[i].a<=d[j].b&&d[j].a<=d[i].b)return false;return true;} // six certainly different distances
// cap[c]: a circle about a point of S carries at most 4 points of S, the points p_j on it included; cu[c]: weight already used on circle c
struct Clq{Dist*D=0;int n;vector<int> cv;int cap[32],cu[32];
 int gain(int v){int c=cv[v];return min(w[v],cap[c]-cu[c]);}
 vector<B>&adj;vector<int>&w;int best;long nodes=0,lim;vector<int> cs,bs;
 // is there a clique of weight > best
 bool rec(vector<int>P,int W){if(++nodes>lim)return true; {vector<int>P2;for(int v:P)if(gain(v)>0)P2.push_back(v);P.swap(P2);} if(P.empty()){return false;}
  // greedy colour, weight = max in class
  vector<vector<int>> cl;vector<int> cw;for(int v:P){size_t c=0;for(;c<cl.size();c++){bool f=true;for(int u:cl[c])if(adj[v][u>>6]>>(u&63)&1){f=false;break;}if(f)break;}
   if(c==cl.size()){cl.push_back({});cw.push_back(0);}cl[c].push_back(v);cw[c]=max(cw[c],gain(v));}
  vector<int> ord,ub;int s=0;for(size_t c=0;c<cl.size();c++){s+=cw[c];for(int v:cl[c]){ord.push_back(v);ub.push_back(s);}}
  for(int k=ord.size()-1;k>=0;k--){if(W+ub[k]<=best)return false;int v=ord[k];int gv=gain(v);cs.push_back(v);if(W+gv>best){bs=cs;return true;}
   vector<int>Q;for(int m=0;m<k;m++)if(adj[v][ord[m]>>6]>>(ord[m]&63)&1)Q.push_back(ord[m]);
   if(D&&cs.size()>1){vector<int>Q2;for(int q:Q){bool ok=true;for(size_t x=0;x+1<cs.size()&&ok;x++){int u=cs[x];Iv vu=D->z[v*D->n+u],vq=D->z[v*D->n+q],uq=D->z[u*D->n+q];
      for(int e=0;e<5&&ok;e++){Iv d[6]={vu,vq,uq,D->b[v][e],D->b[u][e],D->b[q][e]};if(sep(d))ok=false;}
      for(size_t y=0;y<x&&ok;y++){int w2=cs[y];Iv d[6]={vu,vq,uq,D->z[v*D->n+w2],D->z[u*D->n+w2],D->z[q*D->n+w2]};if(sep(d))ok=false;}}
     if(ok)Q2.push_back(q);}Q.swap(Q2);}
   cu[cv[v]]+=gv;if(rec(Q,W+gv))return true;cu[cv[v]]-=gv;cs.pop_back();}
  return false;}};
int KK,MD,HD=99;const int M0=48;const double OFF=-3.1002;long nnode=0;int maxd=0;double done=0;int fails=0;
void run(double t0,double t1,vector<V> vs,vector<B>*padj,vector<int>*par,int dep){
 nnode++;maxd=max(maxd,dep);Glob G=mk(t0,t1);vector<V> U;vector<int> pu;
 for(size_t i=0;i<vs.size();i++){V v=vs[i];if(!build(v,G))continue;v.w=1;if(int q=compat(v,v,G))v.w=min(q,capw(v,G));U.push_back(v);pu.push_back(par?(*par)[i]:-1);}
 int n=U.size();vector<B> adj(n,B((n+63)/64,0));vector<int> deg(n);
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){if(padj&&pu[i]!=pu[j]&&!((*padj)[pu[i]][pu[j]>>6]>>(pu[j]&63)&1))continue;
   if(compat(U[i],U[j],G)){adj[i][j>>6]|=1ull<<(j&63);adj[j][i>>6]|=1ull<<(i&63);}}
 vector<char> al(n,1);for(int i=0;i<n;i++){deg[i]=U[i].w;for(int j=0;j<n;j++)if(adj[i][j>>6]>>(j&63)&1)deg[i]+=U[j].w;}
 vector<int> st;for(int i=0;i<n;i++)if(deg[i]<=KK){al[i]=0;st.push_back(i);}
 while(!st.empty()){int i=st.back();st.pop_back();for(int j=0;j<n;j++)if(al[j]&&(adj[i][j>>6]>>(j&63)&1)){deg[j]-=U[i].w;if(deg[j]<=KK){al[j]=0;st.push_back(j);}}}
 vector<int> P;for(int i=0;i<n;i++)if(al[i])P.push_back(i);
 if(getenv("VERB"))printf("%*s[%.5f,%.5f] n=%d core=%zu\n",dep,"",t0,t1,n,P.size());
 vector<int> w(n);for(int i=0;i<n;i++)w[i]=U[i].w;
 bool bad=false;Clq q{0,n,{},{},{},adj,w,KK};for(int i=0;i<n;i++)q.cv.push_back(U[i].c);for(int c=0;c<32;c++){q.cap[c]=9;q.cu[c]=0;}for(size_t c=0;c<cur.size();c++)q.cap[c]=4-(idx(cur[c].a+cur[c].n)>=0)-(idx(cur[c].a-cur[c].n)>=0);q.lim=dep>=MD?2000000:3000;
 Dist D;if(!P.empty()&&dep>=HD&&P.size()<=700){D.n=n;D.z.assign((size_t)n*n,Iv{0,0});D.b.resize(n);A io=G.c1*G.c1;for(int i:P){for(int j=0;j<4;j++)D.b[i][j]=iv(U[i].d[j]);
   double l=io.c-io.rad()-PAD,h=io.c+io.rad()+PAD;A o=U[i].O2;double ol=max(0.0,o.c-o.rad()-PAD),oh=o.c+o.rad()+PAD;D.b[i][4]=l>0?Iv{ol/h*(1-1e-12),oh/l*(1+1e-12)}:Iv{0,1e300};
   for(int j:P)if(i!=j){A dx=U[i].x-sw(U[j].x),dy=U[i].y-sw(U[j].y);D.z[(size_t)i*n+j]=iv(dx*dx+dy*dy);}}q.D=&D;}
 if(!P.empty()){sort(P.begin(),P.end(),[&](int a,int b){return deg[a]>deg[b];});bad=q.rec(P,0);}
 if(!bad){done+=t1-t0;return;}
 if(dep>=MD){fails++;if(fails<=40){printf("FAIL t in [%.7f,%.7f] deg %.4f core=%zu clique:",t0,t1,t0*180/PI,P.size());for(int i:q.bs)printf(" (%d,%d;%.4f)w%d",cur[U[i].c].a,cur[U[i].c].n,(U[i].s0+U[i].s1)/2,U[i].w);puts(q.nodes>q.lim?" LIMIT":"");fflush(stdout);}return;}
 // compress to core and split
 int m=P.size();sort(P.begin(),P.end());vector<B> a2(m,B((m+63)/64,0));for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(adj[P[i]][P[j]>>6]>>(P[j]&63)&1)a2[i][j>>6]|=1ull<<(j&63);
 vector<V> ch;vector<int> pr;for(int i=0;i<m;i++){V v=U[P[i]];double mid=(v.s0+v.s1)/2;V a=v,b=v;a.s1=mid;b.s0=mid;ch.push_back(a);ch.push_back(b);pr.push_back(i);pr.push_back(i);}
 U.clear();adj.clear();double tm=(t0+t1)/2;run(t0,tm,ch,&a2,&pr,dep+1);run(tm,t1,ch,&a2,&pr,dep+1);}
#ifndef NOMAIN
#define MAIN main
#else
#define MAIN main_unused
#endif
void setup(const char*s){sscanf(s,"%d,%d,%d,%d",T,T+1,T+2,T+3);L=T[3];sc.clear();
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++)if(T[j]-T[i]!=T[k]-T[j])sc.push_back({T[i],T[j],T[k]});
 assert(sc.size()==2);auto a=atoms(sc[0]),b=atoms(sc[1]);
 for(At x:a){bool f=false;for(At y:b)if(same(x,y))f=true;if(f){if(!x.bis)cur.push_back({x.a,x.b,0});else printf("free axis %d %d\n",x.a,x.b);}else nfA.push_back(x);}
 for(At y:b){bool f=false;for(At x:a)if(same(x,y))f=true;if(!f)nfB.push_back(y);}
 for(At x:nfA)if(!x.bis)cur.push_back({x.a,x.b,1});for(At x:nfB)if(!x.bis)cur.push_back({x.a,x.b,2});}
int MAIN(int c,char**v){setup(v[1]);for(auto&x:cur)printf("curve (%d,%d) kind %d\n",x.a,x.n,x.kind);
 if(getenv("DEL"))DEL=atof(getenv("DEL"));double OF=getenv("OF")?atof(getenv("OF")):0;if(getenv("HD"))HD=atoi(getenv("HD"));KK=atoi(v[2]);MD=atoi(v[3]);double a=c>4?atof(v[4]):0,b=c>5?atof(v[5]):PI/L+1e-9;int N0=max(1,(int)ceil((b-a)/0.07));
 for(int k=0;k<N0;k++){vector<V> vs;for(size_t q=0;q<cur.size();q++)for(int i=0;i<M0;i++){V x;x.c=q;x.i=i;x.s0=OF+OFF+2*PI*i/M0;x.s1=OF+OFF+2*PI*(i+1)/M0;vs.push_back(x);}
  double ta=a+(b-a)*k/N0,tb=a+(b-a)*(k+1)/N0;long n0=nnode;clock_t c0=clock();int f0=fails;run(ta,tb,vs,0,0,0);
  printf("slab [%.5f,%.5f] nodes %ld fails %d maxdepth %d %.1fs\n",ta,tb,nnode-n0,fails-f0,maxd,(clock()-c0)/1e6);fflush(stdout);}
 printf("K=%d covered %.8f of %.8f fails %d\n",KK,done,b-a,fails);return fails?1:0;}

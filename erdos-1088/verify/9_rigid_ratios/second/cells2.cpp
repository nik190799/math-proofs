// Second program for four points at angles T*t about O, T = 0,1,2,3 or 0,1,2,4: cells on the 12 or 14 circles, affine forms, clique bound.
// scaled coords: true point = 1 + i t w. p_k -> P_k=(e^{ikt}-1)/(it), chords C_n=2sin(nt/2)/t, G(w)=(|z|^2-1)/t.
// usage: cells2 shape(0123|0124) K t0 t1 nt [mut maxdepth r]   (points within r of O are left out; mut = 0)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
// MUT (6th argument, default 0) switches on one of nine deliberately wrong variants, used only to see that the tests detect errors; all runs of the proof use MUT=0.
const double PAD=1e-7; int MUT=0;double NO=0,fl=9,fh=0;
struct F{double c=0,t=0,a=0,b=0,e=0; double r()const{return fabs(t)+fabs(a)+fabs(b)+e;}};
F operator+(F x,F y){return{x.c+y.c,x.t+y.t,x.a+y.a,x.b+y.b,x.e+y.e};}
F operator-(F x,F y){return{x.c-y.c,x.t-y.t,x.a-y.a,x.b-y.b,x.e+y.e};}
F operator*(F x,F y){return{x.c*y.c,x.c*y.t+y.c*x.t,x.c*y.a+y.c*x.a,x.c*y.b+y.c*x.b,fabs(x.c)*y.e+fabs(y.c)*x.e+x.r()*y.r()};}
F sq(F x){return x*x;}
F K_(double c){F f;f.c=c;return f;}
bool z0(const F&d){return fabs(d.c)<=d.r()+PAD;}
bool eq(const F&x,const F&y){return fabs(x.c-y.c)<=fabs(x.t-y.t)+fabs(x.a-y.a)+fabs(x.b-y.b)+x.e+y.e+PAD;}
F swp(F x){swap(x.a,x.b);return x;}
double S(double u){return u<.05?1-u*u/6+u*u*u*u/120-pow(u,6)/5040:sin(u)/u;}
double S1(double u){return u<.05?-u/3+u*u*u/30-pow(u,5)/840:(cos(u)-sin(u)/u)/u;}
double Q(double u){return u<.05?u/2-u*u*u/24+pow(u,5)/720:(1-cos(u))/u;}
double Q1(double u){return u<.05?.5-u*u/8+pow(u,4)/144-pow(u,6)/5760:(sin(u)-(1-cos(u))/u)/u;}
int nT,T[4]; double t0,ht; F tf,PX[5],PY[5],C[5],C2[5],one; // C2 squared scaled chord
struct Circ{int a,n;bool fr;}; vector<Circ> CI; int tri[2][3]; int axis[2]; // indices are positions 0..4 in units of t
F BB[5][5]; // base dist in "scaled sq" ; index 0..3 = p, 4 = O (kind 1)
void setT(double lo,double hi){t0=(lo+hi)/2;ht=(hi-lo)/2;tf=K_(t0);tf.t=ht;one=K_(1);
 for(int k=0;k<5;k++){double u=k*t0;PX[k]={k*S(u),k*k*S1(u)*ht,0,0,k*k*k/6.*ht*ht};PY[k]={k*Q(u),k*k*Q1(u)*ht,0,0,k*k*k/6.*ht*ht};
  double v=u/2;C[k]={k*S(v),k*k/2.*S1(v)*ht,0,0,k*k*k/24.*ht*ht};C2[k]=sq(C[k]);}}
struct N{int c;double s,h;F x,y,D[5];/*D[4]=G*/ F DO;/*true |zO|^2*/ F DT[4];/*t^2 D*/ bool zz[5][5],zb[5][5];int w;};
double md(double x);
// exact zero sets on circle (a,n): f = A(cos(s-m)-cos(s1-m)) vanishes only at s1 and 2m-s1.
// s1 = position of e^{iJt}, |J-a|=n; excluded if J in [0,Tmax] (base point, or 5th point on a short arc)
bool con(const N&n,double c0,double cs){return fabs(md(n.s-(c0+cs*t0)))<=n.h+fabs(cs)*ht+PAD;}
bool ex2(const N&n,int J,double mcoef){int a=CI[n.c].a;double k=(J-a)/2.,o=J<a?M_PI:0;
 if((J<0||J>T[3]||MUT==4)&&con(n,o,k))return true;return con(n,-o,2*mcoef-k);}
bool chord(const N&n,int i,int ch){int a=CI[n.c].a,r=CI[n.c].n;if(T[i]==a)return ch==r; // |z-p_i|=c_ch
 bool hit=false,res=false;for(int J:{T[i]-ch,T[i]+ch})if(abs(J-a)==r){hit=true;res|=ex2(n,J,(T[i]-a)/2.);}
 return hit?res:eq(n.D[i],C2[ch]);}
bool bis(const N&n,int i,int j){int a=CI[n.c].a,r=CI[n.c].n;int q=T[i]+T[j];
 if(q%2==0&&abs(q/2-a)==r)return ex2(n,q/2,q/2-a)&&eq(n.D[i],n.D[j]);return eq(n.D[i],n.D[j]);}
bool unitc(const N&n){int a=CI[n.c].a,r=CI[n.c].n;for(int J:{a-r,a+r})if((J<0||J>T[3]||MUT==4)&&con(n,J<a?M_PI:0,(J-a)/2.))return true;return false;}
bool mk(N&n){Circ&ci=CI[n.c];double th=ci.a*t0+n.s;double lt=ci.a*ht,ls=n.h;double q=(fabs(lt)+ls);q=q*q/2;
 F cs={cos(th),-sin(th)*lt,-sin(th)*ls,0,q},sn={sin(th),cos(th)*lt,cos(th)*ls,0,q};
 n.x=PX[ci.a]+C[ci.n]*cs;n.y=PY[ci.a]+C[ci.n]*sn;
 for(int i=0;i<4;i++)n.D[i]=T[i]==ci.a?C2[ci.n]:sq(n.x-PX[T[i]])+sq(n.y-PY[T[i]]);
 n.D[4]=tf*(sq(n.x)+sq(n.y))-K_(2)*n.y; n.DO=one+tf*n.D[4]; F t2=tf*tf;for(int i=0;i<4;i++)n.DT[i]=t2*n.D[i];
 int ia=0;for(int i=0;i<4;i++)if(T[i]==ci.a)ia=i;
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j){ // zz: |z i|=|z j| ; zb: |z i|=|i j|
  if(i<4&&j<4)n.zz[i][j]=bis(n,i,j);else n.zz[i][j]=eq(n.DO,n.DT[min(i,j)]);
  if(i<4&&j<4)n.zb[i][j]=chord(n,i,abs(T[i]-T[j]));
  else if(i==4)n.zb[i][j]=unitc(n);else n.zb[i][j]=eq(n.DT[i],one);}
 if(ci.fr)return true;
 for(auto&tr:tri){bool ok=false;for(int i=0;i<3&&!ok;i++)for(int j=0;j<3;j++)if(i!=j){int p=tr[i],q=tr[j];
   if(n.zb[p][q])ok=true; int r=3-i-j; (void)r;
   // any chord of the triple from p: also chord not at p
   int o=tr[3-i-j]; int ch=abs(T[q]-T[o]); if(chord(n,p,ch))ok=true;
   bool ax=(min(p,q)==axis[0]&&max(p,q)==axis[1]);if(!ax&&n.zz[p][q])ok=true;}
  if(!ok)return false;}
 return true;}
double md(double x){return x-2*M_PI*floor(x/(2*M_PI)+.5);}
// returns mask-type: 0 incompatible,1 only via E q (mirror) ,2 generally possible
struct PI{double lo,hi;int e;};PI gPI; // |zz'|^2 range (scaled) and mask of base x with |z x|=|z' x| possible
int pr(const N&A,const N&B,bool same,int*which=0){
 F x2=swp(B.x),y2=swp(B.y);F E2[5],ET[4];for(int i=0;i<5;i++)E2[i]=swp(B.D[i]);for(int i=0;i<4;i++)ET[i]=swp(B.DT[i]);F EO=swp(B.DO);
 F dd;bool sc=A.c==B.c; 
 if(sc){ // |zz'|^2 = 4 C^2 sin^2((s-s')/2)
  double u=(A.s-B.s)/2;double r=(A.h+B.h)/2;F sn={sin(u),0,cos(u)*A.h/2,-cos(u)*B.h/2,r*r/2};dd=K_(4)*C2[CI[A.c].n]*sq(sn);}
 else dd=sq(A.x-x2)+sq(A.y-y2);
 F dT=tf*tf*dd; bool dz[5],de[5];
 for(int i=0;i<4;i++){dz[i]=eq(dd,A.D[i]);de[i]=eq(dd,E2[i]);}dz[4]=eq(dT,A.DO);de[4]=eq(dT,EO);
 bool db[5];for(int k=1;k<5;k++)db[k]=eq(dd,C2[k]);bool dbO=eq(dT,one);
 bool e[5];
 if(sc){for(int i=0;i<5;i++){if(i<4&&T[i]==CI[A.c].a){e[i]=true;continue;}
   double L=0,l=0; if(i<4){L=(T[i]-CI[A.c].a)*t0;l=fabs((T[i]-CI[A.c].a)*ht);}else L=M_PI;if(MUT==6)L=-L+.3;
   e[i]=fabs(md(A.s+B.s-L))<=l+A.h+B.h+PAD;}}
 else for(int i=0;i<5;i++)e[i]=eq(A.D[i],E2[i]);
 gPI.lo=dd.c-dd.r();gPI.hi=dd.c+dd.r();gPI.e=0;for(int i=0;i<5;i++)if(e[i])gPI.e|=1<<i;
 int bad[10][2],nb=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
  if(A.zz[i][j]||B.zz[i][j]||A.zb[i][j]||A.zb[j][i]||B.zb[i][j]||B.zb[j][i]||dz[i]||dz[j]||de[i]||de[j])continue;
  if(j<4){if(db[abs(T[i]-T[j])]||eq(A.D[i],E2[j])||eq(A.D[j],E2[i]))continue;}
  else if(dbO||eq(A.DT[i],EO)||eq(A.DO,ET[i]))continue;
  bad[nb][0]=i;bad[nb++][1]=j;}
 if(!nb)return 2;
 int ia=-1;if(sc)for(int i=0;i<4;i++)if(T[i]==CI[A.c].a)ia=i;
 auto cov=[&](int p,int q){for(int k=0;k<nb;k++)if(bad[k][0]!=p&&bad[k][0]!=q&&bad[k][1]!=p&&bad[k][1]!=q)return false;return true;};
 if(sc){if(cov(ia,ia))return 2;int r=0;for(int q=0;q<5;q++)if(q!=ia&&e[q]&&cov(ia,q)){r=1;if(which)*which|=1<<q;}return r;}
 for(int p=0;p<5;p++)if(e[p]&&cov(p,p))return 1;
 // |E|=2: z' is the mirror image of z in line pq, so the signed offsets from that line are opposite (z=z' is not allowed)
 for(int p=0;p<4;p++)if(e[p])for(int q=p+1;q<5;q++)if(e[q]&&cov(p,q)){int P=T[p];
  F ux,uy;if(q<4){ux=PX[T[q]]-PX[P];uy=PY[T[q]]-PY[P];}else{ux=tf*PX[P];uy=tf*PY[P]-one;}
  F h1=(A.x-PX[P])*uy-(A.y-PY[P])*ux,h2=(x2-PX[P])*uy-(y2-PY[P])*ux;if(MUT==5||z0(MUT==7?h1-h2:h1+h2))return 1;}
 return 0;}
long long Nd,LIM=300;
typedef bitset<768> BS;vector<int> PATH;const int WM=24;
// is there a clique of weight > K-cur inside P? vertices are pre-sorted into weight buckets; greedy colouring bound
bool big(const vector<int>&w,const vector<BS>&A,BS P,int cur,int K){
 if(cur>K)return true;if(++Nd>LIM)return true;
 static thread_local int dummy;vector<int>ord,bd;int acc=cur;
 BS U=P;BS W[WM+1];for(int p=P._Find_first();p<768;p=P._Find_next(p))W[w[p]][p]=1;
 while(U.any()){BS Qq=U;int mx=0;for(int q=WM;q>=1;q--){BS R=Qq&W[q];while(R.any()){int p=R._Find_first();if(!mx){mx=q;acc+=q;}U[p]=0;Qq[p]=0;R[p]=0;R&=~A[p];Qq&=~A[p];ord.push_back(p);bd.push_back(acc);}}}
 for(int i=ord.size()-1;i>=0;i--){if(bd[i]<=K)return false;int p=ord[i];P[p]=0;PATH.push_back(p);if(big(w,A,P&A[p],cur+w[p],K))return true;PATH.pop_back();}
 return false;}
// Cap-3 lemma: >=4 points of one circle (a,n) inside a small arc [lo,hi]: take base x!=a farther from the arc than its length, whose
// direction from p_a is not in the arc mod pi. {z,z',z'',x}: no |z x|=|z' x|, no |zz'|=|z x| => every triple is isosceles => <=3 points.
int capg(const vector<N>&v,const vector<int>&g){ if(MUT==2)return 2; if(MUT==9)return 4;
 double lo=1e9,hi=-1e9;for(int j:g){lo=min(lo,v[j].s-v[j].h);hi=max(hi,v[j].s+v[j].h);}
 if(hi-lo>.05)return 4;const N&n=v[g[0]];Circ&c=CI[n.c];double len=(hi-lo)*(C[c.n].c+C[c.n].r())*1.01+PAD;
 for(int i=0;i<5;i++){if(i<4&&T[i]==c.a)continue;
  double k=i<4?(T[i]-c.a)/2.:0,o=i<4?0:M_PI/2;double m=(lo+hi)/2-o-k*t0;m-=M_PI*floor(m/M_PI+.5);if(fabs(m)<=(hi-lo)/2+fabs(k)*ht+PAD)continue;
  bool far=true;for(int j:g)for(int q=0;q<1;q++){F D=i<4?v[j].D[i]:v[j].DO;double L2=i<4?len*len:len*len*(t0+ht)*(t0+ht);if(D.c-D.r()<=L2*1.01+PAD)far=false;}
  if(far)return 3;}
 return 4;}
// Place lemma: points of S in a small disc from which the far base points need >=4 different lines through the disc:
// three bisectors meet <=3 of them, so every triple is isosceles => <=7 points (Lemma 17). Otherwise add up the arcs.
int capp(const vector<N>&v,const vector<int>&g){map<int,vector<int>>by;for(int j:g)by[v[j].c].push_back(j);int s=0;for(auto&x:by)s+=capg(v,x.second);
 if(s<=7||t0-ht<.1||MUT==9||MUT==2)return s;double cx=0,cy=0,R=0;for(int j:g)cx+=v[j].x.c/g.size(),cy+=v[j].y.c/g.size();
 for(int j:g)R=max(R,hypot(v[j].x.c-cx,v[j].y.c-cy)+v[j].x.r()+v[j].y.r());R+=PAD;
 vector<pair<double,double>>I;for(int i=0;i<5;i++){double bx=i<4?PX[T[i]].c:0,by_=i<4?PY[T[i]].c:1/t0,br=i<4?PX[T[i]].r()+PY[T[i]].r():1/(t0-ht)-1/t0;
  double D=hypot(bx-cx,by_-cy);if(D<4*(R+br))continue;double an=atan2(by_-cy,bx-cx),w=asin((R+br)/D)+PAD;an-=M_PI*floor(an/M_PI);I.push_back({an-w,an+w});}
 if(I.size()<4)return s;sort(I.begin(),I.end());int k=0;double e=-9;for(auto&x:I){if(x.first>e)k++;e=max(e,x.second);}if(k>1&&I[0].first+M_PI<=e)k--;
 return k>=4?min(7,s):s;}
int GP=1,TRI=getenv("NOTRI")?0:1;
// same search, but every chosen pair j,p also filters candidates c through 4-sets {j,p,c,base}
template<class Fn,class Fq> bool big3(const vector<int>&w,const vector<BS>&A,BS P,int cur,int K,vector<int>&ch,Fn&ok,Fq&ok4){
 if(cur>K)return true;if(++Nd>LIM)return true;vector<int>ord,bd;int acc=cur;
 BS U=P;BS W[WM+1];for(int p=P._Find_first();p<768;p=P._Find_next(p))W[w[p]][p]=1;
 while(U.any()){BS Qq=U;int mx=0;for(int q=4;q>=1;q--){BS R=Qq&W[q];while(R.any()){int p=R._Find_first();if(!mx){mx=q;acc+=q;}U[p]=0;Qq[p]=0;R[p]=0;R&=~A[p];Qq&=~A[p];ord.push_back(p);bd.push_back(acc);}}}
 for(int i=ord.size()-1;i>=0;i--){if(bd[i]<=K)return false;int p=ord[i];P[p]=0;BS R=P&A[p];
  for(int c=R._Find_first();c<768;c=R._Find_next(c))for(int j:ch)if(!ok(j,p,c)){R[c]=0;break;}
  for(int c=R._Find_first();c<768;c=R._Find_next(c))for(int a=0;a<(int)ch.size()&&R[c];a++)for(int b=0;b<a;b++)if(!ok4(ch[a],ch[b],p,c)){R[c]=0;break;}
  ch.push_back(p);if(big3(w,A,R,cur+w[p],K,ch,ok,ok4))return true;ch.pop_back();}
 return false;}
long cells=0,failc=0;int maxd=0;int MAXD=14;double hsmin;
void rec(double lo,double hi,vector<pair<int,pair<double,double>>> L,int K,int d){
 maxd=max(maxd,d);cells++;LIM=d<1?1:d<3?20:d<6?300:20000;setT(lo,hi);vector<N>v;for(auto&l:L){N n;n.c=l.first;n.s=l.second.first;n.h=l.second.second;if(mk(n)&&!(NO>0&&n.DO.c+n.DO.r()<NO*NO-PAD)){int wh=0;int r=pr(n,n,true,&wh);n.w=r==2?4:r==1?(__builtin_popcount(wh)==1?2:4):1;if(MUT==1)n.w=1;v.push_back(n);}}
 int n=v.size();bool TR=TRI&&d>=5&&n<900&&t0-ht>.1;vector<PI>M2(TR?n*n:0),bx(TR?5*n:0);
 vector<vector<char>>A(n,vector<char>(n,0));for(int i=0;i<n;i++)for(int j=0;j<i;j++){A[i][j]=A[j][i]=pr(v[i],v[j],false)>0;if(TR)M2[i*n+j]=M2[j*n+i]=gPI;}
 if(TR)for(int i=0;i<n;i++){pr(v[i],v[i],true);M2[i*n+i]=gPI;for(int x=0;x<5;x++){bx[i*5+x].lo=x<4?v[i].D[x].c-v[i].D[x].r():(v[i].DO.c-v[i].DO.r())/((t0+ht)*(t0+ht));bx[i*5+x].hi=x<4?v[i].D[x].c+v[i].D[x].r():(v[i].DO.c+v[i].DO.r())/((t0-ht)*(t0-ht));}}
 auto ov=[](const PI&a,const PI&b){return a.lo<=b.hi+PAD&&b.lo<=a.hi+PAD;};
 // 4-sets {i,j,k,x}, x in base (j==k allowed: two points of one cell)
 auto trip=[&](int i,int j,int k){if(!TR)return true;PI&a=M2[i*n+j],&b=M2[i*n+k],&c=M2[j*n+k];if(ov(a,b)||ov(a,c)||ov(b,c))return true;int e=a.e|b.e|c.e;
  for(int x=0;x<5;x++){if(e>>x&1)continue;PI&p=bx[i*5+x],&q=bx[j*5+x],&r=bx[k*5+x];
   if(ov(p,a)||ov(p,b)||ov(p,c)||ov(q,a)||ov(q,b)||ov(q,c)||ov(r,a)||ov(r,b)||ov(r,c))continue;return false;}return true;};
 vector<char>al(n,1);bool any=true;int alive=n;
 vector<vector<int>>nb(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A[i][j])nb[i].push_back(j);
 for(int pass=0;pass<4&&any;pass++){any=false;
  for(int i=0;i<n;i++)if(al[i]){ // local supergraph on N(i): groups = arcs (<=.25 rad) of one circle, weight <= arc cap
   vector<int>wi(n,1);vector<vector<int>>g;vector<int>og(1,i);int own=v[i].w,lc=-1;double st=0;
   bool pl=GP&&d>=3;auto close=[&](int j,int k){return hypot(v[j].x.c-v[k].x.c,v[j].y.c-v[k].y.c)<max(.0005,3*ht*4+6*v[k].h);};
   for(int j:nb[i])if(al[j]){wi[j]=v[j].w>1&&trip(i,j,j)?v[j].w:1;if(pl?close(j,i):(v[j].c==v[i].c&&fabs(v[j].s-v[i].s)<.25)){own+=wi[j];og.push_back(j);continue;}
     if(pl){int f=-1;for(int k=0;k<(int)g.size();k++)if(close(j,g[k][0])){f=k;break;}if(f<0)g.push_back({j});else g[f].push_back(j);continue;}
     if(v[j].c!=lc||v[j].s-st>.25){g.push_back({});lc=v[j].c;st=v[j].s;}g.back().push_back(j);}
   own=min(own,pl?capp(v,og):capg(v,og));int m=g.size();if(m>768){puts("m too big");exit(1);}vector<int>w(m);vector<BS>B(m);int tot=own;
   for(int k=0;k<m;k++){int mx=0;for(int j:g[k]){int q=wi[j];for(int l:g[k])if(A[j][l]&&trip(i,j,l))q+=wi[l];mx=max(mx,q);}if(TR&&g[k].size()<=60){int z=g[k].size();vector<int>ww(z);vector<BS>BB(z);BS PP;for(int a=0;a<z;a++){PP[a]=1;ww[a]=wi[g[k][a]];if(ww[a]>3)ww[a]=capg(v,{g[k][a]});for(int b=0;b<a;b++)if(A[g[k][a]][g[k][b]]&&trip(i,g[k][a],g[k][b]))BB[a][b]=BB[b][a]=1;}
     int q=1;Nd=0;while(q<mx&&big(ww,BB,PP,0,q)){q++;Nd=0;}mx=min(mx,q);}
    w[k]=min(mx,pl?capp(v,g[k]):capg(v,g[k]));if(w[k]>WM){puts("weight over WM");exit(1);}tot+=w[k];}
   bool sv=tot>K;
   if(sv){for(int k=0;k<m;k++)for(int l=0;l<k;l++){bool h=false;for(int p:g[k]){for(int q:g[l])if(A[p][q]&&trip(i,p,q)){h=true;break;}if(h)break;}if(h)B[k][l]=B[l][k]=1;}
    BS P;for(int k=0;k<m;k++)P[k]=1;Nd=0;PATH.clear();sv=big(w,B,P,own,K);}
   if(sv&&TR){vector<int>id;for(int j:nb[i])if(al[j])id.push_back(j);int z=id.size();if(z<768){vector<int>ww(z);vector<BS>BB(z);BS PP;for(int a=0;a<z;a++){PP[a]=1;ww[a]=wi[id[a]];if(ww[a]>3)ww[a]=capg(v,{id[a]});for(int b=0;b<a;b++)if(A[id[a]][id[b]]&&trip(i,id[a],id[b]))BB[a][b]=BB[b][a]=1;}
     Nd=0;vector<int>sP=PATH;if(!big(ww,BB,PP,min(v[i].w,capg(v,{i})),K))sv=false;PATH=sP;
     if(sv&&d>=6){Nd=0;vector<int>ch;auto ok=[&](int a,int b,int c){return trip(id[a],id[b],id[c]);};auto ok4=[&](int a,int b,int c,int e){int q[4]={id[a],id[b],id[c],id[e]};PI u[6];int k=0;for(int x=0;x<4;x++)for(int y=0;y<x;y++)u[k++]=M2[q[x]*n+q[y]];for(int x=0;x<6;x++)for(int y=0;y<x;y++)if(ov(u[x],u[y]))return true;return false;};if(!big3(ww,BB,PP,min(v[i].w,capg(v,{i})),K,ch,ok,ok4))sv=false;
      if(sv&&d>=MAXD&&getenv("C3")){printf("B3 Nd %lld:",Nd);for(int a:ch)printf(" (%d,%d)[%.3f,%.3f]w%d",CI[v[id[a]].c].a,CI[v[id[a]].c].n,v[id[a]].x.c,v[id[a]].y.c,ww[a]);puts("");}}}}
   if(getenv("CL")&&sv&&d>=MAXD&&i%atoi(getenv("CL"))==0){printf("clique own w%d ",own);auto sh=[&](vector<int>&g,int w){double t=t0;printf("[%.3f,%.3f] w%d:",v[g[0]].x.c,v[g[0]].y.c,w);map<string,int>m;for(int j:g)m["("+to_string(CI[v[j].c].a)+","+to_string(CI[v[j].c].n)+")w"+to_string(v[j].w)]++;for(auto&x:m)printf("%s*%d ",x.first.c_str(),x.second);printf("| ");};sh(og,own);for(int p:PATH)sh(g[p],w[p]);puts("");}
   if(!sv){al[i]=0;any=true;alive--;}}
 }
 if(getenv("VV"))fprintf(stderr,"d%d t%.5f+-%.5f n %d alive %d %.1fs\n",d,t0,ht,n,alive,double(clock())/CLOCKS_PER_SEC);
 if(!alive)return;
 if(d>=MAXD){failc++;fl=min(fl,lo);fh=max(fh,hi);if(failc<=8){printf("FAIL t[%.7f,%.7f] alive %d:",lo,hi,alive);int c=0;for(int i=0;i<n&&c<14;i++)if(al[i]){printf(" (%d,%d;%.4f w%d)",CI[v[i].c].a,CI[v[i].c].n,v[i].s,v[i].w);c++;}puts("");fflush(stdout);}return;}
 vector<pair<int,pair<double,double>>>M;for(int i=0;i<n;i++)if(al[i]){double h=v[i].h/2;M.push_back({v[i].c,{v[i].s-h,h}});M.push_back({v[i].c,{v[i].s+h,h}});}
 double mi=(lo+hi)/2;rec(lo,mi,M,K,d+1);rec(mi,hi,M,K,d+1);}
#ifdef TEST
#define main main0
#endif
int main(int c,char**a){string sh=a[1];int K=atoi(a[2]);double A=atof(a[3]),B=atof(a[4]);int nt=atoi(a[5]);if(c>6)MUT=atoi(a[6]);if(c>7)MAXD=atoi(a[7]);if(c>8)NO=atof(a[8]);
 int tt[2][4]={{0,1,2,3},{0,1,2,4}};int f=sh=="0124";for(int i=0;i<4;i++)T[i]=tt[f][i];
 int t3[2][2][3]={{{0,1,3},{0,2,3}},{{0,1,3},{1,2,3}}};memcpy(tri,t3[f],sizeof tri);axis[0]=f?1:0;axis[1]=3;
 // circles from the two scalene triples, derived mechanically
 for(int i=0;i<4;i++)for(int n=1;n<=4;n++){int cnt=0;for(auto&tr:tri){bool in=false,ch=false;for(int x=0;x<3;x++){if(tr[x]==i)in=true;for(int y=0;y<x;y++)if(abs(T[tr[x]]-T[tr[y]])==n)ch=true;}cnt+=in&&ch;}
  if(MUT==3&&T[i]==2)cnt=0; if(cnt)CI.push_back({T[i],n,cnt==2});}
 printf("circles");for(auto&q:CI)printf(" (%d,%d)%s",q.a,q.n,q.fr?"*":"");puts("");
 int ns=128;clock_t t=clock();
 for(int i=0;i<nt;i++){vector<pair<int,pair<double,double>>>L;double h=M_PI/ns;for(int q=0;q<(int)CI.size();q++)for(int j=0;j<ns;j++)L.push_back({q,{-1.3+(2*j+1)*h,h*(1+1e-12)}});
  long f0=failc,c0=cells;double lo=A+(B-A)*i/nt,hi=A+(B-A)*(i+1)/nt;rec(lo,hi,L,K,0);if(getenv("V"))printf("t %.4f cells %ld fail %ld  %.0fs\n",lo,cells-c0,failc-f0,double(clock()-t)/CLOCKS_PER_SEC),fflush(stdout);}
 printf("%s K=%d t[%.6f,%.6f] mut%d: cells %ld depth %d FAILED %ld in [%.6f,%.6f] nearO %.2f  %.0fs\n",sh.c_str(),K,A,B,MUT,cells,maxd,failc,fl,fh,NO,double(clock()-t)/CLOCKS_PER_SEC);return failc?1:0;}

#ifdef TEST
#undef main
// containment test: brute-force points and pairs (complex doubles, own naive rules) must survive mk and pr in random boxes
typedef complex<double> Z;mt19937_64 rg(5);double U(double a,double b){return a+(b-a)*(rg()%1000000007)/1000000007.;}
const double EP=1e-10;bool rep(vector<Z> q){vector<double>d;for(int i=0;i<4;i++)for(int j=0;j<i;j++)d.push_back(abs(q[i]-q[j]));sort(d.begin(),d.end());for(int i=0;i<5;i++)if(d[i+1]-d[i]<EP)return true;return false;}
int main(int c,char**a){MUT=c>1?atoi(a[1]):0;long np=0,mp=0,nq=0,mq=0,nsame=0,close_=0;double sp[]={M_PI/6,M_PI/9,2*M_PI/7,2*M_PI/11,4*M_PI/11,M_PI/5,2*M_PI/9,M_PI/12,.05,.3,.45,.65,.77,1.0,1.04};
 for(int f=0;f<2;f++){int tt[2][4]={{0,1,2,3},{0,1,2,4}};for(int i=0;i<4;i++)T[i]=tt[f][i];int t3[2][2][3]={{{0,1,3},{0,2,3}},{{0,1,3},{1,2,3}}};memcpy(tri,t3[f],sizeof tri);axis[0]=f?1:0;axis[1]=3;CI.clear();
  for(int i=0;i<4;i++)for(int n=1;n<=4;n++){int cnt=0;for(auto&tr:tri){bool in=false,ch=false;for(int x=0;x<3;x++){if(tr[x]==i)in=true;for(int y=0;y<x;y++)if(abs(T[tr[x]]-T[tr[y]])==n)ch=true;}cnt+=in&&ch;}if(MUT==3&&T[i]==2)cnt=0;if(cnt)CI.push_back({T[i],n,cnt==2});}
  for(int it=0;it<75;it++){double t=it<15?sp[it]:U(.02,M_PI/T[3]);if(t>=M_PI/T[3])continue;
   vector<Z>B;for(int i=0;i<4;i++)B.push_back(polar(1.,T[i]*t));B.push_back(0);
   struct Ci{Z c;double r;};vector<Ci>cc;for(int i=0;i<5;i++){for(int n=1;n<=4;n++)cc.push_back({B[i],2*sin(n*t/2)});cc.push_back({B[i],1});}
   vector<pair<Z,Z>>ln;for(int i=0;i<5;i++)for(int j=0;j<i;j++)ln.push_back({(B[i]+B[j])/2.,Z(0,1)*(B[i]-B[j])/abs(B[i]-B[j])});
   vector<Z>X;auto cl=[&](Ci k,pair<Z,Z>l){Z w=(k.c-l.first)/l.second;double h=k.r*k.r-w.imag()*w.imag();if(h<0)return;h=sqrt(h);X.push_back(l.first+l.second*(w.real()+h));X.push_back(l.first+l.second*(w.real()-h));};
   for(auto&k:cc)for(auto&l:ln)cl(k,l);for(int i=0;i<(int)cc.size();i++)for(int j=0;j<i;j++){Z d=cc[i].c-cc[j].c;double D=abs(d);if(D<1e-9)continue;double u=(D*D+cc[i].r*cc[i].r-cc[j].r*cc[j].r)/(2*D);if(fabs(u)>cc[i].r)continue;cl(cc[i],{cc[i].c-d/D*u,Z(0,1)*d/D});}
   int base=X.size();for(int i=0;i<60;i++){X.push_back(polar(U(.01,2),U(0,6.3)));}  // mostly invalid
   for(int k=0;k<40;k++){auto&q=CI[rg()%CI.size()];if(q.fr)X.push_back(polar(1.,q.a*t)+2*sin(q.n*t/2)*polar(1.,U(0,6.3)));}
   int m=X.size();for(int i=0;i<m;i++)for(int k=0;k<2;k++){int x=rg()%5,y=rg()%5;if(x==y)continue;Z d=(B[y]-B[x])/abs(B[y]-B[x]);X.push_back(B[x]+d*conj((X[i]-B[x])/d));}
   vector<Z>V;Z ax=polar(1.,(T[axis[0]]+T[axis[1]])*t/2);for(Z z:X){bool ok=fabs((z/ax).imag())>1e-7;for(Z b:B)if(abs(z-b)<1e-7)ok=false;for(int i=0;i<5&&ok;i++)for(int j=0;j<i&&ok;j++)for(int k=0;k<j&&ok;k++)ok=rep({z,B[i],B[j],B[k]});for(Z v:V)if(abs(v-z)<1e-7)ok=false;if(ok)V.push_back(z);}
   double h=pow(10,U(-6,-2.2));setT(max(0.,t-h*U(0,1)),t+h*U(0,1));vector<vector<N>>nd;vector<Z>W;
   for(Z z:V){vector<N>ns;bool on=false;for(int q=0;q<(int)CI.size();q++){Z w=(z-polar(1.,CI[q].a*t));if(fabs(abs(w)-2*sin(CI[q].n*t/2))>1e-10)continue;on=true;double s=arg(w/Z(0,1)/polar(1.,CI[q].a*t));N n;n.c=q;n.h=h*U(.3,3);n.s=s+n.h*U(-1,1)*.999;if(mk(n))ns.push_back(n);else ns.clear(),q=99;}
    np++;if(!on||ns.empty()){mp++;continue;}nd.push_back(ns);W.push_back(z);}
   int w=W.size();for(int i=0;i<w;i++)for(int j=0;j<i;j++){bool ok=true;for(int x=0;x<5&&ok;x++)for(int y=0;y<x&&ok;y++)ok=rep({W[i],W[j],B[x],B[y]});if(!ok)continue;
     for(auto&p:nd[i])for(auto&q:nd[j]){nq++;if(p.c==q.c)nsame++;if(abs(W[i]-W[j])<.05)close_++;if(!pr(p,q,false))mq++;}}
  }}
 printf("mut%d: points %ld missed %ld; pairs %ld (same circle %ld, close %ld) missed %ld\n",MUT,np,mp,nq,nsame,close_,mq);}
#endif

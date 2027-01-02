// Part B: sets A with one free ratio, A = {c_i + s d_i}, s in closed strips of [0,1] (a strip with left end 0 is claimed for s > 0), and single sets A (d_i = 0).
// usage: line UNITS STRIPS OUT CLASS.  UNITS: lines "name c_0 d_0 0 ... c_4 d_4 0"; STRIPS: lines "name a b"; one line per strip is appended to OUT:
//   name a b closed|open class CLASS boxes n places-taken-out-tasks m time seconds [details] program-tag
// CLASS (the options of the method, all fixed here): G = no monomial bounds, N = monomial bounds and elimination, V = N with FIXV, T = options from the environment (tests only, never counted).
#ifndef TAG
#define TAG "untagged"
#endif
#include <quadmath.h>
#include "curves.h"
#include "mono.h"
#ifndef BSN
#define BSN 12288
#endif
typedef __int128 Z; typedef long double LD;
struct Q{int n=0;Z c[11];bool zero()const{return n==0;}};
static Q qt(Q a){while(a.n&&a.c[a.n-1]==0)a.n--;return a;}
static void big_(Z x){const Z T=(Z)1<<120;if(x>T||x<-T){puts("Q TOO LARGE");exit(1);}}
static Q qc(L x,L y=0){Q o;o.n=2;o.c[0]=x;o.c[1]=y;return qt(o);}
static Q lcq(L x,const Q&a,L y,const Q&b){Q o;o.n=max(a.n,b.n);for(int i=0;i<o.n;i++){o.c[i]=(i<a.n?x*a.c[i]:0)+(i<b.n?y*b.c[i]:0);big_(o.c[i]);}return qt(o);}
static Q operator+(const Q&a,const Q&b){return lcq(1,a,1,b);} static Q operator-(const Q&a,const Q&b){return lcq(1,a,-1,b);}
static Q operator*(const Q&a,const Q&b){Q o;if(!a.n||!b.n)return o;o.n=a.n+b.n-1;if(o.n>11){puts("DEG");exit(1);}for(int i=0;i<o.n;i++)o.c[i]=0;
  for(int i=0;i<a.n;i++){const Z T=(Z)1<<58;for(int j=0;j<b.n;j++){if(a.c[i]>T||a.c[i]<-T||b.c[j]>T||b.c[j]<-T){puts("Q FACTOR");exit(1);}o.c[i+j]+=a.c[i]*b.c[j];}}for(int i=0;i<o.n;i++)big_(o.c[i]);return qt(o);}
static LD SA,SB; // strip
// sign on (0,inf) cap [a,b]: +1,-1 (certain) or 0
static int sg0(const LD*q,int n,LD a,LD b,int dep){LD c=(a+b)/2,h=(b-a)/2,T[11],A=0;for(int i=n-1;i>=0;i--)A=A*b+fabsl(q[i]);for(int i=0;i<n;i++)T[i]=q[i];
  for(int k=0;k<n;k++)for(int i=n-2;i>=k;i--)T[i]+=c*T[i+1];LD r=0,hp=1;for(int i=1;i<n;i++){hp*=h;r+=fabsl(T[i])*hp;}r+=A*4e-17L;   // <= 2*11*11 operations of relative error 2^-64
  if(T[0]>r)return 1;if(T[0]<-r)return -1;if(!dep)return 0;int x=sg0(q,n,a,c,dep-1);if(!x)return 0;return sg0(q,n,c,b,dep-1)==x?x:0;}
static int sgn(const Q&p){if(!p.n)return 0;int k=0;while(p.c[k]==0)k++;if(p.n-k==1)return p.c[k]>0?1:-1;LD q[11];for(int i=k;i<p.n;i++)q[i-k]=(LD)p.c[i];return sg0(q,p.n-k,SA,SB,3);}
static bool nz(const Q&p){return sgn(p)!=0;}
static I sI;
static I evq(const Q&p,int k){I o(0);for(int i=p.n-1;i>=k;i--)o=o*sI+I((D)p.c[i])*I(1);return o;}   // coefficients < 2^53 checked in mkc
static int val(const Q&p){int k=0;while(k<p.n&&p.c[k]==0)k++;return k;}
static Q PT[5],D2[5][5],LL[10];static int dcl[5][5],nd=0;static int CEN; 
struct Cx{Q W,X,N[5],H,N0;int sw;Q NN[5],WL[10];};     // x=X/W, |y t|^2=N[t]/W, y^2=H/W^2, sw=sign W
static int CLU[5];static I L2S[5][5];   // cluster (points of A that meet at s=0) of each point, 0: none; distances inside a cluster divided by s^2
typedef __float128 QF;static QF TQ=1e-29Q;static QF m1vq(const M1&a,QF s){return a.c==0?(QF)0:a.c*powq(CPX>0?(QF)CPX:s,(QF)a.k)*(CPX>0?powq((QF)CPY,(QF)a.q):(QF)1);}
template<class T>static auto cv_(T x){if constexpr(is_same<T,QF>::value)return (long double)x;else return x;}template<class...A>static void pf_(const char*f,A...a){printf(f,cv_(a)...);}
struct Itm{int sc=0;int fr0=0;I xs,ys,ds[5];   // sc: cluster near which the item lies at the scale s: (x-q)/s, y/s, |y t|^2/s^2 for t in the cluster
 unsigned ey=0,el[5],eyc=0,elc[5]={0,0,0,0,0},ft=0;MQ ma[5];I al[5];bool on=false;bool on2=false;MQ m2;MQ mx,md[5];MI my;   // m2: y^2 exact; ey: bit 5t+u: |yt|=|yu| (possible); el[t]: distances k with |yt|=L_k possible (cells: identities); al/ma: |yt|^2-|y rep(t)|^2, rep = first point of the cluster of t   // on: exact forms, valid for all s in (0,s0]
 int fk=0,fs=0;D fE[2]={0,0},fc[2]={0,0};MI fm;   // foot data: fk=1 end E=fE of a big circle with centre fc, side fs, tau in fm; fk=2 low cell of the line x=fE, height fm
 I x,y,d[5];int cr=-1;unsigned long long g=0;int curve=-1;int K=0,col=0,free=0;D ua=0,ub=0;int per=0;};
static vector<Cx> CX;
static bool mkc(const Crv&a0,const Crv&b0,Cx&o){Crv a=a0,b=b0;if(!a.t)swap(a,b);if(!a.t)return false;const Q&q=PT[a.i];const Q&r=D2[a.j][a.k];
  if(!b.t){o.W=qc(2);o.X=PT[b.i]+PT[b.j];}else{if(a.i==b.i)return false;o.W=lcq(2,PT[b.i],-2,q);o.X=r-D2[b.j][b.k]+PT[b.i]*PT[b.i]-q*q;}
  Q u=o.X-q*o.W;o.H=o.W*o.W*r-u*u;if(o.H.zero())return false;for(int j=0;j<5;j++){o.N[j]=o.W*(r+PT[j]*PT[j]-q*q)-lcq(2,o.X*(PT[j]-q),0,Q());if(o.N[j].zero())return false;}
  o.N0=o.W*(r-q*q)+lcq(2,o.X*q,0,Q());for(int k=0;k<nd;k++)o.WL[k]=o.W*LL[k];
  for(const Q*p:{&o.W,&o.X,&o.H,&o.N[0],&o.N[1],&o.N[2],&o.N[3],&o.N[4]})for(int i=0;i<p->n;i++)if(p->c[i]>((Z)1<<50)||p->c[i]<-((Z)1<<50)){puts("COEF");exit(1);}return true;}
static int SABX=0;   // damaged versions for the tests (1 to 15)
// may |yz|^2 = M/W with W=1*(W_y W_z)-cleared right side R = W_y W_z * D ?   K = N0 W' + N0' W - 2 X X' - R = 2 sd sign(WW') sqrt(HH')
static bool eqyz(const Cx&a,const Cx&b,const Q&S,const Q&HH,const Q&R,int sd){Q K=S-R;Q q=K*K-HH;if(nz(q))return false;int s=sgn(K);return !(s&&s*sd*a.sw*b.sw<0);}
static MQ mdist(const Itm&y,const Itm&z,bool same){D q[3];for(int i=0;i<3;i++)q[i]=y.mx.b[i]-z.mx.b[i];MQ o;for(int i=0;i<3;i++)for(int j=0;j<3;j++)o.b[i+j]+=q[i]*q[j];
  MI dx=y.mx.e+(-z.mx.e),dy=y.my+(same?-z.my:z.my);
  if(same&&y.on2&&z.on2&&!y.my.l.k&&!z.my.l.k&&!y.my.h.k&&!z.my.h.k&&!y.my.l.q&&!z.my.l.q&&!y.my.h.q&&!z.my.h.q&&y.my.l.c>0&&z.my.l.c>0){MQ w=y.m2;for(int i=0;i<5;i++)w.b[i]-=z.m2.b[i];w.e=w.e+(-z.m2.e);dy=(w.e+polyMI(w.b,5))*mi0(1/(y.my.h.c+z.my.h.c)*(1-1e-15),1/(y.my.l.c+z.my.l.c)*(1+1e-15),0);}D q2[3]={2*q[0],2*q[1],2*q[2]};o.e=msq(dx)+msq(dy)+polyMI(q2,3)*dx;return o;}
static I ind_(I a){a.r=up(a.r+fabs(a.g[1]));a.g[1]=0;D l=a.l,h=a.h;a.fin();a.cut(l,h);return a;}
static MQ ML2[5][5];static bool MON=false;
static bool ovd(const Itm&y,int t,const Itm&z,int u){if(!ov(y.d[t],z.d[u]))return false;if(y.on&&z.on&&!ovm(y.md[t],z.md[u]))return false;return !(y.sc&&z.sc&&CLU[t]==y.sc&&CLU[u]==z.sc)||ov(y.ds[t],z.ds[u]);}
static bool ovl(const Itm&y,int t,int a,int b){if(!ov(y.d[t],L2[a][b]))return false;if(y.on&&!ovm(y.md[t],ML2[a][b]))return false;return !(y.sc&&CLU[t]==y.sc&&CLU[a]==CLU[b])||ov(y.ds[t],L2S[a][b]);}
static int REPP[5];static D ECc[5],ECd[5];static bool LINK=true;static MI mqm(const MQ&a){return a.e+polyMI(a.b,5);}static MI pMI(D a,D b){D q[2]={a,b};return polyMI(q,2);}
struct PD{MQ a,b;bool h2=false;unsigned y_=0,z_=0;};   // a,b: two enclosures of |yz|^2; y_: points p of A with |yz|!=|yp| (z close to p); z_: |yz|!=|zp| (y close to p)
static bool FOOT=true,SHF=true;static int SABF=0;
static void foot1(const Itm&v,const Itm&z,bool same,unsigned&mask,PD&o){bool mac=!z.ft&&z.my.l.c>0&&!z.my.l.k&&!z.my.l.q;for(int p=0;p<5;p++)if(v.ft>>p&1){ // |vz|^2=|zp|^2+|vp|^2-2(x_z-p)(x_v-p)-+2 Y_z Y_v
    MQ a=v.mx,b=z.mx;a.b[0]-=ECc[p];a.b[1]-=ECd[p];b.b[0]-=ECc[p];b.b[1]-=ECd[p];MI cr=mi0(2,2,0)*(z.my*v.my);MI d=mqm(v.md[p])+mi0(-2,-2,0)*(mqm(a)*mqm(b))+((same!=(SABF==1))?-cr:cr);
    if(!ovMI(d,MI()))mask|=1u<<p;else if(SHF&&v.fk){const int sh=(same!=(SABF==1))?-1:1;MQ c2=z.mx;c2.b[0]-=ECc[p];c2.b[1]-=ECd[p];const D q0=v.fE[0]-ECc[p],q1=v.fE[1]-ECd[p];MI K0;bool kz=q0==0&&q1==0;if(!kz)K0=pMI(q0,q1)*(pMI(q0,q1)+mi0(-2,-2,0)*mqm(c2));MI br;if(v.fk==1){MQ c3=z.mx;c3.b[0]-=v.fc[0];c3.b[1]-=v.fc[1];br=mi0((SABF==2?-2:2)*v.fs,(SABF==2?-2:2)*v.fs,0)*v.fm*mqm(c3);}else br=v.fm;br=br+mi0(2*sh,2*sh,0)*z.my;if(kz?!ovMI(br,MI()):!ovMI(K0+v.my*br,MI()))mask|=1u<<p;}if(!o.h2&&mac){o.h2=true;o.b=z.md[p];o.b.e=o.b.e+d;}}}
static PD mkpd(const Itm&y,const Itm&z,bool same){PD o;o.a=mdist(y,z,same);if(FOOT){if(y.ft)foot1(y,z,same,o.z_,o);if(z.ft)foot1(z,y,same,o.y_,o);}return o;}
static bool pdv(const PD&p,const MQ&q){return ovm(p.a,q)&&!(p.h2&&!ovm(p.b,q));}
static bool pdt(const PD&p,unsigned mk,const Itm&y,int t){if(!pdv(p,y.md[t]))return false;for(;mk;mk&=mk-1){int q=__builtin_ctz(mk);if(q==t||(y.eyc>>(5*q+t)&1))return false;}return true;}   // |yz|=|yt| possible? mk: |yz|!=|yq|
static bool pdl(const PD&p,const Itm&y,const Itm&z,int a,int b){if(!pdv(p,ML2[a][b]))return false;int k=dcl[a][b];for(unsigned m=p.y_;m;m&=m-1)if(y.elc[__builtin_ctz(m)]>>k&1)return false;for(unsigned m=p.z_;m;m&=m-1)if(z.elc[__builtin_ctz(m)]>>k&1)return false;return true;}
static bool pdp(const PD&p,const PD&q){if(!ovm(p.a,q.a))return false;if(p.h2&&!ovm(p.b,q.a))return false;if(q.h2&&!ovm(p.a,q.b))return false;return !(p.h2&&q.h2&&!ovm(p.b,q.b));}
static void setft(Itm&t){t.ft=0;if(!t.on)return;auto sm=[](const M1&a){return a.c==0||a.k>0||a.q>0||fabs(a.c)<1;};if(!sm(t.my.h)||!sm(t.mx.e.l)||!sm(t.mx.e.h))return;for(int p=0;p<5;p++)if(t.mx.b[0]==ECc[p])t.ft|=1u<<p;}
static bool DEEP=false;static long ndeep=0,nkill=0;
static MQ msubq(const MQ&a,const MQ&c){MQ o;for(int i=0;i<5;i++)o.b[i]=a.b[i]-c.b[i];o.e=a.e+(-c.e);return o;}
// y,z in the items: every good triple needs a defect; are there defects, one for each triple, that can hold AT THE SAME TIME? false: the couple is impossible
static bool DBG=false;
static bool deepx(const Itm&y,const Itm&z,bool same,bool mirr,const unsigned long long*M,int nM,const I&e){
  static signed char cm[45][45];unsigned long long un=0;for(int i=0;i<nM;i++)un|=M[i];memset(cm,-1,sizeof cm);bool mo=y.on&&z.on;
  auto cmp=[&](auto&cmp_,int a,int b)->bool{if(a>b)swap(a,b);auto&c=cm[a][b];if(c>=0)return c;c=1;
    if(b<25){int t=a/5,u=a%5,t2=b/5,u2=b%5;if(t==t2)c=z.ey>>(5*u+u2)&1;else if(u==u2)c=y.ey>>(5*t+t2)&1;else if(t==u&&t2==u2)c=mirr;
      if(c&&REPP[t]==REPP[t2]&&REPP[u]==REPP[u2]){if(!ov(z.al[u]-y.al[t],z.al[u2]-y.al[t2])||(mo&&!ovm(msubq(z.ma[u],y.ma[t]),msubq(z.ma[u2],y.ma[t2]))))c=0;}}
    else if(a>=25){if(b<30)c=y.ey>>(5*(a-25)+b-25)&1;else if(a>=30&&b<35)c=z.ey>>(5*(a-30)+b-30)&1;else if(a<30&&b<35)c=ovd(y,a-25,z,b-30);else if(a<30)c=y.el[a-25]>>(b-35)&1;else if(a<35)c=z.el[a-30]>>(b-35)&1;else{int p=-1,q=0,p2=-1,q2=0;for(int i=0;i<5;i++)for(int j=0;j<i;j++){if(dcl[i][j]==a-35)p=i,q=j;if(dcl[i][j]==b-35)p2=i,q2=j;}c=ov(L2[p][q],L2[p2][q2])&&!(mo&&!ovm(ML2[p][q],ML2[p2][q2]));}}
    if(c&&LINK&&y.curve>=0&&y.curve==z.curve&&a<25&&REPP[a/5]==REPP[a%5]&&REPP[a/5]!=CEN){int t=a/5,u=a%5,p=REPP[t],ct=CEN; // one curve: d_p(y)-d_p(z)=2(c-p)(X_y-X_z) (circle) or Y_y^2-Y_z^2 (line)
      I J=z.al[u]-y.al[t];MI Jm;if(mo)Jm=mqm(msubq(z.ma[u],y.ma[t]));
      if(b>=25&&same){ // |yz|^2=(X_y-X_z)^2 (1+((X_y+X_z)/(Y_y+Y_z))^2), on a line (Y_y-Y_z)^2
        I E;MQ Em;if(b<30)E=y.d[b-25],Em=y.md[b-25];else if(b<35)E=z.d[b-30],Em=z.md[b-30];else{for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(dcl[i][j]==b-35)E=L2[i][j],Em=ML2[i][j];}
        I sy=y.y+z.y;if(ct<5){I sx=y.x+z.x-B[ct].x*I(2),cp=(B[ct].x-B[p].x)*I(2);I l=E*sq(cp)*sq(sy),r=sq(J)*(sq(sy)+sq(sx));if(!ov(l,r))c=0;
          if(c&&mo){D g0=2*(ECc[ct]-ECc[p]),g1=2*(ECd[ct]-ECd[p]);MI s1=y.my+z.my,cc_=pMI(-2*ECc[ct],-2*ECd[ct]),xx=mqm(y.mx)+mqm(z.mx)+cc_;if(!ovMI(mqm(Em)*msq(pMI(g0,g1))*msq(s1),msq(Jm)*(msq(s1)+msq(xx))))c=0;}}
        else{if(!ov(sq(J),E*sq(sy)))c=0;if(c&&mo&&!ovMI(msq(Jm),mqm(Em)*msq(y.my+z.my)))c=0;}}
      else if(b<25&&REPP[b/5]==REPP[b%5]&&REPP[b/5]!=p&&REPP[b/5]!=CEN){int t2=b/5,u2=b%5,q=REPP[t2];I J2=z.al[u2]-y.al[t2];MI J2m;if(mo)J2m=mqm(msubq(z.ma[u2],y.ma[t2]));
        if(ct<5){if(!ov(J*(B[ct].x-B[q].x),J2*(B[ct].x-B[p].x)))c=0;if(c&&mo&&!ovMI(Jm*pMI(ECc[ct]-ECc[q],ECd[ct]-ECd[q]),J2m*pMI(ECc[ct]-ECc[p],ECd[ct]-ECd[p])))c=0;}
        else{if(!ov(J,J2))c=0;if(c&&mo&&!ovMI(Jm,J2m))c=0;}}}
    if(c&&LINK&&a>=25&&a<30&&b>=30&&b<35&&y.curve>=0&&y.curve==z.curve)c=cmp_(cmp_,5*(a-25)+b-30,a);   // E=|yt|^2=|zu|^2
    return c;};
  int R[64];function<bool(int,int)> dfs;auto rec=[&](auto&self,int i,int nr)->bool{if(i==nM){if(DBG){printf("   DEFECTS");for(int j=0;j<nr;j++){int c=R[j];if(c<25)printf(" y%d=z%d",c/5,c%5);else if(c<30)printf(" E=y%d",c-25);else if(c<35)printf(" E=z%d",c-30);else printf(" E=L%d",c-35);}puts("");}return true;}for(int j=0;j<nr;j++)if(M[i]>>R[j]&1)return self(self,i+1,nr);for(unsigned long long g=M[i];g;g&=g-1){int c=__builtin_ctzll(g);bool ok=true;for(int j=0;j<nr&&ok;j++)ok=cmp(cmp,c,R[j]);if(!ok)continue;R[nr]=c;if(self(self,i+1,nr+1))return true;}return false;};
  return rec(rec,0,0);}
static bool incx(const Itm&y,const Itm&z,bool same,bool selfcell,unsigned ign,bool deep=true){
  unsigned long long g=y.g&z.g;if(!g)return false;bool cc=y.cr>=0&&z.cr>=0;const Cx*a=cc?&CX[y.cr]:0,*b=cc?&CX[z.cr]:0;if(cc&&y.cr==z.cr)return same;
  I e=sq(y.x-z.x)+sq(same?y.y-z.y:y.y+z.y);bool ss=y.sc&&y.sc==z.sc;I es;if(ss)es=sq(y.xs-z.xs)+sq(same?y.ys-z.ys:y.ys+z.ys);signed char cr[5][5],ey[5],ez[5],ed[10];memset(cr,-1,25);memset(ey,-1,5);memset(ez,-1,5);memset(ed,-1,10);bool mo=y.on&&z.on,mh=false;PD me;auto ME=[&]()->const PD&{if(!mh)me=mkpd(y,z,same),mh=true;return me;};Q S,HH;bool hs=false;auto prep=[&]{if(hs)return;hs=true;S=a->N0*b->W+b->N0*a->W-lcq(2,a->X*b->X,0,Q());HH=lcq(4,a->H*b->H,0,Q());};
  auto CR=[&](int t,int u)->bool{auto&c=cr[t][u];if(c<0){c=ovd(y,t,z,u);if(c&&y.curve>=0&&y.el[t]&&!(y.el[t]&z.el[u]))c=0;if(c&&z.curve>=0&&z.el[u]&&!(y.el[t]&z.el[u]))c=0;   // a point of a cell lies on no second special curve
      if(c&&cc)c=!nz(a->N[t]*b->W-b->N[u]*a->W);}return c;};
  auto EY=[&](int t)->bool{auto&c=ey[t];if(c<0){c=ov(e,y.d[t])&&!(mo&&(ME(),!pdt(me,me.y_,y,t)))&&!(ss&&CLU[t]==y.sc&&!ov(es,y.ds[t]));if(c&&cc){prep();c=eqyz(*a,*b,S,HH,a->N[t]*b->W,same?1:-1);}}return c;};
  auto EZ=[&](int t)->bool{auto&c=ez[t];if(c<0){c=ov(e,z.d[t])&&!(mo&&(ME(),!pdt(me,me.z_,z,t)))&&!(ss&&CLU[t]==y.sc&&!ov(es,z.ds[t]));if(c&&cc){prep();c=eqyz(*a,*b,S,HH,b->N[t]*a->W,same?1:-1);}}return c;};
  auto ED=[&](int t,int u)->bool{int k=dcl[t][u];auto&c=ed[k];if(c<0){c=ov(e,L2[t][u])&&!(mo&&!pdl(ME(),y,z,t,u))&&!(ss&&CLU[t]==CLU[u]&&!ov(es,L2S[t][u]));if(c&&cc){prep();c=eqyz(*a,*b,S,HH,a->WL[k]*b->W,same?1:-1);}}return c;};
  unsigned E[64];int ne=0;bool sc=y.curve>=0&&y.curve==z.curve&&same;int C=CEN;
  while(g){int k=__builtin_ctzll(g);g&=g-1;const Tr&t=TR[k];bool ok=true;unsigned m=0;
    for(int i=0;i<3&&ok;i++)for(int j=0;j<3&&ok;j++){int p=t.v[i],q=t.v[j];if(p==q){if(sc?p==C:CR(p,p))m|=1u<<p;}else if(SABX!=2&&!(ign>>pid[p][q]&1)&&CR(p,q))ok=false;}
    if(ok&&SABX!=1)for(int i=0;i<3&&ok;i++)if((!(same&&(ign>>(10+t.v[i])&1))&&(EY(t.v[i])||EZ(t.v[i])))||(!(same&&(ign>>(15+dcl[t.v[i]][t.v[(i+1)%3]])&1))&&ED(t.v[i],t.v[(i+1)%3])))ok=false;
    if(!ok)continue;if(!m||SABX==4)return true;E[ne++]=m;}
  if(DEEP&&deep&&!(cc&&!nz(a->X*b->W-b->X*a->W)&&!same)){ // simultaneous defects
    ndeep++;unsigned long long M[64];int nM=0;bool mirr=!same&&ov(y.x,z.x)&&ov(y.y,z.y)&&!(mo&&(!ovm(y.mx,z.mx)||!ovMI(y.my,z.my)))&&!cc;if(mirr&&!sc&&y.curve>=0&&z.curve>=0&&y.curve!=z.curve)mirr=false;if(mirr&&(y.cr>=0)!=(z.cr>=0))mirr=false;
    if(mirr)return false;   // z may be the mirror image of y
    for(unsigned long long g2=y.g&z.g;g2;g2&=g2-1){const Tr&t=TR[__builtin_ctzll(g2)];unsigned long long q=0;
      for(int i=0;i<3;i++)for(int j=0;j<3;j++){int p=t.v[i],r=t.v[j];if(p==r?(sc?p==C:CR(p,p)):(!(ign>>pid[p][r]&1)&&CR(p,r)))q|=1ull<<(5*p+r);}
      for(int i=0;i<3;i++){int p=t.v[i],k=dcl[p][t.v[(i+1)%3]];if(!(same&&(ign>>(10+p)&1))){if(EY(p))q|=1ull<<(25+p);if(EZ(p))q|=1ull<<(30+p);}if(!(same&&(ign>>(15+k)&1))&&ED(p,t.v[(i+1)%3]))q|=1ull<<(35+k);}
      if(!q)return true;M[nM++]=q;}
    for(int i=0;i<nM;i++)for(int j=i+1;j<nM;j++)if(__builtin_popcountll(M[j])<__builtin_popcountll(M[i]))swap(M[i],M[j]);
    if(SABX==12&&nM>1){M[0]&=M[0]-1;if(!M[0])return true;}
    if(!deepx(y,z,same,mirr,M,nM,e)){nkill++;return true;}}
  if(!ne)return false;if(sc)return false;   // on one curve, same side: |yt|=|zt| only for the centre; so a triple with m=0 is needed
  auto hit=[&](unsigned M){for(int i=0;i<ne;i++)if(!(E[i]&M))return false;return true;};
  for(int i=0;i<5;i++)if(hit(1u<<i))return false;
  if(!same){if(cc){if(nz(a->X*b->W-b->X*a->W))return true;}else if(!ov(y.x,z.x)||!ov(y.y,z.y)||(mo&&(!ovm(y.mx,z.mx)||!ovMI(y.my,z.my)))||(ss&&(!ov(y.xs,z.xs)||!ov(y.ys,z.ys))))return true;return false;}      // the bisector is l only if z is the mirror image of y
  return true;}
typedef bitset<BSN> BS;static vector<BS>G;
static long rck_g[2];static BS VNs;static vector<char> TLs;
static const char*const OPT[3][2]={{"G","COLL=1 V1=2 DPB=2 ML=1 XR=3 PS=3 RR=8 FREE=1 KT=9 FA=60 BL=3000 RM=12 DP=5 UTL=20000"},{"N","COLL=1 NEAR=1 V1=2 DPB=2 ML=1 XR=3 PS=3 RR=8 FREE=1 KT=9 FA=60 BL=3000 RM=12 DP=7 UTL=20000"},
 {"V","COLL=1 NEAR=1 V1=2 DPB=0 ML=1 XR=3 PS=1 RR=0 RRZ=0 FREE=1 KT=9 FA=8 BL=3000 RM=3 NC=28 NN=2 NZ=4 RV=2 FIXV=12000 DP=0 UTL=40000"}};
static void options(const char*c){if(string(c)=="T")return;for(auto&o:OPT)if(string(c)==o[0]){if(clearenv())exit(2);stringstream q(o[1]);string w;while(q>>w){size_t k=w.find('=');setenv(w.substr(0,k).c_str(),w.substr(k+1).c_str(),1);}return;}puts("unknown class");exit(2);}
int main(int ac,char**v){auto E_=[&](const char*n,D x){return getenv(n)?atof(getenv(n)):x;};if(ac<5){puts("usage: line UNITS STRIPS OUT CLASS");return 2;}const char*CLS=v[4];options(CLS);map<string,vector<array<D,2>>> SL;{ifstream f(v[2]);string l;while(getline(f,l)){stringstream q(l);string a,b,c;if(q>>a>>b>>c)SL[a].push_back({strtod(b.c_str(),0),strtod(c.c_str(),0)});}}NA=5;NAx=5;CAP=E_("CAP",129);SABX=E_("SAB",0);
  int DP=E_("DP",3),NC=E_("NC",48),SPL=E_("SPL",2),RM=E_("RM",120),CHK=E_("CHK",0),PS=E_("PS",3),FA=E_("FA",40),RR=E_("RR",6),MAXK=E_("MAXK",5),SPL2=E_("SPL2",1),LPR=E_("LPR",1),BL=E_("BL",300),DPB=E_("DPB",2);int verb=E_("V",0);int LL0=0;D UM=E_("UM",.5);D UTL=E_("UTL",1e9);bool ELIM=E_("ELIM",1);D SPW=E_("SPW",1);long ck_mq=0,ckv_[2]={0,0};long ck_[7]={0},ckf_[6]={0},xt_[2]={0};bool LP0=!getenv("LP0");
  FILE*fo=fopen(v[3],"a");if(!fo)return 2;setvbuf(fo,0,_IOFBF,1<<20);auto now=[]{return (D)clock()/CLOCKS_PER_SEC;};D t00=now();
  struct Ed{string nm;L c[5],d[5],g[5];};vector<Ed>ES;{ifstream f(v[1]);string l;while(getline(f,l)){stringstream q(l);Ed e;q>>e.nm;for(int i=0;i<5;i++)q>>e.c[i]>>e.d[i]>>e.g[i];if(SL.count(e.nm))ES.push_back(e);}}
  mt19937 rg(E_("SEED",5));long nc=0,no=0;
  for(auto&e:ES){bool coll=false;for(int i=0;i<5;i++)for(int j=0;j<i;j++)coll|=e.c[i]==e.c[j];if(getenv("NEAR"))for(int i=0;i<5;i++)e.c[i]*=2,e.d[i]*=2;
    AR.clear();D W=0;for(int o=4;o>=0;o--){int f[4],k=0;for(int i=0;i<5;i++)if(i!=o)f[k++]=i;set<array<L,2>>z;for(int a=0;a<4;a++)for(int b=0;b<a;b++){L x=e.c[f[a]]-e.c[f[b]],y=e.d[f[a]]-e.d[f[b]];if(x<0||(x==0&&y<0))x=-x,y=-y;z.insert({x,y});}if(z.size()==6)AR.push_back({f[0],f[1],f[2],f[3]});}
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)W=max(W,(D)abs(e.c[i]-e.c[j]));W=max(W,1.);for(int i=0;i<5;i++)LF[i][0]=e.c[i],LF[i][1]=e.d[i],LF[i][2]=0,PT[i]=qc(e.c[i],e.d[i]);
    Four f0;for(int k=0;k<4;k++)f0.v[k]=AR[0][k];Crv cs[30];REP=false;crvof(f0,cs);REP=true;struct Cu{unsigned ey,elp[5];Crv C;vector<char>tm;unsigned long long g;};vector<Cu>X;
    vector<Tr> T0;for(int c=0;c<30;c++){NB=6;Crv C=cs[c];gensample(e.c,e.d,C.t,C.i,C.j,C.k,(L)W);bool dup=false;for(int b=0;b<c;b++)dup|=possSame(cs[b],C);if(dup||genprune())continue;
      Cu x;x.C=C;x.g=0;x.ey=0;for(int t=0;t<5;t++){x.elp[t]=0;for(int u=0;u<5;u++)if(t!=u&&gc[5][t]==gc[5][u])x.ey|=1u<<(5*t+u);for(int p=0;p<5;p++)for(int q=0;q<5;q++)if(p!=q&&gc[5][t]==gc[p][q])x.elp[t]|=1u<<(5*p+q);}NB=5;setF();for(size_t q=0;q<TR.size();q++){const int*w=TR[q].v;bool ok=true;for(int i=0;i<3;i++){for(int j=0;j<i;j++)if(gc[5][w[i]]==gc[5][w[j]])ok=false;for(int a=0;a<3;a++)for(int b=0;b<a;b++)if(gc[5][w[i]]==gc[w[a]][w[b]])ok=false;}if(ok)x.g|=1ull<<q;}X.push_back(x);}
    NB=5;setF();nd=0;{map<int,int>q;for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j){D2[i][j]=(PT[i]-PT[j])*(PT[i]-PT[j]);auto it=q.find(gc[i][j]);if(it==q.end()){q[gc[i][j]]=nd;LL[nd]=D2[i][j];dcl[i][j]=nd++;}else dcl[i][j]=it->second;}}
    vector<Crv> sc;{set<array<int,2>> z;for(int i=0;i<5;i++)for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(z.insert({i,gc[a][b]}).second){int*r=rep[gc[a][b]];sc.push_back({1,i,r[0],r[1]});}for(int a=0;a<5;a++)for(int b=a+1;b<5;b++){Crv c={0,a,b,0};bool d=false;for(auto&u:sc)d|=possSame(u,c);if(!d)sc.push_back(c);}}
    for(int i=0;i<5;i++)ECc[i]=e.c[i],ECd[i]=e.d[i];LINK=E_("LINK",1);FOOT=E_("FOOT",1);SHF=E_("SHF",1);SABF=E_("SABF",0);for(int i=0;i<5;i++){int n=0,f=i;for(int j=4;j>=0;j--)if(e.c[j]==e.c[i])n++,f=j;CLU[i]=coll?f+1:0;REPP[i]=f;}DEEP=E_("DEEP",1);for(int i=0;i<5;i++)for(int j=0;j<5;j++)L2S[i][j]=I((D)((e.d[i]-e.d[j])*(e.d[i]-e.d[j])));
    CX.clear();vector<array<Crv,2>> CP;{set<vector<L>> seen;for(size_t i=0;i<sc.size();i++)for(size_t j=0;j<i;j++){Cx o;if(!mkc(sc[i],sc[j],o))continue;bool dup=false;for(auto&q:CX)if((q.X*o.W-o.X*q.W).zero()&&(q.N0*o.W-o.N0*q.W).zero()){dup=true;break;}if(dup)continue;CX.push_back(o);CP.push_back({sc[i],sc[j]});}}
    // identities at crossings: triples of A good and fours of A satisfied: exact on every strip
    D t1=now();if(verb)printf("%s curves %zu special %zu crossings %zu fours %zu\n",e.nm.c_str(),X.size(),sc.size(),CX.size(),AR.size());
    D TT0a=E_("T0",.125),TT0b=E_("T0Z",.0625),TSTR=0,T2a=E_("T2",1),MONB=E_("MONB",1/16.),NPO=E_("NPO",2),TT0=TT0a,V0a=E_("V0",4),V0=V0a,V1a=E_("V1",4),V1=V1a,SN=E_("SN",1/16.);bool NEAR=getenv("NEAR");vector<M1> ND;vector<int> NS;int NN=E_("NN",4);int VMODE=0;   // 0: the whole graph; 4: FIXV, the places compatible with v; 5: only make the cells
       // nodes tau_0 > ... > tau_n=0 of the grid near the ends of a curve
    auto setS=[&](D a,D b){SA=a;SB=b;MON=NEAR&&(a==0||b<=MONB);MS0=MX0=b;MY0=1;TT0=MON?max(TT0b,TSTR):TT0a;ND.clear();NS.clear();if(NEAR&&b<=SN){if(MON){D T2=max(T2a,TSTR);if(T2<TT0/1.5){D q2=sqrt(b);if(!(T2>=V1*q2&&q2/V1>=V0*b)){puts("NODES");exit(1);}ND={{TT0,0},{T2,0},{V1,.5},{1/V1,.5},{V0,1},{0,1}};NS={(int)ceil(log2(TT0/T2)*NPO),NN,NN,NN,NN};}else ND={{TT0,0},{V1,.5},{1/V1,.5},{V0,1},{0,1}};D q=sqrt(b);if(!(TT0>=V1*q&&q/V1>=V0*b)){puts("NODES");exit(1);}}else{ND={{TT0,0},{V0,1},{0,1}};if(!(TT0>=V0*b)){puts("NODES");exit(1);}}}
      if(MON)for(int i=0;i<5;i++)for(int j=0;j<5;j++){MQ o;L p=e.c[i]-e.c[j],q=e.d[i]-e.d[j];o.b[0]=p*p;o.b[1]=2*p*q;o.b[2]=q*q;ML2[i][j]=o;}sI=I();sI.c=(a+b)/2;sI.g[0]=(b-a)/2;sI.l=a;sI.h=b;sI.fin();sI.cut(a,b);auto lin_=[&](L p,L q){return I((D)p)+I((D)q)*sI;};for(int i=0;i<5;i++)B[i]={lin_(e.c[i],e.d[i]),I(0)};for(int i=0;i<5;i++)for(int j=0;j<5;j++)L2[i][j]=i==j?I(0):sq(lin_(e.c[i]-e.c[j],e.d[i]-e.d[j]));};
    auto setal=[&](Itm&t){for(int i=0;i<5;i++){int r0=REPP[i];if(r0==i){t.al[i]=I(0);t.ma[i]=MQ();continue;}I df=I((D)(e.d[i]-e.d[r0]))*sI;t.al[i]=ind_(df*(B[i].x+B[r0].x-t.x*I(2)));   // t^2-r^2-2(t-r)x, t-r=s*(..)
        if(t.on){D g=e.d[i]-e.d[r0],p[3]={2.*e.c[i],(D)(e.d[i]+e.d[r0]),0};MQ o;for(int j=0;j<3;j++)o.b[j+1]=g*(p[j]-2*t.mx.b[j]);o.e=mi0(-2*g,-2*g,1)*t.mx.e;if(g>0)o.e=-(mi0(2*g,2*g,1)*t.mx.e);t.ma[i]=o;}}};
    int vIt=-1;int V4cr=-1,V4c=-1;Itm V4i;bool RAWV=false;vector<Itm> CRC;D t2f=0;vector<Itm> Zs;vector<vector<int>> KF;vector<char> bad;string info;
    // extra point h (item vh): setup XTb for the items vs, test XTe(i,j): no two different points in i and j together with h (triples {a,b,h})
    vector<I> dh;vector<PD> dhm;vector<unsigned> ok;bool base[10];int pa[10],pb[10],np=0,vh=0;auto distm=[&](int i,int j){int m=Zs.size();return mkpd(Zs[i%m],Zs[j%m],(i<m)==(j<m));};auto dist=[&](int i,int j){int m=Zs.size();const Itm&p=Zs[i%m],&q=Zs[j%m];return sq(p.x-q.x)+sq((i<m)==(j<m)?p.y-q.y:p.y+q.y);};
    auto XTb=[&](int v,const vector<int>&vs){int m=Zs.size(),n=2*m;vh=v;const Itm&H=Zs[v%m];
          dh.assign(n,I(0));dhm.assign(MON?n:0,PD());ok.assign(n,0);np=0;for(int a=0;a<5;a++)for(int b=a+1;b<5;b++){pa[np]=a;pb[np]=b;base[np]=!ovl(H,a,a,b)&&!ovl(H,b,a,b)&&!ovd(H,a,H,b);np++;}
          for(int i:vs){const Itm&z=Zs[i%m];dh[i]=dist(i,v);if(MON)dhm[i]=distm(i,v);bool mo=MON;auto oz=[&](const Itm&u,int t){return ov(dh[i],u.d[t])&&!(mo&&!pdt(dhm[i],&u==&z?dhm[i].y_:dhm[i].z_,u,t));};auto ol=[&](int p,int q){return ov(dh[i],L2[p][q])&&!(mo&&!pdl(dhm[i],z,H,p,q));};
            for(int k=0;k<10;k++)if(base[k]){int a=pa[k],b=pb[k];if(ovd(z,a,z,b)||oz(z,a)||oz(z,b)||ovl(z,a,a,b)||ovl(z,b,a,b)||ol(a,b)||ovd(z,a,H,a)||ovd(z,a,H,b)||ovd(z,b,H,a)||ovd(z,b,H,b)||oz(H,a)||oz(H,b))continue;ok[i]|=1u<<k;}}
    };
          auto XTe=[&](int i,int j)->bool{int m=Zs.size();const Itm&H=Zs[vh%m];unsigned q=ok[i]&ok[j];if(!q)return false;const Itm&z=Zs[i%m],&w=Zs[j%m];I e;PD em;bool he=false,mo=MON;if(ov(dh[i],dh[j])&&!(mo&&!pdp(dhm[i],dhm[j])))return false;
            auto od=[&](const Itm&u,int t,int g){return ov(u.d[t],dh[g])&&!(mo&&!pdv(dhm[g],u.md[t]));};auto oe=[&](const Itm&u,int t){return ov(e,u.d[t])&&!(mo&&!(&u==&H?pdv(em,u.md[t]):pdt(em,&u==&z?em.y_:em.z_,u,t)));};auto oh=[&](int g){return ov(e,dh[g])&&!(mo&&!pdp(em,dhm[g]));};auto ol=[&](int a,int b){return ov(e,L2[a][b])&&!(mo&&!pdl(em,z,w,a,b));};
            for(;q;q&=q-1){int k=__builtin_ctz(q),a=pa[k],b=pb[k];if(ovd(z,a,w,a)||ovd(z,b,w,b)||ovd(z,a,w,b)||ovd(z,b,w,a)||od(z,a,j)||od(z,b,j)||od(w,a,i)||od(w,b,i))continue;if(!he){e=dist(i,j);if(mo)em=distm(i,j);he=true;}
              if(SABX!=8&&(oe(z,a)||oe(z,b)||oe(w,a)||oe(w,b)||oh(i)||oh(j)||ol(a,b)||oe(H,a)||oe(H,b)))continue;return true;}return false;};
    struct Stt{vector<vector<array<D,2>>> ce;vector<char> cr,tl;bool lp=true;int nn=-1;};vector<char> TL,TL0;bool EXON=false;bool FREE=E_("FREE",0);int KT=E_("KT",15);int CMG=E_("CMG",0);long nx1=0,nx2=0;int XR=E_("XR",2);vector<vector<char>> TC;   // where S can still have points off l: cells of the common curves, crossings
    const int FIXV=E_("FIXV",0),FDEP=E_("FDEP",0);long nfix=0,ntask=0;Stt st0;st0.lp=LP0;st0.cr.assign(CX.size(),1);for(auto&x:X)st0.tl.push_back(!x.C.t);   // tl: far part (y>=W(1+UM)/(1-UM)) of a line, at most 6 points, treated as one vertex of weight 6
    auto bigc=[&](const Crv&C){return !C.t||e.c[C.j]!=e.c[C.k];};int ZM=E_("ZM",4),NZ=E_("NZ",8);D DZ=E_("DZ",1/16.),VZ=E_("VZ",16);vector<vector<D>> ZP(X.size());vector<M1> NDZ={{DZ,0},{VZ,1},{0,1}};
    if(NEAR&&ZM)for(size_t c=0;c<X.size();c++){const Crv&C=X[c].C;if(!C.t||e.c[C.j]==e.c[C.k])continue;map<D,int> cn;double r0=abs(e.c[C.j]-e.c[C.k]);for(auto&o:CX){if(!(o.N[C.i]-o.WL[dcl[C.j][C.k]]).zero())continue;int w=val(o.W);if(!o.X.n||val(o.X)<w){if(!o.X.n)cn[0]++;continue;}Z p=w<o.X.n?o.X.c[w]:0;if((64*p)%o.W.c[w])continue;cn[(D)(64*p/o.W.c[w])/64]++;}
      vector<pair<int,D>> v;for(auto&q:cn){double f=(q.first-e.c[C.i])/r0;if(q.second>=ZM&&fabs(f)<.93&&fabs(f)+DZ/r0<.95)v.push_back({-q.second,q.first});}sort(v.begin(),v.end());for(auto&q:v){bool far_=true;for(D x:ZP[c])far_&=fabs(x-q.second)>2.5*DZ;if(far_&&ZP[c].size()<4)ZP[c].push_back(q.second);}if(verb>1&&ZP[c].size()){printf("   zoom c%d(t1 %d|%d%d):",(int)c,C.i,C.j,C.k);for(D x:ZP[c])printf(" %g(%d)",x,cn[x]);puts("");}}
    bool ZK=false;double mshift=0;for(size_t c=0;c<X.size();c++)if(ZP[c].size())mshift=max(mshift,(double)(abs(e.d[X[c].C.i])+abs(e.d[X[c].C.j]-e.d[X[c].C.k])));
    auto nnk=[&]{return (int)ND.size()+(ZK?10:0)+100*(int)lrint(4096*TT0)+(NS.empty()?0:50*NS[0]*4096);};auto grid=[&](Stt&q){double u0=(1-TT0)/(1+TT0);q.ce.assign(X.size(),{});q.nn=nnk();int nn_=ND.size();auto sg_=[&](int j){return NS.empty()?NN:NS[j];};for(size_t c=0;c<X.size();c++){const Crv&C=X[c].C;bool nr=nn_&&bigc(C);D um=C.t?(nr?u0:1):UM,lo=nr?-u0:-1,h=(um-lo)/NC;vector<array<D,2>> gap;if(nr&&C.t){double c0=e.c[C.i],r0=abs(e.c[C.j]-e.c[C.k]);if(ZK&&ZP[c].size()&&MS0*(abs(e.d[C.i])+abs(e.d[C.j]-e.d[C.k]))>.19*DZ){puts("ZOOM SHIFT");exit(1);}for(size_t j=0;j<ZP[c].size()&&ZK;j++){auto U=[&](double x){double f=(x-c0)/r0;return f/(1+sqrt(1-f*f));};gap.push_back({U(ZP[c][j]-.8*DZ),U(ZP[c][j]+.8*DZ)});
            for(int sd=-1;sd<=1;sd+=2)for(int k=0;k<2;k++){int nn=k?NZ:NN;for(int i=0;i<nn;i++){D p=k+i/(D)nn,r_=k+(i+1)/(D)nn,o=100*(j+1);if(sd<0)q.ce[c].push_back({o-r_,o-p});else q.ce[c].push_back({o+p,o+r_});}}}}
        for(int i=0;i<NC;i++){D p=lo+i*h,r_=i==NC-1?um:lo+(i+1)*h;vector<array<D,2>> w={{p,r_}};for(auto&g:gap){vector<array<D,2>> w2;for(auto&v:w){if(v[1]<=g[0]||v[0]>=g[1]){w2.push_back(v);continue;}if(v[0]<g[0])w2.push_back({v[0],g[0]});if(v[1]>g[1])w2.push_back({g[1],v[1]});}w=w2;}for(auto&v:w)q.ce[c].push_back(v);}
        if(nr)for(int j=0;j+1<nn_;j++)for(int i=0;i<sg_(j);i++){D p=1+j+i/(D)sg_(j),r_=1+j+(i+1)/(D)sg_(j);q.ce[c].push_back({-r_,-p});if(C.t)q.ce[c].push_back({p,r_});}}};
    auto TAU=[&](D z)->M1{bool zm=z>50;D g=zm?fabs(z-100*floor(z/100+.5)):fabs(z)-1;const vector<M1>&NDq=zm?NDZ:ND;int j=min((int)g,(int)NDq.size()-2);D f=g-j;const M1&a=NDq[j],&b=NDq[j+1];if(b.c==0)return {f>=1?0:a.c*(1-f),a.k,a.q};if(f==0)return a;if(f==1)return b;return {pow(a.c,1-f)*pow(b.c,f),a.k*(1-f)+b.k*f,a.q*(1-f)+b.q*f};};
    // number of colours for a label K: order the points of S on the curve by abscissa (lines: height). |yt|=|zt'| is w_z=lambda*w_y+k; lambda>0: each point has at most ONE lower neighbour by this relation
    // (f increasing: f(x) and f^-1(x) lie on different sides of x), lambda<0: at most two. |yz|=|yt|, t on the circle (angle doubles), and |yz|=L_k (angle +- const): one. t not on the circle: at most four. Colours <= 1 + sum.
    auto ncolK=[&](int c,int K)->int{const Crv&C=X[c].C;int q=1;for(int t=0;t<5;t++)for(int u=t+1;u<5;u++)if(K>>pid[t][u]&1)q+=!C.t||sgn((PT[C.i]-PT[t])*(PT[C.i]-PT[u]))>0?1:2;
      for(int t=0;t<5;t++)if(K>>(10+t)&1)q+=C.t&&gc[C.i][t]==gc[C.j][C.k]?1:4;for(int i=0;i<10;i++)if(K>>(15+i)&1)q+=1;return q;};
    // cells of a big circle near its end e=c+sg*rho, VRT*s^.5 <= tau <= TT0: with w = distance (along l) from e, every relation of the label K is w_z = lambda*w_y*(1+-eps), or cannot hold there.
    // S has at most 20 points on the circle; if no product of an odd number <=19 of factors lambda_i^{+-1}(1+-eps) is 1, the relation graph on S has no odd cycle: 2 colours.
    const bool LINP=E_("LINP",1);const bool RATK=E_("RATK",1);const D VRT=E_("VRT",3.99);long nrat=0;long*rck_=rck_g;int SABR=E_("SABR",0);
    auto ratioK=[&](int c,int K,int sg)->bool{const Crv&C=X[c].C;D c0=e.c[C.i],c1=e.d[C.i],r0=e.c[C.j]-e.c[C.k],r1=e.d[C.j]-e.d[C.k];if(r0<0)r0=-r0,r1=-r1;if(r0==0||K>>15&1023)return false;D s0=MS0,T2_=TT0*TT0,e0=c0+sg*r0,e1=c1+sg*r1,rmin=r0-fabs(r1)*s0;if(rmin<r0/2)return false;vector<D> L;D em=0;
      for(int t=0;t<5;t++)for(int u=t+1;u<5;u++)if(K>>pid[t][u]&1){D a0=c0-e.c[t],a1=c1-e.d[t],b0=c0-e.c[u],b1=c1-e.d[u];if(a0==0||b0==0)return false;
          D p0=e0-e.c[t],p1=e1-e.d[t],q0=e0-e.c[u],q1=e1-e.d[u];if(p0*p0!=q0*q0)return false;D ka=fabs(2*(p0*p1-q0*q1))+s0*fabs(p1*p1-q1*q1);D am=min(fabs(a0)-s0*fabs(a1),fabs(b0)-s0*fabs(b1));if(am<=0)return false;
          D wm=2*rmin*VRT*VRT/(1+T2_);D sh=ka/(2*am*wm),er=s0*(fabs(a1)/fabs(a0)+fabs(b1)/fabs(b0))*1.1;if(sh>.3||er>.1)return false;if(a0*b0<0)continue;   // w_z=(a/b)w_y+shift with a/b<0: impossible for w>0 and |shift|<w
          if(a0==b0)return false;L.push_back(fabs(log(a0/b0)));em=max(em,(sh/(1-sh)+er/(1-er))*1.01);}
      for(int t=0;t<5;t++)if(K>>(10+t)&1){D p0=e0-e.c[t],p1=e1-e.d[t];if(p0!=0)return false;D A_=fabs(p1)/rmin,Bq=p1*p1/(4*rmin*rmin*VRT*VRT)*(1+VRT*VRT*s0);   // |yz|=|yt|, t at distance |p1|*s from e: theta_z=2 theta_y (1+-eta/2), or |theta_z|<=eta*theta_y, eta<=(A_+Bq)*s
          D eta=(A_+Bq)*s0*1.1;if(eta>.1||eta*sqrt(s0)>0&&(A_*s0*2*TT0/sqrt(s0)+p1*p1*s0/(rmin*rmin*VRT))*2>=VRT)return false;L.push_back(log(4.));em=max(em,(2.2*eta+T2_)*1.1);}
      if(SABR==2)for(D&x:L)x*=.97;if(SABR==1)em=0;
      if(getenv("RCHK")){auto R=[&]{return (QF)(rg()/4294967296.0);};for(int it=0;it<300;it++){QF s_=(QF)s0*powq(10,-6*R()),tmn=3.99Q*sqrtq(s_),tmx=TT0;if(tmn>=tmx)continue;QF ty=tmn*powq(tmx/tmn,R()),cc=c0+s_*c1,rr=r0+s_*r1,th=2*atanq(ty);auto P_=[&](int t){return e.c[t]+s_*(QF)e.d[t];};
          auto pos=[&](QF h,QF&x,QF&y){x=cc+sg*rr*cosq(h);y=rr*sinq(h);};QF yx,yy;pos(th,yx,yy);auto dt=[&](QF x,QF y,int t){return (x-P_(t))*(x-P_(t))+y*y;};vector<QF> zt;
          for(int t=0;t<5;t++)for(int u=0;u<5;u++)if(t!=u&&(K>>pid[t][u]&1)){QF q=dt(yx,yy,t),x=(q-rr*rr-P_(u)*P_(u)+cc*cc)/(2*(cc-P_(u)));QF cs=sg*(x-cc)/rr;if(cs<1&&cs>-1)zt.push_back(acosq(cs));}   // |zu|^2=rr^2+(cc-u)^2+2(x-cc)(cc-u)
          for(int t=0;t<5;t++)if(K>>(10+t)&1){QF q=sqrtq(dt(yx,yy,t))/(2*rr);if(q<1){QF a=2*asinq(q);zt.push_back(fabsq(th+a));zt.push_back(fabsq(th-a));}}
          for(QF h:zt){QF tz=tanq(h/2);if(tz<tmn||tz>tmx)continue;rck_[0]++;QF lr=fabsq(logq((1-cosq(h))/(1-cosq(th))));bool ok=false;for(D x:L)ok|=fabsq(lr-x)<=em+1e-15Q;if(!ok){if(rck_[1]++<3)printf("RATIO WRONG c%d K %x sg %d s %.3Lg tau_y %.4Lg tau_z %.4Lg log ratio %.9Lg em %.4g\n",c,K,sg,(LD)s_,(LD)ty,(LD)tz,(LD)lr,em);}}}}sort(L.begin(),L.end());vector<D> U;for(D x:L)if(U.empty()||x>U.back()+1e-9)U.push_back(x);if(U.size()>3)return false;while(U.size()<3)U.push_back(0);int n1=U[1]?19:0,n2=U[2]?19:0;
      for(int a=0;a<=19;a++)for(int b=-n1;b<=n1;b++)for(int d=-n2;d<=n2;d++)if(a+abs(b)+abs(d)<=19&&((a+b+d)&1)&&fabs(a*U[0]+b*U[1]+d*U[2])<=19*em+1e-6)return false;return true;};
    auto solve=[&](D a,D b,Stt&stt)->int{const bool M4=VMODE==4||VMODE==5;if(!M4){setS(a,b);ZK=NEAR&&ND.size()&&b*mshift<=.19*DZ&&VZ*b<=DZ;if(stt.nn!=nnk())grid(stt);}D t0_=now();Zs.clear();bad.assign(X.size(),0);int nx=0,ncell=0,nK=0,cost=5,nfree=0;vIt=-1;const bool VM=VMODE==4;if(M4&&V4cr>=0){vIt=0;Zs.push_back(CRC[V4cr]);}
      for(size_t h=0;h<CX.size();h++){if(!stt.cr[h])continue;if(M4){if((int)h!=V4cr)Zs.push_back(CRC[h]),nx++;continue;}Cx&o=CX[h];int sh=sgn(o.H);if(sh<0){stt.cr[h]=0;continue;}o.sw=sgn(o.W);if(!o.sw){puts("SW");exit(1);}
        unsigned long long eq=0,eqL[5];for(int i=0;i<5;i++)eqL[i]=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){if(!nz(o.N[i]-o.N[j]))eq|=1ull<<pid[i][j];}
        for(int i=0;i<5;i++){bool r[10];for(int k=0;k<nd;k++)r[k]=!nz(o.N[i]-o.WL[k]);for(int x=0;x<5;x++)for(int y=x+1;y<5;y++)if(r[dcl[x][y]])eqL[i]|=1ull<<pid[x][y];}
        bool al=true;for(size_t f=0;f<F.size()&&al;f++){if(eq&Fm[f])continue;bool ok=false;for(int q=0;q<4&&!ok;q++)if(eqL[F[f].v[q]]&Fm[f])ok=true;al=ok;}if(!al){stt.cr[h]=0;continue;}
        Itm t;t.cr=h;for(size_t q=0;q<TR.size();q++){bool ok=!(eq&TR[q].m);for(int i=0;i<3&&ok;i++)if(eqL[TR[q].v[i]]&TR[q].m)ok=false;if(ok)t.g|=1ull<<q;}
        int w=val(o.W);auto rat=[&](const Q&p,int k)->I{if(!p.n)return I(0);int m=min(val(p),k);if(m<k){I z;z.l=-1e140;z.h=1e140;z.r=1e140;return z;}return evq(p,k);};I iw=inv(evq(o.W,w));
        if(o.X.n&&val(o.X)<w){t.x=rat(o.X,w);t.y=t.x;t.y.l=0;for(int i=0;i<5;i++)t.d[i]=t.x,t.d[i].l=0;}else{t.x=rat(o.X,w)*iw;I hh=val(o.H)<2*w?rat(o.H,2*w):rat(o.H,2*w)*sq(iw);if(hh.h<=0)continue;t.y=sqr(hh);for(int i=0;i<5;i++){t.d[i]=rat(o.N[i],w)*iw;I q=sq(t.x-B[i].x)+hh;t.d[i].cut(max(q.l,0.),q.h);}}
        for(int q=0;q<5;q++)if(CLU[q]&&a==0){bool first=true;for(int i=0;i<q;i++)first&=CLU[i]!=CLU[q];if(!first||(o.N[q].n&&val(o.N[q])<w+2))continue;t.sc=CLU[q];Q px=o.X-PT[q]*o.W;t.xs=px.n?rat(px,w+1)*iw:I(0);I hh=rat(o.H,2*w+2)*sq(iw);if(hh.l<-1e130||hh.h<=0){t.sc=0;continue;}t.ys=sqr(hh);
          for(int i=0;i<5;i++)if(CLU[i]==t.sc){t.ds[i]=rat(o.N[i],w+2)*iw;if(t.ds[i].l<0&&t.ds[i].h>0)t.ds[i].cut(0,1e300);}}
        t.ey=0;for(int i=0;i<5;i++){t.el[i]=0;for(int j=0;j<5;j++)if(j!=i&&(eq>>pid[i][j]&1))t.ey|=1u<<(5*i+j);for(int k=0;k<nd;k++){if(!nz(o.N[i]-o.WL[k]))t.el[i]|=1u<<k;if((o.N[i]-o.WL[k]).zero())t.elc[i]|=1u<<k;}for(int j=0;j<5;j++)if(j!=i&&(o.N[i]-o.N[j]).zero())t.eyc|=1u<<(5*i+j);}
        if(MON){t.on=true;auto ser=[&](Q p)->MQ{MQ m;Z w0=o.W.c[w];{bool bg=false;for(int i=0;i<p.n;i++)bg|=p.c[i]>((Z)1<<44)||p.c[i]<-((Z)1<<44);if(bg){int k=val(p);I j=evq(p,k)*iw;m.e=mi0(j.l,j.h,k-w);return m;}for(int i=0;i<p.n;i++)p.c[i]*=64;}for(int j=0;j<3&&p.n&&val(p)>=w;j++){Z c=w+j<p.n?p.c[w+j]:0;if(c%w0)break;Z q=c/w0;if(q>((Z)1<<26)||q<-((Z)1<<26))break;Q p2;p2.n=max(p.n,o.W.n+j);for(int i=0;i<p2.n;i++)p2.c[i]=(i<p.n?p.c[i]:0)-(i>=j&&i-j<o.W.n?q*o.W.c[i-j]:0);bool big=false;for(int i=0;i<p2.n;i++)big|=p2.c[i]>((Z)1<<50)||p2.c[i]<-((Z)1<<50);if(big)break;m.b[j]=(D)q/64;p=qt(p2);}
            if(p.n){int k=val(p);I j=evq(p,k)*iw*I(1/64.);m.e=mi0(j.l,j.h,k-w);if(SABX==11)m.e=mi0(j.l,j.h,k-w+1);}return m;};
          t.mx=ser(o.X);for(int i=0;i<5;i++)t.md[i]=ser(o.N[i]);int kh=val(o.H);I hh=evq(o.H,kh)*sq(iw);if(hh.h<=0)continue;t.my=mi0(hh.l<=0?0:sqrt(hh.l)*(1-1e-15),sqrt(hh.h)*(1+1e-15),kh/2.-w);
          if(kh==2*w&&hh.l>0){Q w2=o.W*o.W;bool bg=false;for(const Q*q:{(const Q*)&w2,(const Q*)&o.H})for(int i=0;i<q->n;i++)bg|=q->c[i]>((Z)1<<44)||q->c[i]<-((Z)1<<44);if(!bg){Q p=o.H;Z w0=w2.c[2*w];for(int i=0;i<p.n;i++)p.c[i]*=64;I i2=sq(iw);for(int j=0;j<3&&p.n&&val(p)>=2*w;j++){Z c=2*w+j<p.n?p.c[2*w+j]:0;if(c%w0)break;Z q=c/w0;if(q>((Z)1<<26)||q<-((Z)1<<26))break;Q p2;p2.n=max(p.n,w2.n+j);if(p2.n>11)break;bool b2=false;for(int i=0;i<p2.n;i++){p2.c[i]=(i<p.n?p.c[i]:0)-(i>=j&&i-j<w2.n?q*w2.c[i-j]:0);b2|=p2.c[i]>((Z)1<<50)||p2.c[i]<-((Z)1<<50);}if(b2)break;t.m2.b[j]=(D)q/64;p=qt(p2);}
            if(p.n){int k=val(p);I j=evq(p,k)*i2*I(1/64.);t.m2.e=mi0(j.l,j.h,k-2*w);}t.on2=true;}}}
        if(SABX==3&&nx%7==0){nx++;continue;}CRC[h]=t;Zs.push_back(t);nx++;}
      for(size_t c=0;c<X.size();c++){Crv C=X[c].C;CEN=C.t?C.i:9;vector<Itm> ce;
        function<bool(D,D,int)> put=[&](D p,D q,int dep)->bool{Itm t;t.ua=p;t.ub=q;t.curve=c;t.g=X[c].g;bool zm=p>50,nr=!zm&&((p+q)/2>1||(p+q)/2<-1);I u;MI tm;D tb=0;D bc[2],br[2]={0,0};
          if(C.t){bc[0]=e.c[C.i];bc[1]=e.d[C.i];br[0]=e.c[C.j]-e.c[C.k];br[1]=e.d[C.j]-e.d[C.k];if(br[0]<0||(br[0]==0&&br[1]<0))br[0]=-br[0],br[1]=-br[1];}else{bc[0]=(e.c[C.i]+e.c[C.j])/2.;bc[1]=(e.d[C.i]+e.d[C.j])/2.;}
          if(nr){M1 lo=TAU(p>0?q:p),hi=TAU(p>0?p:q);lo.c*=1-1e-13;hi.c*=1+1e-13;tm={lo,hi};D tl=lo.c==0?0:lo.c*(lo.k==0&&lo.q==0?1:a==0?0:pow(a,lo.k))*(1-1e-13);tb=hi.c*(hi.k==0?1:pow(b,hi.k))*(1+1e-13);u.c=(tl+tb)/2;u.g[1]=(tb-tl)/2;u.l=tl;u.h=tb;u.fin();u.cut(tl,tb);}   // here u=tau: x=c+-rho(1-tau^2)/(1+tau^2) or y=W tau
          else{u.c=(p+q)/2;u.g[1]=(q-p)/2;u.l=p;u.h=q;u.fin();u.cut(p,q);}
          auto pol=[&](D x0,D x1){D z[2]={x0,x1};return polyMI(z,2);};
          if(zm){int j=(int)floor(p/100+.5)-1;D o=100*(j+1),x0=ZP[c][j];bool ps=(p+q)/2>o;M1 lo=TAU(ps?q:p),hi=TAU(ps?p:q);lo.c*=1-1e-13;hi.c*=1+1e-13;MI et={lo,hi};D tl=lo.c==0?0:lo.c*(lo.k==0?1:a==0?0:pow(a,lo.k))*(1-1e-13),th=hi.c*(hi.k==0?1:pow(b,hi.k))*(1+1e-13);I eI;eI.c=(tl+th)/2;eI.g[1]=(th-tl)/2;eI.l=tl;eI.h=th;eI.fin();eI.cut(tl,th);if(!ps){et=-et;eI=-eI;}
            I rho2=L2[C.j][C.k];t.x=I(x0)+eI;I r=t.x-B[C.i].x;I yy=rho2-sq(r);if(yy.l<=0){puts("ZOOM Y");exit(1);}t.y=sqr(yy);for(int i=0;i<5;i++){I w=B[C.i].x-B[i].x;t.d[i]=i==C.i?rho2:rho2+w*(r*I(2)+w);I q2=sq(t.x-B[i].x)+yy;t.d[i].cut(max(0.,q2.l),q2.h);}
            if(MON){t.on=t.on2=true;t.mx.b[0]=x0;t.mx.e=et;t.my=mi0(t.y.l,t.y.h,0);D g0=x0-bc[0],g1=-bc[1];t.m2.b[0]=br[0]*br[0]-g0*g0;t.m2.b[1]=2*(br[0]*br[1]-g0*g1);t.m2.b[2]=br[1]*br[1]-g1*g1;t.m2.e=pol(-2*g0,-2*g1)*et+(-msq(et));
              for(int i=0;i<5;i++){D f=bc[0]-e.c[i],h=bc[1]-e.d[i];t.md[i].b[0]=br[0]*br[0]+f*f+2*f*g0;t.md[i].b[1]=2*(br[0]*br[1]+f*h+f*g1+h*g0);t.md[i].b[2]=br[1]*br[1]+h*h+2*h*g1;t.md[i].e=pol(2*f,2*h)*et;}}}
          else if(nr&&C.t){I rho=B[C.j].x-B[C.k].x;if(rho.c<0)rho=-rho;if(rho.l<0)rho.cut(0,1e300);I dd=inv(I(1)+sq(u)),w=rho*(sq(u)*I(2))*dd;int sg=p>0?1:-1;I ee=sg>0?B[C.i].x+rho:B[C.i].x-rho;t.x=sg>0?ee-w:ee+w;t.y=rho*(u*I(2))*dd;if(t.y.l<0)t.y.cut(0,1e300);
            for(int i=0;i<5;i++){I cw=(B[C.i].x-B[i].x)*w*I(2);t.d[i]=i==C.i?L2[C.j][C.k]:sg>0?sq(ee-B[i].x)-cw:sq(ee-B[i].x)+cw;I q2=sq(t.x-B[i].x)+sq(t.y);t.d[i].cut(max(0.,q2.l),q2.h);}
            if(MON){t.on=true;MI R=pol(br[0],br[1]),mdd=mi0(1/(1+tb*tb)*(1-1e-15),1,0),mw=R*msq(tm)*mdd*mi0(2,2,0);D e0=bc[0]+sg*br[0],e1=bc[1]+sg*br[1];t.mx.b[0]=e0;t.mx.b[1]=e1;t.mx.e=sg>0?-mw:mw;t.my=R*tm*mdd*mi0(2,2,0);t.fk=1;t.fs=sg;t.fE[0]=e0;t.fE[1]=e1;t.fc[0]=bc[0];t.fc[1]=bc[1];t.fm=tm;
              for(int i=0;i<5;i++){D f=e0-e.c[i],g=e1-e.d[i];t.md[i].b[0]=f*f;t.md[i].b[1]=2*f*g;t.md[i].b[2]=g*g;t.md[i].e=pol(-2*sg*(bc[0]-e.c[i]),-2*sg*(bc[1]-e.d[i]))*mw;}}}
          else 
          if(C.t){I rho=B[C.j].x-B[C.k].x;if(rho.c<0)rho=-rho;if(rho.l<0)rho.cut(0,1e300);I dd=inv(I(1)+sq(u)),r=rho*(u*I(2))*dd;
            if(MON){t.on=true;MI R=pol(br[0],br[1]);I g=(u*I(2))*dd,y1=I(2)*dd-I(1);if(y1.l<0)y1.cut(0,1e300);MI mX=R*mi0(g.l,g.h,0);t.mx.b[0]=bc[0];t.mx.b[1]=bc[1];t.mx.e=mX;t.my=R*mi0(y1.l,y1.h,0);for(int i=0;i<5;i++){D f=bc[0]-e.c[i],h=bc[1]-e.d[i];t.md[i].b[0]=f*f+br[0]*br[0];t.md[i].b[1]=2*(f*h+br[0]*br[1]);t.md[i].b[2]=h*h+br[1]*br[1];t.md[i].e=pol(2*f,2*h)*mX;}}
            t.x=B[C.i].x+r;t.y=rho*(I(2)*dd-I(1));if(t.y.h<=0)return true;if(t.y.l<0)t.y.cut(0,1e300);for(int i=0;i<5;i++){I w=B[C.i].x-B[i].x;t.d[i]=i==C.i?L2[C.j][C.k]:L2[C.j][C.k]+w*(r*I(2)+w);I q2=sq(t.x-B[i].x)+sq(t.y);t.d[i].cut(max(0.,q2.l),q2.h);}
            if(a==0&&CLU[C.i]&&CLU[C.j]==CLU[C.k]){t.sc=CLU[C.i];int q=0;while(CLU[q]!=t.sc)q++;D rs=fabs((D)(e.d[C.j]-e.d[C.k]));I rr=I(rs)*(u*I(2))*dd;t.xs=I((D)(e.d[C.i]-e.d[q]))+rr;t.ys=I(rs)*(I(2)*dd-I(1));if(t.ys.l<0)t.ys.cut(0,1e300);for(int i=0;i<5;i++)if(CLU[i]==t.sc){I w((D)(e.d[C.i]-e.d[i]));t.ds[i]=i==C.i?I(rs*rs):I(rs*rs)+w*(rr*I(2)+w);if(t.ds[i].l<0)t.ds[i].cut(0,1e300);}}}
          else{t.x=(B[C.i].x+B[C.j].x)*I(.5);if(nr)t.y=I(W)*u;else{I m=I(1)-u;t.y=I(W)*(I(2)*inv(m)-I(1));}
            if(MON){t.on=true;MI yy=nr?mi0(W,W,0)*tm:mi0(max(0.,t.y.l),t.y.h,0);t.mx.b[0]=bc[0];t.mx.b[1]=bc[1];t.my=yy;if(nr){t.fk=2;t.fE[0]=bc[0];t.fE[1]=bc[1];t.fm=yy;}for(int i=0;i<5;i++){D f=bc[0]-e.c[i],g=bc[1]-e.d[i];t.md[i].b[0]=f*f;t.md[i].b[1]=2*f*g;t.md[i].b[2]=g*g;t.md[i].e=msq(yy);}}
            if(t.y.l<0)t.y.cut(0,1e300);for(int i=0;i<5;i++)t.d[i]=sq(t.x-B[i].x)+sq(t.y);}
          {bool al=true;for(auto&f:AR){bool may=false;for(int a=0;a<4&&!may;a++){for(int b=0;b<a&&!may;b++)may=ovd(t,f[a],t,f[b]);for(int b=0;b<4&&!may;b++)for(int k=0;k<b&&!may;k++)may=ovl(t,f[a],f[b],f[k]);}if(!may)al=false;}if(!al)return true;}
          if(t.sc){t.xs=ind_(t.xs);t.ys=ind_(t.ys);for(int i=0;i<5;i++)t.ds[i]=ind_(t.ds[i]);}t.x=ind_(t.x);t.y=ind_(t.y);for(int i=0;i<5;i++)t.d[i]=ind_(t.d[i]);
          t.ey=X[c].ey;for(int i=0;i<5;i++){t.el[i]=0;for(int p_=0;p_<5;p_++)for(int q_=0;q_<5;q_++)if(X[c].elp[i]>>(5*p_+q_)&1)t.el[i]|=1u<<dcl[p_][q_];t.elc[i]=t.el[i];}t.eyc=t.ey;setft(t);setal(t);if(RAWV){ce.push_back(t);return true;}
          if(incx(t,t,true,true,0)){ce.push_back(t);return true;}
          // bit 15+k: |yz|^2=L_k, same side, injective. relations: bit pid[t][t'] (|yt|=|zt'| or |yt'|=|zt|: one injective function of the abscissa), bit 10+t (|yz|=|yt| or |yz|=|zt|, same side: one function if t is on the circle, else two)
          for(int w=1;w<=MAXK;w++){if(w>1&&dep<(w==2?SPL2:SPL))break;static vector<unsigned> kw[6];if(kw[1].empty()){vector<unsigned> all;for(int i=0;i<25;i++){all.push_back(1u<<i);for(int j=0;j<i;j++){all.push_back(1u<<i|1u<<j);for(int k=0;k<j;k++)all.push_back(1u<<i|1u<<j|1u<<k);}}for(int q=1;q<6;q++)for(unsigned m:all){int p=__builtin_popcount(m);if(p<=q&&p+__builtin_popcount(m>>10&31)>=q)kw[q].push_back(m);}}
            if(w>MAXK)break;auto&ks=kw[w];bool any=false;
            for(unsigned m:ks){int wt=0;for(int i=0;i<10;i++)wt+=m>>i&1;for(int i=0;i<5;i++)if(m>>(10+i)&1)wt+=C.t&&gc[C.i][i]==gc[C.j][C.k]?1:2;for(int i=0;i<10;i++)if(m>>(15+i)&1)wt+=i<nd?1:99;if(wt!=w)continue;if(C.t){bool z=m>>(10+C.i)&1;for(int i=0;i<5;i++)if(i!=C.i&&(m>>pid[C.i][i]&1))z=true;if(z)continue;}
              if(incx(t,t,true,true,m)){Itm s=t;s.K=m;s.per=w;ce.push_back(s);any=true;if(w>2)break;}}
            if(any)return true;}
          if(dep>=SPL&&KT){CEN=C.t?C.i:9;int bw=99;Itm bs;vector<Itm> bsv;I ee=sq(t.x-t.x)+sq(t.y-t.y);for(unsigned long long g=t.g;g;g&=g-1){const int*v=TR[__builtin_ctzll(g)].v;unsigned m=0;auto PO=[&](int p,int q){if(!ovd(t,p,t,q))return false;if(t.el[p]&&!(t.el[p]&t.el[q]))return false;if(t.el[q]&&!(t.el[p]&t.el[q]))return false;return true;};
              MQ me;MQ dum_;if(t.on)me=mdist(t,t,true);for(int i=0;i<3;i++)for(int j=0;j<i;j++){int p=v[i],q=v[j];if(PO(p,q)||PO(q,p))m|=1u<<pid[p][q];if(ov(ee,L2[p][q])&&!(t.on&&!ovm(me,ML2[p][q])))m|=1u<<(15+dcl[p][q]);}for(int i=0;i<3;i++){int p=v[i];if(ov(ee,t.d[p])&&!(t.on&&!ovm(me,t.md[p])))m|=1u<<(10+p);}
              if(!m||(C.t&&(m>>(10+C.i)&1))||!incx(t,t,true,true,m))continue;for(int i=0;i<25;i++)if(m>>i&1&&incx(t,t,true,true,m&~(1u<<i)))m&=~(1u<<i);if(!m)continue;int wt=0;for(int i=0;i<10;i++)wt+=m>>i&1;for(int i=0;i<5;i++)if(m>>(10+i)&1)wt+=C.t&&gc[C.i][i]==gc[C.j][C.k]?1:2;for(int i=0;i<10;i++)if(m>>(15+i)&1)wt+=1;if(C.t){bool z=m>>(10+C.i)&1;for(int i=0;i<5;i++)if(i!=C.i&&(m>>pid[C.i][i]&1))z=true;if(z)continue;}
              if(wt<bw)bsv.clear(),bw=wt;if(wt==bw){bs=t;bs.K=m;bs.per=wt;bool du=false;for(auto&q:bsv)du|=q.K==(int)m;if(!du)bsv.push_back(bs);}}
            if(getenv("VC")&&atoi(getenv("VC"))>1)printf("  KSEL c%d %.3f %.3f weight %d labels %zu %x\n",(int)c,t.ua,t.ub,bw,bsv.size(),bs.K);if(2*bw+1<=KT){for(auto&q:bsv)ce.push_back(q);return true;}}
          if(dep>=SPL){if(getenv("VC")){printf("  BAD c%d t%d centre %d x %.5f y %.5f+-%.2g d",(int)c,C.t,C.i,t.x.c,t.y.c,(t.y.h-t.y.l)/2);for(int i=0;i<5;i++)printf(" [%.5g,%.5g]",t.d[i].l,t.d[i].h);for(size_t k=0;k<TR.size();k++)if(t.g>>k&1)printf(" %d%d%d",TR[k].v[0],TR[k].v[1],TR[k].v[2]);printf(" B");for(int i=0;i<5;i++)printf(" %.4g",B[i].x.c);puts("");DBG=true;incx(t,t,true,true,0);DBG=false;}if(FREE){int na=0;for(int i=0;i<5;i++){if(C.t)na+=i!=C.i&&gc[C.i][i]==gc[C.j][C.k];else na+=i!=C.i&&i!=C.j&&gc[C.i][i]==gc[C.j][i];}Itm s_=t;s_.free=(C.t?20:6)-na;s_.fr0=1;if(SABX==9)s_.free=0;ce.push_back(s_);nfree++;return true;}return false;}D h=(p+q)/2;return put(p,h,dep+1)&&put(h,q,dep+1);};
        if(VMODE==5){RAWV=true;for(auto&q:stt.ce[c])put(q[0],q[1],99);RAWV=false;for(auto&t:ce)Zs.push_back(t);continue;}
        if(VMODE==4&&V4cr<0&&(int)c==V4c){vIt=Zs.size();Zs.push_back(V4i);}
        if(!C.t&&stt.lp){cost+=6;bad[c]=1;continue;}   // first rounds: whole lines are paid
        
        if(stt.ce[c].empty())continue;bool ok=true;for(auto&q:stt.ce[c]){if(!ok)break;ok=put(q[0],q[1],0);}
        if(!ok){bad[c]=1;cost+=C.t?20:6;continue;}
        if(RATK&&MON&&C.t)for(auto&t:ce)if(t.K&&t.per>=2&&!t.free&&fabs((t.ua+t.ub)/2)>1&&t.ua<50){int sg=t.ua>0?1:-1;M1 lo=TAU(sg>0?t.ub:t.ua);if(lo.c>0&&lo.k<=.5&&lo.q<=.5&&lo.c*(1-1e-12)>=VRT*msp(.5-lo.k,.5-lo.q)&&ratioK(c,t.K,sg)){t.K|=1<<29;t.per=1;nrat++;}}
        // cells with several possible relations: choose the relation that serves most cells of the curve
        map<pair<D,D>,vector<Itm>>grp;for(auto&t:ce)grp[{t.ua,t.ub}].push_back(t);vector<vector<Itm>>gs;for(auto&g:grp)gs.push_back(g.second);vector<char>dn_(gs.size(),0);
        for(size_t i=0;i<gs.size();i++)if(gs[i][0].K==0){Zs.push_back(gs[i][0]);dn_[i]=1;ncell++;}
        while(1){map<int,int>cn;for(size_t i=0;i<gs.size();i++)if(!dn_[i])for(auto&t:gs[i])cn[t.K]++;if(cn.empty())break;int bk=0,bn=0;for(auto&z:cn)if(z.second>bn)bn=z.second,bk=z.first;
          for(size_t i=0;i<gs.size();i++)if(!dn_[i])for(auto&t:gs[i])if(t.K==bk){dn_[i]=1;int nq=SABX==5?1:t.per==1?2:ncolK(c,t.K);for(int q=0;q<nq;q++){Itm s=t;s.col=q;Zs.push_back(s);nK++;}break;}}}
      if(VMODE==5)return 0;
      int m0_=0;int cost0=cost+(VM?1:0);TL.assign(X.size(),0);for(size_t c=0;c<X.size();c++)if(!X[c].C.t&&!bad[c]&&stt.tl[c])TL[c]=1,cost+=6;
      { // h far on the line c, z a signed item: |zh|^2-|h t|^2 = (x-m)^2-(t-m)^2+y^2-2 Y y ; everything else is far from |h.|
        int m=Zs.size();m0_=m;TC.assign(X.size(),vector<char>());for(size_t c=0;c<X.size();c++)if(TL[c]){TC[c].assign(2*m,1);I mm_=(B[X[c].C.i].x+B[X[c].C.j].x)*I(.5);I q;D Y0=W*(1+UM)/(1-UM)*(1-1e-12),qm=1/Y0;q.c=q.r=qm/2*(1+1e-15);q.fin();q.cut(0,qm*(1+1e-14));
          for(int i=0;i<m;i++){const Itm&z=Zs[i];bool okk=z.y.h<Y0;D lo=(Y0-z.y.h)*(Y0-z.y.h)*(1-1e-12);okk&=lo>W*W*1.000001;if(!getenv("SABW"))for(int t=0;t<5;t++)for(int u=0;u<t;u++)okk&=L2[t][u].h*1.000001<lo;for(int t=0;t<5;t++)okk&=z.d[t].h<lo;if(!okk)continue;bool nzt[2][5];for(int t=0;t<5;t++){I a=sq(z.x-mm_)-sq(B[t].x-mm_)+sq(z.y);I f=q*a;nzt[0][t]=!ov(z.y*I(2),f);nzt[1][t]=!ov(-(z.y*I(2)),f);}
            unsigned long long g=z.g&X[c].g;for(;g;g&=g-1){const int*w=TR[__builtin_ctzll(g)].v;for(int sd=0;sd<2;sd++)if((nzt[sd][w[0]]&&nzt[sd][w[1]]&&nzt[sd][w[2]])||SABX==7)TC[c][i+(SABX==15?1-sd:sd)*m]=0;}}}}
      if(VM&&vIt>=0)for(size_t c=0;c<X.size();c++)if(TL[c]&&!TC[c][vIt]&&!TC[c][vIt+m0_])TL[c]=0,cost-=6;   // far part of a line that cannot be in S together with v
      // conflict graph on signed items
      if(verb>1)printf("      items %zu t %.2f\n",Zs.size(),now()-t0_);int m=Zs.size(),n=2*m;for(auto&t:Zs){if(t.curve>=0){t.ey=X[t.curve].ey;for(int i=0;i<5;i++){t.el[i]=0;for(int p=0;p<5;p++)for(int q=0;q<5;q++)if(X[t.curve].elp[i]>>(5*p+q)&1)t.el[i]|=1u<<dcl[p][q];t.elc[i]=t.el[i];}t.eyc=t.ey;}setft(t);setal(t);if(!M4&&t.cr>=0)CRC[t.cr]=t;}
      if(n>BSN){char bf[99];snprintf(bf,99,"items %d",n);info=bf;return 9999;}G.assign(n,BS());
      vector<char> nbv(m,1);if(VM){if(vIt<0){puts("no v");exit(1);}nbv.assign(m,0);const Itm&y=Zs[vIt];for(int j=0;j<m;j++){const Itm&z=Zs[j];bool scu=y.curve>=0&&y.curve==z.curve;CEN=scu?(X[y.curve].C.t?X[y.curve].C.i:9):9;nbv[j]=!incx(y,z,true,false,0)||!incx(y,z,false,false,0);}nbv[vIt]=1;}
      vector<int> rp(m);{map<tuple<int,D,D,int>,int> fi;for(int i=0;i<m;i++){auto&t=Zs[i];if(t.curve<0||!t.K||i==vIt){rp[i]=i;continue;}rp[i]=fi.insert({{t.curve,t.ua,t.ub,t.K},i}).first->second;}}   // colour copies of one cell: same neighbours outside their own curve+label
      for(int i=0;i<m;i++)for(int j=0;j<=i;j++)if(nbv[i]&&nbv[j]){ {int a=rp[i],b_=rp[j];if((a!=i||b_!=j)&&!(Zs[i].curve>=0&&Zs[i].curve==Zs[j].curve&&Zs[i].K&&Zs[i].K==Zs[j].K)){if(G[a][b_])G[i].set(j),G[j].set(i),G[i+m].set(j+m),G[j+m].set(i+m);if(G[a][b_+m])G[i].set(j+m),G[j+m].set(i),G[i+m].set(j),G[j].set(i+m);continue;}}const Itm&y=Zs[i],&z=Zs[j];bool scu=y.curve>=0&&y.curve==z.curve;CEN=scu?(X[y.curve].C.t?X[y.curve].C.i:9):9;unsigned ign=scu&&y.K&&y.K==z.K&&y.col==z.col?y.K&~(1<<29):0;
        if(i!=j&&!incx(y,z,true,false,ign))G[i].set(j),G[j].set(i),G[i+m].set(j+m),G[j+m].set(i+m);if(!incx(y,z,false,false,ign>>10?0:ign))G[i].set(j+m),G[j+m].set(i),G[i+m].set(j),G[j].set(i+m);}
      for(int i=0;i<m;i++)if(Zs[i].free&&SABX!=9)G[i].set(i),G[i+m].set(i+m);   // a cell that is not resolved may hold many points: its curve is always paid (capcol)
      BS VN_;if(VM){ // v is in S: only its neighbours, and couples that no triple {a,b,v} excludes
        if(vIt<0){puts("no v");exit(1);}cost+=1;VN_=G[vIt];VNs=VN_;TLs=TL;vector<int> vs;for(int i=0;i<n;i++)if(VN_[i])vs.push_back(i);XTb(vIt,vs);for(int i=0;i<n;i++)if(VN_[i])G[i]&=VN_;else G[i].reset();
        for(size_t i=0;i<vs.size();i++)for(size_t j=0;j<i;j++)if(G[vs[i]][vs[j]]&&XTe(vs[i],vs[j]))G[vs[i]].reset(vs[j]),G[vs[j]].reset(vs[i]);if(getenv("NVD")){map<string,array<int,3>> gr;for(int i=0;i<n;i++){const Itm&t=Zs[i%m];D z=(t.ua+t.ub)/2;char bf[100];snprintf(bf,100,"%s %s",t.cr>=0?"cross":fabs(z)<=1?"mac":fabs(z)>50?"zoom":("n"+to_string((int)fabs(z)-1)).c_str(),t.cr>=0?(t.my.h.k==0?"s0":"s+"):"");auto&q=gr[bf];q[0]++;q[1]+=VN_[i];if(VN_[i])q[2]+=G[i].count();}for(auto&g:gr)printf("    N(v): %-12s %d of %d, mean degree %d\n",g.first.c_str(),g.second[1],g.second[0],g.second[2]/max(1,g.second[1]));}
        if(verb>1)printf("      N(v) %zu t %.2f\n",vs.size(),now()-t0_);}
      int frc=0;{set<int>q;for(int i=0;i<m;i++){auto&t=Zs[i];if(t.free&&(!VM||VN_[i]||VN_[i+m])&&q.insert(t.curve).second)frc+=t.free;}}
      vector<int>o,dg(n);for(int i=0;i<n;i++)if(!Zs[i%m].free&&(!VM||VN_[i]))o.push_back(i);for(int i=0;i<n;i++)dg[i]=G[i].count();stable_sort(o.begin(),o.end(),[&](int x,int y){return dg[x]>dg[y];});int best=9999,since=0;mt19937 r2(1);
      for(int rd=0;rd<RM&&since<RM/3&&!(ELIM&&cost+best>CAP+8&&rd>=3);rd++){vector<BS>K;vector<vector<int>>M;for(int i:o){size_t k=0;for(;k<K.size();k++)if((K[k]&G[i]).none())break;if(k==K.size())K.push_back(BS()),M.push_back({});K[k].set(i);M[k].push_back(i);}
        if((int)K.size()+frc<best)best=K.size()+frc,since=0,KF=M;else since++;if(cost+best<=CAP||best+cost>CAP*2)break;int w=rd%3;if(w==0)reverse(M.begin(),M.end());else if(w==1)shuffle(M.begin(),M.end(),r2);else stable_sort(M.begin(),M.end(),[](const vector<int>&x,const vector<int>&y){return x.size()>y.size();});o.clear();for(auto&q:M)for(int i:q)o.push_back(i);}
      if(verb>1)printf("      graph+colours t %.2f\n",now()-t0_);
      TL0=TL;int left_=n;LL0=0;if(verb>1)printf("      ratio cells %ld\n",nrat);if(cost+best>CAP&&ELIM&&best<9999){ // S\A (without the paid lines and circles) is a clique of G. If v is in S then S lies in v and its neighbours: colour these; if few enough, v is not in S. Repeat with the vertices left.
                static vector<BS> ONC;vector<int> capc(X.size());ONC.assign(X.size(),BS());for(size_t c=0;c<X.size();c++){const Crv&C=X[c].C;int na=0;for(int t=0;t<5;t++){if(C.t)na+=t!=C.i&&gc[C.i][t]==gc[C.j][C.k];else na+=t!=C.i&&t!=C.j&&gc[C.i][t]==gc[C.j][t];}capc[c]=(C.t?20:6)-na+(SABX==10?-12:0);if(bad[c])continue;
          for(int i=0;i<m;i++){const Itm&t=Zs[i];bool on=t.curve==(int)c;if(t.cr>=0){const Cx&o=CX[t.cr];on=C.t?(o.N[C.i]-o.WL[dcl[C.j][C.k]]).zero():(o.N[C.i]-o.N[C.j]).zero();}if(on)ONC[c].set(i),ONC[c].set(i+m);}}

        BS A;auto elim=[&](int cp,bool tails,const BS*A0=nullptr)->int{   // A: the vertices left, at the beginning all (or A0)
          if(SABX==13&&VM)cp+=12;vector<int> tl;if(tails)for(size_t c=0;c<X.size();c++)if(TL[c])tl.push_back(c);A=BS();for(int i=0;i<n;i++)if(A0?(*A0)[i]:!VM||VN_[i])A.set(i);vector<int> co(n,0);int left_=n;for(size_t k=0;k<KF.size();k++)for(int i:KF[k])co[i]=k;vector<int> od(n);iota(od.begin(),od.end(),0);
        static vector<BS> cls;auto colr=[&](const BS&N,int goal,int tries)->int{int cnt=N.count();if(cnt<=goal)return cnt;vector<int> vs;vs.reserve(cnt);for(int i=N._Find_first();i<BSN;i=N._Find_next(i))vs.push_back(i);
          {static vector<int> st;static int stamp=0;if(st.size()<BSN+1)st.assign(BSN+1,0);stamp++;int q=0;for(int i:vs)if(st[co[i]]!=stamp)st[co[i]]=stamp,q++;if(q<=goal)return q;}
          vector<pair<int,int>> d;for(int i:vs)d.push_back({-(int)(G[i]&N).count(),i});stable_sort(d.begin(),d.end());for(size_t i=0;i<vs.size();i++)vs[i]=d[i].second;int bst=9999;
          for(int rd=0;rd<tries;rd++){vector<vector<int>>M;cls.clear();for(int i:vs){size_t k=0;for(;k<cls.size();k++)if((cls[k]&G[i]).none())break;if(k==cls.size())cls.push_back(BS()),M.push_back({});cls[k].set(i);M[k].push_back(i);}
            bst=min(bst,(int)cls.size());if(bst<=goal||bst>goal+12)return bst;if(rd%2)shuffle(M.begin(),M.end(),r2);else reverse(M.begin(),M.end());vs.clear();for(auto&q:M)for(int i:q)vs.push_back(i);}return bst;};
        // circles about points of A carry at most 20 points of S, lines at most 6: pay a curve instead of colouring its items (cells of the curve and crossings on it)
        static vector<BS> FRC;FRC.assign(X.size(),BS());vector<int> frl;for(int i=0;i<m;i++)if(Zs[i].free){int c=Zs[i].curve;if(!FRC[c].any())frl.push_back(c);FRC[c].set(i);FRC[c].set(i+m);}
        auto capcol=[&](const BS&N0,int goal0,const function<int(const BS&,int)>&f)->int{BS N=N0;int goal=goal0,pre=0;for(int c:frl)if((N&FRC[c]).any())pre+=capc[c],N&=~ONC[c];goal-=pre;if(goal<0)return goal0+1;
          // candidates: N, and N with some curves paid; estimate = number of colours of the global colouring; f only for the best three
          auto qe=[&](const BS&U)->int{static vector<int> st;static int stamp=0;if(st.size()<BSN+1)st.assign(BSN+1,0);stamp++;int q=0;for(int i=U._Find_first();i<n;i=U._Find_next(i))if(st[co[i]]!=stamp)st[co[i]]=stamp,q++;return q;};
          struct Cd{BS M;int paid,est;};static vector<Cd> cd;cd.clear();cd.push_back({N,0,qe(N)});if(cd[0].est<=goal)return cd[0].est+pre;if(!getenv("NOCAP")){vector<pair<int,int>> d;for(size_t c=0;c<X.size();c++){BS U=N&ONC[c];int q=U.count();if(q>capc[c])d.push_back({capc[c]-qe(U),(int)c});}sort(d.begin(),d.end());BS M=N;int paid=0;
            for(auto&q:d){int c=q.second;BS U=M&ONC[c];if((int)U.count()<=capc[c]||qe(U)<=capc[c]+CMG)continue;M&=~ONC[c];paid+=capc[c];if(paid>goal)break;int es=qe(M)+paid;if(es<=goal)return es+pre;cd.push_back({M,paid,es});}}
          vector<pair<int,int>> od2;for(size_t i=0;i<cd.size();i++)od2.push_back({cd[i].est,-(int)i});sort(od2.begin(),od2.end());int c0=9999;for(size_t i=0;i<od2.size()&&i<3;i++){BS M=cd[-od2[i].second].M;int pd=cd[-od2[i].second].paid;if(od2[i].first>2.2*goal+20)break;int x=f(M,goal-pd)+pd;c0=min(c0,x);if(x<=goal)break;}return c0+pre;};
        // the same with the vertex v as an extra point of S: triples {a,b,v}, a,b in A (Lemma 4); no free cells in N (capcol has paid them)
        auto colrX=[&](int v,const BS&N,int goal)->int{static vector<int> vs;vs.clear();for(int i=N._Find_first();i<BSN;i=N._Find_next(i))vs.push_back(i);if((int)vs.size()<=goal)return vs.size();
          XTb(v,vs);auto&extra=XTe;
          vector<pair<int,int>> d;for(int i:vs)d.push_back({-(int)(G[i]&N).count(),i});stable_sort(d.begin(),d.end());cls.clear();
          for(auto&q:d){int i=q.second;size_t k=0;for(;k<cls.size();k++){BS c=cls[k]&G[i];bool g=true;for(int j=c._Find_first();j<BSN&&g;j=c._Find_next(j))g=extra(i,j);if(g)break;}if(k==cls.size()){cls.push_back(BS());if((int)cls.size()>goal)return cls.size();}cls[k].set(i);}return cls.size();};
        left_=n;for(int ps=0;ps<PS;ps++){int rem=0;vector<pair<int,int>> d;for(int i=0;i<(VM?n:m);i++)if(A[i])d.push_back({(int)(G[i]&A).count(),i});sort(d.begin(),d.end());int fails=0;for(auto&q:d){int v=q.second;if(!A[v])continue;BS N=G[v]&A;int bud=cp-cost0;for(int l:tl)if(TC[l][v]||TC[l][(v+m)%n]){bud-=6;if(LINP)N&=~ONC[l];}int c=bud<1?9999:capcol(N,bud-1,[&](const BS&M,int g){return colr(M,g,2);});if(c>bud-1&&bud>1&&EXON){c=capcol(N,bud-1,[&](const BS&M,int g){return colrX(v,M,g);});nx1++;nx2+=c<=bud-1;}if(c<=bud-(SABX==6?-5:1)){A.reset(v);if(!VM)A.reset(v+m);rem++;fails=0;}else if(++fails>FA)break;}
          // far part of the line l: a far point h above l (sd=0) or below (sd=1). TC[l][i]: item i goes with h above, TC[l][(i+m)%n]: with h below. Without v the graph is symmetric and sd=0 is enough; with v fixed above l both sides need their own bound.
          for(size_t z=0;z<tl.size();z++){int l=tl[z];const int bud=cp-cost0-6*(int)tl.size();bool gone=true;for(int sd=0;sd<(VM&&SABX!=14?2:1)&&gone;sd++){if(VM&&SABX!=14&&!TC[l][vIt+sd*m])continue;   // h and v exclude each other
              BS N;for(int i=0;i<n;i++)if(A[i]&&TC[l][(i+sd*m)%n])N.set(i);if(LINP)for(int q:tl)N&=~ONC[q];int cn=capcol(N,bud,[&](const BS&M,int g){return colr(M,g,2);});if(verb>2)printf("      tail %d side %d colours %d bud %d items %zu\n",l,sd,cn,bud,N.count());gone=cn<=bud;}
            if(gone){TL[l]=0;stt.tl[l]=0;tl.erase(tl.begin()+z);z--;rem+=50;}}
          left_=A.count();if(verb>1)printf("    pass %d removed %d left %d tails %zu t %.2f\n",ps,2*rem,left_,tl.size(),now()-t0_);if(!left_&&tl.empty())break;int bud=cp-cost0-6*(int)tl.size();{BS AL=A;if(LINP)for(int q:tl)AL&=~ONC[q];int cz=capcol(AL,bud,[&](const BS&M,int g){return colr(M,g,4);});if(verb>1)printf("      capped bound %d budget %d\n",cz,bud);if(cz<=bud){left_=0;break;}}if(rem<left_/40+1)break;}
        return left_?left_:tl.empty()||cost0+6*(int)tl.size()<=cp?0:1;};
        if(CHK&&!(SABX==7)&&(!VM||getenv("CHKV"))){ // test: a clique with one point more than the bound allows must survive, in the whole graph and (CHKV) inside N(v)
          for(int tr=0;tr<3;tr++){BS N;for(int i=0;i<n;i++)if(!VM||VN_[i])N.set(i);if(N.none())break;vector<int> cq,cn_(X.size(),0);if(tr){ // first fill one curve up to its cap
              int bc=-1,bq=0;for(size_t c=0;c<X.size();c++){int q=ONC[c].count();if(ONC[c].any()){bool hf=false;for(int i=0;i<m&&!hf;i++)hf=Zs[i].fr0&&Zs[i].curve==(int)c;if(hf)q+=100000;}if(q>bq&&(tr==1||r2()%2))bq=q,bc=c;}if(bc>=0){BS U=ONC[bc];while(U.any()&&cn_[bc]<capc[bc]+(SABX==10?12:0)){int b1=-1,b2=-1;for(int i=U._Find_first();i<n;i=U._Find_next(i)){int q=(G[i]&U).count();if(q>b2)b2=q,b1=i;}cq.push_back(b1);bool fr_=Zs[b1%m].fr0,uw=fr_;U&=G[b1];N&=G[b1];if(fr_)U.set(b1),N.set(b1);for(size_t c=0;c<X.size();c++)if(ONC[c][b1]&&++cn_[c]>=capc[c]+(SABX==10?12:0))N&=~ONC[c],U&=~ONC[c];}N&=~ONC[bc];}}
            while(N.any()){int bi=-1,bc=-1;for(int z=0;z<40;z++){int i=N._Find_next(r2()%n);if(i>=BSN)i=N._Find_first();int c=(G[i]&N).count();if(c>bc)bc=c,bi=i;}cq.push_back(bi);N&=G[bi];if(Zs[bi%m].fr0)N.set(bi);for(size_t c=0;c<X.size();c++)if(ONC[c][bi]&&++cn_[c]>=capc[c]+(SABX==10?12:0))N&=~ONC[c];}
            int lf_=elim(cost0+(int)cq.size()-1,false);(VM?ckv_[0]:ck_[4])++;bool ok=lf_!=0;for(int i:cq)ok&=A[i];if(!ok)(VM?ckv_[1]:ck_[5])++;}}
#ifdef TEST
#include "../tests/farcliques.h"
#endif
        left_=elim(CAP,true);for(size_t c=0;c<X.size();c++)if(!bad[c])stt.ce[c].clear();
        set<pair<int,pair<D,D>>> sn;for(int i=0;i<m;i++){const Itm&t=Zs[i];if(t.cr>=0){if(!A[i]&&!A[i+m])stt.cr[t.cr]=0;}else if((A[i]||A[i+m])&&i!=vIt&&sn.insert({t.curve,{t.ua,t.ub}}).second)stt.ce[t.curve].push_back({t.ua,t.ub});}
        if(!left_)best=min(best,CAP-cost);LL0=left_;}
      char bf[200];int nb=0;for(size_t c=0;c<X.size();c++)nb+=bad[c]&&X[c].C.t;snprintf(bf,200,"rat %ld total %d cost %d badcircles %d crossings %d cells %d relcells %d left %d free %d",nrat,cost+best,cost,nb,nx,ncell,nK,LL0,nfree);info=bf;return cost+best;};
#ifdef TEST
#include "../tests/pairs.h"
#include "../tests/partners.h"
#else
    auto check=[](D,D){};
#endif
#include "fixv.h"
    vector<array<D,2>> st=SL[e.nm];
    for(auto&s:st){char id[120];snprintf(id,120,"%s %.17g %.17g",e.nm.c_str(),s[0],s[1]);V1=NEAR&&s[1]<=1/512.?max(V1a,E_("V1Z",4)):NEAR&&s[1]<=1/256.?max(V1a,E_("V1Y",3)):V1a;V0=s[1]>1/64.?min(V0a,2.):V0a;TSTR=NEAR&&s[1]<=SN?V1*sqrt(s[1])*(1+1e-12):0;if(!getenv("SABW")){W=1;for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(D s_:{s[0],s[1]})W=max(W,fabs((D)(e.c[i]-e.c[j])+s_*(D)(e.d[i]-e.d[j])));W=ceil(W*64)/64;}D t2=now();nfix=0;ntask=0;int nb=0,left=0;string lf;
      function<void(D,D,int,Stt)> go=[&](D a,D b,int dep,Stt stt){if(left>(int)E_("ML",1))return;if(now()-t2>UTL){left+=99;lf+=" TIMELIMIT";return;}nb++;int r=9999,pl=1<<30;bool z0=NEAR&&a==0;const int DP0=E_("DP0",1);int XRl=z0||(NEAR&&b<=SN)?0:XR,LPRl=z0?5:LPR,RRl=z0?(int)E_("RRZ",2):RR;Stt stC=stt,stF=stt;int lF=1<<30;CRC.assign(CX.size(),Itm());for(int rr=0;rr<=RRl;rr++){if(rr){size_t nc=0;for(size_t qi=0;qi<stt.ce.size();qi++){auto&q=stt.ce[qi];if(stt.lp&&!X[qi].C.t)continue;vector<array<D,2>> w;for(auto&z:q){D h=(z[0]+z[1])/2;w.push_back({z[0],h});w.push_back({h,z[1]});}nc+=w.size();q=w;}if(nc>3400)break;}LL0=0;EXON=rr>=XRl;r=solve(a,b,stt);if(CHK&&r<9999&&!rr&&!dep)check(a,b);if(r<9999&&rr==0)stC=stt;if(r<9999&&r>CAP&&LL0&&LL0<lF)stF=stt,lF=LL0;if(r<=CAP||r==9999||LL0==0)break;if(rr==0&&LL0>BL&&dep<DPB)break;if(now()-t2>UTL)break;if(verb>1)printf("   round %d (extra point %ld/%ld) %s t %.2f\n",rr,nx2,nx1,info.c_str(),now()-t2),fflush(stdout);if(verb>2&&!stt.lp){for(size_t c=0;c<X.size();c++)if(stt.ce[c].size()){printf("     c%zu t%d %d%d%d:",c,X[c].C.t,X[c].C.i,X[c].C.j,X[c].C.k);D l=-9,h=-9;for(auto&q:stt.ce[c]){if(q[0]!=h){if(l>-9)printf(" [%.4f,%.4f]",l,h);l=q[0];}h=q[1];}printf(" [%.4f,%.4f]\n",l,h);}}if(stt.lp){if(rr>=LPRl||(LPRl==1&&LL0>400)||LL0<150)stt.lp=false;pl=1<<30;continue;}if(rr>2&&LL0>1.6*pl)break;pl=LL0;}
        if(verb){printf("  [%.8g,%.8g] %s t %.2f\n",a,b,info.c_str(),now()-t2);fflush(stdout);}if(r<=CAP)return;
        if(FIXV&&lF<FIXV&&dep>=FDEP){t2f=t2;int q=fixloop(a,b,stF);if(q==0){nfix++;return;}char bf[60];snprintf(bf,60," fixv stuck %d",q);info+=bf;if(q==99999){left++;lf+=" FIXV TIMELIMIT";return;}}if(dep>=DP||(z0&&dep>=DP0)){left++;char q[300];snprintf(q,300," [%.9g %.9g %s]",a,b,info.c_str());lf+=q;return;}
        D m=a==0?b/8:b>2.5*a?sqrt(a*b):(a+b)/2;go(a,m,dep+1,stC);go(m,b,dep+1,stC);};
      go(s[0],s[1],0,st0);(left?no:nc)++;fprintf(fo,"%s %s class %s boxes %d fixv %ld tasks %ld time %.2f%s %s\n",id,left?"open":"closed",CLS,nb,nfix,ntask,now()-t2,lf.c_str(),TAG);fflush(fo);}}
  if(getenv("RCHK"))printf("RATIO CHECK: %ld relations, wrong %ld\n",rck_g[0],rck_g[1]);
  if(CHK&&getenv("CHKV"))printf("CHECK inside FIXV: planted cliques %ld lost %ld\n",ckv_[0],ckv_[1]);
  if(getenv("CHKF"))printf("CHECK far parts: planted cliques %ld (%ld with triples), lost %ld; lines with far points above %ld below %ld; mean size %.1f\n",ckf_[0],ckf_[5],ckf_[1],ckf_[2],ckf_[3],ckf_[4]/max(1.,(D)ckf_[0]));
  if(CHK)printf("CHECK: points %ld, not covered %ld, compatible couples %ld, wrong %ld; cliques %ld lost %ld; tail couples %ld; extra-point couples %ld wrong %ld; MQ items checked %ld\n",ck_[0],ck_[1],ck_[2],ck_[3],ck_[4],ck_[5],ck_[6],xt_[0],xt_[1],ck_mq);printf("closed %ld open %ld time %.1f\n",nc,no,now()-t00);}

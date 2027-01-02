// first-order engine at c->0. small parameter EP in [0,ep1], c=EP*KA. a_i=PP+c*QQ. y=Y0+EP*Y1, z=z0+EP*ze. Two lengths^2 U=U0+EP*U1, V=V0+EP*V1 with U0==V0 identically on the box are compared through U1,V1.
#include "kk.h"
#include "qs.h"
static bool LTYPE=!getenv("NOLT");
static const int NS=4;static I EP,KA,Y0x,Y0h,Y1x,Y1h;static QF SX[NS],SH[NS],SU1[NS],SU2[NS],SK[NS]; // samples of Y0, Y1, KA
static I P0[5],P1_[5],DR[6],CR_;static int RP[5],RQ[5];static QF SC[NS]; // far chart: lengths scaled by t=EP; a_i=t*(RP+c RQ), c=CR_; y=Y0+t*Y1; SC samples of c
struct W{I x0,h0,ex,eh,x,h;QF sx[NS],sh[NS];bool fine;bool xf=false;int R,e1,e2;I U0[5],U1[5],U[5];QF sU[NS][5];bool fu[5]={0,0,0,0,0};}; // fu[b]: U1[b] valid (also without fine position)
static vector<W> LW;static W YW;static long nWild=0;
static I f2(const I&a,const I&a1,const I&b,const I&b1){return I(2)*(a*a1+b*b1)+EP*(sq(a1)+sq(b1));} // first-order part of a^2+b^2
static void finW(W&z){for(int b=0;b<5;b++){I dx=z.x-AX[b];z.U[b]=sq(dx)+sq(z.h);z.U0[b]=sq(z.x0-P0[b])+sq(z.h0);z.fu[b]=z.fine;if(z.fine){z.U1[b]=f2(z.x0-P0[b],z.ex-P1_[b],z.h0,z.eh);z.U[b]=meet(z.U[b],z.U0[b]+EP*z.U1[b]);}z.U[b].cut(max(0.,z.U[b].l),z.U[b].h);for(int j=0;j<NS;j++)z.sU[j][b]=(z.sx[j]-PP[b])*(z.sx[j]-PP[b])+z.sh[j]*z.sh[j];}}
static inline bool same(const QF*a,const QF*b,int st){for(int j=0;j<NS;j++)if(!(fabsq(a[j*st]-b[j*st])<QT))return false;return true;}
static inline bool ovW(const W&y,int a,const W&z,int b){if(!ov(y.U[a],z.U[b]))return false;if(y.fu[a]&&z.fu[b]&&same(&y.sU[0][a],&z.sU[0][b],5)&&!ov(y.U1[a],z.U1[b]))return false;return true;}
static D EPLO=0;
static void setE(D e1,const I&cc){EP=par(EPLO,e1,2);EP.cut(EPLO,e1);CR_=cc;KA=I(1);ECP=&CR_;static const int rp[5]={0,0,0,1,-1},rq[5]={0,1,-1,0,0};for(int i=0;i<5;i++){RP[i]=rp[i];RQ[i]=rq[i];PP[i]=QQ[i]=0;P0[i]=I(0);P1_[i]=rq[i]?I(rq[i])*CR_:I(rp[i]);AX[i]=EP*P1_[i];}
  SV=EP*CR_;SV.cut(0,SV.h);DR[0]=CR_;DR[1]=I(1);DR[2]=I(2)*CR_;DR[3]=I(2);DR[4]=I(1)-CR_;DR[5]=I(1)+CR_;for(int i=0;i<6;i++){DV[i]=EP*DR[i];D2[i]=sq(DV[i]);}}
static void setYW(){W&z=YW;z.x0=Y0x;z.h0=Y0h;z.ex=Y1x;z.eh=Y1h;z.x=Y0x+EP*Y1x;z.h=Y0h+EP*Y1h;z.h.cut(max(0.,z.h.l),z.h.h);z.fine=true;z.R=-1;for(int j=0;j<NS;j++)z.sx[j]=SX[j],z.sh[j]=SH[j];finW(z);YX=z.x;YH=z.h;for(int i=0;i<5;i++)YU[i]=z.U[i];}
static inline I SQ(const I&a){return sq(a);}static inline QF SQ(QF a){return a*a;}static inline I RT(const I&a){return sqr(a);}static inline QF RT(QF a){return sqrtq(a);}static inline I IV(const I&a){return inv(a);}static inline QF IV(QF a){return 1/a;}
static inline bool bad0(const I&a){return a.l<=0;}static inline bool bad0(QF a){return a<=0;}static inline bool neg0(const I&a){return a.h<0;}static inline bool neg0(QF a){return a<0;}
// |z b|=|y a| exactly, so |z t|^2=|y a|^2+(b-t)(2x'-b-t): first-order part, exact in t; needs ze only if b0!=t0
static void linU(W&z,int a,int b,bool exOK){for(int t=0;t<5;t++){I A0=P0[b]-P0[t],A1=P1_[b]-P1_[t],F=AX[b]-AX[t],B=I(2)*z.x-AX[b]-AX[t];I full=YU[a]+(t==b?I(0):F*B);z.U[t]=meet(z.U[t],full);
  bool same0=PP[b]==PP[t];if(!same0&&!exOK)continue;I u1=YW.U1[a];if(t!=b)u1=u1+A1*B;if(!same0)u1=u1+A0*(I(2)*z.ex-P1_[b]-P1_[t]);if(z.fu[t])z.U1[t]=meet(z.U1[t],u1);else z.U1[t]=u1;if(!z.fu[t]){if(same0){for(int j=0;j<NS;j++)z.sU[j][t]=YW.sU[j][a];}else for(int j=0;j<NS;j++)z.sU[j][t]=YW.sU[j][a]+(PP[b]-PP[t])*(2*z.sx[j]-PP[b]-PP[t]);}z.fu[t]=true;}}
// crossing of |yz|=R and edge (a,b), sign sg. 0 ok, 1 empty, 2 not resolvable
template<class T>static int cr1(int R,int a,int b,int sg,T x,T h,const T*A,const T*DD,T&zx,T&zh){auto U=[&](int i){return SQ(x-A[i])+SQ(h);};T Ua=U(a),p,N,nx;
  if(R>=5&&R<10){int s=R-5;T si=A[s]-A[b];p=(U(b)-SQ(si))*T(.5);nx=x-A[s];N=U(s);}else{T d=R<5?(A[b]-A[R])*(A[b]+A[R]-T(2)*x):U(b)-SQ(DD[R-10]);p=(Ua+d)*T(.5);nx=x-A[b];N=U(b);}
  if(bad0(N))return 2;T k2=Ua*N-SQ(p);if(neg0(k2))return 1;T k=RT(k2),in=IV(N);if(sg)k=-k;zx=(p*nx-k*h)*in+A[b];zh=(p*h+k*nx)*in;return 0;}
// second test: further edges
static bool okW(const W&z,u8 rem,u32 al,int e,int e2){if(!rem)return true;int a=e/5,b=e%5;u32 m=0;for(int f=0;f<25;f++)if(al>>f&1&&(HF(f)&rem)&&ovW(YW,f/5,z,f%5))m|=1u<<f;int id=(a==b),an=(NEG[a]==b);if(e2>=0)id+=e2/5==e2%5,an+=NEG[e2/5]==e2%5;if(id>1||an>1)return false;CHO[0]=e;NCH=1;if(e2>=0)CHO[NCH++]=e2;return cover(rem,m,id,an);}
static void wildW(int e,int R){W z;z.R=99;z.e1=e;z.e2=R;z.fine=false;LW.push_back(z);LW.push_back(z);nWild++;}
// edges e,f not resolvable: kept only if they extend to a cover with every three edges consistent at the abscissa of y (triOK, exact polynomials in c)
static void wildE(int e,int f,u8 rm,u32 al){int id=(e/5==e%5)+(f/5==f%5),an=(NEG[e/5]==e%5)+(NEG[f/5]==f%5);CHO[0]=e;CHO[1]=f;NCH=2;CY=-1;if(rm&&!cover(rm,al,id,an))return;wildW(e,f);}
// points z of K with |yz|=d c, d=1,2 (relations R10, R12): z=y+c*om, |om|=d. |z-b|^2=|y-a|^2: 2(y-b).om = g-c d^2, g=(|y-a|^2-|y-b|^2)/c
static long nLump=0;
// 0: no point z with |zb|=|ya|, |yz|<=2c ; 1: possible, g known ; 2: possible, g not known
static void nearC(){D xl=YX.l>0?YX.l:0;for(int R=10;R<16;R++){int d=R-10;if((d==0||d==2)&&xl>.03&&xl>.52*EP.h*(1+1e-12))continue;// Lemma 14
   u8 rem=255&~HD[d];u32 al=ALL;CY=-1;for(int q=-1;q<25;q++){int e=q<0?(d>=4?0:-1):q;if(e<0||(q>=0&&!(al>>e&1)))continue;int a=e/5,b=e%5;al&=~(1u<<e);u32 al1=drop(al,e);u8 rm=rem&~HF(e);{u8 c=0;for(int f=0;f<25;f++)if(al1>>f&1)c|=HF(f);if(rm&~c)continue;}
      I g=a==b?I(0):(P1_[a]-P1_[b])*(AX[a]+AX[b]-I(2)*YX);I mx=I(2)*(YX-AX[b]),mh=I(2)*YH,dd=sq(DR[d]),w=g-EP*dd,mm=sq(mx)+sq(mh),k2=dd*mm-sq(w);if(k2.h<0)continue;if(mm.l<=0){wildW(e,R);continue;}I kk=sqr(k2),im=inv(mm);D lim=DR[d].h;
      for(int sg=0;sg<2;sg++){I qq=sg?-kk:kk;I ox=(mx*w-mh*qq)*im,oh=(mh*w+mx*qq)*im;ox.cut(-lim,lim);oh.cut(-lim,lim);W z=YW;z.R=R;z.e1=e;z.e2=-1;z.ex=Y1x+ox;z.eh=Y1h+oh;z.x=YX+EP*ox;z.h=YH+EP*oh;finW(z);z.U[b]=meet(z.U[b],YU[a]);z.U1[b]=meet(z.U1[b],YW.U1[a]);if(!okW(z,rm,al1,e,-1))continue;LW.push_back(z);}}}}
static void candW(){EPO++;XNUM=YX;XDEN=EP;if(isz(Y0x)){XNUM=Y1x;XDEN=I(1);}LW.clear();
  for(int k=1;k<4;k++){W z=YW;z.R=17;z.e1=k;z.e2=-1;if(k>1){z.x=-z.x;z.x0=-z.x0;z.ex=-z.ex;for(QF&t:z.sx)t=-t;}if(k&1){z.h=-z.h;z.h0=-z.h0;z.eh=-z.eh;for(QF&t:z.sh)t=-t;}finW(z);LW.push_back(z);}
  static const int d0[6]={0,0,0,0,0,0},d1[6]={0,0,0,0,0,0};I DF[6],DB[6];QF DS[6],AS[5];for(int i=0;i<6;i++)DF[i]=DV[i],DB[i]=I(d0[i]),DS[i]=d0[i];for(int i=0;i<5;i++)AS[i]=PP[i];
  nearC();for(int R=0;R<16;R++){if(R>=10)break;CY=R<5?R:-1;int s=R<5?R:R<10?R-5:-1;u8 rem=255&~(s>=0?HS[s]:HD[R-10]);int f0=s>0?6*NEG[s]:(R>=14?0:-1),f1=R>0&&R<5?5*R+NEG[R]:-1;u32 al=ALL;if(R>=5&&R<10)for(int a=0;a<5;a++)al&=~(1u<<(5*a+s));
    for(int q=-2;q<25;q++){int e=q==-2?f0:q==-1?f1:q;if(e<0||(q>=0&&(e==f0||e==f1))||!(al>>e&1))continue;al&=~(1u<<e);int a=e/5,b=e%5;u32 al1=drop(al,e);u8 rm=rem&~HF(e);{u8 c=0;for(int f=0;f<25;f++)if(al1>>f&1)c|=HF(f);if(rm&~c)continue;}
      if(R>=5&&R<10&&s==b)continue;
      for(int sg=0;sg<2;sg++){W z;z.R=R;z.e1=e;z.e2=-1;int r=cr1<I>(R,a,b,sg,YX,YH,AX,DF,z.x,z.h);if(r==1)continue;if(r==2){wildW(e,R);break;}
        int r0=cr1<I>(R,a,b,sg,Y0x,Y0h,P0,DB,z.x0,z.h0);z.fine=r0==0;for(int j=0;j<NS;j++)if(cr1<QF>(R,a,b,sg,SX[j],SH[j],AS,DS,z.sx[j],z.sh[j]))z.sx[j]=z.sh[j]=NAN;
        if(z.fine){ // two linear equations for ze: m1.ze=v1, m2.ze=v2
          I m1x=z.x+z.x0-AX[b]-P0[b],m1h=z.h+z.h0,v1=YW.U1[a]+m1x*P1_[b],m2x,m2h,v2;
          if(R>=5&&R<10){I nx=AX[s]-YX,nh=-YH;m2x=I(2)*nx;m2h=I(2)*nh;I t=(I(2)*P0[s]*P1_[s]+EP*sq(P1_[s]))-f2(Y0x,Y1x,Y0h,Y1h);v2=t-I(2)*(z.x0*(P1_[s]-Y1x)-z.h0*Y1h);}
          else{m2x=z.x+z.x0-YX-Y0x;m2h=z.h+z.h0-YH-Y0h;I V1;if(R<5)V1=YW.U1[s];else{int d=R-10;V1=KA*(I(2*d0[d]*d1[d])+SV*I(d1[d]*d1[d]));}v2=V1+m2x*Y1x+m2h*Y1h;}
          I det=m1x*m2h-m1h*m2x;if(z0(det))z.fine=false;else{I id=det.l>0?inv(det):-inv(-det);z.ex=(v1*m2h-v2*m1h)*id;z.eh=(m1x*v2-m2x*v1)*id;}}
        finW(z);z.U[b]=meet(z.U[b],YU[a]);linU(z,a,b,z.fine);if(!okW(z,rm,al1,e,-1))continue;LW.push_back(z);}}}
  CY=-1;
  for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f];u32 al=ALL&~((2u<<f)-1);al=drop(drop(al,e),f);{u8 c=0;for(int g=0;g<25;g++)if(al>>g&1)c|=HE[g];if(rm&~c)continue;}
     int p=RP[s]-RP[a],q=RQ[s]-RQ[a],p1=RP[r]-RP[b],q1=RQ[r]-RQ[b];W z;z.R=16;z.e1=e;z.e2=f;z.fine=true;
     // F(t(s+a)-2x)=G(t(r+b)-2x'), F=p+c q, G=p1+c q1 ; x'=rho x+t[(r+b)-rho(s+a)]/2, rho=F/G
     if(!p1&&p){I F=I(p)+I(q)*CR_;I R_=sqr(YU[a]);I X2=I(2*-R_.h,2*R_.h)+I(2)*AX[b];if(!ov(F*(AX[s]+AX[a]-I(2)*YX),CR_*I(q1)*(AX[r]+AX[b]-X2)))continue;wildE(e,f,rm,al);continue;}
     I rho;QF rs[NS];if(!p1){rho=I(q)*(q1>0?inv(I(q1)):-inv(I(-q1)));if(q==q1)rho=I(1);if(q==-q1)rho=I(-1);for(QF&t:rs)t=(QF)q/q1;}else{I G=I(p1)+I(q1)*CR_,F=I(p)+I(q)*CR_;if(p==p1&&q==q1)rho=I(1);else if(p==-p1&&q==-q1)rho=I(-1);else rho=F*(p1>0?inv(G):-inv(-G));for(int j=0;j<NS;j++)rs[j]=(p+q*SC[j])/(p1+q1*SC[j]);}
     z.x0=rho*Y0x;z.ex=rho*Y1x+((P1_[r]+P1_[b])-rho*(P1_[s]+P1_[a]))*I(.5);for(int j=0;j<NS;j++)z.sx[j]=rs[j]*SX[j];
     z.x=z.x0+EP*z.ex;I wx=z.x-AX[b];I h2=YU[a]-sq(wx);if(h2.h<=0)continue;I h=sqr(h2);I h20=YW.U0[a]-sq(z.x0-P0[b]);if(h20.h<0)h20=I(0);I h0=sqr(h20);QF sh[NS];for(int j=0;j<NS;j++)sh[j]=sqrtq((SX[j]-PP[a])*(SX[j]-PP[a])+SH[j]*SH[j]-(z.sx[j]-PP[b])*(z.sx[j]-PP[b]));
     I hs=h+h0;bool fi=hs.l>0;I eh;if(fi)eh=(YW.U1[a]-(z.x+z.x0-AX[b]-P0[b])*(z.ex-P1_[b]))*inv(hs);
     for(int sg=0;sg<2;sg++){W w=z;w.fine=fi;w.h=sg?-h:h;w.h0=sg?-h0:h0;w.eh=sg?-eh:eh;for(int j=0;j<NS;j++)w.sh[j]=sg?-sh[j]:sh[j];finW(w);w.xf=true;linU(w,a,b,true);w.U[r]=meet(w.U[r],YU[s]);if(!okW(w,rm,al,e,f))continue;LW.push_back(w);}}
}
// 2 = only the local pair type of Lemma 14 is possible (x'/x=((1-c)/(1+c))^+-1): at most two points of K are pairwise of this type
static bool ltype(const W&y,const W&z){return false;}
// near pairs with cluster edges and (1,1),(-1,-1) only: type L needs |x|<=.51 (Lemma 14), so such a pair is impossible when |x|>.52 t
static bool noL(const W&y,const W&z){if(!LTYPE||!y.fine||!z.fine)return false;if(!((y.h.l>0&&z.h.l>0)||(y.h.h<0&&z.h.h<0)))return false;if(syz||(sdm&~5))return false;static const u32 OK=1u<<0|1u<<1|1u<<2|1u<<5|1u<<6|1u<<7|1u<<10|1u<<11|1u<<12|1u<<18|1u<<24;if(sm_&~OK)return false;
  for(int j=0;j<NS;j++)if(!(fabsq(y.sx[j]-z.sx[j])+fabsq(y.sh[j]-z.sh[j])<QT))return false;D w=max(fabs(y.ex.h-z.ex.l),fabs(z.ex.h-y.ex.l))*(1+1e-12);D ax=min(y.x.l>0?y.x.l:y.x.h<0?-y.x.h:0.,z.x.l>0?z.x.l:z.x.h<0?-z.x.h:0.);return ax>max(.52,2*w+.005)*EP.h*(1+1e-12);}
static bool incW(const W&y,const W&z){if(y.R==99||z.R==99)return false;I e=sq(y.x-z.x)+sq(y.h-z.h),e1;bool fi=y.fine&&z.fine;QF s0[NS];bool nul=false;I g2;
  if(fi){I dx=y.x0-z.x0,dh=y.h0-z.h0,gx=y.ex-z.ex,gh=y.eh-z.eh;e1=f2(dx,gx,dh,gh);e=meet(e,sq(dx)+sq(dh)+EP*e1);e.cut(max(0.,e.l),e.h);nul=true;for(int j=0;j<NS;j++){QF a=y.sx[j]-z.sx[j],b=y.sh[j]-z.sh[j];s0[j]=a*a+b*b;nul&=fabsq(a)+fabsq(b)<QT;}if(nul){g2=sq(gx)+sq(gh);e=meet(e,sq(EP)*g2);}}
  // both abscissas known to first order, equal limits: |zz'|>=EP|ex-ex'|
  bool far2=false;if(!fi&&(y.fine||y.xf)&&(z.fine||z.xf)){bool q=true;for(int j=0;j<NS;j++)q&=fabsq(y.sx[j]-z.sx[j])<QT;if(q){I d=y.ex-z.ex;D m=d.l>0?d.l:d.h<0?-d.h:0;far2=m>2.01;}}
  u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(ovW(y,a,z,b))m|=1u<<(5*a+b);int yz=0,dm=0;
  auto t=[&](const W&w,int a){if(!ov(e,w.U[a]))return false;if(fi){bool q=true;for(int j=0;j<NS;j++)q&=fabsq(s0[j]-w.sU[j][a])<QT;if(q&&!nul&&!ov(e1,w.U1[a]))return false;}return true;};
  for(int a=0;a<5;a++)if(t(y,a)||t(z,a))yz|=1<<a;
  for(int d=0;d<6;d++){if(far2||!ov(e,D2[d]))continue;if(nul&&!ov(g2,sq(DR[d])))continue;dm|=1<<d;}
  if(SABK==2)m&=~(1u<<6);if(SABK==3)yz=0;if(SABK==4)dm=0;sm_=m;syz=yz;sdm=dm;
  for(int k=0;k<8;k++){if(yz&TM[k])continue;const int*t=TT[k];if(dm>>PD[t[0]][t[1]]&1||dm>>PD[t[0]][t[2]]&1||dm>>PD[t[1]][t[2]]&1)continue;bool g=true;for(int i=0;i<3&&g;i++)for(int j=0;j<3;j++)if(m>>(5*t[i]+t[j])&1){g=false;break;}if(g)return true;}return noL(y,z);}
static void(*POSTW)()=0;
static vector<vector<int>> BCL;
static D CAPR=0;static int clsW();
// Lemma 15, far: points with |zz'|<=.05 pairwise: at most 4 points of K, at most 1 if |x|>.56. Here: same z0, |ze-ze'|<=.05 (real distance)
static bool PATCH=true;static bool eq0(const W&a,const W&b){for(int j=0;j<NS;j++)if(!(fabsq(a.sx[j]-b.sx[j])+fabsq(a.sh[j]-b.sh[j])<QT))return false;return true;}
struct Hu{D a,b,c,d;void add(const W&z){a=min(a,z.ex.l);b=max(b,z.ex.h);c=min(c,z.eh.l);d=max(d,z.eh.h);}bool ok()const{return hypot(b-a,d-c)<=.05*(1-1e-9);}};
static int capT(const vector<W>&g,bool withy){D xl=1e9,hl=1e9;auto f=[&](const W&z){xl=min(xl,z.x.l>0?z.x.l:z.x.h<0?-z.x.h:0.);hl=min(hl,z.h.l>0?z.h.l:z.h.h<0?-z.h.h:0.);};for(auto&z:g)f(z);if(withy)f(YW);if(hl<.19*EP.h)return 99;return xl>.56*EP.h?1:4;}
// Lemma 18: at most 12 points of K in |angle|<=.0005 (one side), |z|>=1999
static bool inS0(const W&z,int sg){D x=sg>0?z.x.l:-z.x.h,h=max(fabs(z.h.l),fabs(z.h.h));return x>0&&h<=.0005*x*(1-1e-9)&&x>=1999*EP.h*(1+1e-9);}
static int clsW();static int clsP(){int n=LW.size();vector<char>u(n,0);vector<vector<W>> g;vector<int> cp;vector<W> rest;
  for(int i=-1;i<n;i++){if(i>=0&&u[i])continue;const W z=i<0?YW:LW[i];if(i>=0&&(z.R==99||!z.fine)){rest.push_back(z);continue;}Hu h={1e9,-1e9,1e9,-1e9};h.add(z);if(!h.ok()){if(i>=0)rest.push_back(z);continue;}vector<W> v;if(i>=0)v.push_back(z);for(int j=i+1;j<n;j++)if(!u[j]&&LW[j].R!=99&&LW[j].fine&&eq0(z,LW[j])){Hu k=h;k.add(LW[j]);if(k.ok())h=k,u[j]=1,v.push_back(LW[j]);}
   int c=capT(v,i<0);g.push_back(v);cp.push_back(i<0?c-1:c);}
  int s=0,G=GOAL;GOAL=1;for(size_t k=0;k<g.size();k++){if(g[k].empty())continue;LW=g[k];int c=(int)LW.size()<=1?LW.size():clsW()-1;if(c<=1&&cp[k]>=1){for(auto&z:g[k])rest.push_back(z);continue;}s+=min(c,cp[k]);}LW=rest;GOAL=max(1,G-s);int c=clsW();GOAL=G;return s+c;}
static int best3(vector<W> v,int goal){if(v.empty())return 0;int g=GOAL;GOAL=max(1,goal);LW=v;int b=clsW();LW=v;b=min(b,clsP());GOAL=g;return b-1;}
// y near the vertical: candidates at the bottom (A) and at 60 degrees (S) exclude each other (checked pair by pair): only the larger of the two counts
static int split(){vector<W> A,S,T;for(auto&z:LW){D xl=max(z.x.l,-z.x.h);if(z.R==99)T.push_back(z);else if(xl>.3)S.push_back(z);else if(z.h.h<0)A.push_back(z);else T.push_back(z);}for(auto&a:A)for(auto&s:S)if(incW(a,s)!=1)return 999;int g=GOAL;int a=best3(A,1),s=best3(S,1);return 1+best3(T,max(1,g-max(a,s)))+max(a,s);}
#include "clqt.h"
static int boundW(){candW();if(POSTW)POSTW();int n0=LW.size();vector<W> ALL=LW;int b=clsW();lastN=n0;if(b>GOAL&&PATCH){vector<W> sv=LW;b=min(b,split());LW=sv;}if(b>GOAL&&PATCH)b=min(b,clsP());if(b>GOAL&&!getenv("NOCLQ")){LW=ALL;if(clqT())b=GOAL;}lastN=n0;return b;}
static int clsW(){int n=LW.size();lastN=n;MC_.clear();if(1+n<=GOAL)return 1+n;if(n>600)return 999;static vector<char>M;M.assign(n*n,0);vector<int>o(n),dg(n,0);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=incW(LW[i],LW[j]);if(!c&&LW[i].R!=99&&LW[j].R!=99&&ltype(LW[i],LW[j]))c=2;M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}
  MC_=M;int best=999;for(int ps=0;ps<2;ps++){if(ps){if(NODEEP||best>GOAL+60)break;for(int i=0;i<n;i++){if(LW[i].R==99)continue;EPO++;XNUM=LW[i].x;XDEN=EP;if(LW[i].fine&&isz(LW[i].x0)){XNUM=LW[i].ex;XDEN=I(1);}for(int j=0;j<n;j++)if(j!=i&&M[i*n+j]!=1&&LW[j].R!=99&&!mayOrb(LW[i].x,LW[i].h,LW[j].x,LW[j].h)){incW(LW[i],LW[j]);if(deep(syz,sdm,sm_,XNUM,XDEN)){if(!M[i*n+j])dg[i]--,dg[j]--;M[i*n+j]=M[j*n+i]=1;}}}}
  MC_=M;iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;vector<char>wt;for(int i:o){int k0=-1;for(size_t k=0;k<cl.size();k++){bool ok=true,two=false;for(int j:cl[k]){char v=M[i*n+j];if(!v){ok=false;break;}two|=v==2;}if(!ok)continue;if(!two||wt[k]==2){cl[k].push_back(i);k0=-2;break;}if(k0<0)k0=k;}if(k0==-2)continue;if(k0>=0)cl[k0].push_back(i),wt[k0]=2;else cl.push_back({i}),wt.push_back(1);}
    int sw=1;for(char w:wt)sw+=w;if(sw<best)best=sw,BCL=cl;if(best<=GOAL)return best;if(best>GOAL+8)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}}
  return best;}
static const D SR[NS][3]={{.137,.719,.377},{.853,.311,.911},{.411,.097,.583},{.291,.883,.173}};
static I mkA(D v,D dv,D h,D lo,D hi,int g){I o;o.c=v;o.g[g]=dv*h;o.r=h*h/2+4e-15;o.fin();o.cut(lo-1e-15,hi+1e-15);return o;}
// chart 1: y=(cos p,sin p), c in [q0,q1], t in [EPLO,e1]. chart 2: y=(t p,1) (p=abscissa, t=1/height). chart 3: y=(p,1) (p=tangent)
static void boxT(int ch,D p0,D p1,D q0,D q1,D e1){I P=par(p0,p1,0),Q=par(q0,q1,1);P.cut(p0,p1);Q.cut(q0,q1);setE(e1,Q);for(int j=0;j<NS;j++){QF p=p0+(QF)(p1-p0)*SR[j][0];SC[j]=q0+(QF)(q1-q0)*SR[j][1];SK[j]=1;SU1[j]=SU2[j]=0;if(ch==1)SX[j]=cosq(p),SH[j]=sinq(p);else if(ch==2)SX[j]=0,SH[j]=1,SU1[j]=p;else SX[j]=p,SH[j]=1;}
  Y1x=Y1h=I(0);if(ch==1){D c=(p0+p1)/2,h=(p1-p0)/2*(1+1e-14)+1e-15;Y0x=mkA(cos(c),-sin(c),h,cos(p1),cos(p0),0);Y0h=mkA(sin(c),cos(c),h,sin(p0),sin(p1),0);}else if(ch==2){Y0x=I(0);Y0h=I(1);Y1x=P;}else{Y0x=P;Y0h=I(1);}
  setYW();}

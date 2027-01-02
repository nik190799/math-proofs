// first-order engine at c->0. small parameter EP in [0,ep1], c=EP*KA. a_i=PP+c*QQ. y=Y0+EP*Y1, z=z0+EP*ze. Two lengths^2 U=U0+EP*U1, V=V0+EP*V1 with U0==V0 identically on the box are compared through U1,V1.
// identity is recognised at NS random parameter points of the box (values of the limit solutions agree to 1e-25, computed with 106 bits, see qs.h).
#include "kk.h"
#include "clq0.h"
#include "qs.h"
static bool LTYPE=!getenv("NOLT");
static const int NS=4;static I EP,KA,Y0x,Y0h,Y1x,Y1h;static QF SX[NS],SH[NS],SU1[NS],SU2[NS],SK[NS]; // samples of Y0, Y1, KA
static I P0[5],P1_[5];
struct W{I x0,h0,ex,eh,x,h;QF sx[NS],sh[NS];bool fine;bool xf=false;int R,e1,e2;I U0[5],U1[5],U[5];QF sU[NS][5];bool fu[5]={0,0,0,0,0};}; // fu[b]: U1[b] valid (also without fine position)
static vector<W> LW;static W YW;static long nWild=0;
static I f2(const I&a,const I&a1,const I&b,const I&b1){return I(2)*(a*a1+b*b1)+EP*(sq(a1)+sq(b1));} // first-order part of a^2+b^2
static void finW(W&z){for(int b=0;b<5;b++){I dx=z.x-AX[b];z.U[b]=sq(dx)+sq(z.h);z.U0[b]=sq(z.x0-P0[b])+sq(z.h0);z.fu[b]=z.fine;if(z.fine){z.U1[b]=f2(z.x0-P0[b],z.ex-P1_[b],z.h0,z.eh);z.U[b]=meet(z.U[b],z.U0[b]+EP*z.U1[b]);}z.U[b].cut(max(0.,z.U[b].l),z.U[b].h);for(int j=0;j<NS;j++)z.sU[j][b]=(z.sx[j]-PP[b])*(z.sx[j]-PP[b])+z.sh[j]*z.sh[j];}}
static inline bool same(const QF*a,const QF*b,int st){for(int j=0;j<NS;j++)if(!(fabsq(a[j*st]-b[j*st])<QT))return false;return true;}
static inline bool ovW(const W&y,int a,const W&z,int b){if(!ov(y.U[a],z.U[b]))return false;if(y.fu[a]&&z.fu[b]&&same(&y.sU[0][a],&z.sU[0][b],5)&&!ov(y.U1[a],z.U1[b]))return false;return true;}
static D EPLO=0;
static void setE(D e1,const I&ka){EP=par(EPLO,e1,2);EP.cut(EPLO,e1);KA=ka;I c=EP*KA;c.cut(0,c.h);setc(c);for(int i=0;i<5;i++){P0[i]=I(PP[i]);P1_[i]=I(QQ[i])*KA;}}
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
// points z of K with |yz|=d c, d=1,2 (relations R10, R12): z=y+c*om, |om|=d. |z-b|^2=|y-a|^2: 2(y-b).om = g-c d^2, g=(|y-a|^2-|y-b|^2)/c
static long nLump=0;
// 0: no point z with |zb|=|ya|, |yz|<=2c ; 1: possible, g known ; 2: possible, g not known
static int nearE(int a,int b,I&g){if(a==b){g=I(0);return 1;}if(PP[a]==PP[b]){int d=QQ[a]-QQ[b];g=I(d)*(AX[a]+AX[b]-I(2)*YX);return 1;}
  D B=4*sqrt(max(0.,YU[b].h))+4*SV.h;B*=1+1e-12;I BB(-B,B);if(!ov(YU[a]-YU[b],SV*BB))return 0;if(!same(&YW.sU[0][a],&YW.sU[0][b],5))return 2;I d=YW.U1[a]-YW.U1[b];if(!ov(d,KA*BB))return 0;if(KA.l<=0)return 2;g=d*inv(KA);return 1;}
static void nearC(){bool L2=false;I g;for(int a=0;a<5&&L2;a++)for(int b=0;b<5;b++)if((a>2||b>2)&&a!=b&&nearE(a,b,g))L2=false; // other edges than cluster, (1,1),(-1,-1)
  if(L2){D x=YX.l>0?YX.l:0;bool ok=x>5.01*SV.h;if(!ok&&isz(Y0x)&&Y1x.l>5.01*KA.h)ok=true;if(!ok||YH.l<=2.01*SV.h)L2=false;}
  if(L2){ // type (L) of Lemma 14 of L5R: at most one such z (x'=x((1-c)/(1+c))^+-1, |yz|=c)
    // |x-x'|=c S, |h-h'|=c S(2-+S)/(h+h'), S=|x+x'|: |yz|=c only if S^2(1+((2-+S)/(h+h'))^2)=1
    {I S=I(2)*YX+SV*I(-1,1),H=I(2)*YH+SV*I(-1,1);I h1=inv(H);if(!z0(sq(S)*(I(1)+sq((I(2)-S)*h1))-I(1))&&!z0(sq(S)*(I(1)+sq((I(2)+S)*h1))-I(1)))return;}
    W z=YW;z.R=10;z.e1=0;z.e2=-1;I b2(-1,1);z.ex=Y1x+KA*b2;z.eh=Y1h+KA*b2;z.x=YX+SV*b2;z.h=YH+SV*b2;finW(z);LW.push_back(z);nLump++;return;}
  for(int R=14;R<15;R++){int d=1;u8 rem=255&~HD[R-10];u32 al=ALL;CY=-1;for(int e=0;e<25;e++){int a=e/5,b=e%5;al&=~(1u<<e);int k=nearE(a,b,g);if(!k)continue;u32 al1=drop(al,e);u8 rm=rem&~HF(e);{u8 c=0;for(int f=0;f<25;f++)if(al1>>f&1)c|=HF(f);if(rm&~c)continue;}
      if(k==2){W z;z.R=R;z.e1=e;z.e2=-1;z.fine=false;z.x0=Y0x;z.h0=Y0h;z.x=YX+SV*I(-1,1);z.h=YH+SV*I(-1,1);for(int j=0;j<NS;j++)z.sx[j]=SX[j],z.sh[j]=SH[j];z.ex=Y1x+KA*I(-1,1);z.eh=Y1h+KA*I(-1,1);z.fine=true;finW(z);z.U[b]=meet(z.U[b],YU[a]);if(okW(z,rm,al1,e,-1)){LW.push_back(z);LW.push_back(z);}continue;}I mx=I(2)*(YX-AX[b]),mh=I(2)*YH,w=g-SV*I(d*d),mm=sq(mx)+sq(mh),k2=I(d*d)*mm-sq(w);if(k2.h<0)continue;if(mm.l<=0){wildW(e,R);continue;}I q=sqr(k2),im=inv(mm);
      for(int sg=0;sg<2;sg++){I qq=sg?-q:q;I ox=(mx*w-mh*qq)*im,oh=(mh*w+mx*qq)*im;ox.cut(-d,d);oh.cut(-d,d);W z=YW;z.R=R;z.e1=e;z.e2=-1;z.ex=Y1x+KA*ox;z.eh=Y1h+KA*oh;z.x=YX+SV*ox;z.h=YH+SV*oh;finW(z);z.U[b]=meet(z.U[b],YU[a]);if(!okW(z,rm,al1,e,-1))continue;LW.push_back(z);}}}}
static void candW(){EPO++;XNUM=YX;XDEN=I(1);LW.clear();
  for(int k=1;k<4;k++){W z=YW;z.R=17;z.e1=k;z.e2=-1;if(k>1){z.x=-z.x;z.x0=-z.x0;z.ex=-z.ex;for(QF&t:z.sx)t=-t;}if(k&1){z.h=-z.h;z.h0=-z.h0;z.eh=-z.eh;for(QF&t:z.sh)t=-t;}finW(z);LW.push_back(z);}
  static const int d0[6]={1,1,2,2,0,2},d1[6]={-1,0,-2,0,1,-1};I DF[6],DB[6];QF DS[6],AS[5];for(int i=0;i<6;i++)DF[i]=DV[i],DB[i]=I(d0[i]),DS[i]=d0[i];for(int i=0;i<5;i++)AS[i]=PP[i];
  nearC();for(int R=0;R<16;R++){if(R==14)continue;CY=R<5?R:-1;int s=R<5?R:R<10?R-5:-1;u8 rem=255&~(s>=0?HS[s]:HD[R-10]);int f0=s>0?6*NEG[s]:(R>=14?0:-1),f1=R>0&&R<5?5*R+NEG[R]:-1;u32 al=ALL;if(R>=5&&R<10)for(int a=0;a<5;a++)al&=~(1u<<(5*a+s));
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
  // pair of edges e,f ; if the abscissa of z is not determined (b,r in one cluster): a third edge g>f is needed (two edges into one cluster never hit T on the other side), so z is found as (e,g)
  function<void(int,int)> third;auto PR=[&](int e,int f,u8 rm,u32 al){int a=e/5,b=e%5,s=f/5,r=f%5;int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];W z;z.R=16;z.e1=e;z.e2=f;z.fine=true;
     // F(s+a-2x)=G(r+b-2x'), F=p+c q, G=p1+c q1
     if(!p1&&p){ // right side O(c): x near the midpoint of s,a
       I F=I(p)+I(q)*SV;I R_=sqr(YU[a]);I X2;X2=I(2*-R_.h,2*R_.h)+I(2)*AX[b];I lhs=F*(AX[s]+AX[a]-I(2)*YX),rhs=SV*I(q1)*(AX[r]+AX[b]-X2);if(!ov(lhs,rhs))return;
       bool idt=true;for(int j=0;j<NS;j++)idt&=fabsq(PP[s]+PP[a]-2*SX[j])<QT;if(!idt){if(!third)wildW(e,f);else third(e,f);return;}
       I l1=F*(P1_[s]+P1_[a]-I(2)*Y1x);if(!ov(l1,KA*I(q1)*(AX[r]+AX[b]-X2)))return;if(KA.l<=0){if(!third)wildW(e,f);else third(e,f);return;}
       I w=(P1_[s]+P1_[a]-I(2)*Y1x)*inv(KA*I(2*abs(q1)));if(q1<0)w=-w;z.x0=I((PP[r]+PP[b])*.5)-I(p)*w;z.ex=(P1_[r]+P1_[b])*I(.5)-KA*I(q)*w;for(int j=0;j<NS;j++)z.sx[j]=(PP[r]+PP[b])*.5-p*((QQ[s]+QQ[a])*SK[j]-2*SU1[j])/(2*SK[j]*q1);}
     else if(!p1&&!p){QF g=QF(q)/QF(q1);z.x0=I((PP[r]+PP[b])*.5)-I(q)*I(.5)*(I(PP[s]+PP[a])-I(2)*Y0x)*(q1>0?inv(I(q1)):-inv(I(-q1)));z.ex=(P1_[r]+P1_[b])*I(.5)-I(q)*I(.5)*(P1_[s]+P1_[a]-I(2)*Y1x)*(q1>0?inv(I(q1)):-inv(I(-q1)));for(int j=0;j<NS;j++)z.sx[j]=(PP[r]+PP[b])*.5-g*.5*(PP[s]+PP[a]-2*SX[j]);}
     else{I G0(p1),G1=KA*I(q1),G=G0+EP*G1,F0(p),F1=KA*I(q);I ig=p1>0?inv(G):-inv(-G);I ig0=p1>0?inv(G0):-inv(-G0);I B0=I(PP[s]+PP[a])-I(2)*Y0x,B1=P1_[s]+P1_[a]-I(2)*Y1x,BB=AX[s]+AX[a]-I(2)*YX;
       z.x0=I((PP[r]+PP[b])*.5)-F0*B0*ig0*I(.5);z.x=(AX[r]+AX[b])*I(.5)-(F0+EP*F1)*BB*ig*I(.5);// G(x'-m)= -F B/2, m=(r+b)/2 ; x'-m=: k, G k = -FB/2: G ke + G1 k0 = -(F B1 + F1 B0)/2
       I k0=-F0*B0*ig0*I(.5);z.ex=(P1_[r]+P1_[b])*I(.5)+(-((F0+EP*F1)*B1+F1*B0)*I(.5)-G1*k0)*ig;for(int j=0;j<NS;j++)z.sx[j]=(PP[r]+PP[b])*.5-QF(p)*(PP[s]+PP[a]-2*SX[j])/QF(2.*p1);}
     z.x=z.x0+EP*z.ex;I wx=z.x-AX[b];I h2=YU[a]-sq(wx);if(h2.h<=0)return;I h=sqr(h2);I h20=YW.U0[a]-sq(z.x0-P0[b]);if(h20.h<0)h20=I(0);I h0=sqr(h20);QF sh[NS];for(int j=0;j<NS;j++)sh[j]=sqrtq((SX[j]-PP[a])*(SX[j]-PP[a])+SH[j]*SH[j]-(z.sx[j]-PP[b])*(z.sx[j]-PP[b]));
     I hs=h+h0;bool fi=hs.l>0;I eh;if(fi)eh=(YW.U1[a]-(z.x+z.x0-AX[b]-P0[b])*(z.ex-P1_[b]))*inv(hs);
     for(int sg=0;sg<2;sg++){W w=z;w.fine=fi;w.h=sg?-h:h;w.h0=sg?-h0:h0;w.eh=sg?-eh:eh;for(int j=0;j<NS;j++)w.sh[j]=sg?-sh[j]:sh[j];finW(w);w.xf=true;linU(w,a,b,true);w.U[r]=meet(w.U[r],YU[s]);if(!okW(w,rm,al,e,f))continue;LW.push_back(w);}};
  third=[&](int e,int f){int b=e%5;for(int g=f+1;g<25;g++){int s=g/5,r=g%5;if(s==e/5||r==b||s==f/5||r==f%5)continue;if(PP[r]==PP[b]){printf("third\n");exit(1);}if((e/5==b)+(f/5==f%5)+(s==r)>1||(NEG[e/5]==b)+(NEG[f/5]==f%5)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f]&~HE[g];u32 al=ALL&~((2u<<g)-1);al=drop(drop(drop(al,e),f),g);u8 c=0;for(int k=0;k<25;k++)if(al>>k&1)c|=HE[k];if(rm&~c)continue;PR(e,g,rm,al);}};
  for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f];u32 al=ALL&~((2u<<f)-1);al=drop(drop(al,e),f);{u8 c=0;for(int g=0;g<25;g++)if(al>>g&1)c|=HE[g];if(rm&~c)continue;}
     PR(e,f,rm,al);}
}
// 2 = only the pair type (L) of Lemma 14 of L5R is possible (x'/x=((1-c)/(1+c))^+-1): at most two points of K are pairwise of this type
static bool ltype(const W&y,const W&z){return false;if(!((y.h.l>0&&z.h.l>0)||(y.h.h<0&&z.h.h<0)))return false;if(syz||(sdm&~5))return false;static const u32 OK=1u<<0|1u<<1|1u<<2|1u<<5|1u<<6|1u<<7|1u<<10|1u<<11|1u<<12|1u<<18|1u<<24;if(sm_&~OK)return false;
  D w=max(fabs(y.x.h-z.x.l),fabs(z.x.h-y.x.l))*(1+1e-12);D ax=min(y.x.l>0?y.x.l:y.x.h<0?-y.x.h:0.,z.x.l>0?z.x.l:z.x.h<0?-z.x.h:0.);if(ax>(2*w+SV.h)*(1+1e-12))return true;
  if(y.fine&&z.fine){for(int j=0;j<NS;j++)if(y.sx[j]!=0||z.sx[j]!=0)return false;if(!isz(y.x0)||!isz(z.x0))return false;/* x=EP*ex, c=EP*KA */w=max(fabs(y.ex.h-z.ex.l),fabs(z.ex.h-y.ex.l))*(1+1e-12);ax=min(y.ex.l>0?y.ex.l:y.ex.h<0?-y.ex.h:0.,z.ex.l>0?z.ex.l:z.ex.h<0?-z.ex.h:0.);return ax>(2*w+KA.h)*(1+1e-12);}return false;}
// Lemma 2: K does not have points both in |z|<=.1 and in |z-+1|<=.1
static int nr1(const W&z){D h=max(fabs(z.h.l),fabs(z.h.h));for(int m=0;m<2;m++){D l=m&&z.x.h<0?-z.x.h:z.x.l,u=m&&z.x.h<0?-z.x.l:z.x.h,d=max(fabs(l-m),fabs(u-m));if(d*d+h*h<=.0099)return m+1;}return 0;}
static bool incW(const W&y,const W&z){if(y.R==99||z.R==99)return false;{int a=nr1(y),b=a?nr1(z):0;if(a&&b&&a!=b&&SV.h<=.01000001)return true;}I e=sq(y.x-z.x)+sq(y.h-z.h),e1;bool fi=y.fine&&z.fine;QF s0[NS];bool nul=false;I g2;
  if(fi){I dx=y.x0-z.x0,dh=y.h0-z.h0,gx=y.ex-z.ex,gh=y.eh-z.eh;e1=f2(dx,gx,dh,gh);e=meet(e,sq(dx)+sq(dh)+EP*e1);e.cut(max(0.,e.l),e.h);nul=true;for(int j=0;j<NS;j++){QF a=y.sx[j]-z.sx[j],b=y.sh[j]-z.sh[j];s0[j]=a*a+b*b;nul&=fabsq(a)+fabsq(b)<QT;}if(nul){g2=sq(gx)+sq(gh);e=meet(e,sq(EP)*g2);}}
  // both abscissas known to first order, equal limits: |zz'|>=EP|ex-ex'|
  bool far2=false;if(!fi&&(y.fine||y.xf)&&(z.fine||z.xf)){bool q=true;for(int j=0;j<NS;j++)q&=fabsq(y.sx[j]-z.sx[j])<QT;if(q){I d=y.ex-z.ex;D m=d.l>0?d.l:d.h<0?-d.h:0;far2=m>KA.h*(1+1e-12);}}
  u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(ovW(y,a,z,b))m|=1u<<(5*a+b);int yz=0,dm=0;
  auto t=[&](const W&w,int a){if(!ov(e,w.U[a]))return false;if(fi&&same(s0,&w.sU[0][0]+0,1)&&0)return false;if(fi){bool q=true;for(int j=0;j<NS;j++)q&=fabsq(s0[j]-w.sU[j][a])<QT;if(q&&!nul&&!ov(e1,w.U1[a]))return false;}return true;};
  for(int a=0;a<5;a++)if(t(y,a)||t(z,a))yz|=1<<a;
  static const int d0[6]={1,1,2,2,0,2},d1[6]={-1,0,-2,0,1,-1};
  for(int d=0;d<6;d++){if(!ov(e,D2[d])||(far2&&d==4))continue;if(fi){if(nul){if(d0[d]==0&&!ov(g2,sq(KA)*I(d1[d]*d1[d])))continue;}else if(d0[d]){bool q=true;for(int j=0;j<NS;j++)q&=fabsq(s0[j]-d0[d]*d0[d])<QT;if(q&&!ov(e1,KA*(I(2*d0[d]*d1[d])+SV*I(d1[d]*d1[d]))))continue;}}dm|=1<<d;}
  if(SABK==2)m&=~(1u<<6);if(SABK==3)yz=0;if(SABK==4)dm=0;sm_=m;syz=yz;sdm=dm;
  for(int k=0;k<8;k++){if(yz&TM[k])continue;const int*t=TT[k];if(dm>>PD[t[0]][t[1]]&1||dm>>PD[t[0]][t[2]]&1||dm>>PD[t[1]][t[2]]&1)continue;bool g=true;for(int i=0;i<3&&g;i++)for(int j=0;j<3;j++)if(m>>(5*t[i]+t[j])&1){g=false;break;}if(g)return true;}return false;}
static void(*POSTW)()=0;
static vector<vector<int>> BCL;
static D CAPR=0;static int clsW();
// CAPR>0: at most 4 points of K in |z-+1|<=CAPR (Lemma 16 of L5R), at most 12 in |z|<=CAPR (Lemma 17 of L5R): candidates certainly in such a disc count at most so much
// CPF: patches (a,h,rad,cap): at most cap points of K in the two discs about (a,+-h) (spot.cpp); mirror images x->-x are separate patches
struct Pt{D a,h,r;int cap;D r1,r2;};static vector<Pt> PAT;static int verbW=0;
// Lemma 8: one disc of radius r about (x0,h) holds at most 7 (x0=0, r<=.02) or 4 (x0=+-1/2, r<=.01) points of K; the two discs about (x0,+-h) together 10 or 6, if no |yz| with y, z on different sides of l is a distance of A or one of |ya|,|za|.
// crossD: can |yz| be such a number for some h in [hl,hh]? (0<s<=.01)
static bool crossD(D x0,D hl,D hh,D r){D A=2*(hl-r)*(1-1e-9),B=hypot(2*(hh+r),2*r)*(1+1e-9);if(A<=.01)return true;auto hit=[&](D l,D h){return A<=h*(1+1e-9)&&B>=l*(1-1e-9);};if(hit(.99,1)||hit(1.98,2))return true;for(D m:{0.,1.,-1.}){D w=m==0?0:.01,d=fabs(x0-m);if(hit(hypot(max(0.,d-w-r),hl-r),hypot(d+w+r,hh+r)))return true;}return false;}
static int cap8(D x0,D hl,D hh,D r){bool c=crossD(x0,hl,hh,r);return x0==0?(c?14:10):(c?8:6);}
static bool inP(const W&z,const Pt&p){if(z.R==99)return false;D dx=max(fabs(z.x.l-p.a),fabs(z.x.h-p.a)),dh=min(max(fabs(z.h.l-p.h),fabs(z.h.h-p.h)),max(fabs(z.h.l+p.h),fabs(z.h.h+p.h)));return dx*dx+dh*dh<=p.r*p.r*(1-1e-12);}
// exact clique step with patch caps: K minus y = T, pairwise possible, at most cap[g] points in patch g (own patch: cap-1, y counted)
static bool capClq(const vector<W>&A,const vector<int>&grp,const vector<int>&cap,int need){int n=A.size();if(n>250)return false;CQG=grp;CQC=cap;CQI.assign(n,B2());CQT.assign(n,B2());B2 P;for(int i=0;i<n;i++){if(CQC[CQG[i]]>0)P.set(i);for(int j=0;j<i;j++)if(incW(A[i],A[j])){CQI[i].set(j);CQI[j].set(i);}}CQN=0;CQbest=0;bool r=cqS(P,CQC,{},need);if(verbW)printf(" capClq n %d nodes %ld best %d %s",n,CQN,CQbest,r?"no":"ok");return !r;}
// second pass (sw2.cpp): z can lie in no live place except the live patch about (a,+-h)
static bool(*ONLYP)(const W&,D,D,D)=0;
static int OWNC=getenv("OWNC")?atoi(getenv("OWNC")):99; // second pass: all points of K near y lie in the live patch, and OWNC is a cap for it (mid.sh)
static int boundW(){candW();if(POSTW)POSTW();int n0=LW.size();int b=clsW();lastN=n0;if(b<=GOAL||PAT.empty())return b;vector<vector<W>> d(PAT.size());vector<W> rest;
 int yp=-1;if(YH.l>=.1&&SV.h<=.01)for(D a:{0.,.5,-.5}){D RD=a==0?.0195:.0095,dl=(YH.h-YH.l)/2*(1+1e-9);/* spot.cpp: U1=RD=.02 (x=0), .01 (x=+-1/2) */if(dl<=.4*RD&&max(fabs(YX.l-a),fabs(YX.h-a))<=RD){PAT.insert(PAT.begin(),Pt{a,(YH.l+YH.h)/2,RD-dl,min(OWNC,cap8(a,YH.l,YH.h,RD)),0,RD-dl});yp=0;d.resize(PAT.size());break;}}struct Un{bool on;~Un(){if(on)PAT.erase(PAT.begin());}}un{yp==0};
 for(auto&z:LW){int k=-1;for(size_t i=0;i<PAT.size();i++){Pt p=PAT[i];if((int)i==yp)p.r=p.r2;if(inP(z,p)||(ONLYP&&ONLYP(z,p.a,p.h,p.r))){k=i;break;}}if(k<0)rest.push_back(z);else d[k].push_back(z);}
 int own=0;if(yp>=0){if(d[yp].empty())own=1;else{LW=d[yp];int g=GOAL;GOAL=1;own=min(clsW(),PAT[yp].cap);GOAL=g;}}/* points in the patch of y, y counted: the cap, or 1 + classes of the candidates in it */int s=yp>=0?-1:0; /* y itself is counted once in clsW(rest)=1+.. and once in its patch */int w=0;for(auto&z:rest)w+=z.R==99;if(verbW)printf("n %d plain %d yp %d rest %zu wild %d;",n0,b,yp,rest.size(),w);
 for(size_t k=0;k<PAT.size();k++){if((int)k==yp){s+=own;continue;}if(d[k].empty())continue;LW=d[k];int g=GOAL;GOAL=1;int c=clsW()-1;GOAL=g;s+=min(c,PAT[k].cap);if(verbW)printf(" (%g,%g):%zu,%d",PAT[k].a,PAT[k].h,d[k].size(),min(c,PAT[k].cap));}if(getenv("VR"))for(auto&z:rest)printf("   rest R%d e%d,%d e%d,%d x %.4f..%.4f h %.4f..%.4f fine %d\n",z.R,z.e1/5,z.e1%5,z.e2/5,z.e2%5,z.x.l,z.x.h,z.h.l,z.h.h,z.fine);int nr=rest.size();LW=rest;int g=GOAL;GOAL=max(1,g-s);int c=clsW();GOAL=g;lastN=n0;if(min(b,s+c)>GOAL&&getenv("CQL")){vector<W> A;vector<int> gr,cp;vector<W> r2;int nW=0; // Lemma W: at most 16 points of K with |z|<=.1, |x|>=2s
  cp={16,4,4,4,4};/* groups 1..4: at most 4 in each open quadrant */for(auto&z:rest){bool w=false;if(z.R!=99&&sq(z.x).h+sq(z.h).h<=.0099){D m=max(z.x.l,-z.x.h)-2*SV.h*(1+1e-12);if(m>=0)w=true;else if(z.fine||z.xf){bool o=true;for(int j=0;j<NS;j++)o&=fabsq(z.sx[j])<QT;if(o&&max(z.ex.l,-z.ex.h)>=2*KA.h*(1+1e-12))w=true;}}if(w){A.push_back(z);nW++;int sx=z.x.l>0?1:z.x.h<0?-1:0,sh=z.h.l>0?1:z.h.h<0?-1:0;if(z.fine){bool o=true;for(int j=0;j<NS;j++)o&=fabsq(z.sx[j])<QT&&fabsq(z.sh[j])<QT;if(o){if(!sx)sx=z.ex.l>0?1:z.ex.h<0?-1:0;if(!sh)sh=z.eh.l>0?1:z.eh.h<0?-1:0;}}gr.push_back(sx&&sh?1+(sx>0)+2*(sh>0):0);}else r2.push_back(z);}if(verbW)printf(" W %d",nW);
  for(size_t k=0;k<PAT.size();k++){int id=cp.size();cp.push_back((int)k==yp?own-1:PAT[k].cap);for(auto&z:d[k])A.push_back(z),gr.push_back(id);}for(auto&z:r2){if(getenv("VR2")&&z.R!=99)printf("   r2 R%d e%d%d,%d x %.2g..%.2g (%.3g) h %.2g..%.2g (%.3g) fine %d\n",z.R,z.e1/5,z.e1%5,z.e2,z.x.l,z.x.h,z.ex.c,z.h.l,z.h.h,z.eh.c,z.fine);gr.push_back(cp.size());cp.push_back(1);A.push_back(z);}if(capClq(A,gr,cp,GOAL))return GOAL;}if(verbW)printf(" rest %d\n",c);return min(b,s+c);}
static int clsW(){int n=LW.size();lastN=n;if(1+n<=GOAL)return 1+n;if(n>600)return 999;static vector<char>M;M.assign(n*n,0);vector<int>o(n),dg(n,0);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=incW(LW[i],LW[j]);if(!c&&LW[i].R!=99&&LW[j].R!=99&&ltype(LW[i],LW[j]))c=2;M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}
  int best=999;for(int ps=0;ps<2;ps++){if(ps){if(NODEEP||best>GOAL+60)break;for(int i=0;i<n;i++){if(LW[i].R==99)continue;EPO++;XNUM=LW[i].x;XDEN=I(1);for(int j=0;j<n;j++)if(j!=i&&M[i*n+j]!=1&&LW[j].R!=99&&!mayOrb(LW[i].x,LW[i].h,LW[j].x,LW[j].h)){incW(LW[i],LW[j]);if(deep(syz,sdm,sm_,XNUM,XDEN)){if(!M[i*n+j])dg[i]--,dg[j]--;M[i*n+j]=M[j*n+i]=1;}}}}
  iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;vector<char>wt;for(int i:o){int k0=-1;for(size_t k=0;k<cl.size();k++){bool ok=true,two=false;for(int j:cl[k]){char v=M[i*n+j];if(!v){ok=false;break;}two|=v==2;}if(!ok)continue;if(!two||wt[k]==2){cl[k].push_back(i);k0=-2;break;}if(k0<0)k0=k;}if(k0==-2)continue;if(k0>=0)cl[k0].push_back(i),wt[k0]=2;else cl.push_back({i}),wt.push_back(1);}
    int sw=1;for(char w:wt)sw+=w;if(sw<best)best=sw,BCL=cl;if(best<=GOAL)return best;if(best>GOAL+8)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}}
  if(best>GOAL&&GOAL>1&&getenv("CQL")&&clqM(vector<char>(M),n,GOAL))best=GOAL;return best;}
static const D SR[NS][3]={{.137,.719,.377},{.853,.311,.911},{.411,.097,.583},{.291,.883,.173}};
// the height of a corner: 48 v^2 is a whole number (corners.txt); the exact root, not the double number v
static QF hq(D v){D n=rint(48*v*v);if(fabs(48*v*v-n)>1e-13){puts("corner");exit(1);}return sqrtq(QF(n)/QF(48));}
static I mkA(D v,D dv,D h,D lo,D hi,int g){I o;o.c=v;o.g[g]=dv*h;o.r=h*h/2+4e-15;o.fin();o.cut(lo-1e-15,hi+1e-15);return o;}
// chart 0: y=(p,q), eps=c. chart 1 (inner): on stratum, normal offset eps*q, c=eps. chart 2: offset +-eps, c=eps*q. strata: kind 0 line x=v ; 1 circle centre v0 radius v. p = height or angle
static void boxW(int ch,int kind,D v0,D v,D p0,D p1,D q0,D q1,D e1,int sgn){I P=par(p0,p1,0),Q=par(q0,q1,1);P.cut(p0,p1);Q.cut(q0,q1);setE(e1,ch==2||ch==6?Q:I(1));
  // chart 5: y=(v0,v)+eps*(p,q), s=eps ; chart 6: y=(v0,v)+eps*(side), s=eps*q ; side sgn 1: (1,p) 2: (-1,p) 3: (p,1) 4: (p,-1)
  if(ch>=5){for(int j=0;j<NS;j++){D p=p0+(p1-p0)*SR[j][0],q=q0+(q1-q0)*SR[j][1];SX[j]=v0;SH[j]=hq(v);SK[j]=ch==6?q:1;if(ch==5){SU1[j]=p;SU2[j]=q;}else{SU1[j]=sgn==1?1:sgn==2?-1:p;SU2[j]=sgn==3?1:sgn==4?-1:p;}}
    Y0x=I(v0);Y0h=I(v-1e-15,v+1e-15);if(ch==5){Y1x=P;Y1h=Q;}else{Y1x=sgn==1?I(1):sgn==2?I(-1):P;Y1h=sgn==3?I(1):sgn==4?I(-1):P;}setYW();return;}for(int j=0;j<NS;j++){D p=p0+(p1-p0)*SR[j][0],q=q0+(q1-q0)*SR[j][1];SK[j]=ch==2?q:1;
   if(ch==0){SX[j]=p;SH[j]=q;SU1[j]=SU2[j]=0;}else{D u=ch==1?q:sgn;if(kind==0){SX[j]=v;SH[j]=p;SU1[j]=u;SU2[j]=0;}else{QF C=cosq(QF(p)),S=sinq(QF(p));SX[j]=v0+v*C;SH[j]=v*S;SU1[j]=u*C;SU2[j]=u*S;}}}
  if(ch==0){Y0x=P;Y0h=Q;Y1x=Y1h=I(0);}else{I u=ch==1?Q:I(sgn);if(kind==0){Y0x=I(v);Y0h=P;Y1x=u;Y1h=I(0);}else{D c=(p0+p1)/2,h=(p1-p0)/2*(1+1e-14)+1e-15;I C=mkA(cos(c),-sin(c),h,cos(p1),cos(p0),0),S=mkA(sin(c),cos(c),h,min(sin(p0),sin(p1)),p0<M_PI/2&&p1>M_PI/2?1:max(sin(p0),sin(p1)),0);Y0x=I(v0)+I(v)*C;Y0h=I(v)*S;Y1x=u*C;Y1h=u*S;}}
  setYW();}

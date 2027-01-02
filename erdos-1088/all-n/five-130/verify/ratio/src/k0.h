// first-order engine at c->0. small parameter EP in [0,ep1], c=EP*KA. a_i=PP+c*QQ. y=Y0+EP*Y1, z=z0+EP*ze. Two lengths^2 U=U0+EP*U1, V=V0+EP*V1 with U0==V0 identically on the box are compared through U1,V1.
#include "kk.h"
#include "qs.h"
static bool LTYPE=!getenv("NOLT");
static const int NS=4;static I EP,KA,Y0x,Y0h,Y1x,Y1h;static QF SX[NS],SH[NS],SU1[NS],SU2[NS],SK[NS]; // samples of Y0, Y1, KA
static I P0[5],P1_[5];static I LA;static QF SL[NS];static bool DROPD=false; /* chart 3: no point at distance c, 2c (Lemma 14) */static int CHB=0; // K0: everything scaled by LA (=c, chart A; =rho, chart B); indices 3,4: functional LA*|z|^2-+2x instead of |z-+1|^2
static int dd0[6]={1,0,2,0,0,0},dd1[6]={0,0,0,0,0,0};static const int bh[5]={0,0,0,1,-1};
struct W{I x0,h0,ex,eh,x,h;QF sx[NS],sh[NS];bool fine;int R,e1,e2;I U0[5],U1[5],U[5];QF sU[NS][5];};
static vector<W> LW;static W YW;static long nWild=0;
static I f2(const I&a,const I&a1,const I&b,const I&b1){return I(2)*(a*a1+b*b1)+EP*(sq(a1)+sq(b1));} // first-order part of a^2+b^2
static void finW(W&z){{I N=sq(z.x)+sq(z.h),N0=sq(z.x0)+sq(z.h0),N1=z.fine?f2(z.x0,z.ex,z.h0,z.eh):I(0);if(z.fine)N=meet(N,N0+EP*N1);for(int b=3;b<5;b++){z.U[b]=LA*N-I(2*bh[b])*z.x;z.U0[b]=LA*N0-I(2*bh[b])*z.x0;if(z.fine){z.U1[b]=LA*N1-I(2*bh[b])*z.ex;z.U[b]=meet(z.U[b],z.U0[b]+EP*z.U1[b]);}for(int j=0;j<NS;j++)z.sU[j][b]=SL[j]*(z.sx[j]*z.sx[j]+z.sh[j]*z.sh[j])-2*bh[b]*z.sx[j];}}
  for(int b=0;b<3;b++){I dx=z.x-AX[b];z.U[b]=sq(dx)+sq(z.h);z.U0[b]=sq(z.x0-P0[b])+sq(z.h0);if(z.fine){z.U1[b]=f2(z.x0-P0[b],z.ex-P1_[b],z.h0,z.eh);z.U[b]=meet(z.U[b],z.U0[b]+EP*z.U1[b]);}z.U[b].cut(max(0.,z.U[b].l),z.U[b].h);for(int j=0;j<NS;j++)z.sU[j][b]=(z.sx[j]-PP[b])*(z.sx[j]-PP[b])+z.sh[j]*z.sh[j];}}
static inline bool same(const QF*a,const QF*b,int st){for(int j=0;j<NS;j++)if(!(fabsq(a[j*st]-b[j*st])<QT))return false;return true;}
static inline bool ovW(const W&y,int a,const W&z,int b){if((a<3)!=(b<3))return false;if(!ov(y.U[a],z.U[b]))return false;if(y.fine&&z.fine&&same(&y.sU[0][a],&z.sU[0][b],5)&&!ov(y.U1[a],z.U1[b]))return false;return true;}
static void setE(D e1,const I&ka){EP=par(0,e1,2);EP.cut(0,e1);KA=ka;NOTRI=true;LTYPE=CHB;static const int H3[3]={0,1,-1};for(int i=0;i<3;i++){PP[i]=CHB?0:H3[i];QQ[i]=CHB?H3[i]:0;P0[i]=I(PP[i]);P1_[i]=I(QQ[i])*KA;AX[i]=P0[i]+EP*P1_[i];}for(int i=3;i<5;i++)PP[i]=QQ[i]=0,AX[i]=P0[i]=P1_[i]=I(0);SV=EP*KA;SV.cut(0,SV.h);dd0[0]=CHB?0:1;dd0[2]=CHB?0:2;dd1[0]=CHB?1:0;dd1[2]=CHB?2:0;for(int i=0;i<6;i++)DV[i]=I(dd0[i])+SV*I(dd1[i]),D2[i]=sq(DV[i]);}
static void setYW(){W&z=YW;z.x0=Y0x;z.h0=Y0h;z.ex=Y1x;z.eh=Y1h;z.x=Y0x+EP*Y1x;z.h=Y0h+EP*Y1h;z.h.cut(max(0.,z.h.l),z.h.h);z.fine=true;z.R=-1;for(int j=0;j<NS;j++)z.sx[j]=SX[j],z.sh[j]=SH[j];finW(z);YX=z.x;YH=z.h;for(int i=0;i<5;i++)YU[i]=z.U[i];}
static inline I SQ(const I&a){return sq(a);}static inline QF SQ(QF a){return a*a;}static inline I RT(const I&a){return sqr(a);}static inline QF RT(QF a){return sqrtq(a);}static inline I IV(const I&a){return inv(a);}static inline QF IV(QF a){return 1/a;}
static inline bool bad0(const I&a){return a.l<=0;}static inline bool bad0(QF a){return a<=0;}static inline bool neg0(const I&a){return a.h<0;}static inline bool neg0(QF a){return a<0;}
// crossing of |yz|=R and edge (a,b), sign sg. 0 ok, 1 empty, 2 not resolvable
template<class T>static int cr1(int R,int a,int b,int sg,T x,T h,const T*A,const T*DD,T&zx,T&zh){auto U=[&](int i){return SQ(x-A[i])+SQ(h);};T Ua=U(a),p,N,nx;
  if(R>=5&&R<10){int s=R-5;T si=A[s]-A[b];p=(U(b)-SQ(si))*T(.5);nx=x-A[s];N=U(s);}else{T d=R<5?(A[b]-A[R])*(A[b]+A[R]-T(2)*x):U(b)-SQ(DD[R-10]);p=(Ua+d)*T(.5);nx=x-A[b];N=U(b);}
  if(bad0(N))return 2;T k2=Ua*N-SQ(p);if(neg0(k2))return 1;T k=RT(k2),in=IV(N);if(sg)k=-k;zx=(p*nx-k*h)*in+A[b];zh=(p*h+k*nx)*in;return 0;}
// second test: further edges
static bool okW(const W&z,u8 rem,u32 al,int e,int e2){if(!rem)return true;int a=e/5,b=e%5;u32 m=0;for(int f=0;f<25;f++)if(al>>f&1&&(HF(f)&rem)&&ovW(YW,f/5,z,f%5))m|=1u<<f;int id=(a==b),an=(NEG[a]==b);if(e2>=0)id+=e2/5==e2%5,an+=NEG[e2/5]==e2%5;if(id>1||an>1)return false;CHO[0]=e;NCH=1;if(e2>=0)CHO[NCH++]=e2;return cover(rem,m,id,an);}
static void wildW(int e,int R){W z;z.R=99;z.e1=e;z.e2=R;z.fine=false;LW.push_back(z);LW.push_back(z);nWild++;}
static void candW(){EPO++;XNUM=YX;XDEN=I(1);LW.clear();
  for(int k=1;k<4;k++){W z=YW;z.R=17;z.e1=k;z.e2=-1;if(k>1){z.x=-z.x;z.x0=-z.x0;z.ex=-z.ex;for(QF&t:z.sx)t=-t;}if(k&1){z.h=-z.h;z.h0=-z.h0;z.eh=-z.eh;for(QF&t:z.sh)t=-t;}finW(z);LW.push_back(z);}
  const int*d0=dd0,*d1=dd1;I DF[6],DB[6];QF DS[6],AS[5];for(int i=0;i<6;i++)DF[i]=DV[i],DB[i]=I(d0[i]),DS[i]=d0[i];for(int i=0;i<5;i++)AS[i]=PP[i];
  for(int R=0;R<13;R++){if(R==3||R==4||R==8||R==9||R==11||(R>=10&&DROPD))continue;CY=R<5?R:-1;int s=R<5?R:R<10?R-5:-1;u8 rem=255&~(s>=0?HS[s]:HD[R-10]);int f0=s>0?6*NEG[s]:(R>=14?0:-1),f1=R>0&&R<5?5*R+NEG[R]:-1;u32 al=ALL;if(R>=5&&R<10)for(int a=0;a<5;a++)al&=~(1u<<(5*a+s));
    for(int q=-2;q<25;q++){int e=q==-2?f0:q==-1?f1:q;if(e<0||(q>=0&&(e==f0||e==f1))||!(al>>e&1))continue;int a=e/5,b=e%5;if(a>2||b>2)continue;al&=~(1u<<e);u32 al1=drop(al,e);u8 rm=rem&~HF(e);{u8 c=0;for(int f=0;f<25;f++)if(al1>>f&1)c|=HF(f);if(rm&~c)continue;}
      if(R>=5&&R<10&&s==b)continue;
      for(int sg=0;sg<2;sg++){W z;z.R=R;z.e1=e;z.e2=-1;if(CHB&&R>=10){ // |yz|=d1*EP: z0=y0
          z=YW;z.R=R;z.e1=e;z.e2=-1;z.fine=true;I m1x=I(2)*Y0x-I(2)*P0[b],m1h=I(2)*Y0h;/* ze=Y1+w, |w|=d1*KA: m1.w = U1_y[a]-m1.(Y1-P1b)-EP|Y1+w-P1b|^2 */
          I d=I(d1[R-10])*KA;I lim(-d.h,d.h);I zz=sq(Y1x-P1_[b]+lim)+sq(Y1h+lim);I w=YW.U1[a]-m1x*(Y1x-P1_[b])-m1h*Y1h-EP*zz;I mm=sq(m1x)+sq(m1h);I k2=sq(d)*mm-sq(w);if(k2.h<0)continue;I k=sqr(k2);if(sg)k=-k;I im=inv(mm);z.ex=(m1x*w-m1h*k)*im;z.eh=(m1h*w+m1x*k)*im;z.ex.cut(-d.h,d.h);z.eh.cut(-d.h,d.h);z.ex=Y1x+z.ex;z.eh=Y1h+z.eh;z.x=Y0x+EP*z.ex;z.h=Y0h+EP*z.eh;finW(z);z.U[b]=meet(z.U[b],YU[a]);if(!okW(z,rm,al1,e,-1))continue;LW.push_back(z);continue;}
        int r=cr1<I>(R,a,b,sg,YX,YH,AX,DF,z.x,z.h);if(r==1)continue;if(r==2){wildW(e,R);break;}
        int r0=cr1<I>(R,a,b,sg,Y0x,Y0h,P0,DB,z.x0,z.h0);z.fine=r0==0;for(int j=0;j<NS;j++)if(cr1<QF>(R,a,b,sg,SX[j],SH[j],AS,DS,z.sx[j],z.sh[j]))z.sx[j]=z.sh[j]=NAN;
        if(z.fine){ // two linear equations for ze: m1.ze=v1, m2.ze=v2
          I m1x=z.x+z.x0-AX[b]-P0[b],m1h=z.h+z.h0,v1=YW.U1[a]+m1x*P1_[b],m2x,m2h,v2;
          if(R>=5&&R<10){I nx=AX[s]-YX,nh=-YH;m2x=I(2)*nx;m2h=I(2)*nh;I t=(I(2)*P0[s]*P1_[s]+EP*sq(P1_[s]))-f2(Y0x,Y1x,Y0h,Y1h);v2=t-I(2)*(z.x0*(P1_[s]-Y1x)-z.h0*Y1h);}
          else{m2x=z.x+z.x0-YX-Y0x;m2h=z.h+z.h0-YH-Y0h;I V1;if(R<5)V1=YW.U1[s];else{int d=R-10;V1=KA*(I(2*d0[d]*d1[d])+SV*I(d1[d]*d1[d]));}v2=V1+m2x*Y1x+m2h*Y1h;}
          I det=m1x*m2h-m1h*m2x;if(z0(det))z.fine=false;else{I id=det.l>0?inv(det):-inv(-det);z.ex=(v1*m2h-v2*m1h)*id;z.eh=(m1x*v2-m2x*v1)*id;}}
        finW(z);z.U[b]=meet(z.U[b],YU[a]);if(!okW(z,rm,al1,e,-1))continue;LW.push_back(z);}}}
  CY=-1;
  for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(a>2||b>2||s>2||r>2)continue;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f];u32 al=ALL&~((2u<<f)-1);al=drop(drop(al,e),f);{u8 c=0;for(int g=0;g<25;g++)if(al>>g&1)c|=HE[g];if(rm&~c)continue;}
     int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];W z;z.R=16;z.e1=e;z.e2=f;z.fine=true;
     // F(s+a-2x)=G(r+b-2x'), F=p+c q, G=p1+c q1
     if(!p1&&p){ // right side O(c): x near the midpoint of s,a
       I F=I(p)+I(q)*SV;I R_=sqr(YU[a]);I X2;X2=I(2*-R_.h,2*R_.h)+I(2)*AX[b];I lhs=F*(AX[s]+AX[a]-I(2)*YX),rhs=SV*I(q1)*(AX[r]+AX[b]-X2);if(!ov(lhs,rhs))continue;
       bool idt=true;for(int j=0;j<NS;j++)idt&=fabsq(PP[s]+PP[a]-2*SX[j])<QT;if(!idt){wildW(e,f);continue;}
       I l1=F*(P1_[s]+P1_[a]-I(2)*Y1x);if(!ov(l1,KA*I(q1)*(AX[r]+AX[b]-X2)))continue;if(KA.l<=0){wildW(e,f);continue;}
       I w=(P1_[s]+P1_[a]-I(2)*Y1x)*inv(KA*I(2*abs(q1)));if(q1<0)w=-w;z.x0=I((PP[r]+PP[b])*.5)-I(p)*w;z.ex=(P1_[r]+P1_[b])*I(.5)-KA*I(q)*w;for(int j=0;j<NS;j++)z.sx[j]=(PP[r]+PP[b])*.5-p*((QQ[s]+QQ[a])*SK[j]-2*SU1[j])/(2*SK[j]*q1);}
     else if(!p1&&!p){QF g=(QF)q/q1;z.x0=I((PP[r]+PP[b])*.5)-I(q)*I(.5)*(I(PP[s]+PP[a])-I(2)*Y0x)*(q1>0?inv(I(q1)):-inv(I(-q1)));z.ex=(P1_[r]+P1_[b])*I(.5)-I(q)*I(.5)*(P1_[s]+P1_[a]-I(2)*Y1x)*(q1>0?inv(I(q1)):-inv(I(-q1)));for(int j=0;j<NS;j++)z.sx[j]=(PP[r]+PP[b])*.5-g*.5*(PP[s]+PP[a]-2*SX[j]);}
     else{I G0(p1),G1=KA*I(q1),G=G0+EP*G1,F0(p),F1=KA*I(q);I ig=p1>0?inv(G):-inv(-G);I ig0=p1>0?inv(G0):-inv(-G0);I B0=I(PP[s]+PP[a])-I(2)*Y0x,B1=P1_[s]+P1_[a]-I(2)*Y1x,BB=AX[s]+AX[a]-I(2)*YX;
       z.x0=I((PP[r]+PP[b])*.5)-F0*B0*ig0*I(.5);z.x=(AX[r]+AX[b])*I(.5)-(F0+EP*F1)*BB*ig*I(.5);// G(x'-m)= -F B/2, m=(r+b)/2 ; x'-m=: k, G k = -FB/2: G ke + G1 k0 = -(F B1 + F1 B0)/2
       I k0=-F0*B0*ig0*I(.5);z.ex=(P1_[r]+P1_[b])*I(.5)+(-((F0+EP*F1)*B1+F1*B0)*I(.5)-G1*k0)*ig;for(int j=0;j<NS;j++)z.sx[j]=(PP[r]+PP[b])*.5-(QF)p*(PP[s]+PP[a]-2*SX[j])/(2.*p1);}
     z.x=z.x0+EP*z.ex;I wx=z.x-AX[b];I h2=YU[a]-sq(wx);if(h2.h<=0)continue;I h=sqr(h2);I h20=YW.U0[a]-sq(z.x0-P0[b]);if(h20.h<0)h20=I(0);I h0=sqr(h20);QF sh[NS];for(int j=0;j<NS;j++)sh[j]=sqrtq((SX[j]-PP[a])*(SX[j]-PP[a])+SH[j]*SH[j]-(z.sx[j]-PP[b])*(z.sx[j]-PP[b]));
     I hs=h+h0;bool fi=hs.l>0;I eh;if(fi)eh=(YW.U1[a]-(z.x+z.x0-AX[b]-P0[b])*(z.ex-P1_[b]))*inv(hs);
     for(int sg=0;sg<2;sg++){W w=z;w.fine=fi;w.h=sg?-h:h;w.h0=sg?-h0:h0;w.eh=sg?-eh:eh;for(int j=0;j<NS;j++)w.sh[j]=sg?-sh[j]:sh[j];finW(w);w.U[b]=meet(w.U[b],YU[a]);w.U[r]=meet(w.U[r],YU[s]);if(!okW(w,rm,al,e,f))continue;LW.push_back(w);}}
}
// 2 = only the local pair type of Lemma 14 is possible (x'/x=((1-c)/(1+c))^+-1): at most two points of K are pairwise of this type
static bool ltype(const W&y,const W&z){if(!LTYPE)return false;if(!((y.h.l>0&&z.h.l>0)||(y.h.h<0&&z.h.h<0)))return false;if(syz||(sdm&~5))return false;static const u32 OK=1u<<0|1u<<1|1u<<2|1u<<5|1u<<6|1u<<7|1u<<10|1u<<11|1u<<12|1u<<18|1u<<24;if(sm_&~OK)return false;
  D w=max(fabs(y.x.h-z.x.l),fabs(z.x.h-y.x.l))*(1+1e-12);D ax=min(y.x.l>0?y.x.l:y.x.h<0?-y.x.h:0.,z.x.l>0?z.x.l:z.x.h<0?-z.x.h:0.);return ax>(2*w+SV.h)*(1+1e-12);}
static bool incW(const W&y,const W&z){if(y.R==99||z.R==99)return false;I e=sq(y.x-z.x)+sq(y.h-z.h),e1;bool fi=y.fine&&z.fine;QF s0[NS];bool nul=false;I g2;
  if(fi){I dx=y.x0-z.x0,dh=y.h0-z.h0,gx=y.ex-z.ex,gh=y.eh-z.eh;e1=f2(dx,gx,dh,gh);e=meet(e,sq(dx)+sq(dh)+EP*e1);e.cut(max(0.,e.l),e.h);nul=true;for(int j=0;j<NS;j++){QF a=y.sx[j]-z.sx[j],b=y.sh[j]-z.sh[j];s0[j]=a*a+b*b;nul&=fabsq(a)+fabsq(b)<QT;}if(nul){g2=sq(gx)+sq(gh);e=meet(e,sq(EP)*g2);}}
  u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(ovW(y,a,z,b))m|=1u<<(5*a+b);int yz=0,dm=0;
  auto t=[&](const W&w,int a){if(!ov(e,w.U[a]))return false;if(fi){bool q=true;for(int j=0;j<NS;j++)q&=fabsq(s0[j]-w.sU[j][a])<QT;if(q&&!nul&&!ov(e1,w.U1[a]))return false;}return true;};
  for(int a=0;a<3;a++)if(t(y,a)||t(z,a))yz|=1<<a;
  const int*d0=dd0,*d1=dd1;
  for(int d=0;d<3;d+=2){if(!ov(e,D2[d]))continue;if(fi){if(nul){if(d0[d]==0&&!ov(g2,sq(KA)*I(d1[d]*d1[d])))continue;}else if(d0[d]){bool q=true;for(int j=0;j<NS;j++)q&=fabsq(s0[j]-d0[d]*d0[d])<QT;if(q&&!ov(e1,KA*(I(2*d0[d]*d1[d])+SV*I(d1[d]*d1[d]))))continue;}}dm|=1<<d;}
  if(SABK==2)m&=~(1u<<6);if(SABK==3)yz=0;if(SABK==4)dm=0;sm_=m;syz=yz;sdm=dm;
  for(int k=0;k<8;k++){if(yz&TM[k])continue;const int*t=TT[k];if(dm>>PD[t[0]][t[1]]&1||dm>>PD[t[0]][t[2]]&1||dm>>PD[t[1]][t[2]]&1)continue;bool g=true;for(int i=0;i<3&&g;i++)for(int j=0;j<3;j++)if(m>>(5*t[i]+t[j])&1){g=false;break;}if(g)return true;}return false;}
static void(*POSTW)()=0;
static vector<vector<int>> BCL;
// exact clique step: K minus y is a set T of candidates with no separated pair (M=1), no three pairwise L-type (M=2), at most cap[g] in group g.
// returns true if PROVED |T|<=need-1 (need=GOAL, so |K|<=GOAL); false = larger set exists or node limit.
typedef bitset<256> B2;static vector<char> MC_;static long CQN,CQL=getenv("CQL")?atol(getenv("CQL")):3000;static int CQ_n;static vector<B2> CQA,CQI,CQT;static vector<int> CQG,CQC;static long CQst[4];static int CQbest;
static int cqB(const B2&P,vector<int>&cap){int s=0;B2 R=P;static thread_local vector<int> cnt;int ng=cap.size();vector<int> c(ng,0);// colours per group
  while(R.any()){int i=R._Find_first();int g=CQG[i];B2 Q=R;R.reset(i);Q&=CQI[i];B2 K;for(int j=Q._Find_first();j<256;j=Q._Find_next(j))if(CQG[j]==g){R.reset(j);Q&=CQI[j];}c[g]++;}
  for(int g=0;g<ng;g++)s+=min(c[g],cap[g]);return s;}
static int cqB0(const B2&P,const vector<int>&cap){int s=0;B2 R=P;while(R.any()){int i=R._Find_first();B2 Q=R&CQI[i];R.reset(i);for(int j=Q._Find_first();j<256;j=Q._Find_next(j)){R.reset(j);Q&=CQI[j];}s++;}return s;}
// true = exists/unknown
static bool cqS(B2 P,vector<int> cap,vector<int> sel,int need){if((int)sel.size()>CQbest)CQbest=sel.size();if(need<=0)return true;if(++CQN>CQL)return true;
  for(;;){if((int)P.count()<need)return false;if(cqB0(P,cap)<need||cqB(P,cap)<need)return false;if(++CQN>CQL)return true;
    int v=-1,bd=-1;for(int i=P._Find_first();i<256;i=P._Find_next(i)){int d=(P&CQI[i]).count();if(d>bd)bd=d,v=i;}
    if(bd==0){/* no separated pairs left: only caps and L-triangles */ }
    B2 N=P;N.reset(v);N&=~CQI[v];vector<int> c2=cap;int g=CQG[v];c2[g]--;if(c2[g]<=0)for(int j=N._Find_first();j<256;j=N._Find_next(j))if(CQG[j]==g)N.reset(j);
    for(int u:sel)if(CQT[v][u])N&=~(CQT[v]&CQT[u]);vector<int> s2=sel;s2.push_back(v);if(cqS(N,c2,s2,need-1))return true;P.reset(v);}}
static int boundW0(){candW();if(POSTW)POSTW();int n=LW.size();lastN=n;if(1+n<=GOAL)return 1+n;if(n>600)return 999;static vector<char>M;M.assign(n*n,0);vector<int>o(n),dg(n,0);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=incW(LW[i],LW[j]);if(!c&&LW[i].R!=99&&LW[j].R!=99&&ltype(LW[i],LW[j]))c=2;M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}
  MC_=M;int best=999;for(int ps=0;ps<2;ps++){if(ps){if(NODEEP||best>GOAL+60)break;for(int i=0;i<n;i++){if(LW[i].R==99)continue;EPO++;XNUM=LW[i].x;XDEN=I(1);for(int j=0;j<n;j++)if(j!=i&&M[i*n+j]!=1&&LW[j].R!=99&&!mayOrb(LW[i].x,LW[i].h,LW[j].x,LW[j].h)){incW(LW[i],LW[j]);if(deep(syz,sdm,sm_,XNUM,XDEN)){if(!M[i*n+j])dg[i]--,dg[j]--;M[i*n+j]=M[j*n+i]=1;}}}MC_=M;}
  iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;vector<char>wt;for(int i:o){int k0=-1;for(size_t k=0;k<cl.size();k++){bool ok=true,two=false;for(int j:cl[k]){char v=M[i*n+j];if(!v){ok=false;break;}two|=v==2;}if(!ok)continue;if(!two||wt[k]==2){cl[k].push_back(i);k0=-2;break;}if(k0<0)k0=k;}if(k0==-2)continue;if(k0>=0)cl[k0].push_back(i),wt[k0]=2;else cl.push_back({i}),wt.push_back(1);}
    int sw=1;for(char w:wt)sw+=w;if(sw<best)best=sw,BCL=cl;if(best<=GOAL)return best;if(best>GOAL+8)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}}
  return best;}
static int boundW(){MC_.clear();int b=boundW0();if(b<=GOAL||getenv("NOCLQ"))return b;int n=LW.size();if(n>250||(int)MC_.size()!=n*n)return b;CQst[0]++;CQG.resize(n);for(int i=0;i<n;i++)CQG[i]=i;CQC.assign(n,1);
  CQI.assign(n,B2());CQT.assign(n,B2());for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){if(MC_[i*n+j]==1)CQI[i].set(j);if(MC_[i*n+j]==2)CQT[i].set(j);}
  B2 P;for(int i=0;i<n;i++)P.set(i);CQN=0;CQbest=0;bool r=cqS(P,CQC,{},GOAL);CQst[r?(CQN>CQL?2:3):1]++;return r?b:GOAL;}
static const D SR[NS][3]={{.137,.719,.377},{.853,.311,.911},{.411,.097,.583},{.291,.883,.173}};
static I mkA(D v,D dv,D h,D lo,D hi,int g){I o;o.c=v;o.g[g]=dv*h;o.r=h*h/2+4e-15;o.fin();o.cut(lo-1e-15,hi+1e-15);return o;}
static D LAM1=0,LAM0=0;
// chart A (CHB=0): y=(p,q) in units c, LA=c in [l0,l1]. chart B: y=(cos p,sin p), LA=rho in [q0,q1], EP=c/rho in [0,e1]. chart V (ch 2): y=(EP*p,1), LA=q, c/h=EP. ch 3: y=(EP,1), c/h=EP*p
static void boxK(int ch,D p0,D p1,D q0,D q1,D e1){CHB=ch>0;DROPD=ch==3||(ch==2&&p0>=10&&p1*e1<=.4);I P=par(p0,p1,0),Q=par(q0,q1,1);P.cut(p0,p1);Q.cut(q0,q1);setE(ch?e1:0,ch==3?P:I(1));if(!ch){LA=par(LAM0,LAM1,2);LA.cut(LAM0,LAM1);}else LA=Q;
  for(int j=0;j<NS;j++){QF p=p0+(QF)(p1-p0)*SR[j][0],q=q0+(QF)(q1-q0)*SR[j][1];SK[j]=1;SU1[j]=SU2[j]=0;if(!ch){SX[j]=p;SH[j]=q;SL[j]=LAM0+(QF)(LAM1-LAM0)*SR[j][2];}else{SL[j]=q;if(ch==1)SX[j]=cosq(p),SH[j]=sinq(p);else SX[j]=0,SH[j]=1,SU1[j]=ch==3?1:p,SK[j]=ch==3?p:1;}}
  Y1x=Y1h=I(0);if(!ch){Y0x=P;Y0h=Q;}else if(ch==1){D c=(p0+p1)/2,h=(p1-p0)/2*(1+1e-14)+1e-15;Y0x=mkA(cos(c),-sin(c),h,cos(p1),cos(p0),0);Y0h=mkA(sin(c),cos(c),h,sin(p0),sin(p1),0);}else{Y0x=I(0);Y0h=I(1);Y1x=ch==3?I(1):P;}
  setYW();if(ch==1)for(int i=0;i<3;i++){YW.U0[i]=I(1);YW.U1[i]=I(-2*QQ[i])*Y0x+EP*I(QQ[i]*QQ[i]);YW.U[i]=meet(YW.U[i],I(1)+EP*YW.U1[i]);YU[i]=YW.U[i];}}

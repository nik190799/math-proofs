// kf6.h: every quantity Q is carried as J=(enclosure on the box (base class I), d: enclosure of dQ/ds for s in [0,s1], S: samples of Q(s=0) at NS parameter points, four near the box and four in it).
// Duals only for boxes with s0=0 (DUA): if the samples of Q-Q' vanish (identity at s=0), then Q-Q' = s*(d-d')(xi), so for s>0 Q=Q' needs d,d' to overlap.
#include "kk0.h"
#include "clq0.h"
#include "qs.h"
static const int NS=8;static bool DU=!getenv("NODU"),DUA=false;
struct J:I{I d;QF S[NS];J(D a=0):I(a),d(0){for(QF&t:S)t=a;}J(const I&a):I(a),d(0){for(QF&t:S)t=isc(a)?a.c:NAN;}J(D a,D b):I(a,b),d(0){for(QF&t:S)t=NAN;}const I&v()const{return *this;}I&v(){return *this;}};
static inline J operator+(const J&a,const J&b){J o(a.v()+b.v());o.d=a.d+b.d;for(int i=0;i<NS;i++)o.S[i]=a.S[i]+b.S[i];return o;}
static inline J operator-(const J&a){J o(-a.v());o.d=-a.d;for(int i=0;i<NS;i++)o.S[i]=-a.S[i];return o;}
static inline J operator-(const J&a,const J&b){return a+(-b);}
static inline J operator*(const J&a,const J&b){J o(a.v()*b.v());o.d=a.d*b.v()+a.v()*b.d;for(int i=0;i<NS;i++)o.S[i]=a.S[i]*b.S[i];return o;}
static const I BIG(-1e12,1e12);
static inline J sq(const J&a){J o(sq(a.v()));o.d=I(2)*(a.v()*a.d);for(int i=0;i<NS;i++)o.S[i]=a.S[i]*a.S[i];return o;}
static inline J inv(const J&a){J o(inv(a.v()));o.d=isz(a.d)?I(0):-(a.d*sq(o.v()));for(int i=0;i<NS;i++)o.S[i]=1/a.S[i];return o;}
static inline J sqr(const J&a){J o(sqr(a.v()));if(isz(a.d))o.d=I(0);else if(o.l>1e-9)o.d=a.d*inv(o.v())*I(.5);else o.d=BIG;for(int i=0;i<NS;i++)o.S[i]=sqrtq(a.S[i]);return o;}
static inline bool idt(const J&a,const J&b){if(!DU||!DUA)return false;for(int i=0;i<NS;i++)if(!(fabsq(a.S[i]-b.S[i])<QT))return false;return true;}
static inline bool ov(const J&a,const J&b){if(!ov(a.v(),b.v()))return false;return !idt(a,b)||ov(a.d,b.d);}
static const J JZ(0.);static inline bool z0(const J&a){return z0(a.v())&&(!idt(a,JZ)||z0(a.d));}
static inline J meet(const J&a,const J&b){J o=a;o.v()=meet(a.v(),b.v());o.d=meet(a.d,b.d);return o;}
static J jAX[5],jD2[6],jSV;
static J TAU,XI,SG,HH,TT_,N0;static bool VC=false; // VC: chart V (tau may be 0)
static J wy[5];static const J R3=sqr(J(3))*J(.5);
struct ZF{int R,e1,e2,cl,cc=-1;J x,h,zx,zh,cx,cy;J w[5],W[5];bool fine[5];J U[5];}; // cl: cluster (-1 none), (zx,zh): offset in units t; chart V: coarse cluster cc 6,7 = (0,+-H), offset (cx,cy) in units tau
static vector<ZF> LF_;
static J da(int i,int j){return J(PP[i]-PP[j])+J(QQ[i]-QQ[j])*jSV;}
static inline J dwf(int s,int a){return (s==a)?J(0):da(s,a)*(SG*(jAX[s]+jAX[a])-J(2)*XI);} // wy[s]-wy[a]
static void setF(){TT_=TAU*SG;N0=sq(HH)+sq(TAU*XI);for(int i=0;i<5;i++)wy[i]=jAX[i]*(SG*jAX[i]-J(2)*XI);}
static J Uy(int i){return N0+TT_*TAU*wy[i];}
static void fin(ZF&z){for(int r=0;r<5;r++){J u=z.fine[r]?N0+TT_*TAU*z.w[r]:N0+TT_*z.W[r];z.U[r]=u;if(z.fine[r])z.W[r]=TAU*z.w[r];}}
// further edges: fine: abscissa xi'; coarse: abscissa zx
static bool okf(u8 rem,u32 al,int e,int e2,bool fine,const J&X2){int a=e/5,b=e%5;u32 m=0;for(int f=0;f<25;f++)if(al>>f&1&&(HF(f)&rem)){int s=f/5,r=f%5;J L=dwf(s,a),M=r==b?J(0):da(r,b)*((fine?SG:TT_)*(jAX[r]+jAX[b])-X2);if(fine?z0(L-M):z0(TAU*L-M))m|=1u<<f;}
  int id=(a==b),an=(NEG[a]==b);if(e2>=0)id+=e2/5==e2%5,an+=NEG[e2/5]==e2%5;if(id>1||an>1)return false;CHO[0]=e;NCH=1;if(e2>=0)CHO[NCH++]=e2;return cover(rem,m,id,an);}
static bool addM(int e,int f,const J&xp2,int phi){ // xp2=2 xi' ; two mirrored points
  int a=e/5,b=e%5;J xp=xp2*J(.5);J w0=wy[a]-jAX[b]*(SG*jAX[b]-xp2);J dd=(XI-xp)*(XI+xp)+SG*w0;J h2=sq(HH)+sq(TAU)*dd;if(h2.h<=0)return false;J h=sqr(h2);J hs=h+HH;
  for(int sg=0;sg<2;sg++){ZF z;z.R=16;z.e1=e;z.e2=f;z.x=TAU*xp;z.h=sg?-h:h;z.cl=-1;
    if(VC){z.cc=sg?7:6;z.cx=xp;J d=TAU*dd*inv(hs);z.cy=sg?-d:d;}
    if(phi&&hs.l>0){int s=f/5,r=f%5;J de=jAX[b]+(da(r,b)-J(phi)*(jAX[s]+jAX[a]))*J(.5);z.zx=de;J d=TAU*(w0-de*(xp+J(phi)*XI))*inv(hs);z.zh=sg?-d:d;z.cl=(phi>0?0:2)+(sg?1:0);}
    for(int r=0;r<5;r++){z.fine[r]=true;z.w[r]=r==b?wy[a]:wy[a]+da(r,b)*(SG*(jAX[r]+jAX[b])-xp2);}fin(z);LF_.push_back(z);}return true;}
static void wild(int e,int R){ZF z;z.R=99;z.e1=e;z.e2=R;z.cl=-1;LF_.push_back(z);LF_.push_back(z);}
static void candsF(){EPO++;XNUM=XI;XDEN=SG;LF_.clear();J X=TAU*XI;
  // clusters 0..3: (X,H),(X,-H),(-X,H),(-X,-H); 4,5: y turned by +-60 degrees; 6,7: (0,+-H) (chart V)
  for(int k=1;k<4;k++){ZF z;z.R=17;z.e1=k;z.e2=-1;z.x=k>=2?-X:X;z.h=k&1?-HH:HH;z.cl=k;if(VC)z.cc=k&1?7:6,z.cx=k>=2?-XI:XI;for(int r=0;r<5;r++){z.fine[r]=true;z.w[r]=k>=2?wy[NEG[r]]:wy[r];}fin(z);LF_.push_back(z);}
  for(int R=0;R<16;R++){CY=R<5?R:-1;int s=R<5?R:R<10?R-5:-1;u8 rem=255&~(s>=0?HS[s]:HD[R-10]);int f0=s>0?6*NEG[s]:(R>=14?0:-1),f1=R>0&&R<5?5*R+NEG[R]:-1;u32 al=ALL;if(R>=5&&R<10)for(int a=0;a<5;a++)al&=~(1u<<(5*a+s));
    for(int q=-2;q<25;q++){int e=q==-2?f0:q==-1?f1:q;if(e<0||(q>=0&&(e==f0||e==f1))||!(al>>e&1))continue;al&=~(1u<<e);int a=e/5,b=e%5;u32 al1=drop(al,e);u8 rm=rem&~HF(e);{u8 c=0;for(int f=0;f<25;f++)if(al1>>f&1)c|=HF(f);if(rm&~c)continue;}
      if(R>=5&&R<10&&s==b)continue;J vx=TAU*(XI-SG*jAX[b]);J N=Uy(b);if(N.l<=0){wild(e,R);continue;}J in=inv(N);
      if(R>=10){J p=(TAU*dwf(a,b)-TT_*jD2[R-10])*J(.5);J k2=jD2[R-10]*N-sq(p);if(k2.h<0)continue;J k=sqr(k2);
        for(int sg=0;sg<2;sg++){J kk=sg?-k:k;J zx=(p*vx-kk*HH)*in,zh=(p*HH+kk*vx)*in;J xp2=J(2)*(XI+SG*zx);if(rm&&!okf(rm,al1,e,-1,true,xp2))continue;ZF z;z.R=R;z.e1=e;z.e2=-1;z.x=X+TT_*zx;z.h=HH+TT_*zh;if(VC){z.cc=6;z.cx=XI+SG*zx;z.cy=SG*zh;}z.cl=0;z.zx=zx;z.zh=zh;for(int r=0;r<5;r++){z.fine[r]=true;z.w[r]=r==b?wy[a]:wy[a]+da(r,b)*(SG*(jAX[r]+jAX[b])-xp2);}fin(z);LF_.push_back(z);}continue;}
      J Ua=Uy(a);J k0=R3*N;
      for(int sg=0;sg<2;sg++){J A,zx;J r3=sg?-R3:R3;J ex=X*J(.5)-r3*HH,eh=HH*J(.5)+r3*X;
        if(R<5)A=TAU*dwf(a,s)*J(.5);
        else{J nx=TAU*(XI-SG*jAX[s]),M=Uy(s);if(M.l<=0){wild(e,R);goto nq;}J si=TT_*da(s,b);J p=(N-sq(si))*J(.5),k2=Ua*M-sq(p);if(k2.h<0)goto nq;J k=sqr(k2);J kk=sg?-k:k;zx=TT_*jAX[b]+(p*nx-kk*HH)*inv(M);A=-da(s,b)*(TT_*(jAX[s]+jAX[b])-J(2)*zx)*J(.5);}
        J p=N*J(.5)+TT_*A,k2=Ua*N-sq(p);if(k2.h<0)goto nq;J k=sqr(k2);J ka=(N*TAU*dwf(a,b)-A*(p+N*J(.5)))*inv(k+k0);if(sg)ka=-ka;
        J ox=(A*vx-ka*HH)*in+jAX[b]*J(.5),oh=(A*HH+ka*vx)*in-jAX[b]*r3; // offset in units t
        J zx2=ex+TT_*ox;if(R<5)zx=zx2;else zx=meet(zx,zx2);J xp2=J(2)*zx;if(rm&&!okf(rm,al1,e,-1,false,xp2))continue;
        ZF z;z.R=R;z.e1=e;z.e2=-1;z.x=zx;z.h=eh+TT_*oh;z.cl=4+sg;z.zx=ox;z.zh=oh;for(int r=0;r<5;r++){z.fine[r]=r==b;if(r==b)z.w[r]=wy[a];else z.W[r]=TAU*wy[a]+da(r,b)*(TT_*(jAX[r]+jAX[b])-xp2);}fin(z);LF_.push_back(z);}
      nq:;}}
  CY=-1;
  auto PR=[&](int e,int f,u8 rm,u32 al){int a=e/5,b=e%5,s=f/5,r=f%5;int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];int phi=p==p1&&q==q1?1:p==-p1&&q==-q1?-1:0;J G=da(r,b);if(z0(G)){wild(e,f);return;}
     J fg=phi?J(phi):da(s,a)*inv(G);J xp2=SG*(jAX[r]+jAX[b])-fg*(SG*(jAX[s]+jAX[a])-J(2)*XI);if(!okf(rm,al,e,f,true,xp2))return;addM(e,f,xp2,phi);};
  auto third=[&](int e,int f){int b=e%5;for(int g=f+1;g<25;g++){int s=g/5,r=g%5;if(s==e/5||r==b||s==f/5||r==f%5)continue;if((e/5==b)+(f/5==f%5)+(s==r)>1||(NEG[e/5]==b)+(NEG[f/5]==f%5)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f]&~HE[g];u32 al=ALL&~((2u<<g)-1);al=drop(drop(drop(al,e),f),g);u8 c=0;for(int k=0;k<25;k++)if(al>>k&1)c|=HE[k];if(rm&~c)continue;PR(e,g,rm,al);}};
  for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f];u32 al=ALL&~((2u<<f)-1);al=drop(drop(al,e),f);{u8 c=0;for(int g=0;g<25;g++)if(al>>g&1)c|=HE[g];if(rm&~c)continue;}
     if(PP[r]==PP[b]&&!getenv("NO3")){if(rm)third(e,f);continue;}PR(e,f,rm,al);}
}
static u32 fm_;static int fyz,fdm;
static bool incF(const ZF&y,const ZF&z){if(y.R==99||z.R==99)return false;u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(y.fine[a]&&z.fine[b]?ov(y.w[a],z.w[b]):ov(y.W[a],z.W[b]))m|=1u<<(5*a+b);
  J e=sq(y.x-z.x)+sq(y.h-z.h);int yz=0,dm=0;for(int a=0;a<5;a++)if(ov(e,y.U[a])||ov(e,z.U[a]))yz|=1<<a;
  if(y.cl>=0&&y.cl==z.cl){J o=sq(y.zx-z.zx)+sq(y.zh-z.zh);bool id=idt(y.zx,z.zx)&&idt(y.zh,z.zh);if(id){I q=sq(y.zx.d-z.zx.d)+sq(y.zh.d-z.zh.d);for(int d=0;d<6;d++)if(ov(o,jD2[d])&&(d!=4||ov(q,I(1))))dm|=1<<d;}else for(int d=0;d<6;d++)if(ov(o,jD2[d]))dm|=1<<d;}else if(VC&&y.cc>=0&&y.cc==z.cc){J o=sq(y.cx-z.cx)+sq(y.cy-z.cy);bool id=idt(y.cx,z.cx)&&idt(y.cy,z.cy);I q=sq(y.cx.d-z.cx.d)+sq(y.cy.d-z.cy.d);for(int d=0;d<6;d++)if(ov(o,jD2[d]*sq(SG))&&(!id||d!=4||ov(q,sq(SG.v()))))dm|=1<<d;}else{J t2=sq(TT_);for(int d=0;d<6;d++)if(ov(e,jD2[d]*t2))dm|=1<<d;}
  if(SABK==2)m&=~(1u<<6);if(SABK==3)yz=0;if(SABK==4)dm=0;fm_=m;fyz=yz;fdm=dm;
  for(int k=0;k<8;k++){if(yz&TM[k])continue;const int*t=TT[k];if(dm>>PD[t[0]][t[1]]&1||dm>>PD[t[0]][t[2]]&1||dm>>PD[t[1]][t[2]]&1)continue;bool g=true;for(int i=0;i<3&&g;i++)for(int j=0;j<3;j++)if(m>>(5*t[i]+t[j])&1){g=false;break;}if(g)return true;}return false;}
// second pass: LIVE = angle intervals (to l, folded into [0,pi/2]) that contain every far point of K if |K|>GOAL (the boxes left open by the first pass); z outside them and away from A is dropped. Needs: no point of K in |.|max<4 off the discs.
static vector<array<D,2>> LIVE_;
static bool liveZ(const ZF&z){if(LIVE_.empty()||z.R==99)return true;for(int r=0;r<5;r++)if(z.U[r].l<=.02*TT_.h*TT_.h)return true;auto ab=[](const J&a,D&l,D&h){if(a.l>=0){l=a.l;h=a.h;}else if(a.h<=0){l=-a.h;h=-a.l;}else{l=0;h=max(-a.l,a.h);}};D a,b,c,d;ab(z.x,a,b);ab(z.h,c,d);D lo=atan2(c,b)-1e-9,hi=atan2(d,a)+1e-9;for(auto&q:LIVE_)if(q[0]<=hi&&q[1]>=lo)return true;return false;}
static void setX(const ZF&z){EPO++;if(z.cc>=0){XNUM=z.cx;XDEN=SG;}else{XNUM=z.x;XDEN=TT_;}}
static bool orbF(const ZF&a,const ZF&b){return mayOrb(a.x,a.h,b.x,b.h);}
static void deepF(vector<char>&M,int n,vector<int>&dg){for(int i=0;i<n;i++){if(LF_[i].R==99)continue;setX(LF_[i]);for(int j=0;j<n;j++)if(j!=i&&!M[i*n+j]&&LF_[j].R!=99&&!orbF(LF_[i],LF_[j])){incF(LF_[i],LF_[j]);if(deep(fyz,fdm,fm_,XNUM,XDEN)){M[i*n+j]=M[j*n+i]=1;dg[i]--;dg[j]--;}}}}
// FC: chart; FP1 largest angle of the box. Caps: (F, angle<=.2) Lemma 6 (text): at most 4 points of K in P u P* (P* mirror image in l), at y+(zx,zh) or -y+(zx,zh); <=2 in some cases (crossfree); <=2 in a patch near y turned by +-60 deg that does not meet its mirror image.
// (V) y within .0095 of x=0: at most 10 points of K in the two discs .01 about (0,+-H) (spot.cpp).
static bool HB=false,H3=false;static D h0_=0,h1_=0;static int FC=0;static D FP1=9;
static D lpG(const I&x,const I&h){D X=x.l>0?x.l:x.h<0?-x.h:0,R=hypot(max(fabs(x.l),fabs(x.h)),max(fabs(h.l),fabs(h.h)));return max(0.,.98*(2*X-TT_.h)/(2*R+TT_.h));}static bool offl(const I&h){return max(h.l,-h.h)>.15*TT_.h;}
// Lemma 6 (b), (c): P u P* (P* mirror image in l) holds at most 2 points if no |yz|, y in P, z in P*, is a distance of A or one of |ya|,|za|, or if |x|>=100, |h|>2, |h|>=.42|y| on P. The points of P lie within lm (units t) of z in both coordinates; c>=.99.
static bool crossfree(const I&x,const I&h,D lm){if(!offl(h))return false;D t=TT_.h,hl=max(h.l,-h.h),hh=max(fabs(h.l),fabs(h.h)),xl=x.l>0?x.l:x.h<0?-x.h:0,xh=max(fabs(x.l),fabs(x.h));D A=2*(hl-lm*t),B=2*(hh+lm*t)+lm*t,rl=hypot(xl,hl)-(1+1.5*lm)*t,rh=hypot(xh,hh)+(1+1.5*lm)*t;const D e=1+1e-9;if(A>4*t*e&&xl>=101*t&&hl>=.43*rh)return true;return (B*e<.98*TT_.l||A>2*t*e)&&(B*e<rl||A>rh*e);}
static vector<char> MM_;static int MMn=-1;
static int capF(){int n=LF_.size();struct G{D lm=0;vector<int> m;int cap,w;J x,h;int ty;};vector<G> g;int own=0;G O;O.cap=0;O.w=0;
  if(FC==0&&FP1<=1.1){const bool OS=HB||HH.l>3.3*TT_.h;for(int i=0;i<n;i++){const ZF&z=LF_[i];if(z.R==99||z.cl<0||(z.cl>3&&HB))continue;D lm=min(.1,.65*lpG(z.x,z.h));if(lm<.003)continue;int ty=z.cl<4?z.cl>>1:z.cl;J h=z.zh;if(z.cl<4&&(z.cl&1))h=-h;J x=z.zx;if(x.h-x.l>.9*lm||h.h-h.l>.9*lm)continue;const int cp_=(z.cl<4?crossfree(z.x,z.h,lm):offl(z.h))?2:4;bool put=false;for(auto&k:g)if(k.ty==ty&&k.cap==cp_&&lm>=k.lm){D a=min(k.x.l,x.l),b=max(k.x.h,x.h),c=min(k.h.l,h.l),d=max(k.h.h,h.h);if(b-a<=k.lm&&d-c<=k.lm){k.m.push_back(i);k.x=J(a,b);k.h=J(c,d);put=true;break;}}if(!put){G k;k.m={i};k.x=J(x.l,x.h);k.h=J(h.l,h.h);k.ty=ty;k.lm=lm;k.cap=cp_;g.push_back(k);}}
    // own patch: offsets 0
    G k;k.ty=0;k.x=J(0,0);k.h=J(0,0);k.cap=4;int j=-1;for(size_t i=0;i<g.size();i++)if(g[i].ty==0&&g[i].x.l>=-.05&&g[i].x.h<=.05&&g[i].h.l>=-.05&&g[i].h.h<=.05){j=i;break;}if(j>=0&&.95*lpG(XI,HH)>.142){O=g[j];O.cap=4;g.erase(g.begin()+j);}if(!O.cap)O.cap=1;}
  else if(FC==1){ // Lemma 8: discs of radius .0095 about (v,+-H), v=0 (cap 10), 1/2, -1/2 (cap 6)
    static const D V3[3]={0,.5,-.5};static const int C3[3]={10,6,6};for(int q=0;q<3;q++){G k;k.ty=20+q;k.cap=C3[q];k.w=0;for(int i=0;i<n;i++){const ZF&z=LF_[i];if(z.R==99)continue;J x,h;if(z.cl>=0&&z.cl<4){x=z.zx;h=z.zh;if(z.cl>1)x=x-XI;else x=x+XI;}else if(z.cc>=6){x=z.cx;h=z.cy;}else continue;x=x-J(V3[q]);if(sq(x).h+sq(h).h<=.0095*.0095)k.m.push_back(i);}
      if(max(fabs(XI.l-V3[q]),fabs(XI.h-V3[q]))<=.0095)O=k;else if(!k.m.empty())g.push_back(k);}
    if(!O.cap)O.cap=1;
    // Lemma 6: patches (diameter<=.1) at y turned by +-60 deg, |cos|>=.6 there, not meeting their mirror images (height >=.3): cap 2
    if(TT_.h<=.25)for(int i=0;i<n;i++){const ZF&z=LF_[i];if(z.R==99||z.cl<4)continue;J cx=XI*TAU*J(.5)+(z.cl==4?-R3*HH:R3*HH),ch=HH*J(.5)+(z.cl==4?R3*XI*TAU:-R3*XI*TAU);if(lpG(z.x,z.h)<.11||!offl(z.h))continue;J x=z.zx,h=z.zh;if(x.h-x.l>.065||h.h-h.l>.065)continue;bool put=false;for(auto&k:g)if(k.ty==z.cl){D a=min(k.x.l,x.l),b=max(k.x.h,x.h),c=min(k.h.l,h.l),d=max(k.h.h,h.h);if(hypot(b-a,d-c)<=.0999){k.m.push_back(i);k.x=J(a,b);k.h=J(c,d);put=true;break;}}if(!put){G k;k.m={i};k.x=J(x.l,x.h);k.h=J(h.l,h.h);k.ty=z.cl;k.cap=2;g.push_back(k);}}}
  else if(FC==2){ // Lemma 7: |x|>=4: a set of diameter <=.1 contains at most 3 points of K
    for(int i=0;i<n;i++){const ZF&z=LF_[i];if(z.R==99||z.cl<0||z.cl>3)continue;J x=z.zx,h=z.zh;if(x.h-x.l>.065||h.h-h.l>.065)continue;bool put=false;for(auto&k:g)if(k.ty==z.cl){D a=min(k.x.l,x.l),b=max(k.x.h,x.h),c=min(k.h.l,h.l),d=max(k.h.h,h.h);if(hypot(b-a,d-c)<=.0999){k.m.push_back(i);k.x=J(a,b);k.h=J(c,d);put=true;break;}}if(!put){G k;k.m={i};k.x=J(x.l,x.h);k.h=J(h.l,h.h);k.ty=z.cl;k.cap=3;g.push_back(k);}}
    O.cap=1;for(size_t q=0;q<g.size();q++)if(g[q].ty==0&&hypot(max(g[q].x.h,0.)-min(g[q].x.l,0.),max(g[q].h.h,0.)-min(g[q].h.l,0.))<=.0999){O=g[q];g.erase(g.begin()+q);break;}
    // Lemma 6: patches (diameter<=.1) at y turned by +-60 deg, |cos|>=.6 there, not meeting their mirror images (height >=.3): cap 2
    if(TT_.h<=.25)for(int i=0;i<n;i++){const ZF&z=LF_[i];if(z.R==99||z.cl<4)continue;J cx=XI*TAU*J(.5)+(z.cl==4?-R3*HH:R3*HH),ch=HH*J(.5)+(z.cl==4?R3*XI*TAU:-R3*XI*TAU);if(lpG(z.x,z.h)<.11||!offl(z.h))continue;J x=z.zx,h=z.zh;if(x.h-x.l>.065||h.h-h.l>.065)continue;bool put=false;for(auto&k:g)if(k.ty==z.cl){D a=min(k.x.l,x.l),b=max(k.x.h,x.h),c=min(k.h.l,h.l),d=max(k.h.h,h.h);if(hypot(b-a,d-c)<=.0999){k.m.push_back(i);k.x=J(a,b);k.h=J(c,d);put=true;break;}}if(!put){G k;k.m={i};k.x=J(x.l,x.h);k.h=J(h.l,h.h);k.ty=z.cl;k.cap=2;g.push_back(k);}}}
  if(!O.cap)return 999;vector<char> in(n,0);for(int i:O.m)in[i]=1;for(auto&k:g)for(int i:k.m)in[i]=1;for(int i=0;i<n;i++)if(!in[i]){G k;k.m={i};k.cap=1;k.ty=9;g.push_back(k);}
  const bool um=MMn==n;auto inc=[&](int i,int j)->bool{return um?MM_[i*n+j]:incF(LF_[i],LF_[j]);};for(auto&k:g)k.w=min<int>(k.cap,k.m.size());stable_sort(g.begin(),g.end(),[](const G&a,const G&b){return a.w>b.w;});
  vector<vector<int>> cl;int sum=O.cap;for(size_t a=0;a<g.size();a++){bool put=false;for(auto&c:cl){bool ok=true;for(int b:c){for(int i:g[a].m){for(int j:g[b].m)if(!inc(i,j)){ok=false;break;}if(!ok)break;}if(!ok)break;}if(ok){c.push_back(a);put=true;break;}}if(!put){cl.push_back({(int)a});sum+=g[a].w;}}
  if(sum>GOAL&&GOAL>1&&um&&n<=250&&getenv("CQL")){ // exact clique step with group caps: K minus y = set T of pairwise possible candidates, at most cap[g] from group g, at most O.cap-1 from the own group
    int G0=g.size();CQG.assign(n,-1);CQC.clear();for(size_t a=0;a<g.size();a++){for(int i:g[a].m)CQG[i]=a;CQC.push_back(g[a].cap);}CQC.push_back(O.cap-1);for(int i:O.m)CQG[i]=G0;B2 P;for(int i=0;i<n;i++)if(CQG[i]<G0||O.cap>1)P.set(i);else CQG[i]=G0;
    CQI.assign(n,B2());CQT.assign(n,B2());for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&MM_[i*n+j])CQI[i].set(j);CQN=0;CQbest=0;if(!cqS(P,CQC,{},GOAL))sum=GOAL;if(getenv("VW"))printf("  clq caps: nodes %ld best %d\n",CQN,CQbest);}
  if(getenv("VG"))for(auto&c:cl){printf(" class\n");for(int q:c){printf("   grp ty %d cap %d size %zu [%.4f %.4f | %.4f %.4f]:",g[q].ty,g[q].cap,g[q].m.size(),g[q].x.l,g[q].x.h,g[q].h.l,g[q].h.h);for(int i:g[q].m){auto&z=LF_[i];if(g[q].m.size()<3)printf(" R%d e%d%d,%d cl%d cc%d cx %.3f,%.4f off %.3f %.3f",z.R,z.e1/5,z.e1%5,z.e2,z.cl,z.cc,z.cx.c,z.cy.c,z.zx.c,z.zh.c);}puts("");}}
  if(getenv("VW"))printf("  caps: n %d own %zu groups %zu classes %zu sum %d\n",n,O.m.size(),g.size(),cl.size(),sum);return sum;}
static int boundF0();
static int boundF(){int b=boundF0();if(b<=GOAL)return b;return min(b,capF());}
// FL=1: K already confined to discs .1 about 0,+-1, |x|<=.0095 (far), angle<=.2, or (abscissa>=4 and h>=|x|/.09): other z are dropped
static bool FL=getenv("FL");static void filF(){vector<ZF> n;for(auto&z:LF_){if(z.R!=99){J x=sq(z.x),h=sq(z.h);J d=x+h;bool out=d.l>1.3*1.3*sq(TT_).h; // outside the discs
   if(out&&h.l>.0412*x.h&&x.l>.0082*h.h)continue;if(out&&FC==1&&z.cc>=6){D a=z.cx.l>0?z.cx.l:z.cx.h<0?-z.cx.h:0,b=max(fabs(z.cx.l),fabs(z.cx.h));if(a>.0095&&b<3.99)continue;}}n.push_back(z);}LF_.swap(n);}
// second pass (env FL2): every far point of K lies in one of: V: |x|<=.001; V': |x|>=1000 and direction within .002 of the vertical; W: direction within .002 of 30 degrees (folded); other points of K lie in the discs .1 about 0,+-1. Other z are dropped.
static bool FL2=getenv("FL2"),HORI=getenv("HORI");static void filG(){vector<ZF> n;for(auto&z:LF_){if(z.R!=99&&(sq(z.x)+sq(z.h)).l>sq(TT_).h*1.3){ // not in the discs
     auto ab=[](const I&a,D&l,D&h){if(a.l>=0){l=a.l;h=a.h;}else if(a.h<=0){l=-a.h;h=-a.l;}else{l=0;h=max(-a.l,a.h);}};D a,b,c,d;ab(z.x,a,b);ab(z.h,c,d);D lo=atan2(c,b)-1e-9,hi=atan2(d,a)+1e-9;
     bool ok=(lo<=M_PI/6+.002&&hi>=M_PI/6-.002)||hi>=M_PI/2-.002||lo<=.21;if(!ok)continue;
     if(FC==1&&z.cc>=6){D e,f;ab(z.cx,e,f);if(e>.001&&f<1000)continue;}
     if(FC==2){ // y = point of K in V' with the largest |x|
       if((z.cl==0||z.cl==1)&&z.zx.l>0)continue;if((z.cl==2||z.cl==3)&&z.zx.h<0)continue;if(z.cl<0&&z.cc>=6&&(z.cx.l>1||z.cx.h<-1))continue;}
     if(FC==0){ // V and V' are empty: only direction 30 degrees
       if(!HORI&&!(lo<=M_PI/6+.002&&hi>=M_PI/6-.002)&&lo>.21)continue;if(HORI&&lo>.21)continue;}}n.push_back(z);}LF_.swap(n);}
static int boundF0(){MMn=-1;candsF();if(FL2)filG();if(FL)filF();if(LIVE_.size()){vector<ZF>n;for(auto&z:LF_)if(liveZ(z))n.push_back(z);LF_.swap(n);}int n=LF_.size();lastN=n;if(1+n<=GOAL)return 1+n;if(n>400)return 999;static vector<char>M;M.assign(n*n,0);vector<int>o(n),dg(n,0);iota(o.begin(),o.end(),0);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=incF(LF_[i],LF_[j]);M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}
  int best=999;for(int ps=0;ps<2;ps++){if(ps){if(NODEEP||best>GOAL+60)break;deepF(M,n,dg);}iota(o.begin(),o.end(),0);
  stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;for(int i:o){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(!M[i*n+j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}
    best=min(best,1+(int)cl.size());if(best<=GOAL)return best;if(best>GOAL+8)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}
  }
  MM_=M;MMn=n;
  if(best>GOAL&&GOAL>1&&getenv("CQL")&&clqM(M,n,GOAL))best=GOAL;
  return best;}
// box: chart 0=F (p=theta, q=t), 1=V1 (p=xi, q=tau), 2=V2 (p=sg, q=tau)
// chart 3: p=h (height, 0..3.4), q=1/|y| ; chart 4: p=angle, |y|^-1=p*q, q<=.3 (height >=3.3)
static void setJ(D s0,D s1){I s=par(s0,s1,0);if(s0>0)s.cut(s0,s1);else s.cut(0,s1);setc(s);if(s0==0)SV.cut(0,s1);DUA=s0==0;jSV=J(SV);jSV.d=I(1);for(QF&t:jSV.S)t=0;for(int i=0;i<5;i++)jAX[i]=QQ[i]?J(PP[i])+J(QQ[i])*jSV:J(PP[i]);J c=jAX[1],dv[6]={c,J(1),J(2)*c,J(2),PP[1]?jSV:J(1)-c,J(1)+c};for(int i=0;i<6;i++)jD2[i]=sq(dv[i]);}
static void boxF(int fch,D s0,D s1,D p0,D p1,D q0,D q1){int fc0=fch;if(fch>2)fch=0;FC=fch;FP1=fc0==3?p1*q1:p1;HB=fc0==4;H3=fc0==3;h0_=p0;h1_=p1;setJ(s0,s1);J P=par(p0,p1,1);P.cut(p0,p1);J Q=par(q0,q1,2);Q.cut(q0,q1);{static const D R[4][2]={{.0137,.0719},{-.0253,.0311},{.0211,.0497},{-.0091,.0883}};for(int i=0;i<4;i++)P.S[i]=(p0+p1)/2+R[i][0],Q.S[i]=(q0+q1)/2+R[i][1];/* and four points in the box: where all radicands are positive on the box, the two sides are analytic functions on it */static const D RI[4][2]={{.137,.719},{.853,.311},{.411,.197},{.291,.883}};for(int i=0;i<4;i++)P.S[4+i]=p0+(p1-p0)*RI[i][0],Q.S[4+i]=q0+(q1-q0)*RI[i][1];}VC=fch>0;if(fch==0){D c=(p0+p1)/2,h=(p1-p0)/2*(1+1e-14)+1e-15;auto mk=[&](D v,D dv,D lo,D hi){J o;o.c=v;o.g[1]=dv*h;o.r=h*h/2+2e-15;o.fin();o.cut(lo-1e-15,hi+1e-15);return o;};XI=mk(cos(c),-sin(c),cos(p1),cos(p0));HH=mk(sin(c),cos(c),sin(p0),sin(p1));for(int i=0;i<NS;i++)XI.S[i]=cosq(P.S[i]),HH.S[i]=sinq(P.S[i]);HH.cut(0,1);TAU=J(1);SG=Q;if(fc0==3){HH=P*Q;HH.cut(0,1);XI=sqr(J(1)-sq(HH));}if(fc0==4){SG=P*Q;SG.cut(0,1);}}
  else{HH=J(1);TAU=Q;if(fch==1){XI=P;SG=J(1);}else{XI=J(1);SG=P;}}setF();if(fch==0)N0=J(1);}

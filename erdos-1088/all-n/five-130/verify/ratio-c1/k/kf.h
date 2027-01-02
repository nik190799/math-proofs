// far chart for K (nonspecial points), |y| -> infinity included. Lengths scaled by t (t=1/|y|, resp. 1/height): A -> t*a_i.
// y=(tau*xi,H), t=tau*sg. chart F: tau=1, xi=cos th, H=sin th, t=sg in [0,t1]. chart V: H=1, xi and sg of order 1 (V1: sg=1, xi=abscissa of y; V2: xi=1, sg in [0,1/X0]), tau in [0,tau1].
// |y s|^2=N0+t tau wy[s], wy[s]=s(sg s-2xi), N0=|y|^2. z: fine value w[r] (|z r|^2=N0+t tau w[r]) or coarse value W[r] (|z r|^2=N0+t W[r]).
#include "kk.h"
static I TAU,XI,SG,HH,TT_,N0;static bool VC=false; // VC: chart V (tau may be 0)
static I wy[5];static const I R3=sqr(I(3))*I(.5);
struct ZF{int R,e1,e2,cl,cc=-1;I x,h,zx,zh,cx,cy;I w[5],W[5];bool fine[5];I U[5];}; // cl: cluster (-1 none), (zx,zh): offset in units t; chart V: coarse cluster cc 6,7 = (0,+-H), offset (cx,cy) in units tau
static vector<ZF> LF_;
static I da(int i,int j){return I(PP[i]-PP[j])+I(QQ[i]-QQ[j])*SV;}
static inline I dwf(int s,int a){return (s==a)?I(0):da(s,a)*(SG*(AX[s]+AX[a])-I(2)*XI);} // wy[s]-wy[a]
static void setF(){TT_=TAU*SG;N0=sq(HH)+sq(TAU*XI);for(int i=0;i<5;i++)wy[i]=AX[i]*(SG*AX[i]-I(2)*XI);}
static I Uy(int i){return N0+TT_*TAU*wy[i];}
static void fin(ZF&z){for(int r=0;r<5;r++){I u=z.fine[r]?N0+TT_*TAU*z.w[r]:N0+TT_*z.W[r];z.U[r]=u;if(z.fine[r])z.W[r]=TAU*z.w[r];}}
// further edges: fine: abscissa xi'; coarse: abscissa zx
static bool okf(u8 rem,u32 al,int e,int e2,bool fine,const I&X2){int a=e/5,b=e%5;u32 m=0;for(int f=0;f<25;f++)if(al>>f&1&&(HF(f)&rem)){int s=f/5,r=f%5;I L=dwf(s,a),M=r==b?I(0):da(r,b)*((fine?SG:TT_)*(AX[r]+AX[b])-X2);if(fine?z0(L-M):z0(TAU*L-M))m|=1u<<f;}
  int id=(a==b),an=(NEG[a]==b);if(e2>=0)id+=e2/5==e2%5,an+=NEG[e2/5]==e2%5;if(id>1||an>1)return false;CHO[0]=e;NCH=1;if(e2>=0)CHO[NCH++]=e2;return cover(rem,m,id,an);}
static bool addM(int e,int f,const I&xp2,int phi){ // xp2=2 xi' ; two mirrored points
  int a=e/5,b=e%5;I xp=xp2*I(.5);I w0=wy[a]-AX[b]*(SG*AX[b]-xp2);I dd=(XI-xp)*(XI+xp)+SG*w0;I h2=sq(HH)+sq(TAU)*dd;if(h2.h<=0)return false;I h=sqr(h2);I hs=h+HH;
  for(int sg=0;sg<2;sg++){ZF z;z.R=16;z.e1=e;z.e2=f;z.x=TAU*xp;z.h=sg?-h:h;z.cl=-1;
    if(VC){z.cc=sg?7:6;z.cx=xp;I d=TAU*dd*inv(hs);z.cy=sg?-d:d;}
    if(phi&&hs.l>0){int s=f/5,r=f%5;I de=AX[b]+(da(r,b)-I(phi)*(AX[s]+AX[a]))*I(.5);z.zx=de;I d=TAU*(w0-de*(xp+I(phi)*XI))*inv(hs);z.zh=sg?-d:d;z.cl=(phi>0?0:2)+(sg?1:0);}
    for(int r=0;r<5;r++){z.fine[r]=true;z.w[r]=r==b?wy[a]:wy[a]+da(r,b)*(SG*(AX[r]+AX[b])-xp2);}fin(z);LF_.push_back(z);}return true;}
static void wild(int e,int R){ZF z;z.R=99;z.e1=e;z.e2=R;z.cl=-1;LF_.push_back(z);LF_.push_back(z);}
static void candsF(){EPO++;XNUM=XI;XDEN=SG;LF_.clear();I X=TAU*XI;
  // clusters 0..3: (X,H),(X,-H),(-X,H),(-X,-H); 4,5: y turned by +-60 degrees; 6,7: (0,+-H) (chart V)
  for(int k=1;k<4;k++){ZF z;z.R=17;z.e1=k;z.e2=-1;z.x=k>=2?-X:X;z.h=k&1?-HH:HH;z.cl=k;if(VC)z.cc=k&1?7:6,z.cx=k>=2?-XI:XI;for(int r=0;r<5;r++){z.fine[r]=true;z.w[r]=k>=2?wy[NEG[r]]:wy[r];}fin(z);LF_.push_back(z);}
  for(int R=0;R<16;R++){CY=R<5?R:-1;int s=R<5?R:R<10?R-5:-1;u8 rem=255&~(s>=0?HS[s]:HD[R-10]);int f0=s>0?6*NEG[s]:(R>=14?0:-1),f1=R>0&&R<5?5*R+NEG[R]:-1;u32 al=ALL;if(R>=5&&R<10)for(int a=0;a<5;a++)al&=~(1u<<(5*a+s));
    for(int q=-2;q<25;q++){int e=q==-2?f0:q==-1?f1:q;if(e<0||(q>=0&&(e==f0||e==f1))||!(al>>e&1))continue;al&=~(1u<<e);int a=e/5,b=e%5;u32 al1=drop(al,e);u8 rm=rem&~HF(e);{u8 c=0;for(int f=0;f<25;f++)if(al1>>f&1)c|=HF(f);if(rm&~c)continue;}
      if(R>=5&&R<10&&s==b)continue;I vx=TAU*(XI-SG*AX[b]);I N=Uy(b);if(N.l<=0){wild(e,R);continue;}I in=inv(N);
      if(R>=10){I p=(TAU*dwf(a,b)-TT_*D2[R-10])*I(.5);I k2=D2[R-10]*N-sq(p);if(k2.h<0)continue;I k=sqr(k2);
        for(int sg=0;sg<2;sg++){I kk=sg?-k:k;I zx=(p*vx-kk*HH)*in,zh=(p*HH+kk*vx)*in;I xp2=I(2)*(XI+SG*zx);if(rm&&!okf(rm,al1,e,-1,true,xp2))continue;ZF z;z.R=R;z.e1=e;z.e2=-1;z.x=X+TT_*zx;z.h=HH+TT_*zh;if(VC){z.cc=6;z.cx=XI+SG*zx;z.cy=SG*zh;}z.cl=0;z.zx=zx;z.zh=zh;for(int r=0;r<5;r++){z.fine[r]=true;z.w[r]=r==b?wy[a]:wy[a]+da(r,b)*(SG*(AX[r]+AX[b])-xp2);}fin(z);LF_.push_back(z);}continue;}
      I Ua=Uy(a);I k0=R3*N;
      for(int sg=0;sg<2;sg++){I A,zx;I r3=sg?-R3:R3;I ex=X*I(.5)-r3*HH,eh=HH*I(.5)+r3*X;
        if(R<5)A=TAU*dwf(a,s)*I(.5);
        else{I nx=TAU*(XI-SG*AX[s]),M=Uy(s);if(M.l<=0){wild(e,R);goto nq;}I si=TT_*da(s,b);I p=(N-sq(si))*I(.5),k2=Ua*M-sq(p);if(k2.l<=0){wild(e,R);goto nq;}I k=sqr(k2);I kk=sg?-k:k;zx=TT_*AX[b]+(p*nx-kk*HH)*inv(M);A=-da(s,b)*(TT_*(AX[s]+AX[b])-I(2)*zx)*I(.5);}
        I p=N*I(.5)+TT_*A,k2=Ua*N-sq(p);if(k2.l<=0){wild(e,R);goto nq;}I k=sqr(k2);I ka=(N*TAU*dwf(a,b)-A*(p+N*I(.5)))*inv(k+k0);if(sg)ka=-ka;
        I ox=(A*vx-ka*HH)*in+AX[b]*I(.5),oh=(A*HH+ka*vx)*in-AX[b]*r3; // offset in units t
        I zx2=ex+TT_*ox;if(R<5)zx=zx2;else zx=meet(zx,zx2);I xp2=I(2)*zx;if(rm&&!okf(rm,al1,e,-1,false,xp2))continue;
        ZF z;z.R=R;z.e1=e;z.e2=-1;z.x=zx;z.h=eh+TT_*oh;z.cl=4+sg;z.zx=ox;z.zh=oh;for(int r=0;r<5;r++){z.fine[r]=r==b;if(r==b)z.w[r]=wy[a];else z.W[r]=TAU*wy[a]+da(r,b)*(TT_*(AX[r]+AX[b])-xp2);}fin(z);LF_.push_back(z);}
      nq:;}}
  CY=-1;
  for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f];u32 al=ALL&~((2u<<f)-1);al=drop(drop(al,e),f);{u8 c=0;for(int g=0;g<25;g++)if(al>>g&1)c|=HE[g];if(rm&~c)continue;}
     int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];int phi=p==p1&&q==q1?1:p==-p1&&q==-q1?-1:0;I G=da(r,b);if(z0(G)){wild(e,f);continue;}
     I fg=phi?I(phi):da(s,a)*inv(G);I xp2=SG*(AX[r]+AX[b])-fg*(SG*(AX[s]+AX[a])-I(2)*XI);if(!okf(rm,al,e,f,true,xp2))continue;addM(e,f,xp2,phi);}
}
static u32 fm_;static int fyz,fdm;
static bool incF(const ZF&y,const ZF&z){if(y.R==99||z.R==99)return false;u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(y.fine[a]&&z.fine[b]?ov(y.w[a],z.w[b]):ov(y.W[a],z.W[b]))m|=1u<<(5*a+b);
  I e=sq(y.x-z.x)+sq(y.h-z.h);int yz=0,dm=0;for(int a=0;a<5;a++)if(ov(e,y.U[a])||ov(e,z.U[a]))yz|=1<<a;
  if(y.cl>=0&&y.cl==z.cl){I o=sq(y.zx-z.zx)+sq(y.zh-z.zh);for(int d=0;d<6;d++)if(ov(o,D2[d]))dm|=1<<d;}else if(VC&&y.cc>=0&&y.cc==z.cc){I o=sq(y.cx-z.cx)+sq(y.cy-z.cy);for(int d=0;d<6;d++)if(ov(o,D2[d]*sq(SG)))dm|=1<<d;}else{I t2=sq(TT_);for(int d=0;d<6;d++)if(ov(e,D2[d]*t2))dm|=1<<d;}
  if(SABK==2)m&=~(1u<<6);if(SABK==3)yz=0;if(SABK==4)dm=0;fm_=m;fyz=yz;fdm=dm;
  for(int k=0;k<8;k++){if(yz&TM[k])continue;const int*t=TT[k];if(dm>>PD[t[0]][t[1]]&1||dm>>PD[t[0]][t[2]]&1||dm>>PD[t[1]][t[2]]&1)continue;bool g=true;for(int i=0;i<3&&g;i++)for(int j=0;j<3;j++)if(m>>(5*t[i]+t[j])&1){g=false;break;}if(g)return true;}return false;}
// second pass: LIVE = angle intervals (to l, folded into [0,pi/2]) that contain every far point of K if |K|>GOAL (the boxes left open by the first pass); z outside them and away from A is dropped. Needs: no point of K in |.|max<4 off the discs.
static vector<array<D,2>> LIVE_;
static bool liveZ(const ZF&z){if(LIVE_.empty()||z.R==99)return true;for(int r=0;r<5;r++)if(z.U[r].l<=.02*TT_.h*TT_.h)return true;auto ab=[](const I&a,D&l,D&h){if(a.l>=0){l=a.l;h=a.h;}else if(a.h<=0){l=-a.h;h=-a.l;}else{l=0;h=max(-a.l,a.h);}};D a,b,c,d;ab(z.x,a,b);ab(z.h,c,d);D lo=atan2(c,b)-1e-9,hi=atan2(d,a)+1e-9;for(auto&q:LIVE_)if(q[0]<=hi&&q[1]>=lo)return true;return false;}
static void setX(const ZF&z){EPO++;if(z.cc>=0){XNUM=z.cx;XDEN=SG;}else{XNUM=z.x;XDEN=TT_;}}
static bool orbF(const ZF&a,const ZF&b){return mayOrb(a.x,a.h,b.x,b.h);}
static void deepF(vector<char>&M,int n,vector<int>&dg){for(int i=0;i<n;i++){if(LF_[i].R==99)continue;setX(LF_[i]);for(int j=0;j<n;j++)if(j!=i&&!M[i*n+j]&&LF_[j].R!=99&&!orbF(LF_[i],LF_[j])){incF(LF_[i],LF_[j]);if(deep(fyz,fdm,fm_,XNUM,XDEN)){M[i*n+j]=M[j*n+i]=1;dg[i]--;dg[j]--;}}}}
static int boundF(){candsF();if(LIVE_.size()){vector<ZF>n;for(auto&z:LF_)if(liveZ(z))n.push_back(z);LF_.swap(n);}int n=LF_.size();lastN=n;if(1+n<=GOAL)return 1+n;if(n>400)return 999;static vector<char>M;M.assign(n*n,0);vector<int>o(n),dg(n,0);iota(o.begin(),o.end(),0);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=incF(LF_[i],LF_[j]);M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}
  int best=999;for(int ps=0;ps<2;ps++){if(ps){if(NODEEP||best>GOAL+60)break;deepF(M,n,dg);}iota(o.begin(),o.end(),0);
  stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;for(int i:o){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(!M[i*n+j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}
    best=min(best,1+(int)cl.size());if(best<=GOAL)return best;if(best>GOAL+8)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}
  }
  return best;}
// box: chart 0=F (p=theta, q=t), 1=V1 (p=xi, q=tau), 2=V2 (p=sg, q=tau)
static void boxF(int fch,D s0,D s1,D p0,D p1,D q0,D q1){setc(par(s0,s1,0));if(s0>0)SV.cut(s0,s1);I P=par(p0,p1,1);P.cut(p0,p1);I Q=par(q0,q1,2);Q.cut(q0,q1);VC=fch>0;if(fch==0){D c=(p0+p1)/2,h=(p1-p0)/2*(1+1e-14)+1e-15;auto mk=[&](D v,D dv,D lo,D hi){I o;o.c=v;o.g[1]=dv*h;o.r=h*h/2+2e-15;o.fin();o.cut(lo-1e-15,hi+1e-15);return o;};XI=mk(cos(c),-sin(c),cos(p1),cos(p0));HH=mk(sin(c),cos(c),sin(p0),sin(p1));HH.cut(0,1);TAU=I(1);SG=Q;}
  else{HH=I(1);TAU=Q;if(fch==1){XI=P;SG=I(1);}else{XI=I(1);SG=P;}}setF();if(fch==0)N0=I(1);}

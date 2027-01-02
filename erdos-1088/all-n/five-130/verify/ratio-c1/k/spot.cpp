// spot.cpp: K (nonspecial points) in a small disc round P=(x0,h), x0=0 or 1/2, h>=h0 (h=oo included), c=1-s. y=(x0+U tau,h), s=U sg, z=(x0+U X,h'), |z|^2-|y|^2=U P.
// |za|^2=|y|^2+U P+a^2-2a x0-2aUX; a^2-2a x0=B_g+s m_a (g = group of a). fine value f_a(z)=P+sg m_a-2aX. |z-z'|^2/U^2=(X-X')^2+q^2(P-P'-2x0(X-X')-U(X^2-X'^2))^2, q=1/(h+h')
#include "kk0.h"
static D x0_;static int GR_[5];static I M_[5],U_,SGM,TAU,QQ_,AA[5];static D XM=1; // |U X|<=RD
static D RD=.03;
struct S{I X,P,f[5];int R,e,f2;bool w=false;int sg=0;};static int BOTH=getenv("BOTH")?1:0; // sg=1: the other side of l (BOTH=1)
static vector<S> C_;static I FY[5];
static I fv(int a,const I&X,const I&P){return P+SGM*M_[a]-I(2)*AA[a]*X;}
static void wset(S&z){for(int a=0;a<5;a++)z.f[a]=fv(a,z.X,z.P);}
static bool sameG(int a,int b){return GR_[a]==GR_[b];}
static D ZM=0;static long nw=0;
// height of z over the height h of y: r_z=h_z/h=sqrt(1+4q^2 U(P-(X-tau)(2x0+U(X+tau)))), q=1/(2h); for a couple a,b of candidates 1/(h_a+h_b)=2q/(r_a+r_b)
static I QY_;static I rz(const S&z){I t=z.P-(z.X-TAU)*(I(2*x0_)+U_*(z.X+TAU));I a=I(1)+I(4)*sq(QY_)*U_*t;return sqr(a);}
static bool canD(const S&a,const S&b){ // |ab|=s possible
  if(a.w||b.w)return true;I d=a.X-b.X,p=a.P-b.P;I r=rz(a)+rz(b);if(r.l<=0)return true;I v=(p-I(2*x0_)*d-U_*d*(a.X+b.X))*(I(2)*QY_*inv(r));return ov(sq(d)+sq(v),sq(SGM));}
static u8 HS2;
// edges possible between y and z (given first edge (a,b) exact)
static u32 emask(const I*f,const I*g){u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(sameG(a,b)&&ov(f[a],g[b]))m|=1u<<(5*a+b);return m;}
static I dff(int s,int a,int r,int b,const I&X){ // [|ys|^2-|ya|^2]-[|zr|^2-|zb|^2] over U
  I o(0);if(s!=a)o=o+(FY[s]-FY[a]);if(r!=b){o=o-(SGM*(M_[r]-M_[b])-I(2)*(AA[r]-AA[b])*X);}return o;}
static bool okS(u8 rem,u32 al,int e,int e2,const I&X){int a=e/5,b=e%5;u32 m=0;for(int f=0;f<25;f++)if(al>>f&1&&(HE[f]&rem)&&sameG(f/5,f%5)&&sameG(f/5,f/5)){if(z0(dff(f/5,a,f%5,b,X)))m|=1u<<f;}
  int id=a==b,an=NEG[a]==b;if(e2>=0)id+=e2/5==e2%5,an+=NEG[e2/5]==e2%5;if(id>1||an>1)return false;CHO[0]=e;NCH=1;if(e2>=0)CHO[NCH++]=e2;CY=-1;return cover(rem,m,id,an);}
static void candS(){EPO++;XNUM=I(x0_)+U_*TAU;XDEN=I(1);C_.clear();for(int a=0;a<5;a++)FY[a]=fv(a,TAU,I(0));
  if(x0_==0){S z;z.X=-TAU;z.P=I(0);z.R=17;z.e=z.f2=-1;for(int a=0;a<5;a++)z.f[a]=FY[NEG[a]];C_.push_back(z);}
  // D(s) and an edge
  {u8 rem=255&~HD[4];for(int e=0;e<25;e++){int a=e/5,b=e%5;if(!sameG(a,b)||!(HE[e]&rem))continue;u32 al=ALL&~((2u<<e)-1);al=drop(al,e);u8 rm=rem&~HE[e];
     I al_=SGM*(M_[a]-M_[b])+I(2)*(AA[b]-AA[a])*TAU;I dd;dd.c=0;dd.r=SGM.h;dd.fin();I be=I(2)*(AA[b]-I(x0_))-U_*(I(2)*TAU+dd);I bq=be*QQ_,aq=al_*QQ_;I den=inv(I(1)+sq(bq));I k2=sq(SGM)*(I(1)+sq(bq))-sq(aq);if(k2.h<0)continue;I k=sqr(k2);
     for(int g=0;g<2;g++){I d=(g?-(aq*bq)-k:k-(aq*bq))*den;d.cut(-SGM.h,SGM.h);S z;z.X=TAU+d;z.R=4;z.e=e;z.f2=-1;z.P=al_+I(2)*AA[b]*d;if(rm&&!okS(rm,al,e,-1,z.X))continue;wset(z);z.f[b]=FY[a];C_.push_back(z);}}}
  for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b||!sameG(a,b)||!sameG(s,r))continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f];u32 al=ALL&~((2u<<f)-1);al=drop(drop(al,e),f);{u8 c=0;for(int g=0;g<25;g++)if(al>>g&1&&sameG(g/5,g%5))c|=HE[g];if(rm&~c)continue;}
     bool cb=b&&r&&PP[b]==PP[r],ca=a&&s&&PP[a]==PP[s]; // close pairs
     // (r-b)(r+b-2x')=(s-a)(s+a-2x)
     if(cb&&ca){int q=QQ[s]-QQ[a],q1=QQ[r]-QQ[b];I xp=(AX[r]+AX[b]-I(q*q1)*(AX[s]+AX[a]-I(2)*(I(x0_)+U_*TAU)))*I(.5);I of=xp-I(x0_);if(of.l>RD||of.h<-RD)continue;S z;z.w=true;z.R=16;z.e=e;z.f2=f;C_.push_back(z);nw++;continue;}
     if(cb){ // only the abscissa up to RD: condition on y
        int q1=QQ[r]-QQ[b];I lh=FY[s]-FY[a];I xr;xr.c=x0_;xr.r=RD;xr.fin();I rh=I(q1)*SGM*(AX[r]+AX[b]-I(2)*xr);if(!ov(lh,rh))continue;if(rm){/* a third edge fixes X if it lies in another cluster pair; keep it unresolved */}S z;z.w=true;z.R=16;z.e=e;z.f2=f;C_.push_back(z);nw++;continue;}
     I G=I(2)*(AA[r]-AA[b]);I X=(SGM*(M_[r]-M_[b])-(FY[s]-FY[a]))*inv(G);{I o=U_*X;if(o.l>RD||o.h<-RD)continue;}
     if(!okS(rm,al,e,f,X))continue;S z;z.R=16;z.e=e;z.f2=f;z.X=X;z.P=FY[a]-SGM*M_[b]+I(2)*AA[b]*X;wset(z);z.f[b]=FY[a];z.f[r]=FY[s];C_.push_back(z);}
}
static bool incS(const S&y,const S&z,bool dp){if(y.w||z.w)return false;bool ds=y.sg==z.sg&&canD(y,z);if(y.sg!=z.sg&&ov(y.P,z.P)&&ov(y.X,z.X))return false;if(SABK==3)ds=false;u32 m=emask(y.f,z.f);if(SABK==2)m&=~(1u<<6);u8 rem=255&~(ds?HD[4]:0);
  for(int k=0;k<8;k++)if(rem>>k&1){bool g=true;for(int e=0;e<25&&g;e++)if(m>>e&1&&HE[e]>>k&1)g=false;if(g)return true;}
  if(!dp)return false;if(x0_==0){I d=y.X+z.X;if(z0(d)&&ov(y.P,z.P))return false;}
  EPO++;XNUM=I(x0_)+U_*y.X;XDEN=I(1);CY=-1;NCH=0;return !cover(rem,m,0,0);}
static int boundS(int goal){candS();if(BOTH){size_t k=C_.size();for(size_t i=0;i<k;i++)if(C_[i].R!=4){S z=C_[i];z.sg=1;C_.push_back(z);}S z;z.sg=1;z.X=TAU;z.P=I(0);z.R=17;z.e=z.f2=-1;for(int a=0;a<5;a++)z.f[a]=FY[a];C_.push_back(z);}int n=C_.size();lastN=n;if(n+1<=goal)return n+1;if(n>300)return 999;static vector<char>M;M.assign(n*n,0);vector<int>dg(n,0),o(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=incS(C_[i],C_[j],true)||incS(C_[j],C_[i],true);M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});int best=999;
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;for(int i:o){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(!M[i*n+j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}best=min(best,1+(int)cl.size());if(best<=goal)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}return best;}
// box: ch 0: sg=1, tau=p ; 1: tau=+-1, sg=p>=0. q=1/(2h). U in [0,U1]
static void boxS(int ch,int sgn,D p0,D p1,D q0,D q1,D U1){U_=par(0,U1,2);U_.cut(0,U1);I P=par(p0,p1,0);P.cut(p0,p1);if(ch==0){SGM=I(1);TAU=P;}else{TAU=I(sgn);SGM=P;}I s=U_*SGM;s.cut(0,1);setc(s);for(int a=0;a<5;a++)AA[a]=AX[a];
  // y and a candidate z with |yz|=s: q=1/(h+h_z), |h_z-h|<=s<=U1<=RD (checked in main); couples of candidates: canD
  I qq=par(q0,q1,1);qq.cut(q0,q1);QY_=qq;I w;w.c=1;w.r=RD*q1*1.25;w.fin();QQ_=qq*w;
  if(x0_==0){for(int a=0;a<5;a++)GR_[a]=a?1:0;I mc=s-I(2);M_[0]=M_[3]=M_[4]=I(0);M_[1]=M_[2]=mc;}
  else{GR_[0]=GR_[1]=GR_[3]=0;GR_[2]=GR_[4]=1;M_[0]=M_[3]=M_[4]=I(0);M_[1]=s-I(1);M_[2]=s-I(3);}}
int main(int c,char**v){x0_=atof(v[1]);D U1=atof(v[2]),Q1=atof(v[3]),T=atof(v[4]);int goal=atoi(v[5]);D mw=atof(v[6]);RD=atof(v[7]);if(U1>RD){puts("spot: U1>RD");return 1;}if(getenv("SABK"))SABK=atoi(getenv("SABK"));setup(1);long n=0,left=0;map<int,long>H;D t0=clock();int mx=0;
 function<void(int,int,D,D,D,D)>rec=[&](int ch,int sg,D a,D b,D p,D q){n++;boxS(ch,sg,a,b,p,q,U1);int g=boundS(goal);if(g<=goal){mx=max(mx,g);H[g]++;return;}D w0=(b-a)/max(1.,max(fabs(a),fabs(b))),w1=(q-p)/max(.5,q);if(max(w0,w1)<mw){left++;H[g]++;if(left<25)printf("  left ch %d sg %d p %.5g %.5g q %.5g %.5g bound %d cands %d\n",ch,sg,a,b,p,q,g,lastN);return;}if(w0>=w1){D e=(a+b)/2;rec(ch,sg,a,e,p,q);rec(ch,sg,e,b,p,q);}else{D e=(p+q)/2;rec(ch,sg,a,b,p,e);rec(ch,sg,a,b,e,q);}};
 rec(0,1,x0_==0?0:-T,T,0,Q1);rec(1,1,0,1/T,0,Q1);if(x0_!=0)rec(1,-1,0,1/T,0,Q1);
 printf("SPOT x0 %g U1 %g q<=%g RD %g goal %d %s boxes %ld left %ld max %d time %.1f |",x0_,U1,Q1,RD,goal,left?"OPEN":"closed",n,left,mx,(clock()-t0)/CLOCKS_PER_SEC);for(auto&h:H)printf(" %d:%ld",h.first,h.second);puts("");}

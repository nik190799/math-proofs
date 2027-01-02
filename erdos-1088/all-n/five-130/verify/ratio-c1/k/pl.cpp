// pl.cpp: K in the disc .1 about 0, region R0: s<=.006 P, |x|<=10 s (P=|y|^2), 0<s<=.01*.006. y=(sX,h), z=(sX',h'), W=(P'-P)/s. |za|^2-|z|^2=1+s F_a(X) for a in {+-1,+-c}.
// two points of K here: P'=P(1+-.4), so |yz|!=|y|,|z|; the relations are edges (a,b): W=F_a(X)-F_b(X'), (0,0): W=0, and |yz|=s: (X'-X)^2+(W'/2h)^2=1 (same side), up to err for y and a candidate; for two candidates see dist().
#include "kk0.h"
#include "clq0.h"
static I X,S_,TH;static D ERR;static I AL[5],BE[5]; // F_a(X)=AL+BE X
struct Q{I x,w;int R,e,f,sd;bool dup=false;};static vector<Q> C_;
static I F(int a,const I&x){return a?AL[a]+BE[a]*x:I(0);}
static int grp(int b){return b==0?0:(b==1||b==3)?1:2;}
static u32 em(const Q&y,const Q&z){u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if((a==0)==(b==0)){I d=(z.w-y.w)-(F(a,y.x)-F(b,z.x));if(z0(d))m|=1u<<(5*a+b);}return m;}
// |ab|=s for two candidates a, b on one side (real heights): h_a=h r_a, r_a^2=1+(s/h^2)(W_a-s(X_a^2-X^2)), (h_a+h_b) nu=W_b-W_a-s(X_b^2-X_a^2), d^2+nu^2=1 (d=X_b-X_a).
// s<=.006 |y|^2 and s<=s1 give s/h^2<=.0061 and s<=SE=min(s1,.0061 h1^2)
static D SE;static I rr(const Q&z){I a=I(1)+I(0,.0061)*(z.w-I(0,SE)*(sq(z.x)-sq(X)));return sqr(a);}
static bool dist(const Q&y,const Q&z){if(y.sd!=z.sd)return false;I dx=z.x-y.x,dw=z.w-y.w;if(dx.l>1+ERR||dx.h<-1-ERR)return false;I t=TH*(rr(y)+rr(z))*I(.5);if(t.l<=0)return true;/* dx^2 t^2+nu'^2=t^2, nu'=dw-s(X_b^2-X_a^2) */return ov(sq(dx)*sq(t)+sq(dw-I(0,SE)*(sq(z.x)-sq(y.x))),sq(t));}
static bool inc(const Q&y,const Q&z){if(SABK==5)return false;bool ds=SABK==3?false:dist(y,z);u32 m=em(y,z);if(SABK==2)m&=~(1u<<6);u8 rem=255&~(ds?HD[4]:0);for(int k=0;k<8;k++)if(rem>>k&1){bool g=true;for(int e=0;e<25&&g;e++)if(m>>e&1&&HE[e]>>k&1)g=false;if(g)return true;}
  if(ov(y.w,z.w)&&(ov(y.x,z.x)||ov(y.x,-z.x))&&!(y.sd==z.sd&&!ov(y.x,-z.x)))return false; // may be mirror images
  EPO++;XNUM=S_*y.x;XDEN=I(1);CY=-1;NCH=0;return !cover(rem,m,0,0);}
static bool okS(const Q&z,u8 rem,u32 al,int e,int f){if(!rem)return true;u32 m=0;for(int g=0;g<25;g++)if(al>>g&1&&(HE[g]&rem)&&(g/5==0)==(g%5==0)&&z0(z.w-(F(g/5,X)-F(g%5,z.x))))m|=1u<<g;int id=e/5==e%5,an=NEG[e/5]==e%5;if(f>=0)id+=f/5==f%5,an+=NEG[f/5]==f%5;if(id>1||an>1)return false;EPO++;XNUM=S_*X;XDEN=I(1);CY=-1;CHO[0]=e;NCH=1;if(f>=0)CHO[NCH++]=f;return cover(rem,m,id,an);}
static void cand(){C_.clear();{Q z;z.R=17;z.e=z.f=-1;z.w=I(0);z.x=X;z.sd=1;C_.push_back(z);z.x=-X;C_.push_back(z);z.sd=0;C_.push_back(z);}
 // |yz|=s and a least edge e
 {u8 rem=HD[4]^255;for(int e=0;e<25;e++){int a=e/5,b=e%5;if((a==0)!=(b==0)||!(HE[e]&rem))continue;u32 al=drop(ALL&~((2u<<e)-1),e);u8 rm=rem&~HE[e];
   I be=b?BE[b]:I(0);I A=F(a,X)-F(b,X);I er;er.c=0;er.r=ERR;er.fin();A=A+er;I n=sq(be)+sq(TH);/* be d + th nu = A */
   for(int g=0;g<2;g++){Q z;z.R=4;z.e=e;z.f=-1;z.sd=0;I d;if(!b){I r=er*I(3);d=I(g?-1:1)+r;if(TH.l<=0){/* h=0 excluded; th->0: w=0 exactly, nu=(w..)/th -> |d|=1 */}z.w=I(0);}
     else{I k2=n-sq(A);if(k2.h<0)continue;I k=sqr(k2);if(n.l<=0)continue;I in=inv(n);d=(A*be+(g?-(TH*k):TH*k))*in;d.cut(-1-ERR,1+ERR);if(d.l>d.h)continue;z.w=F(a,X)-F(b,X+d);z.w.cut(-TH.h-ERR,TH.h+ERR);if(z.w.l>z.w.h)continue;}
     z.x=X+d;if(!okS(z,rm,al,e,-1))continue;C_.push_back(z);}}}
 // two edges: least couple (e,f) whose right ends lie in different clusters
 for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if((a==0)!=(b==0)||(s==0)!=(r==0)||s==a||r==b||grp(b)==grp(r))continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f];
   u32 al=ALL&~((2u<<f)-1);for(int g=e+1;g<f;g++)if(grp(g%5)==grp(b))al|=1u<<g;al=drop(drop(al,e),f);
   // F_a-F_b(X')=F_s-F_r(X')
   I bb=b?BE[b]:I(0),br=r?BE[r]:I(0),G=bb-br;if(z0(G)){puts("G");exit(1);}I x=(F(a,X)-F(s,X)-(b?AL[b]:I(0))+(r?AL[r]:I(0)))*(G.l>0?inv(G):-inv(-G));
   Q z;z.R=16;z.e=e;z.f=f;z.x=x;z.w=a==0||s==0?I(0):F(a,X)-F(b,x);if(!okS(z,rm,al,e,f))continue;for(int sd=0;sd<2;sd++){z.sd=sd;C_.push_back(z);}}}
// LIVE: K lies in |X|<=LA u ||X|-1/2|<=LB u |X|>=10
static D LA=0,LB=0;static bool LV=false;static bool live(const Q&z){if(!LV||z.R==17)return true;D l=z.x.l>0?z.x.l:z.x.h<0?-z.x.h:0,h=max(fabs(z.x.l),fabs(z.x.h));return l<=LA||h>=10||(l<=.5+LB&&h>=.5-LB);}
static int bound(int goal){cand();if(LV){vector<Q>c;for(auto&z:C_)if(live(z))c.push_back(z);C_.swap(c);}int n=C_.size();lastN=n;if(n+1<=goal)return n+1;if(n>250)return 999;static vector<char>M;M.assign(n*n,0);vector<int>dg(n,0),o(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=inc(C_[i],C_[j])||inc(C_[j],C_[i]);M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});int best=999;
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;for(int i:o){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(!M[i*n+j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}best=min(best,1+(int)cl.size());if(best<=goal)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}if(best>goal&&goal>1&&clqM(M,n,goal))best=goal;return best;}
static void box(D x0,D x1,D h0,D h1,D s1){S_=par(0,s1,2);S_.cut(0,s1);setc(S_);X=par(x0,x1,0);X.cut(x0,x1);TH=par(2*h0,2*h1,1);TH.cut(2*h0,2*h1);
  // x(a^2)-terms: F_1=-2X; F_c=-2+s+2sX-2X
  AL[0]=BE[0]=I(0);AL[1]=AL[2]=S_-I(2);BE[1]=-(I(2)*AX[1]);BE[2]=I(2)*AX[1];AL[3]=AL[4]=I(0);BE[3]=I(-2);BE[4]=I(2);
  // |yz|=s: W=2h nu+s(2Xd+d^2+nu^2): |error|<=s(2X+2); s<=.006h^2*1.01 : relative to th=2h: <= .0031 h(2X+2)
  ERR=min(s1,.0061*h1*h1)*(2*x1+2)*1.01;SE=min(s1,.0061*h1*h1)*(1+1e-9);}
#ifndef NOMAIN
int main(int c,char**v){int goal=atoi(v[1]);D mw=atof(v[2]),s1=atof(v[3]),a0=atof(v[4]),a1=atof(v[5]);if(getenv("SABK"))SABK=atoi(getenv("SABK"));if(getenv("LAB")){LV=true;sscanf(getenv("LAB"),"%lf %lf",&LA,&LB);}setup(1);long n=0,left=0;map<int,long>H;D t0=clock();D hmax=getenv("HM")?atof(getenv("HM")):.1;
 if(c>6){box(a0,a1,atof(v[6]),atof(v[7]),s1);int b=bound(1);printf("bound %d cands %d\n",b,lastN);for(auto&z:C_)printf(" R%d e%d%d f%d sd%d X %.5f+-%.2g W %.5f+-%.2g\n",z.R,z.e/5,z.e%5,z.f,z.sd,z.x.c,(z.x.h-z.x.l)/2,z.w.c,(z.w.h-z.w.l)/2);return 0;}
 vector<array<D,2>> hl;function<void(D,D,D,D)>rec=[&](D a,D b,D p,D q){n++;box(a,b,p,q,s1);int g=bound(goal);if(g<=goal){H[g]++;return;}D w0=b-a,w1=q-p;if(max(w0,w1)<mw){left++;H[g]++;if(hl.size()&&a<=hl.back()[1]+1e-9&&a>=hl.back()[0]-1e-9)hl.back()[1]=max(hl.back()[1],b);else hl.push_back({a,b});return;}if(w0>=w1){D e=(a+b)/2;rec(a,e,p,q);rec(e,b,p,q);}else{D e=(p+q)/2;rec(a,b,p,e);rec(a,b,e,q);}};
 rec(a0,a1,0,hmax);printf("PL goal %d s<=%g X %g..%g h<=%g%s %s boxes %ld left %ld time %.1f |",goal,s1,a0,a1,hmax,LV?" LIVE":"",left?"OPEN":"closed",n,left,(clock()-t0)/CLOCKS_PER_SEC);for(auto&h:H)printf(" %d:%ld",h.first,h.second);puts("");for(auto&h:hl)printf("  HULL X %.6g %.6g\n",h[0],h[1]);}
#endif

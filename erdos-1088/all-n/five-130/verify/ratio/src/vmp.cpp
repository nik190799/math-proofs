// vmp x0 x1 w0 mw DEL : near pairs y=(x,.),z=(x',.) in K, |x|,c in a box, |x-x'|<=DEL, |yz|<=DEL: which exist? Uses exact consequences only: two edges (a,b),(s,r) give x' (independent of the heights), all further edges by triOK (exact polynomials in x,c).
// D relations allowed: |yz|=c, 2c only when |x-x'|<= c, 2c. Y,Z relations and |yz|>=1-c are impossible for |yz|<=DEL (|h|>=.19 or |x|>=.56).
#include "kk.h"
static bool STR=getenv("STRAT");static D SM=STR?atof(getenv("STRAT")):0;static int SS=getenv("SGN")?atoi(getenv("SGN")):1;static I DLT,KAP;
static map<int,bool> T2;static bool tri2(int e,int f,int g){if(!STR)return triOK(e,f,g);triOK(e,f,g);if(e>f)swap(e,f);if(f>g)swap(f,g);if(e>f)swap(e,f);Tri&t=TRI[(e*25+f)*25+g];if(t.st==1)return true;
  // sum_i c^i (D_i x+N_i), x=m+s*delta, c=kappa*delta; if the constant term is 0 divide by delta
  D c0=t.D_.c[0]*SM+t.N_.c[0];I o(0);if(c0!=0){I x=I(SM)+I(SS)*DLT,c=KAP*DLT,pw(1);for(int i=0;i<5;i++){o=o+pw*(I((D)t.D_.c[i])*x+I((D)t.N_.c[i]));pw=pw*c;}return z0(o);}
  o=I((D)(SS*t.D_.c[0]));I pk=KAP,pd(1);for(int i=1;i<5;i++){o=o+pk*pd*(I((D)t.D_.c[i])*(I(SM)+I(SS)*DLT)+I((D)t.N_.c[i]));pk=pk*KAP;pd=pd*DLT;}return z0(o);}
static bool addOK2(int e){for(int i=0;i<NCH;i++)for(int j=0;j<i;j++)if(!tri2(CHO[i],CHO[j],e))return false;return true;}
static bool cover2(u8 rem,u32 al,int id,int an){if(!rem)return true;int k=__builtin_ctz(rem);for(int i=0;i<3;i++)for(int j=0;j<3;j++){int s=TT[k][i],r=TT[k][j],e=5*s+r;if(!(al>>e&1))continue;int i2=id+(s==r),a2=an+(NEG[s]==r);if(i2>1||a2>1)continue;u32 a=al;for(int t=0;t<5;t++)a&=~(1u<<(5*s+t)|1u<<(5*t+r));if(!addOK2(e))continue;CHO[NCH++]=e;bool ok=cover2(rem&~HE[e],a,i2,a2);NCH--;if(ok)return true;}return false;}
int main(int cc,char**v){setup(0);D X0=atof(v[1]),X1=atof(v[2]),w0=atof(v[3]),mw=atof(v[4]),DEL=atof(v[5]);const D CM=.00471;long n=0,left=0;map<string,array<D,3>> bad;
 auto pairs=[&](D x0,D x1,D c0,D c1,bool rec)->int{I X=par(x0,x1,0),c=par(c0,c1,1);c.cut(c0,c1);if(STR){DLT=X;DLT.cut(x0,x1);KAP=c;c=KAP*DLT;c.cut(0,c.h);X=I(SM)+I(SS)*DLT;}setc(c);EPO++;XNUM=X;XDEN=I(1);int k=0;
  for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;
   int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];I lo;bool sing=false;I d;// d=x'-x
   auto rr=[&](const I&F,const I&G){return F*inv(G);};
   I k0=(AX[r]+AX[b])*I(.5),k1=(AX[s]+AX[a])*I(.5);// x'-k0 = (F/G)(x-k1)
   if(!p&&!p1){D g=(D)q/q1;d=g==1?k0-k1:X*I(g-1)-k1*I(g)+k0;}else if(p1){I G=I(p1)+I(q1)*c,F=I(p)+I(q)*c;if(p==p1&&q==q1)d=k0-k1;else{I g=rr(F,G);d=X*(g-I(1))+k0-k1*g;}}
   else{ // G=O(c), F=p+..: F(x-k1)=c q1(x'-k0), |x'-x|<=DEL
     I F=I(p)+I(q)*c;if(!z0(F*(X-k1)-c*I(q1)*(X+I(-DEL,DEL)-k0)))continue;sing=true;d=I(-DEL,DEL);}
   if(d.l>DEL||d.h<-DEL)continue;
   I d1(-1e9,1e9);bool hd=false;if(STR){ // exact factor delta: (x'-x)G = F(x-k1)-G(x-k0) as a polynomial in delta
     D P1=PP[s]+PP[a],Q1=QQ[s]+QQ[a],P0=PP[r]+PP[b],Q0=QQ[r]+QQ[b];I A1=I(SS)-KAP*I(Q1/2),A0=I(SS)-KAP*I(Q0/2);
     if(sing){if((D)p*(SM-P1/2)==0){I L=I(p)*A1+KAP*I(q)*(I(SM-P1/2)+DLT*A1),Rr=KAP*I(q1)*(X+I(-DEL,DEL)-(AX[r]+AX[b])*I(.5));if(!ov(L,Rr))continue;}}
     else{D pp=p,qq=q,p2=p1,q2=q1;if(!p&&!p1){pp=q;qq=0;p2=q1;q2=0;}if(pp*(SM-P1/2)-p2*(SM-P0/2)==0){I L=I(pp)*A1+KAP*I(qq)*(I(SM-P1/2)+DLT*A1)-I(p2)*A0-KAP*I(q2)*(I(SM-P0/2)+DLT*A0);I G=I(p2)+I(q2)*c;d1=L*(p2>0?inv(G):-inv(-G));hd=true;}}}
   for(int R=0;R<3;R++){if(hd&&R){D m=R*KAP.h*(1+1e-12);if(d1.l>m||d1.h<-m)continue;}if(R==1){if(d.l>c.h*(1+1e-12)||d.h<-c.h*(1+1e-12))continue;}if(R==2){if(d.l>2*c.h*(1+1e-12)||d.h<-2*c.h*(1+1e-12))continue;}
     u8 rem=255;if(R==1)rem&=~HD[0];if(R==2)rem&=~HD[2];rem&=~HE[e]&~HE[f];u32 al=ALL&~((2u<<f)-1);al=drop(drop(al,e),f);int id=(a==b)+(s==r),an=(NEG[a]==b)+(NEG[s]==r);CHO[0]=e;CHO[1]=f;NCH=2;CY=-1;if(rem&&!cover2(rem,al,id,an))continue;k++;if(rec){char bf[200];int nc=NCH;snprintf(bf,200,"D%d (%d,%d)(%d,%d)%s",R,a,b,s,r,sing?" sing":"");auto it=bad.find(bf);if(it==bad.end())bad[bf]={x0,x1,(D)1};else it->second={min(it->second[0],x0),max(it->second[1],x1),it->second[2]+1};}}}
  return k;};
 function<void(D,D,D,D)>rec=[&](D a,D b,D p,D q){D w1=(b-a)/max(1.,a),w2=(q-p)*(STR?1:10);D w=max(w1,w2);if(w<=w0){n++;if(!pairs(a,b,p,q,false))return;if(w<mw){left++;pairs(a,b,p,q,true);return;}}if(w1>=w){D m=(a+b)/2;rec(a,m,p,q);rec(m,b,p,q);}else{D m=(p+q)/2;rec(a,b,p,m);rec(a,b,m,q);}};
 rec(X0,X1,0,STR?atof(getenv("KX")):CM);printf("VMP x %g,%g del %g: boxes %ld left %ld\n",X0,X1,DEL,n,left);for(auto&t:bad)printf("  %s x in [%.4f,%.4f] n %g\n",t.first.c_str(),t.second[0],t.second[1],t.second[2]);}

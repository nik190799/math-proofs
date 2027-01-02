// K = nonspecial points of S off l (type Z, A={0,+-c,+-1}). Given y in K (box), list every possible z in K and bound |K| by 1+classes.
// relation of y,z in K, z!=y: every good T (8) is hit by an edge (s,r): |ys|=|zr|, s,r in T; or by R: Y(s) |yz|=|ys|, Z(s) |yz|=|zs| (s in T), D(d) |yz|=d in d(T).
// y,z nonspecial => the edges are a partial matching, R is unique (Y before Z if both), at most one edge (s,s) and at most one (s,-s) unless z in {y*,-y,-y*}.
#include "iv3.h"
typedef double D; typedef unsigned char u8; typedef unsigned int u32;
static int PP[5],QQ[5]; // a_i=PP+QQ*s
static int TT[8][3],TM[8],PD[5][5],NEG[5]={0,2,1,4,3}; static u8 HE[25],HD[6],HS[5]; static I SV,AX[5],DV[6],D2[6];
static int SABK=0;
static void setup(int chart){ // 0: c=s ; 1: c=1-s
  int p0[5]={0,0,0,1,-1},q0[5]={0,1,-1,0,0},p1[5]={0,1,-1,1,-1},q1[5]={0,-1,1,0,0};for(int i=0;i<5;i++)PP[i]=chart?p1[i]:p0[i],QQ[i]=chart?q1[i]:q0[i];
  auto dd=[](int i,int j){if(i>j)swap(i,j);if(i==0)return j<=2?0:1;if(i==1&&j==2)return 2;if(i==3&&j==4)return 3;return (i==1)==(j==3)?4:5;}; // c,1,2c,2,1-c,1+c
  for(int i=0;i<5;i++)for(int j=0;j<5;j++)PD[i][j]=i==j?-1:dd(i,j);
  int n=0;for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int c=b+1;c<5;c++){if(PD[a][b]==PD[a][c]||PD[a][b]==PD[b][c]||PD[a][c]==PD[b][c])continue;TT[n][0]=a;TT[n][1]=b;TT[n][2]=c;TM[n]=1<<a|1<<b|1<<c;n++;}if(n!=8){puts("T");exit(1);}
  memset(HE,0,sizeof HE);memset(HD,0,sizeof HD);memset(HS,0,sizeof HS);for(int k=0;k<8;k++){for(int a=0;a<5;a++)if(TM[k]>>a&1){HS[a]|=1<<k;for(int b=0;b<5;b++)if(TM[k]>>b&1){HE[5*a+b]|=1<<k;if(a!=b)HD[PD[a][b]]|=1<<k;}}}}
static void setc(const I&s){SV=s;for(int i=0;i<5;i++)AX[i]=QQ[i]?I(PP[i])+I(QQ[i])*s:I(PP[i]);I c=AX[1],e=PP[1]?s:I(1)-c;DV[0]=c;DV[1]=I(1);DV[2]=I(2)*c;DV[3]=I(2);DV[4]=e;DV[5]=I(1)+c;for(int i=0;i<6;i++)D2[i]=sq(DV[i]);}
struct Z{I x,h,u[5];int R,e1,e2;}; // R: 0..4 Y(s), 5..9 Z(s), 10..15 D, 16 none, 17 orbit
static I YX,YH,YU[5];
static vector<Z> L;static long nCr=0;
static I sm(int i){return PP[i]||QQ[i]?AX[i]:I(0);}
// |y s|^2-|z r|^2 when |y a|=|z b| exactly; an exact factor s is divided out if possible
static I dif(int s,int a,int r,int b,const I&x2,const I&z2){ // x2=2x, z2=2x'
  int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];I f,g;if(!p&&!p1){f=I(q);g=I(q1);}else{f=I(p)+I(q)*SV;g=I(p1)+I(q1)*SV;}
  I o(0);if(p||q)o=o+f*(AX[s]+AX[a]-x2);if(p1||q1)o=o-g*(AX[r]+AX[b]-z2);return o;}
// three edges (a,b),(s,r),(p,q) of one couple y,z: linear in x,x': solvable only if Dc*x+Nc=0, Dc,Nc integer polynomials in c; common factors c,1-c,1+c,1-2c,1-3c (never 0 in (0,1) off 1/2,1/3) are divided out, so the test is sharp also at the limits
struct Pl{long c[5]={0};bool z()const{for(long v:c)if(v)return false;return true;}};
static Pl pm(const Pl&a,const Pl&b){Pl o;for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(a.c[i]&&b.c[j]){if(i+j>4){puts("PLDEG");exit(1);}o.c[i+j]+=a.c[i]*b.c[j];}return o;}static Pl pa(const Pl&a,const Pl&b,long f){Pl o;for(int i=0;i<5;i++)o.c[i]=a.c[i]+f*b.c[i];return o;}
static bool dv(Pl&a,long p,long q){ // exact division by p+q c (p=0,q=1: by c)
  Pl o;Pl t=a;if(p==0){if(t.c[0])return false;for(int i=0;i<4;i++)o.c[i]=t.c[i+1];a=o;return true;}for(int i=0;i<4;i++){if(t.c[i]%p)return false;o.c[i]=t.c[i]/p;t.c[i+1]-=o.c[i]*q;}if(t.c[4])return false;a=o;return true;}
struct Tri{Pl D_,N_;signed char st=-1;};static vector<Tri> TRI;static vector<int> TST;static vector<u8> TRS;static int EPO=1;static I XNUM,XDEN;static bool NOTRI=getenv("NOTRI");
static Pl al(int i){Pl o;if(i==1)o.c[1]=1;if(i==2)o.c[1]=-1;if(i==3)o.c[0]=1;if(i==4)o.c[0]=-1;return o;}
static I evP(const Pl&p){I c=AX[1],o((D)p.c[4]);for(int i=3;i>=0;i--)o=o*c+I((D)p.c[i]);return o;}
static bool triOK(int e,int f,int g){if(NOTRI)return true;if(e>f)swap(e,f);if(f>g)swap(f,g);if(e>f)swap(e,f);int k=(e*25+f)*25+g;if(TRI.empty())TRI.resize(15625),TST.assign(15625,0),TRS.assign(15625,0);if(TST[k]==EPO)return TRS[k];TST[k]=EPO;Tri&t=TRI[k];
  if(t.st<0){Pl a=al(e/5),b=al(e%5),s=al(f/5),r=al(f%5),p=al(g/5),q=al(g%5);auto K=[&](const Pl&s,const Pl&r){return pa(pa(pm(r,r),pm(b,b),-1),pa(pm(s,s),pm(a,a),-1),-1);};Pl sa=pa(s,a,-1),rb=pa(r,b,-1),pa_=pa(p,a,-1),qb=pa(q,b,-1);
    Pl D1=pa(pm(qb,sa),pm(rb,pa_),-1),N1=pa(pm(qb,K(s,r)),pm(rb,K(p,q)),-1);for(int i=0;i<5;i++)D1.c[i]*=2;if(D1.z()&&N1.z())t.st=1;else{t.st=0;long F[5][2]={{0,1},{1,-1},{1,1},{1,-2},{1,-3}};for(auto&z:F)for(int i=0;i<4;i++){Pl u=D1,v=N1;if(dv(u,z[0],z[1])&&dv(v,z[0],z[1]))D1=u,N1=v;else break;}}t.D_=D1;t.N_=N1;}
  bool ok=t.st==1||z0(evP(t.D_)*XNUM+evP(t.N_)*XDEN);TRS[k]=ok;return ok;}   // x=XNUM/XDEN
static int CHO[8],NCH=0;static bool addOK(int e){for(int i=0;i<NCH;i++)for(int j=0;j<i;j++)if(!triOK(CHO[i],CHO[j],e))return false;return true;}
static int CY=-1; // R=Y(CY): an edge (CY,r) means |ys|=|yz|=|zr|, so Z(r) holds too and every T with r is hit
static inline u8 HF(int e){return e/5==CY?HE[e]|HS[e%5]:HE[e];}
static bool cover(u8 rem,u32 al,int id,int an){ if(!rem)return true;int k=__builtin_ctz(rem);for(int i=0;i<(CY>=0?4:3);i++)for(int j=0;j<3;j++){int s=i<3?TT[k][i]:CY,r=TT[k][j],e=5*s+r;if(!(al>>e&1))continue;int i2=id+(s==r),a2=an+(NEG[s]==r);if(i2>1||a2>1)continue;
   u32 a=al;for(int t=0;t<5;t++)a&=~(1u<<(5*s+t)|1u<<(5*t+r));if(!addOK(e))continue;CHO[NCH++]=e;bool ok=cover(rem&~HF(e),a,i2,a2);NCH--;if(ok)return true;}return false;}
static u32 drop(u32 al,int e){int s=e/5,r=e%5;for(int t=0;t<5;t++)al&=~(1u<<(5*s+t)|1u<<(5*t+r));return al;}
static const u32 ALL=(1u<<25)-1;static int TOPO=0;static D RFAR=1e99;
// possible further edges among al, given |ya|=|zb|; then is the cover possible?
static bool okz(u8 rem,u32 al,int e,int e2,const I&x2,const I&z2){int a=e/5,b=e%5;u32 m=0;for(int f=0;f<25;f++)if(al>>f&1&&(HF(f)&rem)&&z0(dif(f/5,a,f%5,b,x2,z2)))m|=1u<<f;int id=(a==b),an=(NEG[a]==b);if(e2>=0)id+=e2/5==e2%5,an+=NEG[e2/5]==e2%5;if(id>1||an>1)return false;CHO[0]=e;NCH=1;if(e2>=0)CHO[NCH++]=e2;return cover(rem,m,id,an);}
static int EXT=0;static D RR=1e99; // EXT=1: y has the largest |h| of all points of K with |.|<RR
static void addz(const I&wx,const I&zh,int R,int e,int e2){int a=e/5,b=e%5;Z z;z.x=AX[b]+wx;z.h=zh;z.R=R;z.e1=e;z.e2=e2;I w2=I(2)*wx;for(int t=0;t<5;t++){if(t==b){z.u[t]=YU[a];continue;}I d=AX[t]-AX[b];I v=YU[a]+d*(d-w2);I v2=sq(z.x-AX[t])+sq(zh);z.u[t]=meet(v,v2);z.u[t].cut(max(0.,v2.l),v2.h);if(z.u[t].l>z.u[t].h)return;}
  if(EXT&&z.u[0].h<RR*RR&&(sq(YX-AX[a])-sq(wx)).l>0)return;
  L.push_back(z);}
static void setdeb(){}
static void orbit(){for(int k=1;k<4;k++){Z z;z.x=k&1?YX:-YX;z.h=k&2?YH:-YH;if(k==1){z.x=YX;z.h=-YH;}if(k==2){z.x=-YX;z.h=YH;}if(k==3){z.x=-YX;z.h=-YH;}z.R=17;z.e1=k;z.e2=-1;for(int t=0;t<5;t++)z.u[t]=YU[k==1?t:NEG[t]];L.push_back(z);}}
static void cands(){EPO++;XNUM=YX;XDEN=I(1);L.clear();orbit();I x2=I(2)*YX;
  // R and an edge
  for(int R=0;R<16;R++){CY=R<5?R:-1;int s=R<5?R:R<10?R-5:-1;u8 rem=255&~(s>=0?HS[s]:HD[R-10]);int f0=s>0?6*NEG[s]:(R>=14?0:-1),f1=R>0&&R<5?5*R+NEG[R]:-1;u32 al=ALL;if(R>=5&&R<10)for(int a=0;a<5;a++)al&=~(1u<<(5*a+s));
    for(int q=-2;q<25;q++){int e=q==-2?f0:q==-1?f1:q;if(e<0||(q>=0&&(e==f0||e==f1))||!(al>>e&1))continue;al&=~(1u<<e);int a=e/5,b=e%5;u32 al1=drop(al,e);u8 rm=rem&~HF(e);
      {u8 c=0;for(int f=0;f<25;f++)if(al1>>f&1)c|=HF(f);if(rm&~c)continue;}
      I vx=YX-AX[b],wx,wh,p,N,nx;const I&nh=YH;nCr++;
      if(R>=5&&R<10){I si=AX[s]-AX[b];if(s==b)continue;p=(YU[b]-sq(si))*I(.5);p=meet(p,(YU[s]+I(2)*si*(YX-AX[s]))*I(.5));nx=YX-AX[s];N=YU[s];}   // w.n=p, |w|^2=U_a, n=y-s
      else{I qq=s>=0?YU[s]:D2[R-10];if(s>=0&&0)qq=YU[s];I d;if(s>=0){/*U_b-U_s=(b-s)(b+s-2x)*/d=s==b?I(0):(AX[b]-AX[s])*(AX[b]+AX[s]-x2);}else d=YU[b]-qq;p=(YU[a]+d)*I(.5);nx=vx;N=YU[b];}
      if(N.l<=0){ // not resolvable: y near b; the candidate stays unlocalised
        Z z;z.R=99;z.e1=e;z.e2=R;L.push_back(z);L.push_back(z);continue;}
      I k2=YU[a]*N-sq(p);if(k2.h<0)continue;I k=sqr(k2),in=inv(N);I A0=p*nx,A1=k*nh,B0=p*nh,B1=k*nx;
      for(int sg=0;sg<2;sg++){wx=(sg?A0+A1:A0-A1)*in;wh=(sg?B0-B1:B0+B1)*in;I z2=I(2)*(AX[b]+wx);if(rm&&!okz(rm,al1,e,-1,x2,z2))continue;addz(wx,wh,R,e,-1);}}}
  CY=-1;
  // edges only: the two least edges e<e2 give x'
  for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b)continue;if((a==b)+(s==r)>1||(NEG[a]==b)+(NEG[s]==r)>1)continue;u8 rm=255&~HE[e]&~HE[f];u32 al=ALL&~((2u<<f)-1);al=drop(drop(al,e),f);{u8 c=0;for(int g=0;g<25;g++)if(al>>g&1)c|=HE[g];if(rm&~c)continue;}
     int p=PP[s]-PP[a],q=QQ[s]-QQ[a],p1=PP[r]-PP[b],q1=QQ[r]-QQ[b];I F,G;if(!p&&!p1){F=I(q);G=I(q1);}else{F=I(p)+I(q)*SV;G=I(p1)+I(q1)*SV;}bool sm0=false;if(z0(G)){if(p1||!q1){Z z;z.R=99;z.e1=e;z.e2=f;L.push_back(z);L.push_back(z);continue;}sm0=true;}
     // F(s+a-2x)=G(r+b-2x')
     I w2;if(sm0){D W=2*sqrt(max(0.,YU[a].h))*(1+1e-14);I lh=F*(AX[s]+AX[a]-x2),rh=G*(AX[r]-AX[b]-I(-W,W));if(!ov(lh,rh))continue;w2=I(-W,W);}else w2=AX[r]-AX[b]-F*(AX[s]+AX[a]-x2)*inv(G); // 2(x'-b)
     if(!okz(rm,al,e,f,x2,w2+I(2)*AX[b]))continue;I wx=w2*I(.5);I h2=YU[a]-sq(wx);if(h2.h<=0)continue;I h=sqr(h2);addz(wx,h,16,e,f);addz(wx,-h,16,e,f);}
}
static u32 sm_;static int syz,sdm;
static bool incompK(const Z&y,const Z&z){if(y.R==99||z.R==99)return false;I e=sq(y.x-z.x)+sq(y.h-z.h);u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(ov(y.u[a],z.u[b]))m|=1u<<(5*a+b);int yz=0;for(int a=0;a<5;a++)if(ov(e,y.u[a])||ov(e,z.u[a]))yz|=1<<a;int dm=0;for(int d=0;d<6;d++)if(ov(e,D2[d]))dm|=1<<d;
  if(SABK==2)m&=~(1u<<6);if(SABK==3)yz=0;sm_=m;syz=yz;sdm=dm;
  for(int k=0;k<8;k++){if(yz&TM[k])continue;const int*t=TT[k];if(dm>>PD[t[0]][t[1]]&1||dm>>PD[t[0]][t[2]]&1||dm>>PD[t[1]][t[2]]&1)continue;bool g=true;for(int i=0;i<3&&g;i++)for(int j=0;j<3;j++)if(m>>(5*t[i]+t[j])&1){g=false;break;}if(g)return true;}return false;}
// second test for a couple y,z of candidates (z not in the orbit of y): the T not hit by a possible |yz|-relation need one matching of possible edges with every three of them consistent (triOK at the abscissa of y), at most one (s,s), one (s,-s)
static long nDeep[2];
static bool mayOrb(const I&x,const I&h,const I&x2,const I&h2){auto o=[](const I&a,const I&b){return a.l<=b.h&&b.l<=a.h;};return (o(x,x2)&&o(h,-h2))||(o(x,-x2)&&(o(h,h2)||o(h,-h2)));}
static bool deep(int yz,int dm,u32 m,const I&xn,const I&xd){ // true: incompatible. XNUM,XDEN and EPO are set by the caller (one abscissa per EPO)
  u8 rem=0;for(int k=0;k<8;k++){if(yz&TM[k])continue;const int*t=TT[k];if(dm>>PD[t[0]][t[1]]&1||dm>>PD[t[0]][t[2]]&1||dm>>PD[t[1]][t[2]]&1)continue;rem|=1<<k;}if(!rem)return false;CY=-1;NCH=0;nDeep[0]++;bool b=!cover(rem,m,0,0);nDeep[1]+=b;return b;}
static int GOAL=28;static int lastN=0;static bool NODEEP=getenv("NODEEP");
static void deepAll(vector<char>&M,int n,vector<int>&dg){for(int i=0;i<n;i++){if(L[i].R==99)continue;EPO++;XNUM=L[i].x;XDEN=I(1);for(int j=0;j<n;j++)if(j!=i&&!M[i*n+j]&&L[j].R!=99&&!mayOrb(L[i].x,L[i].h,L[j].x,L[j].h)){incompK(L[i],L[j]);if(deep(syz,sdm,sm_,XNUM,XDEN)){M[i*n+j]=M[j*n+i]=1;dg[i]--;dg[j]--;}}}}
static void(*POST)()=0;
static int boundK(){cands();if(POST)POST();int n=L.size();lastN=n;if(1+n<=GOAL)return 1+n;if(n>400)return 999;static vector<char>M;M.assign(n*n,0);vector<int>o(n),dg(n,0);iota(o.begin(),o.end(),0);for(int i=0;i<n;i++)for(int j=0;j<i;j++){char c=incompK(L[i],L[j]);M[i*n+j]=M[j*n+i]=c;if(!c)dg[i]++,dg[j]++;}
  int best=999;for(int ps=0;ps<2;ps++){if(ps){if(NODEEP||best>GOAL+60)break;deepAll(M,n,dg);}iota(o.begin(),o.end(),0);
  stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;for(int i:o){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(!M[i*n+j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}
    best=min(best,1+(int)cl.size());if(best<=GOAL)return best;if(best>GOAL+8)break;reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}
  }
  return best;}
static void setY(const I&x,const I&h){YX=x;YH=h;for(int i=0;i<5;i++)YU[i]=sq(x-AX[i])+sq(h);}

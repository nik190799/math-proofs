// loc mode c1 X goal w : local cliques of K in a small patch, modulo the reflection in l. mode 0: x=1/2+c xi, |z|^2=N*+c nu ; mode 1: x=c xi, |z|^2=N*+c^2 nu. |xi|<=X for y.
// relations: edges whose limits agree; |yz|=c,2c allowed whenever |xi-xi'|<=1,2 (heights not used). Everything else (Y,Z,|yz|>=1-c) is impossible in a small patch.
#include "kk.h"
struct Q{I x,n,f[5];int e1,e2;bool orb=false;};static bool WIDE3=getenv("WIDE3");static D HM=getenv("HM")?atof(getenv("HM")):.19,H1=getenv("HX")?1/(2*atof(getenv("HX"))):0; /* heights in [HM,HX] (HM=0: not used) */static int MO;static D XX=0;static vector<Q> C;static Q Y;static const int HH_[5]={0,1,-1,0,0};
static void fq(Q&q){for(int i=0;i<5;i++){int p=HH_[i];if(i<3)q.f[i]=MO==0?q.n-I(p)*(I(1)+I(2)*SV*q.x)+I(p*p)*SV:q.n-I(2*p)*q.x+I(p*p);else q.f[i]=MO==0?q.n-I(i==3?2:-2)*q.x:SV*q.n-I(i==3?2:-2)*q.x;}}
static bool anch(int a,int b){return MO==0?(a==4)==(b==4):(a<3)==(b<3);}
static u32 mat(const Q&y,const Q&z){u32 m=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(anch(a,b)&&ov(y.f[a],z.f[b]))m|=1u<<(5*a+b);return m;}
static int dmask(const Q&y,const Q&z){I d=y.x-z.x;if(MO==1){I q=sq(d)+sq(SV*(y.n-z.n)*I(0,1/(2*HM)));return (ov(q,I(1))?1:0)|(ov(q,I(4))?4:0);}if(HM>0){I dh=(y.n-z.n)-d*(I(1)+SV*(y.x+z.x));I q=sq(d)+sq(dh*I(H1,1/(2*HM)));return (ov(q,I(1))?1:0)|(ov(q,I(4))?4:0);}D g=d.l>0?d.l:d.h<0?-d.h:0;return (g<=1+1e-9?1:0)|(g<=2+1e-9?4:0);}
// can y,z both be in K? d: at most one of D(c),D(2c)
static bool comp(const Q&y,const Q&z){u32 m=mat(y,z);int dm=dmask(y,z);CY=-1;for(int d=-1;d<3;d++){if(d==1||(d>=0&&!(dm>>d&1)))continue;u8 rem=d<0?255:255&~HD[d];NCH=0;if(cover(rem,m,0,0))return true;}return false;}
static void cand(){C.clear();if(MO==1){Q z=Y;z.x=-z.x;z.orb=true;z.e1=z.e2=-1;fq(z);C.push_back(z);}
 for(int e=0;e<25;e++)for(int f=e+1;f<25;f++){int a=e/5,b=e%5,s=f/5,r=f%5;if(s==a||r==b||!anch(a,b)||!anch(s,r))continue;if((a==b)+(s==r)>1||(MO==1&&(NEG[a]==b)+(NEG[s]==r)>1))continue;Q z;z.e1=e;z.e2=f;
   bool cl=a<3&&b<3&&s<3&&r<3;int A=HH_[a],B=HH_[b],S=HH_[s],R=HH_[r];
   if(cl&&MO==0){if(B-R!=A-S)continue;z.x=Y.x+I((B+R-A-S)*.5);z.n=Y.f[a]+I(B)*(I(1)+I(2)*SV*z.x)-I(B*B)*SV;}
   else if(cl){ // -2(B-R)x'+B^2-R^2=-2(A-S)x+A^2-S^2
     I rhs=I(-2*(A-S))*Y.x+I(A*A-S*S-B*B+R*R);z.x=rhs*I(-.5/(B-R));if(abs(B-R)==1||abs(B-R)==2)z.n=Y.f[a]+I(2*B)*z.x-I(B*B);}
   else{ // gradients (gx,gn) of f_b,f_r
     auto gr=[&](int i,I&gx,I&gn,I&k){int p=HH_[i];if(i<3){gn=I(1);if(MO==0){gx=I(-2*p)*SV;k=I(-p)+I(p*p)*SV;}else{gx=I(-2*p);k=I(p*p);}}else{gx=I(i==3?-2:2);gn=MO==0?I(1):SV;k=I(0);}};
     I x1,n1,k1,x2,n2,k2;gr(b,x1,n1,k1);gr(r,x2,n2,k2);I u=Y.f[a]-k1,v=Y.f[s]-k2;I det=x1*n2-x2*n1;if(b>2&&r>2&&MO==1)continue; /* two axis edges: orbit, or (1,1),(1,-1).. */
     if(z0(det)){ // only mode 0, b,r both in the cluster, a or s =1: x' free; points with |xi|>XX have at most one partner, so |xi'|<=XX
       if(MO==1||b>2||r>2){printf("det %d %d %d %d\n",a,b,s,r);exit(1);}// a third edge fixes x' and is met as another pair (e,g),(f,g) unless that is degenerate too; here: cover by degenerate edges (b,r in the cluster) and D only
       int dl=0;for(int d=0;d<3;d+=2){u32 m=0;for(int g=0;g<25;g++){int gb=g%5;if(gb<3&&anch(g/5,gb))m|=1u<<g;}/* edges into the cluster only */
         // edges g into the cluster with (e,g) and (f,g) both degenerate: all of them have b<3; restrict to those with one of the pairs not (cluster,cluster) solvable: keep e,f only if the matching has just two edges
         u32 m2=(1u<<e)|(1u<<f);NCH=0;CY=-1;if(cover(255&~HD[d],m2,0,0))dl=max(dl,d==0?1:2);if(0)(void)m;}
       if(!dl&&!WIDE3)continue;if(dl)z.x=Y.x+I(-dl-1e-9,dl+1e-9);else z.x=I(-XX,XX);z.n=Y.f[a]+I(B)*(I(1)+I(2)*SV*z.x)-I(B*B)*SV;I w=Y.f[s]+I(R)*(I(1)+I(2)*SV*z.x)-I(R*R)*SV;if(!ov(z.n,w))continue;z.n=meet(z.n,w);}
     else{I id=det.l>0?inv(det):-inv(-det);z.x=(u*n2-v*n1)*id;z.n=(x1*v-x2*u)*id;}if(MO==0&&(z.x.l>XX||z.x.h<-XX))continue;}
   fq(z);z.f[b]=meet(z.f[b],Y.f[a]);z.f[r]=meet(z.f[r],Y.f[s]);if(!comp(Y,z))continue;C.push_back(z);}}
static int bnd(bool pr){cand();int n=C.size();vector<char>M(n*n,0);vector<int>dg(n,0),o(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++){bool k=comp(C[i],C[j]);if(!k)M[i*n+j]=M[j*n+i]=1;else dg[i]++,dg[j]++;}iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return dg[a]>dg[b];});int best=999;
  for(int rd=0;rd<6;rd++){vector<vector<int>>cl;for(int i:o){bool put=false;for(auto&K:cl){bool ok=true;for(int j:K)if(!M[i*n+j]){ok=false;break;}if(ok){K.push_back(i);put=true;break;}}if(!put)cl.push_back({i});}best=min(best,1+(int)cl.size());
    if(pr&&rd==5)for(auto&K:cl){for(int i:K)printf(" e%d%d,%d%d(%.3f,%.3f)",C[i].e1/5,C[i].e1%5,C[i].e2/5,C[i].e2%5,C[i].x.c,C[i].n.c);puts("");}
    reverse(cl.begin(),cl.end());o.clear();for(auto&k:cl)for(int i:k)o.push_back(i);}return best;}
// locp: states of K near (1/2,0) at the three remaining abscissas xi0 in {0,+-1/2} (|xi-xi0|<=w, c<=c1): (i) two states in one place (same xi0, |nu-nu'|<=dn) without |yz|=c,2c: possible? (ii) which places (xi0',nu') are compatible with (xi0,0)
int main(int c,char**v){setup(0);MO=0;XX=10;NOTRI=true;HM=0;D w=atof(v[1]),c1=.00471,dn=.05;setc(par(0,c1,0));SV.cut(0,c1);
 for(D x0:{-.5,0.,.5}){Y.x=I(x0-w,x0+w);Y.n=I(0);fq(Y);Q z=Y;z.x=I(x0-w,x0+w);z.n=I(-dn,dn);fq(z);u32 m=mat(Y,z);printf("xi0 %g: edges",x0);for(int e=0;e<25;e++)if(m>>e&1)printf(" %d%d",e/5,e%5);CY=-1;NCH=0;bool a=cover(255,m,0,0);printf(" ; same place without D: %s\n  places:",a?"POSSIBLE":"impossible");
  for(D x1:{-.5,0.,.5}){for(int k=-100;k<=100;k++){D n=k*.05;Q u=Y;u.x=I(x1-w,x1+w);u.n=I(n-.0251,n+.0251);fq(u);if(k&&comp(Y,u))printf(" (%g,%.2f)",x1,n);else if(!k&&x1!=x0&&comp(Y,u))printf(" (%g,0)",x1);}}puts("");}}

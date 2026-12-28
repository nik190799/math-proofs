// field F_{p^2} in place of intervals: exact Taylor coefficients on the edges, modulo a 61-bit prime p = 1 mod 144 (p2 = nonresidue NR)
typedef unsigned long long u6; typedef __uint128_t u12;
static u6 Pm=0,NR=0,IU=0,Z144=0;
static u6 mm(u6 a,u6 b){return (u12)a*b%Pm;} static u6 pw(u6 a,u6 e){u6 r=1;while(e){if(e&1)r=mm(r,a);a=mm(a,a);e>>=1;}return r;}
static bool isp(u6 n){ if(n%2==0)return false; u6 s=Pm;Pm=n; u6 d=n-1;int r=0;while(d%2==0){d/=2;r++;} bool ok=true; for(u6 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u6 x=pw(a,d);if(x==1||x==n-1)continue;bool c=false;for(int i=1;i<r;i++){x=mm(x,x);if(x==n-1){c=true;break;}} if(!c){ok=false;break;}} Pm=s;return ok;}
static bool initp(){ u6 n=((u6)1<<61)/144*144+1+144*(u6)(getenv("PS")?atoi(getenv("PS")):0); while(!isp(n))n+=144; Pm=n; for(NR=2;pw(NR,(Pm-1)/2)==1;NR++); for(u6 g=2;;g++){Z144=pw(g,(Pm-1)/144); if(pw(Z144,72)!=1&&pw(Z144,48)!=1)break;} IU=pw(Z144,36); return true;}
static bool ini_=initp();
// NANMARK: a coefficient whose interval was (-inf, inf), i.e. beyond the truncation, is not a number; it is given the explicit
// nonzero value NANMARK, so that the order found stops there (it can only be lowered).
static const u6 NANMARK=1;
struct I{ u6 a,b; D h=1; I(D v=0){ b=0; if(v!=v){a=NANMARK;return;} if(v==1./3){a=pw(3,Pm-2);return;} if(v==1./5){a=pw(5,Pm-2);return;} if(v==2./5){a=mm(2,pw(5,Pm-2));return;} bool s=v<0; v=fabs(v); int e; D m=frexp(v,&e); u6 k=(u6)ldexp(m,53); e-=53; a=k%Pm; a=mm(a,e>=0?pw(2,e):pw(pw(2,Pm-2),-e)); if(s&&a)a=Pm-a; } I(D l,D hh){*this=I(0.5*(l+hh));}
 D lo()const{return 1;} bool z()const{return a==0&&b==0;} };
static I mk(u6 a,u6 b=0){I r;r.a=a;r.b=b;return r;}
static inline I operator+(I x,I y){return mk((x.a+y.a)%Pm,(x.b+y.b)%Pm);} static inline I operator-(I x){return mk(x.a?Pm-x.a:0,x.b?Pm-x.b:0);} static inline I operator-(I x,I y){return x+(-y);}
static inline I operator*(I x,I y){ if(!x.b&&!y.b)return mk(mm(x.a,y.a)); return mk((mm(x.a,y.a)+mm(NR,mm(x.b,y.b)))%Pm,(mm(x.a,y.b)+mm(x.b,y.a))%Pm);}
static inline I inv(I x){ u6 n=(mm(x.a,x.a)+Pm-mm(NR,mm(x.b,x.b)))%Pm; u6 k=pw(n,Pm-2); return mk(mm(x.a,k),mm(x.b?Pm-x.b:0,k));}
static u6 sqp(u6 a){ if(!a)return 0; u6 q=Pm-1;int s=0;while(q%2==0){q/=2;s++;} u6 c=pw(NR,q),r=pw(a,(q+1)/2),t=pw(a,q);int m=s; while(t!=1){int i=0;u6 x=t;while(x!=1){x=mm(x,x);i++;} u6 b=c;for(int j=0;j<m-i-1;j++)b=mm(b,b); r=mm(r,b);c=mm(b,b);t=mm(t,c);m=i;} return r;}
static inline I isqrt(I x){ assert(x.b==0); if(x.a==0)return x; if(pw(x.a,(Pm-1)/2)==1)return mk(sqp(x.a)); return mk(0,sqp(mm(x.a,pw(NR,Pm-2))));}
static inline I clampI(I r){return r;} static inline bool nanI(I){return false;} static inline I cap(I a,I){return a;} static inline I pad(D v,D){return I(v);}
// angles: x = (n1*w1+n2*w2), w1=L1/24, w2=L2/24 where L = L1+L2; e^{i w1}, e^{i w2} given
static I GW[2]; static u6 GE[2]; static map<u6,u6> cache; 
static void setang(I L,I LC,int kind){ // kind 0: L generic; 1: LC=2pi/3 ; 2: LC=pi
 u6 i24=pw(24,Pm-2); auto rnd=[&](u6 l){auto it=cache.find(l); if(it!=cache.end())return it->second; mt19937_64 g(l*7+3); return cache[l]=g()%(Pm-2)+1;};
 if(kind==3&&atoi(getenv("LCV"))==120){ GW[0]=mk(mm(LC.a,i24)); GE[0]=Z144; I d=L-LC; GW[1]=mk(mm(d.a,i24)); GE[1]=d.a?rnd(d.a):1; return; } // L0=pi/3, structure of kind 1
 if(kind==3){ u6 q=atoi(getenv("LCV")); GW[0]=mk(mm(mm(LC.a,15),pw(q,Pm-2))); GE[0]=pw(Z144,3); I d=L-LC; GW[1]=mk(mm(d.a,i24)); GE[1]=d.a?rnd(d.a):1; return; } // L = L0 + x on an edge T = 0; the angles there are in Z pi/24 + Z x/24
 if(kind){ GW[0]=mk(mm(LC.a,i24)); GE[0]=kind==1?pw(Z144,2):pw(Z144,3); I d=L-LC; GW[1]=mk(mm(d.a,i24)); GE[1]=d.a?rnd(d.a):1; } else { GW[0]=mk(mm(L.a,i24)); GE[0]=L.a?rnd(L.a):1; GW[1]=mk(0);GE[1]=1; } }

// TWO small parameters: monomial c*X^k*Y^q, X in (0,MX0], Y in (0,MY0], s=X*Y (s^k = X^k Y^k). One parameter: MY0=1, MX0=s0.
// The programs use one parameter only.
// "monomial intervals": bounds c*s^k valid for ALL s in (0,s0]. MQ = exact polynomial in s (integer coefficients) + residual MI.
static D MS0=0; static D MX0=0,MY0=1; struct M1{D c=0,k=0,q=0;M1(){}M1(D c_,D k_):c(c_),k(k_),q(k_){}M1(D c_,D k_,D q_):c(c_),k(k_),q(q_){}};
static inline D powx(D dk){static D key[4096],val[4096],mx=-1;if(mx!=MX0){mx=MX0;for(int i=0;i<4096;i++)key[i]=-1;}unsigned long long b;memcpy(&b,&dk,8);unsigned h=(b*0x9E3779B97F4A7C15ull)>>52;if(key[h]!=dk){key[h]=dk;val[h]=pow(MX0,dk)*(1+1e-13);}return val[h];}   // cache
static inline D msp(D dk,D dq){return (dk==0?1:powx(dk))*(dq==0||MY0==1?1:pow(MY0,dq)*(1+1e-13));} static inline D msp(D dk){return msp(dk,dk);}    // s0^dk, dk>=0, rounded up
static inline M1 mneg(M1 a){a.c=-a.c;return a;}
static inline bool mless(const M1&a,const M1&b){ // a<b for all s in (0,s0]
  if(a.c<=0&&b.c>=0)return a.c<0||b.c>0;if(a.c>0&&b.c>0)return a.k>=b.k&&a.q>=b.q&&a.c*msp(a.k-b.k,a.q-b.q)<b.c*(1-1e-12);if(a.c<0&&b.c<0)return b.k>=a.k&&b.q>=a.q&&-b.c*msp(b.k-a.k,b.q-a.q)<-a.c*(1-1e-12);return false;}
static M1 maddU(const M1&a,const M1&b){ // upper bound of a+b
  if(a.c==0)return b;if(b.c==0)return a;if(a.c>0&&b.c>0){M1 o;o.k=min(a.k,b.k);o.q=min(a.q,b.q);o.c=(a.c*msp(a.k-o.k,a.q-o.q)+b.c*msp(b.k-o.k,b.q-o.q))*(1+1e-14);return o;}
  if(a.k==b.k&&a.q==b.q){M1 o;o.k=a.k;o.q=a.q;o.c=a.c+b.c+1e-15*(fabs(a.c)+fabs(b.c));return o;}
  if(a.c<0&&b.c<0)return a.k+a.q<b.k+b.q?a:b;const M1&p=a.c>0?a:b,&n=a.c>0?b:a;if(p.k<n.k||p.q<n.q)return p;D c=n.c*(1-1e-14)+p.c*msp(p.k-n.k,p.q-n.q)*(1+1e-14);if(c<0)return {c,n.k,n.q};return p;}
static M1 mmaxU(const M1&a,const M1&b){ // upper bound of max(a,b)
  if(a.c>0&&b.c>0){M1 o;o.k=min(a.k,b.k);o.q=min(a.q,b.q);o.c=max(a.c*msp(a.k-o.k,a.q-o.q),b.c*msp(b.k-o.k,b.q-o.q));return o;}if(a.c>0)return a;if(b.c>0)return b;if(a.c==0||b.c==0)return M1();
  if(a.k==b.k&&a.q==b.q)return {max(a.c,b.c),a.k,a.q};D hk=max(a.k,b.k),hq=max(a.q,b.q);return {-min(-a.c/msp(hk-a.k,hq-a.q),-b.c/msp(hk-b.k,hq-b.q))*(1-1e-13),hk,hq};}
struct MI{M1 l,h;};
static MI mi0(D l,D h,D k){MI o;o.l={l,k};o.h={h,k};return o;}
static MI operator+(const MI&a,const MI&b){return {mneg(maddU(mneg(a.l),mneg(b.l))),maddU(a.h,b.h)};}
static MI operator-(const MI&a){return {mneg(a.h),mneg(a.l)};}
static M1 mul1(const M1&a,const M1&b,bool upw){M1 o;o.c=a.c*b.c;if(o.c==0){o.k=o.q=0;return o;}o.k=a.k+b.k;o.q=a.q+b.q;o.c+=(upw?1:-1)*4e-16*fabs(o.c);return o;}
static MI operator*(const MI&a,const MI&b){const M1*x[2]={&a.l,&a.h},*y[2]={&b.l,&b.h};MI o;bool f=true;for(int i=0;i<2;i++)for(int j=0;j<2;j++){M1 u=mul1(*x[i],*y[j],true),d=mul1(*x[i],*y[j],false);if(f)o.h=u,o.l=d,f=false;else o.h=mmaxU(o.h,u),o.l=mneg(mmaxU(mneg(o.l),mneg(d)));}return o;}
static MI msq(const MI&a){MI o=a*a;if(a.l.c<=0&&a.h.c>=0)o.l=M1();return o;}
static bool ovMI(const MI&a,const MI&b){return !(mless(a.h,b.l)||mless(b.h,a.l));}
static MI polyMI(const D*b,int n){int k=0;while(k<n&&b[k]==0)k++;MI o;if(k==n)return o;D r=0;for(int j=k+1;j<n;j++)r+=fabs(b[j])*msp(j-k);r*=1+1e-13;return mi0(b[k]-r-1e-15*fabs(b[k])*(r>0),b[k]+r+1e-15*fabs(b[k])*(r>0),k);}
struct MQ{D b[5]={0,0,0,0,0};MI e;};
static bool ovm(const MQ&a,const MQ&c){D q[5];bool z=true;for(int i=0;i<5;i++){q[i]=a.b[i]-c.b[i];z&=q[i]==0;}if(z)return ovMI(a.e,c.e);return ovMI(a.e+polyMI(q,5),c.e);}
static D mhi(const M1&a){return a.c==0?0:a.c*msp(a.k,a.q)*(1+(a.c>0?1:-1)*1e-13);}   // largest value, a.c>=0
static D CPX=0,CPY=1;   // current point (X,Y) of the tests

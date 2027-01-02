// "monomial intervals": bounds c*s^k valid for ALL s in (0,s0]. MQ = exact polynomial in s (integer coefficients) + residual MI.
static D MS0=0; struct M1{D c=0,k=0;};
static inline D msp(D dk){return dk==0?1:pow(MS0,dk)*(1+1e-13);}    // s0^dk, dk>=0, rounded up
static inline M1 mneg(M1 a){a.c=-a.c;return a;}
static inline bool mless(const M1&a,const M1&b){ // a<b for all s in (0,s0]
  if(a.c<=0&&b.c>=0)return a.c<0||b.c>0;if(a.c>0&&b.c>0)return a.k>=b.k&&a.c*msp(a.k-b.k)<b.c*(1-1e-12);if(a.c<0&&b.c<0)return b.k>=a.k&&-b.c*msp(b.k-a.k)<-a.c*(1-1e-12);return false;}
static M1 maddU(const M1&a,const M1&b){ // upper bound of a+b
  if(a.c==0)return b;if(b.c==0)return a;if(a.c>0&&b.c>0){M1 o;o.k=min(a.k,b.k);o.c=(a.c*msp(a.k-o.k)+b.c*msp(b.k-o.k))*(1+1e-14);return o;}
  if(a.k==b.k){M1 o;o.k=a.k;o.c=a.c+b.c+1e-15*(fabs(a.c)+fabs(b.c));return o;}
  if(a.c<0&&b.c<0)return a.k<b.k?a:b;const M1&p=a.c>0?a:b,&n=a.c>0?b:a;if(p.k<n.k)return p;D c=n.c*(1-1e-14)+p.c*msp(p.k-n.k)*(1+1e-14);if(c<0)return {c,n.k};return p;}
static M1 mmaxU(const M1&a,const M1&b){ // upper bound of max(a,b)
  if(a.c>0&&b.c>0){M1 o;o.k=min(a.k,b.k);o.c=max(a.c*msp(a.k-o.k),b.c*msp(b.k-o.k));return o;}if(a.c>0)return a;if(b.c>0)return b;if(a.c==0||b.c==0)return M1();
  const M1&h=a.k>b.k?a:b,&l=a.k>b.k?b:a;if(h.k==l.k)return {max(a.c,b.c),a.k};D c=-l.c/msp(h.k-l.k)*(1-1e-13);return {-min(c,-h.c),h.k};}
struct MI{M1 l,h;};
static MI mi0(D l,D h,D k){MI o;o.l={l,k};o.h={h,k};return o;}
static MI operator+(const MI&a,const MI&b){return {mneg(maddU(mneg(a.l),mneg(b.l))),maddU(a.h,b.h)};}
static MI operator-(const MI&a){return {mneg(a.h),mneg(a.l)};}
static M1 mul1(const M1&a,const M1&b,bool upw){M1 o;o.c=a.c*b.c;if(o.c==0){o.k=0;return o;}o.k=a.k+b.k;o.c+=(upw?1:-1)*4e-16*fabs(o.c);return o;}
static MI operator*(const MI&a,const MI&b){const M1*x[2]={&a.l,&a.h},*y[2]={&b.l,&b.h};MI o;bool f=true;for(int i=0;i<2;i++)for(int j=0;j<2;j++){M1 u=mul1(*x[i],*y[j],true),d=mul1(*x[i],*y[j],false);if(f)o.h=u,o.l=d,f=false;else o.h=mmaxU(o.h,u),o.l=mneg(mmaxU(mneg(o.l),mneg(d)));}return o;}
static MI msq(const MI&a){MI o=a*a;if(a.l.c<=0&&a.h.c>=0)o.l=M1();return o;}
static bool ovMI(const MI&a,const MI&b){return !(mless(a.h,b.l)||mless(b.h,a.l));}
static MI polyMI(const D*b,int n){int k=0;while(k<n&&b[k]==0)k++;MI o;if(k==n)return o;D r=0;for(int j=k+1;j<n;j++)r+=fabs(b[j])*msp(j-k);r*=1+1e-13;return mi0(b[k]-r-1e-15*fabs(b[k])*(r>0),b[k]+r+1e-15*fabs(b[k])*(r>0),k);}
struct MQ{D b[5]={0,0,0,0,0};MI e;};
static bool ovm(const MQ&a,const MQ&c){D q[5];bool z=true;for(int i=0;i<5;i++){q[i]=a.b[i]-c.b[i];z&=q[i]==0;}if(z)return ovMI(a.e,c.e);return ovMI(a.e+polyMI(q,5),c.e);}
static D m1v(const M1&a,D s){return a.c==0?0:a.c*pow(s,a.k);}
typedef long double LD;static LD m1vl(const M1&a,LD s){return a.c==0?0:a.c*powl(s,(LD)a.k);}
// plain hull over s in (0,s0]
static void mhull(const MI&a,D&l,D&h){auto f=[&](const M1&m,bool up){D v=m.c==0?0:m.c*pow(MS0,m.k)*(1+(m.c>0?1:-1)*(up?1:-1)*1e-13);if(m.k<0)return m.c==0?0.:up?(m.c>0?1e300:v):(m.c<0?-1e300:v);if(m.k==0)return v;return up?max(v,0.):min(v,0.);};l=f(a.l,false);h=f(a.h,true);}

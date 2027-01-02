// DQ: numbers of about 220 bits, the sum of two 113-bit numbers (error-free sum and product). Used only by tests/xpair.h.
#include <quadmath.h>
struct DQ{__float128 h,l;DQ(__float128 a=0,__float128 b=0):h(a),l(b){}explicit operator __float128()const{return h;}explicit operator double()const{return (double)h;}};
static inline DQ qts(__float128 a,__float128 b){__float128 s=a+b,t=s-a;return DQ(s,(a-(s-t))+(b-t));} static inline DQ fts(__float128 a,__float128 b){__float128 s=a+b;return DQ(s,b-(s-a));}
static inline DQ operator-(const DQ&a){return DQ(-a.h,-a.l);}
static inline DQ operator+(const DQ&a,const DQ&b){DQ s=qts(a.h,b.h),t=qts(a.l,b.l);s=fts(s.h,s.l+t.h);return fts(s.h,s.l+t.l);} static inline DQ operator-(const DQ&a,const DQ&b){return a+(-b);}
static inline DQ operator*(const DQ&a,const DQ&b){__float128 p=a.h*b.h,e=fmaq(a.h,b.h,-p);return fts(p,e+(a.h*b.l+a.l*b.h));}
static inline DQ operator/(const DQ&a,const DQ&b){__float128 q=a.h/b.h;DQ r=a-b*DQ(q);__float128 q2=r.h/b.h;r=r-b*DQ(q2);return fts(q,q2)+DQ(r.h/b.h);}
static inline bool operator>(const DQ&a,const DQ&b){return a.h>b.h||(a.h==b.h&&a.l>b.l);} static inline bool operator<(const DQ&a,const DQ&b){return b>a;}
static inline DQ sqrtd(const DQ&a){if(!(a.h>0))return DQ(0);__float128 q=sqrtq(a.h);DQ r=a-DQ(q)*DQ(q);DQ x=fts(q,r.h/(2*q));r=a-x*x;return x+DQ(r.h/(2*q));} static inline DQ fabsd(const DQ&a){return a.h<0||(a.h==0&&a.l<0)?-a:a;}

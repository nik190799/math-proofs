// Recognition of identities. Two quantities of the limit c=0 are called identical on a box if they agree at NS=4 points of the box up to QT=1e-25. The points are fixed multiples of the box; the values are
// computed from the definitions as sums h+l of two double numbers (106 bits). Values that do not agree to this accuracy are treated as different quantities; then only their enclosures on the box are compared.
#include <quadmath.h>
#include <math.h>
struct QF{double h,l;QF(){}QF(double a):h(a),l(0){}QF(double a,double b):h(a),l(b){}explicit operator double()const{return h;}};
static const double QT=1e-25;
static inline QF q2s(double a,double b){double s=a+b,t=s-a;return QF(s,(a-(s-t))+(b-t));}
static inline QF qqs(double a,double b){double s=a+b;return QF(s,b-(s-a));}
static inline QF operator+(QF a,QF b){QF s=q2s(a.h,b.h),t=q2s(a.l,b.l);s=qqs(s.h,s.l+t.h);return qqs(s.h,s.l+t.l);}
static inline QF operator-(QF a){return QF(-a.h,-a.l);}
static inline QF operator-(QF a,QF b){return a+(-b);}
static inline QF operator*(QF a,QF b){double p=a.h*b.h,e=__builtin_fma(a.h,b.h,-p);return qqs(p,e+(a.h*b.l+a.l*b.h));}
static inline QF operator/(QF a,QF b){double q=a.h/b.h;QF r=a-b*QF(q);double q1=r.h/b.h;r=r-b*QF(q1);double q3=r.h/b.h;return qqs(q,q1)+QF(q3);}
static inline QF sqrtq(QF a){if(a.h==0)return QF(0);double x=1/sqrt(a.h),s=a.h*x;QF r=a-QF(s)*QF(s);return qqs(s,r.h*x*.5)+QF(0);}   // not a number for a<0
static inline double fabsq(QF a){return fabs(a.h);}
static inline bool operator!=(QF a,QF b){return a.h!=b.h||a.l!=b.l;}
static inline bool operator<=(QF a,QF b){return a.h<b.h||(a.h==b.h&&a.l<=b.l);}
static inline bool operator<(QF a,QF b){return a.h<b.h||(a.h==b.h&&a.l<b.l);}
static inline QF q_of(__float128 v){double h=(double)v;return QF(h,(double)(v-(__float128)h));}
static inline QF cosq(QF a){return q_of(cosq((__float128)a.h+(__float128)a.l));}
static inline QF sinq(QF a){return q_of(sinq((__float128)a.h+(__float128)a.l));}

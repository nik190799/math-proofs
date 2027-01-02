// P = {0,...,5}. A mirrored far pair p, seen from (5/2,0) under an angle below 50 degrees (so on no line x=m/2), and a mirrored pair q that is seen under an angle between 50 and 130 degrees and is far or
// lies in a strip |x-5/2|<0.0005, 12<=y<=20, but not on the line x=5/2 (for that line see the text), cannot both exist.   usage: side_high
// Boxes: p r>=17.5, 1 degree. q: r>=17.5, 1 degree, class 0 or on x=m/2, m=1,...,9, m!=5; or r>=12 and 89 to 91 degrees, class 0. For q the numbers |q-i| are at least 9.4>5, as far_solver.h uses.
#include "far_solver.h"
int main(){init();vector<FN>S,M;const vector<D>rb{17.5,20,24,30,40};auto mk=[&](D r,D r2,D w){FN n;n.s1=1/r;n.s0=r2>0?1/r2:0;n.t0=w*M_PI/180;n.t1=(w+1)*M_PI/180;ffin(n);return n;};auto nx=[&](size_t r){return r+1<rb.size()?rb[r+1]:0.;};
 long line=0;for(size_t r=0;r<rb.size();r++){for(int k=0;k<50;k++)S.push_back(mk(rb[r],nx(r),k));for(int k=50;k<130;k++){FN b=mk(rb[r],nx(r),k);M.push_back(b);for(int m=1;m<10;m++)if(m!=5&&b.A>>(29+m)&1){FN c=b;c.t=1ULL<<(29+m);M.push_back(c);line++;}}}
 for(int k=89;k<91;k++)M.push_back(mk(12,17.5,k));
 long n=0,poss=0;for(auto&s:S)for(auto&q:M){n++;if(fsolv({&q,&s},20000))poss++;}
 bool ok=poss==0&&S.size()==250&&line==76&&shit==0;printf("boxes for p %zu, for q %zu (%ld on a line x=m/2), pairs of boxes %ld, possible %ld\n%s: no far pair below 50 degrees beside a far or high pair above 50 degrees\n",S.size(),M.size(),line,n,poss,ok?"CLOSED":"NOT CLOSED");return !ok;}

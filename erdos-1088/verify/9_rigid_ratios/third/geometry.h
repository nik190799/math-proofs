// Interval arithmetic, discs, the cover rule and the cluster caps for sets P on the unit circle about O; used by all_points.cpp.
// Rounding is upwards throughout (intervals stored as -lo,hi); sin, cos of the library widened by 4e-16.
#include <bits/stdc++.h>
#include <cfenv>
using namespace std; typedef double D;
struct I{D m,h;}; // [-m,h]
I mkI(D l,D h){return{-l,h};} I pt(D x){return{-x,x};}
I operator+(I a,I b){return{a.m+b.m,a.h+b.h};} I operator-(I a){return{a.h,a.m};} I operator-(I a,I b){return{a.m+b.h,a.h+b.m};}
I operator*(I a,I b){ D A=-a.m,B=-b.m; // products rounded up, and minus products rounded up
 return{max(max(a.m*B,a.m*b.h),max((-a.h)*B,(-a.h)*b.h)),max(max(A*B,A*b.h),max(a.h*B,a.h*b.h))};}
bool pos(I a){return a.m<0;} bool has0(I a){return a.m>=0&&a.h>=0;}
I inv(I a){return{(-1.0)/a.h,1.0/(-a.m)};}                       // a>0 : -lo=-(1/h) rounded up
I sqr(I a){D q=max(a.m*a.m,a.h*a.h); D l; if(has0(a))l=0;else {D s=min(fabs(a.m),fabs(a.h)); l=(-s)*s;} return{l,q};}
I sqrtI(I a){ D h=sqrt(max(a.h,0.)); D lo=a.m<0?-a.m:0; D s=sqrt(lo); s=lo>0?nextafter(nextafter(s,0),0):0; return{-s,h};}
bool ov(I a,I b){return a.h>=-b.m&&b.h>=-a.m;} I hull(I a,I b){return{max(a.m,b.m),max(a.h,b.h)};}
D lo(I a){return -a.m;} D wid(I a){return a.h+a.m;} D mid(I a){return (a.h-a.m)/2;}
I PI2; // 2 pi
// cos(2 pi x), x interval in turns
I cos1(I x){ if(wid(x)>=.5) return mkI(-1,1); D c=mid(x); D k=floor(c); I y=x-pt(k); D l=lo(y),h=y.h; // y in about [-.5,1.5]
 auto f=[&](D u){I a=PI2*pt(u); D v=cos(mid(a)); D e=wid(a)+4e-16; return mkI(-((-v)+e),v+e);}; I r=hull(f(l),f(h)); for(int j=-1;j<=3;j++){D z=j*.5; if(l<=z&&z<=h) r=hull(r,pt(j%2==0?1:-1));} 
 r.h=min(r.h,1.);r.m=min(r.m,1.); return r;}
I sin1(I x){return cos1(x-pt(.25));}
int n,LC,HC; // HC: points of S on an open half circle centred at a point of S 
bool UNIT=true; // no further point of S on the unit circle, so |zO| is not 1
struct Ang{long a,s;}; long L; I T; D minw; bool modeB=false; // modeB: the bound is claimed only for t in T at which no two chords with different names are equal
I ang(Ang q){I r={(-(D)q.a)/L,(D)q.a/L}; return r+pt((D)q.s)*T;}
Ang dif(Ang x,Ang y){Ang r={((x.a-y.a)%L+L)%L,x.s-y.s}; Ang o={(L-r.a)%L,-r.s}; return make_pair(r.s,r.a)<make_pair(o.s,o.a)?o:r;} // canonical up to sign
struct Pt{I x,y;};
struct Cand{Pt z;};
struct Sys{ int nb; Ang A[8]; Pt B[8]; I d2[8][8]; long id[8][8];
 bool sameid(int i,int j,int k,int l){return id[i][j]==id[k][l];} } G;  // base 0 = O, 1..n
struct Tr{int v[3];}; vector<Tr> usable;
struct Cv{int k,a,b,c;}; // k=0 bis(a,b); k=1 circle about a, radius |b c|
void curves(Tr t,vector<Cv>&o){for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)o.push_back({0,t.v[i],t.v[j],0}); for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=j+1;k<3;k++)o.push_back({1,t.v[i],t.v[j],t.v[k]});}
I sumang(Cv c){Ang q={G.A[c.a].a+G.A[c.b].a,G.A[c.a].s+G.A[c.b].s}; return ang(q);}
bool intInside(I x){return floor(x.h)>=lo(x);}
struct Q{D cx,cy,r; I d[8]; int w; int cv; D u0,u1; }; // disc, squared distances to base
I dist2(const Q&q,int x){ I dx=pt(q.cx)-G.B[x].x,dy=pt(q.cy)-G.B[x].y; I s=sqrtI(sqr(dx)+sqr(dy)); I r=mkI(-q.r,q.r)+s; if(r.m>0)r.m=0; return sqr(r);}
void fill(Q&q){for(int x=0;x<G.nb;x++)q.d[x]=dist2(q,x);}
Q disc(const Pt&z){Q q; q.cx=mid(z.x);q.cy=mid(z.y); D a=max(z.x.h-q.cx,z.x.m+q.cx),b=max(z.y.h-q.cy,z.y.m+q.cy); q.r=sqrt(a*a+b*b)*(1+1e-15)+1e-300; fill(q); return q;}
bool served(const Q&q,Tr t){ for(int i=0;i<3;i++)for(int j=i+1;j<3;j++) if(ov(q.d[t.v[i]],q.d[t.v[j]])) return true; for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=j+1;k<3;k++) if(ov(q.d[t.v[i]],G.d2[t.v[j]][t.v[k]])) return true; return false;}
// can the line through base x,y (certainly different points) meet the disc?
bool lineHits(int x,int y,const Q&q){ if(x&&y){ // chord line of two points of the unit circle: z.e(f)=cos(half difference), f = half sum
  Ang a=G.A[x],b=G.A[y]; I f=pt(.5)*ang({a.a+b.a,a.s+b.s}),g=pt(.5)*ang({a.a-b.a,a.s-b.s}); I u=pt(q.cx)*cos1(f)+pt(q.cy)*sin1(f)-cos1(g); return ov(u,mkI(-q.r,q.r)); }
  I dx=G.B[y].x-G.B[x].x,dy=G.B[y].y-G.B[x].y; I c=dx*(pt(q.cy)-G.B[x].y)-dy*(pt(q.cx)-G.B[x].x); I bound=sqr(pt(q.r))*G.d2[x][y]; I c2=sqr(c); return lo(c2)<=bound.h||!pos(G.d2[x][y]);}
bool colin(int x,int y,int z){ if(x&&y&&z)return false; int a=x?x:y,b=z?z:y; if(a==b)a=x; Ang d=dif(G.A[a],G.A[b]); return intInside(ang(d)-pt(.5)); } // different p's: with O collinear only if antipodal
bool colinId(int x,int y,int z){ if(x&&y&&z)return false; int a=x?x:y,b=z?z:y; if(a==b)a=x; Ang d=dif(G.A[a],G.A[b]); return d.s==0&&2*d.a%L==0&&d.a%L!=0; }
// need[] = pairs of base points in mask M for which only |zx|=|z'x| or |zy|=|z'y| can repeat a distance
bool forced(const Q&p,const Q&q,I zz,int x,int y){ I g=G.d2[x][y]; const I e[4]={p.d[x],p.d[y],q.d[x],q.d[y]}; if(ov(zz,g)) return false; for(int i=0;i<4;i++) if((ov(e[i],g)&&!(UNIT&&i%2==0&&x==0))||ov(zz,e[i])) return false;
 return !(ov(e[0],e[1])||ov(e[2],e[3])||ov(e[0],e[3])||ov(e[1],e[2]));}
// list of possible E-types; returns single mask (possible centres c alone) and list of line pairs
void covers(const Q&p,const Q&q,I zz,int M,bool same,int&sing,vector<int>&lines,bool&none,int must=0){ vector<int> nd; for(int x=0;x<G.nb;x++)for(int y=x+1;y<G.nb;y++) if((M>>x&1)&&(M>>y&1)&&forced(p,q,zz,x,y)) nd.push_back(1<<x|1<<y);
 none=nd.empty(); sing=0; int pos_=0; for(int x=0;x<G.nb;x++) if((M>>x&1)&&ov(p.d[x],q.d[x])) pos_|=1<<x; auto cov=[&](int m){for(int u:nd)if(!(u&m))return false;return true;};
 for(int x=0;x<G.nb;x++)if((pos_>>x&1)&&!(must&~(1<<x))&&cov(1<<x))sing|=1<<x;
 for(int x=0;x<G.nb;x++)for(int y=x+1;y<G.nb;y++){int m0=1<<x|1<<y,m=m0; if((pos_&m)!=m)continue; bool unc=false; for(int w=0;w<G.nb;w++)if(w!=x&&w!=y&&(pos_>>w&1)&&colin(x,y,w)){m|=1<<w; if(!colinId(x,y,w))unc=true;} vector<int> ms; for(int mm:{m,m0}){ if(mm==m0&&m!=m0&&!unc)continue; if(mm==m0&&m==m0&&ms.size())continue; if(!cov(mm)||(must&~mm))continue; ms.push_back(mm);} if(ms.empty())continue;
  if(same){ if(!lineHits(x,y,p))continue; }
  else { // mirror images in the line xy: the middle of the centres is within (r+r')/2 of the line, and the difference is orthogonal to it
    Q c; c.cx=(p.cx+q.cx)/2; c.cy=(p.cy+q.cy)/2; c.r=(p.r+q.r)/2*(1+1e-12)+1e-15; if(!lineHits(x,y,c))continue;
    I dx=G.B[y].x-G.B[x].x,dy=G.B[y].y-G.B[x].y; I rr=pt(p.r)+pt(q.r); I e=mkI(-rr.h,rr.h); I s=dx*(pt(p.cx)-pt(q.cx)+e)+dy*(pt(p.cy)-pt(q.cy)+e); if(!has0(s))continue; }
  for(int mm:ms)lines.push_back(mm);} }
int INS_ON=0; long INSDIFF=0; int weight0(const Q&q,int must){ int in=0; int M=0; int F=0; D dm=2*q.r; I four=pt(dm)*pt(dm); for(int x=0;x<G.nb;x++){ if(lo(q.d[x])<=0){ in|=1<<x; } else M|=1<<x; if(lo(q.d[x])>four.h)F|=1<<x; }
 // certainly inside?
 int ins=0; for(int x=0;x<G.nb;x++){ I u=sqr(pt(q.cx)-G.B[x].x)+sqr(pt(q.cy)-G.B[x].y); if(u.h<=-((-q.r)*q.r)){ if(must&&!(INS_ON>>x&1)) INSDIFF++; else ins++; } }
 I zz={0,four.h}; int sg;vector<int>l;bool none; covers(q,q,zz,M,true,sg,l,none,must);
 int cap=99; if(!none&&!sg){ int k=l.size(); sort(l.begin(),l.end()); k=unique(l.begin(),l.end())-l.begin(); cap=k==0?1:(k%2?k+1:k); }
 // C: every possible set E contains c1 or c2 => 'same distance from c1', 'same distance from c2' are two equivalences covering all pairs,
 // so one of them holds for all pairs: the points of S in q are on one circle about a point of S, in an open half circle
 if(!none) for(int a=0;a<G.nb;a++)for(int b=a;b<G.nb;b++){int m=1<<a|1<<b; if((M&m)!=m||lo(q.d[a])<=four.h||lo(q.d[b])<=four.h||(sg&~m))continue; bool all=true;for(int e:l)if(!(e&m))all=false; if(all){cap=min(cap,HC);
   // if a far base point is on no line through a that meets q, and the same for b, then three points of the arc repeat a distance: at most 3
   auto off=[&](int c){ for(int x=0;x<G.nb;x++) if(x!=c&&(F>>x&1)&&!lineHits(c,x,q)) return true; return false;}; if(off(a)&&off(b)) cap=min(cap,3);} }
 // K: the far base points are not covered by 3 lines meeting q
 { vector<int> LN; set<int> UNC; for(int x=0;x<G.nb;x++)if(F>>x&1){LN.push_back(1<<x);for(int y=x+1;y<G.nb;y++)if((F>>y&1)&&lineHits(x,y,q)){int m=1<<x|1<<y;for(int w=0;w<G.nb;w++)if(w!=x&&w!=y&&(F>>w&1)&&colin(x,y,w)){m|=1<<w;if(!colinId(x,y,w)){LN.push_back(1<<x|1<<y);UNC.insert(m);}}LN.push_back(m);}}
   bool c3=false; for(int a:LN)for(int b:LN)for(int c:LN)if((a|b|c)==F)c3=true; if(!F)c3=true;
   // a scalene triple in q needs 3 lines covering F; a line is the bisector of at most one pair at each point (mirror images). If no 3 lines
   // without a certain line m cover F, half of the points avoid mirror pairs in m, and there every triple repeats a distance: <= 2*5
   if(c3&&F){ vector<int> nec; sort(LN.begin(),LN.end()); LN.erase(unique(LN.begin(),LN.end()),LN.end()); for(int m:LN)if(__builtin_popcount(m)>1&&!(__builtin_popcount(m)>2&&UNC.size())){ bool c=false; vector<int> L2; for(int e:LN) if(__builtin_popcount(e&m)<2)L2.push_back(e);
     for(int a:L2)for(int b:L2)for(int d:L2)if((a|b|d)==F)c=true; if(!c){cap=min(cap,10);nec.push_back(m);} }
     // two lines m1,m2 needed in every cover: a scalene triple is a path (mirror in m1, mirror in m2). The graph of these mirror pairs consists of
     // paths and even cycles; without 4- and 8-cycles (angle of m1,m2 not a multiple of 45 deg) 8 points contain 6 without such a path: at most 7
     for(size_t i=0;i<nec.size();i++)for(size_t j=0;j<i;j++){ auto dir=[&](int m)->I{int x=__builtin_ctz(m),y=__builtin_ctz(m&(m-1)); if(!x)return ang(G.A[y]); return pt(.5)*ang({G.A[x].a+G.A[y].a,G.A[x].s+G.A[y].s})+pt(.25);}; if(!intInside(pt(8)*(dir(nec[i])-dir(nec[j]))))cap=min(cap,7); } }
   if(!c3){cap=min(cap,5); // every three points repeat a distance; six would contain a regular pentagon with its centre
     if(!none&&sg&&!(sg&(sg-1))){ bool all=true; for(int m:l)if(!(m&sg))all=false; if(all&&(F&sg)) cap=min(cap,3);} } }  // all on one short arc about a base point
 if(UNIT&&(M&1)) ins=0; // the cap then speaks only of points off the unit circle: the p's inside may not be subtracted
 return max(0,cap-ins); }
int weight(const Q&q,int must=0){ UNIT=false; int a=weight0(q,must); UNIT=true; return min(a,weight0(q,must)); }

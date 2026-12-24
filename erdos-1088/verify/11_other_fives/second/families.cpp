// One-parameter sets P = {p_i = e(a_i/L + s_i t)} of five points on the unit circle about O (e(x) = exp(2 pi i x)).
// For every t in [lo,hi] at which the p_i are different: upper bound for the number of points of a tame set S > P+{O} that are not on the unit circle and not O.
// Hypotheses on S: every line has at most LC = 3 points of S; an open half circle about a point of S has at most HC = 4 points of S; S contains no regular pentagon with its centre.
// The five-cluster lemma of Section 7 is used as well (function fiveClusters); it needs in addition that a circle about a point of S has at most 6 points of S.
// Interval arithmetic, rounding upwards throughout (intervals stored as -lo,hi); sin, cos of the library widened by 4e-16.
// input lines: name L a_1..a_5 s_1..s_5 lonum lohi den   ; usage: families 5 TARGET 3 MINWIDTH [1] < file      (last argument 1: list the clusters of the open boxes)
// The boxes reported as open are those where TARGET is not reached; check_families.py compares them with the runs for larger targets.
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
bool UNIT=true; // the points counted here are not on the unit circle, so |zO| is not |Op|=1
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
// t0 is SPECIAL if two chords with different names are equal at t0 or two base points coincide there. In modeB nothing is claimed for special t.
vector<Ang> CHL; 
bool isSpecial(long p,long q){ for(size_t i=0;i<CHL.size();i++)for(size_t j=0;j<=i;j++)for(int e:{1,-1}){ long c=CHL[i].a+e*CHL[j].a,s=CHL[i].s+e*CHL[j].s; if(s==0||(i==j&&e<0))continue; if(i==j){c=CHL[i].a;s=CHL[i].s;} if((__int128(c)*q+__int128(s)*p*L)%(__int128(L)*q)==0) return true; } return false;}
// d(t)=d.a/L+d.s t is an integer for some t in T only at special t (and not identically)
bool onlySpecial(Ang d){ if(d.s==0) return d.a%L!=0; I v=ang(d); for(long m=(long)floor(lo(v))-1;m<=(long)ceil(v.h)+1;m++){ if(lo(v)>m||v.h<m) continue; long p=m*L-d.a,q=L*d.s; if(q<0)p=-p,q=-q; if(!isSpecial(p,q)) return false; } return true;}
Ang rawdif(int i,int j){return {G.A[i].a-G.A[j].a,G.A[i].s-G.A[j].s};}
// circles about p_a, p_b (centres may run together in the box) with radii the chords x, y: is x-y (or x+y) = kappa*(b-a) modulo integers, identically in t?
bool prop(Cv p,Cv q,Ang&X,Ang&W,Ang&sum,int&sg){ if(!p.a||!q.a||!p.b||!q.b) return false; Ang w=rawdif(q.a,p.a); I vw=ang(w); long m2=lround(mid(vw)); W={w.a-m2*L,w.s}; if(W.s==0)return false; Ang x=rawdif(p.b,p.c); for(int e:{1,-1}){ Ang y=rawdif(q.b,q.c); y.a*=e;y.s*=e; Ang d={x.a-y.a,x.s-y.s}; long m1=lround(mid(ang(d))); X={d.a-m1*L,d.s}; if(X.a*W.s!=X.s*W.a) continue; sum={x.a+y.a,x.s+y.s}; sg=(m1+m2)%2?-1:1; return true;} return false;}
// relation of two curves: 0 no common point except O, 1 transversal formulas usable, 2 possibly equal / unusable
int rel(Cv p,Cv q){ if(p.k==0&&q.k==0){ Ang d={G.A[p.a].a+G.A[p.b].a-G.A[q.a].a-G.A[q.b].a,G.A[p.a].s+G.A[p.b].s-G.A[q.a].s-G.A[q.b].s}; return intInside(ang(d))&&!(modeB&&onlySpecial(d))?2:0;}
 if(p.k==1&&q.k==1){ if(p.a==q.a) return modeB?(G.id[p.b][p.c]==G.id[q.b][q.c]?2:0):ov(G.d2[p.b][p.c],G.d2[q.b][q.c])?2:0; if(pos(G.d2[p.a][q.a])) return 1; I u=sqrtI(G.d2[p.b][p.c]),v=sqrtI(G.d2[q.b][q.c]),d=sqrtI(G.d2[p.a][q.a]); I w=u-v; if(lo(w)>d.h||-w.h>d.h) return 0; Ang X,W,S; int sg; return modeB&&prop(p,q,X,W,S,sg)&&wid(ang(W))<.02&&d.h<.1?1:2;} return 1;}
bool inter(Cv p,Cv q,vector<Pt>&out){ if(p.k==1&&q.k==0) swap(p,q);
 if(p.k==0){ I f=pt(.5)*sumang(p); I ux=cos1(f),uy=sin1(f); I C=cos1(ang(G.A[q.a])-f); I r2=G.d2[q.b][q.c]; I X=sqr(C)-pt(1)+r2; if(X.h<0) return true; I s=sqrtI(X); I l1=C+s,l2=C-s; out.push_back({l1*ux,l1*uy}); out.push_back({l2*ux,l2*uy}); return true;}
 I d2=G.d2[p.a][q.a],r=G.d2[p.b][p.c],s=G.d2[q.b][q.c];
 if(!pos(d2)){ // Q-P = D n, D=2 sin(pi(b-a)), n = i e((a+b)/2); the common points are P+u n +- h i n, u = D/2+(r-s)/(2D) = sin(pi(b-a)) + sin(pi(x+y)) sin(pi(x-y))/sin(pi(b-a))
  Ang X,W,S; int sg; prop(p,q,X,W,S,sg); D k=(D)X.s/W.s; I kp=mkI(min(k*(1-1e-15),k*(1+1e-15)),max(k*(1-1e-15),k*(1+1e-15))); I w=ang(W); D m=max(fabs(lo(w)),fabs(w.h))*3.1416; D km=m*fabs(k)*1.00001; if(!(km<.5&&m<.2)){out.push_back({mkI(-9,9),mkI(-9,9)});return true;}
  I ratio=kp*mkI(1-km*km/5.9-1e-14,1+m*m/5.9+1e-14); if(sg<0)ratio=-ratio; // sin(kx)/sin(x), |x|<=m
  I u=sin1(pt(.5)*ang(rawdif(q.a,p.a)))+sin1(pt(.5)*ang(S))*ratio; I hh=r-sqr(u); if(hh.h<0)return true; I h=sqrtI(hh); I f=pt(.5)*sumang({0,p.a,q.a,0}); I c=cos1(f),sn=sin1(f); Pt P=G.B[p.a]; // n=(-sn,c), i n=(-c,-sn)
  for(int e=0;e<2;e++){I g=e?-h:h; out.push_back({P.x-u*sn-g*c,P.y+u*c-g*sn});} return true; }
 I a=pt(.5)*(pt(1)+(r-s)*inv(d2)); I h2=r*inv(d2)-sqr(a); if(h2.h<0) return true; I h=sqrtI(h2); Pt P=G.B[p.a],Q=G.B[q.a]; I dx=Q.x-P.x,dy=Q.y-P.y;
 for(int e=0;e<2;e++){I g=e?-h:h; out.push_back({P.x+a*dx-g*dy,P.y+a*dy+g*dx});} return true;}
struct Q{D cx,cy,r; I d[8]; int w; int cv=0; }; // disc, squared distances to base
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
void covers(const Q&p,const Q&q,I zz,int M,bool same,int&sing,vector<int>&lines,bool&none){ vector<int> nd; for(int x=0;x<G.nb;x++)for(int y=x+1;y<G.nb;y++) if((M>>x&1)&&(M>>y&1)&&forced(p,q,zz,x,y)) nd.push_back(1<<x|1<<y);
 none=nd.empty(); sing=0; int pos_=0; for(int x=0;x<G.nb;x++) if((M>>x&1)&&ov(p.d[x],q.d[x])) pos_|=1<<x; auto cov=[&](int m){for(int u:nd)if(!(u&m))return false;return true;};
 for(int x=0;x<G.nb;x++)if((pos_>>x&1)&&cov(1<<x))sing|=1<<x;
 for(int x=0;x<G.nb;x++)for(int y=x+1;y<G.nb;y++){int m0=1<<x|1<<y,m=m0; if((pos_&m)!=m)continue; bool unc=false; for(int w=0;w<G.nb;w++)if(w!=x&&w!=y&&(pos_>>w&1)&&colin(x,y,w)){m|=1<<w; if(!colinId(x,y,w))unc=true;} vector<int> ms; for(int mm:{m,m0}){ if(mm==m0&&m!=m0&&!unc)continue; if(mm==m0&&m==m0&&ms.size())continue; if(!cov(mm))continue; ms.push_back(mm);} if(ms.empty())continue;
  if(same){ if(!lineHits(x,y,p))continue; }
  else { // mirror images in the line xy: the middle of the centres is within (r+r')/2 of the line, and the difference is orthogonal to it
    Q c; c.cx=(p.cx+q.cx)/2; c.cy=(p.cy+q.cy)/2; c.r=(p.r+q.r)/2*(1+1e-12)+1e-15; if(!lineHits(x,y,c))continue;
    I dx=G.B[y].x-G.B[x].x,dy=G.B[y].y-G.B[x].y; I rr=pt(p.r)+pt(q.r); I e=mkI(-rr.h,rr.h); I s=dx*(pt(p.cx)-pt(q.cx)+e)+dy*(pt(p.cy)-pt(q.cy)+e); if(!has0(s))continue; }
  for(int mm:ms)lines.push_back(mm);} }
bool compat(const Q&p,const Q&q){ I dx=pt(p.cx)-pt(q.cx),dy=pt(p.cy)-pt(q.cy); I s=sqrtI(sqr(dx)+sqr(dy)); D R=p.r+q.r; I r=mkI(-R,R)+s; if(r.m>0)r.m=0; int sg;vector<int>l;bool none; covers(p,q,sqr(r),(1<<G.nb)-1,false,sg,l,none); return none||sg||!l.empty();}
int cntcap; int EXTRA=0; long FIVE=0;
int weight0(const Q&q){ int in=0; int M=0; int F=0; D dm=2*q.r; I four=pt(dm)*pt(dm); for(int x=0;x<G.nb;x++){ if(lo(q.d[x])<=0){ in|=1<<x; } else M|=1<<x; if(lo(q.d[x])>four.h)F|=1<<x; }
 // certainly inside?
 int ins=0; for(int x=0;x<G.nb;x++){ I u=sqr(pt(q.cx)-G.B[x].x)+sqr(pt(q.cy)-G.B[x].y); if(u.h<=-((-q.r)*q.r)) ins++; }
 I zz={0,four.h}; int sg;vector<int>l;bool none; covers(q,q,zz,M,true,sg,l,none);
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
int weight(const Q&q){ UNIT=false; int a=weight0(q); UNIT=true; return min(a,weight0(q)); }
long nodesT=0; const int FL=0;
bool quadok(const Q&a,const Q&b,const Q&c,const Q*d,int x){ // 4 points in four different clusters / base
 I e[6]; auto dd=[&](const Q&p,const Q&q){I dx=pt(p.cx)-pt(q.cx),dy=pt(p.cy)-pt(q.cy); I s=sqrtI(sqr(dx)+sqr(dy)); D R=p.r+q.r; I r=mkI(-R,R)+s; if(r.m>0)r.m=0; return sqr(r);};
 e[0]=dd(a,b);e[1]=dd(a,c);e[2]=dd(b,c); if(d){e[3]=dd(a,*d);e[4]=dd(b,*d);e[5]=dd(c,*d);} else {e[3]=a.d[x];e[4]=b.d[x];e[5]=c.d[x];} for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(ov(e[i],e[j]))return true; return false;}
I qd(const Q&p,const Q&q){I dx=pt(p.cx)-pt(q.cx),dy=pt(p.cy)-pt(q.cy); I s=sqrtI(sqr(dx)+sqr(dy)); D R=p.r+q.r; I r=mkI(-R,R)+s; if(r.m>0)r.m=0; return r;}
Q BQ[8]; bool BB(const Q*a){return a>=BQ&&a<BQ+8;} bool UN(const Q*a,const Q*b){return UNIT&&a==BQ&&b>BQ&&b<BQ+8;} // a=O, b a base point of the circle: |zO| is not |ab|
bool inl(const Q&q,const Q&a,const Q&b){ I ra=mkI(-(a.r+q.r),a.r+q.r),rb=mkI(-(b.r+q.r),b.r+q.r); I ax=pt(a.cx)-pt(q.cx)+ra,ay=pt(a.cy)-pt(q.cy)+ra,bx=pt(b.cx)-pt(q.cx)+rb,by=pt(b.cy)-pt(q.cy)+rb; return has0(ax*by-ay*bx);}
// cover rule: may the disc q hold two points z,z' of S, if the points F (discs) are in S? E={x in F:|zx|=|z'x|} lies on a line that meets q; every pair x,y of F
// for which {z,z',x,y} has no other possible equality meets E
bool two(const Q&q,const vector<const Q*>&F){ int n=F.size(); I zz=mkI(0,2*q.r); vector<I> d(n); for(int i=0;i<n;i++)d[i]=qd(q,*F[i]); vector<pair<int,int>> nd;
 for(int i=0;i<n;i++){ if(ov(zz,d[i]))continue; for(int j=0;j<i;j++){ if(ov(zz,d[j])||ov(d[i],d[j]))continue; I e=qd(*F[i],*F[j]); bool oi=UN(F[i],F[j]),oj=UN(F[j],F[i]); if((!oi&&ov(e,d[i]))||(!oj&&ov(e,d[j]))||ov(e,zz))continue; nd.push_back({i,j});} }
 if(nd.empty())return true; for(int c:{nd[0].first,nd[0].second}){ vector<char> in(n); for(int i=0;i<n;i++)in[i]=i==c||inl(q,*F[c],*F[i]); bool ok=true; for(auto&p:nd)if(!in[p.first]&&!in[p.second]){ok=false;break;} if(ok)return true; } return false;}
// the same rule for z in p, z' in q (different discs): x in E only if |zx|=|z'x| is possible, and E lies on one line
bool two2(const Q&p,const Q&q,const vector<const Q*>&F){ int n=F.size(); I zz=qd(p,q); vector<I> a(n),b(n); for(int i=0;i<n;i++)a[i]=qd(p,*F[i]),b[i]=qd(q,*F[i]); vector<pair<int,int>> nd;
 for(int i=0;i<n;i++){ if(ov(zz,a[i])||ov(zz,b[i]))continue; for(int j=0;j<i;j++){ if(ov(zz,a[j])||ov(zz,b[j])||ov(a[i],a[j])||ov(b[i],b[j])||ov(a[i],b[j])||ov(b[i],a[j]))continue; I e=qd(*F[i],*F[j]); bool oi=UN(F[i],F[j])&&!BB(&p)&&!BB(&q),oj=UN(F[j],F[i])&&!BB(&p)&&!BB(&q); if((!oi&&(ov(e,a[i])||ov(e,b[i])))||(!oj&&(ov(e,a[j])||ov(e,b[j])))||ov(e,zz))continue; nd.push_back({i,j});} }
 if(nd.empty())return true; vector<char> pos_(n); I zx=pt(p.cx)-pt(q.cx)+mkI(-(p.r+q.r),p.r+q.r),zy=pt(p.cy)-pt(q.cy)+mkI(-(p.r+q.r),p.r+q.r); Q m; m.cx=(p.cx+q.cx)/2;m.cy=(p.cy+q.cy)/2;m.r=(p.r+q.r)/2*(1+1e-12)+1e-15;
 for(int i=0;i<n;i++){ I rr=mkI(-(m.r+F[i]->r),m.r+F[i]->r); pos_[i]=ov(a[i],b[i])&&has0((pt(F[i]->cx)-pt(m.cx)+rr)*zx+(pt(F[i]->cy)-pt(m.cy)+rr)*zy); }
 for(int c:{nd[0].first,nd[0].second}) if(pos_[c]){ bool ok=true; vector<char> in(n); for(int i=0;i<n;i++)in[i]=i==c||(pos_[i]&&inl(m,*F[c],*F[i])); for(auto&p:nd)if(!in[p.first]&&!in[p.second]){ok=false;break;} if(ok)return true; } return false;}
// the same rule for two base points p_a,p_b (they may run together in the box; they are different points for the t considered):
// {p_a,p_b,x,y} repeats a distance; if no other equality is possible, x or y lies on their bisector, the line through O at the mean angle
// Five-cluster lemma (proof in Section 7): all points of S other than O lie in at most 5 discs, at least 4 of which contain base points, no line meets three of {O, the discs},
// and in {z,z',O,x} (z,z' in one disc, x in another) only |zO|=|z'O|, |zx|=|z'x|, |xO|=|zO|, |xO|=|z'O| are possible. Then |S| <= 16.
bool fiveClusters(const vector<Q>&v){ vector<Q> c; c=v; int n=c.size(); Q o=disc(G.B[0]); if(n>5||n<4) return false; set<int> bc;
 for(int x=1;x<G.nb;x++){ Q b=disc(G.B[x]); int cnt=0; for(int i=0;i<n;i++) if(lo(qd(b,c[i]))<=0){cnt++;bc.insert(i);} if(cnt!=1) return false; } if(bc.size()<4) return false;
 for(int i=0;i<n;i++){ I zz=mkI(0,2*c[i].r),oi=qd(o,c[i]); if(ov(zz,oi))return false; for(int j=0;j<n;j++) if(j!=i){ I d=qd(c[i],c[j]); if(ov(d,zz)||ov(d,oi)||ov(d,qd(o,c[j]))||ov(zz,qd(o,c[j]))||inl(c[i],o,c[j])) return false; for(int k=0;k<j;k++) if(k!=i&&inl(c[i],c[j],c[k])) return false; } }
 return true; }
struct BP{int a,b;I c,s;}; vector<BP> bps;
bool twoB(const BP&w,const vector<const Q*>&F){ int n=F.size(); vector<int> H; for(int i=0;i<n;i++) if(i!=w.a&&i!=w.b&&i!=0) H.push_back(i); n=H.size(); I zz=sqrtI(G.d2[w.a][w.b]); if(lo(zz)<0)zz.m=0; vector<I> a(n),b(n); vector<char> on(n);
 for(int i=0;i<n;i++){ const Q&q=*F[H[i]]; a[i]=qd(BQ[w.a],q);b[i]=qd(BQ[w.b],q); on[i]=ov(pt(q.cx)*w.s-pt(q.cy)*w.c,mkI(-q.r,q.r)); }
 for(int i=0;i<n;i++) if(!on[i]&&!ov(zz,a[i])&&!ov(zz,b[i])) for(int j=0;j<i;j++) if(!on[j]&&!ov(zz,a[j])&&!ov(zz,b[j])){ if(ov(a[i],a[j])||ov(b[i],b[j])||ov(a[i],b[j])||ov(b[i],a[j]))continue; I e=qd(*F[H[i]],*F[H[j]]); if(ov(e,a[i])||ov(e,a[j])||ov(e,b[i])||ov(e,b[j])||ov(e,zz))continue; return false; }
 return true;}
int clique(vector<Q>&v0,int gg){ bps.clear(); for(int i=1;i<G.nb;i++)for(int j=1;j<i;j++) if(lo(G.d2[i][j])<.16){ I f=pt(.5)*ang({G.A[i].a+G.A[j].a,G.A[i].s+G.A[j].s}); bps.push_back({i,j,cos1(f),sin1(f)}); } int nb=G.nb; vector<Q> v; vector<int> org; for(size_t i=0;i<v0.size();i++) if(v0[i].w>0){ v.push_back(v0[i]);org.push_back(i); if(v0[i].w>1){Q q=v0[i];q.w=1;v.push_back(q);org.push_back(i);} } for(int x=0;x<nb;x++)BQ[x]=disc(G.B[x]);
 auto okall=[&](const vector<int>&C){ vector<const Q*> F; for(int x=0;x<nb;x++)F.push_back(&BQ[x]); for(int e:C)F.push_back(&v[e]); int n=F.size(); for(auto&w:bps) if(!twoB(w,F)) return false;
  for(size_t c=0;c<C.size();c++) if(v[C[c]].w>1){ vector<const Q*> H; for(int k=0;k<n;k++) if(k!=nb+(int)c)H.push_back(F[k]); if(!two(v[C[c]],H))return false; }
  for(int i=nb;i<n;i++)for(int j=0;j<i;j++){ if(fabs(F[i]->cx-F[j]->cx)+fabs(F[i]->cy-F[j]->cy)>.4&&n>nb+3) continue; vector<const Q*> H; for(int k=0;k<n;k++)if(k!=i&&k!=j)H.push_back(F[k]); if(!two2(*F[i],*F[j],H))return false; } return true;};
 vector<Q> hold; vector<char> isHold(v0.size()); for(size_t i=0;i<v0.size();i++) for(int x=1;x<nb;x++) if(lo(qd(BQ[x],v0[i]))<=0&&!isHold[i]){isHold[i]=1;hold.push_back(v0[i]);} // the clusters at the base points
 int m=v.size(); vector<vector<char>>A(m,vector<char>(m)); vector<char> al(m); for(int i=0;i<m;i++) al[i]=okall({i}); for(int i=0;i<m;i++)for(int j=0;j<i;j++){ bool c=org[i]!=org[j]&&al[i]&&al[j]&&compat(v[i],v[j]); if(c&&(v[i].w>1||v[j].w>1||bps.size())) c=okall({i,j}); A[i][j]=A[j][i]=c;} int best=0; long nodes=0;
 function<void(vector<int>,vector<int>,int)> rec=[&](vector<int>C,vector<int>R,int s){ if(s>best){ if(s<=9)best=s; else { vector<Q> H=hold; for(int c:C)if(!isHold[org[c]])H.push_back(v[c]); best=max(best,(EXTRA==0&&fiveClusters(H)&&++FIVE)?9:s);} } if(best>gg)return; if(++nodes>60000){best=999;return;}
  vector<vector<int>> K; for(int x:R){size_t c=0;for(;c<K.size();c++){bool ok=true;for(int y:K[c])if(A[x][y]){ok=false;break;}if(ok)break;} if(c==K.size())K.push_back({});K[c].push_back(x);} int ub=s; vector<int>o,b; for(auto&k:K){int mx=0;for(int x:k){mx=max(mx,v[x].w);o.push_back(x);b.push_back(ub+mx);}ub+=mx;}
  for(int k=o.size()-1;k>=0;k--){ if(b[k]<=max(best,FL)||best>gg)return; int z=o[k]; auto C2=C;C2.push_back(z); if(!okall(C2))continue; vector<int>Z; for(int t=0;t<k;t++){int y=o[t]; if(!A[z][y])continue; bool ok=true; for(int c:C){ for(int x=0;x<nb&&ok;x++) ok=quadok(v[z],v[y],v[c],0,x); if(ok)for(int c2:C){if(c2==c)break; if(!quadok(v[z],v[y],v[c],&v[c2],0)){ok=false;break;}} if(!ok)break;} if(ok)Z.push_back(y);} rec(C2,Z,s+v[z].w);} };
 vector<int>R; for(int i=0;i<m;i++)if(al[i])R.push_back(i); sort(R.begin(),R.end(),[&](int a,int b){return v[a].w<v[b].w;}); rec({},R,0); nodesT+=nodes; return max(best,min(FL,gg));}
vector<Q> lastc; int lastfree;
int bound(int target){ G.nb=n+1; G.B[0]={pt(0),pt(0)}; for(int i=1;i<=n;i++){I a=ang(G.A[i]);G.B[i]={cos1(a),sin1(a)};} for(int i=1;i<=n;i++){G.d2[0][i]=G.d2[i][0]=pt(1);G.d2[i][i]=pt(0);} G.d2[0][0]=pt(0);
 for(int i=1;i<=n;i++)for(int j=1;j<i;j++){Ang d=dif(G.A[i],G.A[j]); I h=sin1(pt(.5)*ang(d)); I c=pt(4)*sqr(h); G.d2[i][j]=G.d2[j][i]=c; G.id[i][j]=G.id[j][i]=d.a*1000+d.s;}
 usable.clear(); for(int i=1;i<=n;i++)for(int j=i+1;j<=n;j++)for(int k=j+1;k<=n;k++){ if(modeB){ if(G.id[i][j]==G.id[j][k]||G.id[i][j]==G.id[i][k]||G.id[i][k]==G.id[j][k]) continue; }
   else if(ov(G.d2[i][j],G.d2[j][k])||ov(G.d2[i][j],G.d2[i][k])||ov(G.d2[i][k],G.d2[j][k]))continue; usable.push_back({{i,j,k}});}
 int best=999; for(auto&T1:usable){ vector<Cv> cs; curves(T1,cs); vector<Pt> pts; int extra=0; vector<Cv> fr;
  for(auto&c:cs){ int bestk=-1,bc=1e9; for(size_t k=0;k<usable.size();k++){ vector<Cv> c2;curves(usable[k],c2);bool ok=true;int cnt=0;for(auto&e:c2){int r=rel(c,e);if(r==2){ok=false;break;}cnt+=r;} if(ok&&cnt<bc){bc=cnt;bestk=k;} }
   if(bestk<0){ bool dup=false; for(auto&f:fr) if(f.k==c.k&&f.k==0&&rel(f,c)==2) dup=true; if(c.k==0){ if(!dup||true){fr.push_back(c);extra+=LC-1;} } else extra+=99; continue;}
   vector<Cv> c2;curves(usable[bestk],c2); for(auto&e:c2) if(rel(c,e)==1) inter(c,e,pts); }
  if(extra>=best) continue; 
  vector<Q> v; for(auto&z:pts){ if(!(wid(z.x)<3&&wid(z.y)<3)){v.clear();extra=999;break;} Q q=disc(z); bool ok=true; for(auto&t:usable)if(!served(q,t)){ok=false;break;} if(ok)v.push_back(q);} if(extra>=best)continue;
  for(int x=1;x<=n;x++) v.push_back(disc(G.B[x])); // the base points themselves; subtracted again in weight()
  // merge overlapping discs
  bool ch=true; while(ch){ch=false; for(size_t i=0;i<v.size()&&!ch;i++)for(size_t j=0;j<i&&!ch;j++){ D dx=v[i].cx-v[j].cx,dy=v[i].cy-v[j].cy; D d=sqrt(dx*dx+dy*dy); if(d*(1-1e-14)<=(v[i].r+v[j].r)*(1+1e-14)){ Q q; if(d+v[j].r<=v[i].r)q=v[i]; else if(d+v[i].r<=v[j].r)q=v[j]; else { D R=(d+v[i].r+v[j].r)/2; D f=(R-v[i].r)/d; q.cx=v[i].cx-dx*f;q.cy=v[i].cy-dy*f; q.r=R*(1+1e-13)+1e-15;} fill(q); v[i]=q; v.erase(v.begin()+j); ch=true;} } }
  int tot=0; for(auto&q:v){q.w=weight(q);} EXTRA=extra; int b=extra+clique(v,target); if(b<best){best=b;lastc=v;lastfree=extra;} if(best<=target)break; }
 return best;}
int main(int ac,char**av){ fesetround(FE_UPWARD); PI2={-6.283185307179586,6.283185307179587}; n=atoi(av[1]);HC=n==6?5:4;int target=atoi(av[2]);LC=atoi(av[3]);minw=atof(av[4]); string nm; long tot=0,bad=0; int mx=0;
 while(cin>>nm){ cin>>L; for(int i=1;i<=n;i++)cin>>G.A[i].a; for(int i=1;i<=n;i++)cin>>G.A[i].s; long a,b,d;cin>>a>>b>>d;
  // special parameters: t with two differently named chords equal, t=(m L-c)/(L s)
  set<pair<long,long>> sp; vector<Ang> ch; for(int i=1;i<=n;i++)for(int j=1;j<i;j++)ch.push_back(dif(G.A[i],G.A[j])); ch.push_back({0,0}); CHL=ch;
  for(size_t i=0;i<ch.size();i++)for(size_t j=0;j<i;j++)for(int e:{1,-1}){ long c=ch[i].a+e*ch[j].a,s=ch[i].s+e*ch[j].s; if(!s)continue; for(long m=-60;m<=60;m++){ long p=m*L-c,q=L*s; if(q<0)p=-p,q=-q; if(p*d<a*q||p*d>b*q)continue; long g=__gcd(labs(p),q);sp.insert({p/g,q/g});} }
  long boxes=0,spb=0; int worst=0; int nsp=0; vector<array<D,3>> fl; vector<vector<Q>> why;
  for(auto [p,q]:sp){ bool co=false; for(auto&c:ch) if((c.a||c.s)&&(c.a*q+c.s*p*L)%(L*q)==0)co=true; if(co)continue; D t=(D)p/q; T=mkI(nextafter(t,-1),nextafter(t,9)); modeB=false; int r=bound(target); nsp++; if(r>target){printf("  special t=%ld/%ld of %s: bound %d\n",p,q,nm.c_str(),r);spb++;}else worst=max(worst,r);}
  vector<pair<D,D>> st={{nextafter((D)a/d,-1),nextafter((D)b/d,9)}}; if(a==0)st[0].first=0;
  while(!st.empty()){auto [l,h]=st.back();st.pop_back(); T=mkI(l,h); boxes++; modeB=true; int r=bound(target); if(r<=target){worst=max(worst,r);continue;} if(h-l<minw){fl.push_back({l,h,(D)r}); why.push_back(lastc); continue;} D m=l+(h-l)*.4967; st.push_back({m,h});st.push_back({l,m});}
  printf("%s special %d(%ld open) boxes %ld worst %d open %zu",nm.c_str(),nsp,spb,boxes,worst,fl.size()); for(size_t i=0;i<fl.size();i++) if(i<3||i+2>fl.size())printf(" [%.9f,%.9f:%d]",fl[i][0],fl[i][1],(int)fl[i][2]); puts("");
  if(ac>5)for(size_t i=0;i<fl.size();i++) if(!i||fl[i][0]>fl[i-1][1]+1e-9){printf("   box %.9f :",fl[i][0]);for(auto&q:why[i])if(q.w>1)printf(" (%.4f,%.4f;%.0e)%d",q.cx,q.cy,q.r,q.w);puts("");}
  fprintf(stderr,"");fflush(stdout); tot+=boxes;bad+=fl.size()+spb;mx=max(mx,worst);}
 printf("five-cluster lemma used %ld times\n",FIVE); printf("TOTAL boxes %ld worst %d open %ld : %s\n",tot,mx,bad,bad?"NOT CLOSED":"CLOSED"); return bad?1:0;}

// Rigid four: P = {p_k = e^{i(2k-m)u}}, u = t/2, k in 0,1,2,3 (m = 3) or 0,1,2,4 (m = 5), O = 0. One clique search for ALL further points of S.
// Curves: circles (a,n) that serve a scalene triple of P, and the axis (the x-axis). Points of S near O: one vertex of weight 4 (Lemma 20(a)), or 5 for 0123 and t>=1.0138 (Lemma 27(a)).
// 0123, t>=1.04: at most one point of S other than p_0 at distance <.13 from p_0, the same for p_3 (Lemma 27(b)).
// Weight 5 near O is counted by cases (Lemma 27(a),(c)): at most 4 points; or 5, and then no axis point beyond |x|=8 and at most 5 further points of S at distance >=.6 from O.
// Axis points with |x|>8: with all other axis points one vertex of weight 2, joined to everything off the axis.
// usage: all_points 0123|0124 g t0 t1 minwidth [cells] [maxlevel]    shows |S| <= 5+g for t in [t0,t1]
#include "geometry.h"
#include <ctime>
int TT[4]; vector<array<int,3>> SC; struct Cu{int a,n,cap;}; vector<Cu> CU; I cn[5]; int gg; D NR; int md; // md 0: no curve but the axis comes near O, NR=0, no vertex for O. md 1: the points of S at distance <NR from O, those on the axis included, are one vertex nearO
 const bool NOTHREE=getenv("NOTHREE")!=0; /* test only: do not use Lemma 27(d) */ D tl_,th_; bool nearE=false; // nearE: Lemma 27(b) applies
Q nearO; bool Nposs; 
typedef unsigned long long U;
bool setT(D l,D h){ // t=[l,h] radians; T in turns = u/(2 pi)
 T=pt(.5)*mkI(l,h)*inv(PI2); G.nb=5; G.B[0]={pt(0),pt(0)}; for(int i=1;i<=4;i++){I a=ang(G.A[i]);G.B[i]={cos1(a),sin1(a)};} for(int n=1;n<=4;n++) cn[n]=pt(2)*sin1(pt(n)*T);
 for(int i=0;i<=4;i++)for(int j=0;j<=4;j++) G.d2[i][j]= i==j?pt(0): !i||!j?pt(1): sqr(cn[abs(TT[i-1]-TT[j-1])]);
 md=0; NR=0; /* Lemma 27(e): weight 3 for 0123 and .51<=t<=.535 */ int w=(TT[3]==3&&l>=.51&&h<=.535)?3:4; nearE=TT[3]==3&&l>=1.0138; for(int n=1;n<=4;n++){ if(n==4&&TT[3]!=4)continue; if(ov(cn[n]-pt(1),mkI(-.0601,.0601))) md=1; }
 // Points near O (Lemma 20(a)): r<=.2 and r< distance of every line p_ip_j from O (cos of half the span, the smallest one) => at most 4 points of S other than O within r of O
 if(md){ I c=cos1(pt(TT[3])*T); D r=min(.2,lo(c)*.999); if(r>.05) NR=r; else { if(TT[3]!=3||l<1.0138) return false; w=5; NR=.19; } }
 nearO.cx=nearO.cy=0; nearO.r=NR; fill(nearO); nearO.d[0]=mkI(0,(NR*NR)); nearO.w=w; nearO.cv=-5;
 for(auto&c:CU){ if(c.n==0){c.cap=2;continue;} c.cap=4; for(int k=0;k<4;k++) if(abs(TT[k]-c.a)==c.n) c.cap--; } return true; }
bool mk(Q&q){ const Cu&c=CU[q.cv]; Pt z; if(c.n==0){ z.x=mkI(q.u0,q.u1); z.y=pt(0);} else { int i=0;while(TT[i]!=c.a)i++; I f=mkI(q.u0,q.u1); z.x=G.B[i+1].x+cn[c.n]*cos1(f); z.y=G.B[i+1].y+cn[c.n]*sin1(f);} 
 Q o=disc(z); o.cv=q.cv;o.u0=q.u0;o.u1=q.u1; q=o; if(c.n){int i=0;while(TT[i]!=c.a)i++; q.d[i+1]=sqr(cn[c.n]);
  if(md&&q.d[0].h<NR*NR*(1-1e-14)) return false; }
 if(c.n==0) return !(md&&q.d[0].h<NR*NR*(1-1e-14)); for(auto&t:SC){ // a point off the axis: the bisector of the axis pair does not count
  bool ok=false; for(int i=0;i<3&&!ok;i++)for(int j=i+1;j<3;j++) if(TT[t[i]-1]+TT[t[j]-1]!=(TT[3]==3?3:5)&&ov(q.d[t[i]],q.d[t[j]])){ok=true;break;}
  for(int i=0;i<3&&!ok;i++)for(int j=0;j<3&&!ok;j++)for(int k=j+1;k<3;k++) if(ov(q.d[t[i]],G.d2[t[j]][t[k]])){ok=true;break;} if(!ok)return false;}
 return true;}
int mustOf(const Q&p,const Q&q){ if(p.cv<0||p.cv!=q.cv||CU[p.cv].n==0) return 0; int i=0;while(TT[i]!=CU[p.cv].a)i++; return 1<<(i+1);}
bool compat(const Q&p,const Q&q){ I dx=pt(p.cx)-pt(q.cx),dy=pt(p.cy)-pt(q.cy); I s=sqrtI(sqr(dx)+sqr(dy)); D R=p.r+q.r; I r=mkI(-R,R)+s; if(r.m>0)r.m=0; int sg;vector<int>l;bool none; covers(p,q,sqr(r),31,false,sg,l,none,mustOf(p,q)); 
 if(mustOf(p,q)) return sg||!l.empty()|| (none); return none||sg||!l.empty();}
// z = axis point with |z|>FX=8, z' off the axis (so |z'|<=3, |z'x|<=4<5<=|zz'|,7<=|zx|). |zx|=|zy| only for the axis pair and, if cos(angle of p_k)<1/16, for O and p_k (x=1/(2cos)).
// Let E={x:|zx|=|zz'|}. E lies in one class of points of B equidistant from z: {O and the p_k with small cosine}, the axis pair, or one point. All pairs outside E repeat a distance in {z',x,y}, or are equidistant from z.
const D FX=8; int CL[4]; int ncl,nsp=0; 
void setFar(){ int m=TT[3]==3?3:5; int o=1; int ax=0; for(int k=0;k<4;k++){ if(2*TT[k]==m-3||2*TT[k]==m+3)ax|=2<<k; I c=G.B[k+1].x; if(ov(c,mkI(-.0626,.0626))) o|=2<<k; } if(o&ax) o|=ax; ncl=0; CL[ncl++]=o; if(!(o&ax))CL[ncl++]=ax; if(TT[3]==3)CL[ncl++]=4|8; nsp=0; { set<int> pr; for(int k=0;k<4;k++) if(o>>(k+1)&1) pr.insert(abs(2*TT[k]-m)); nsp=min<int>(2,pr.size()); } } // number of special far points: one for each |angle|
// which=1: z equidistant from O and some p_k; there are nsp such points, which=0: not so
bool farok(const Q&q,int which){ bool P[5][5]; for(int x=0;x<5;x++)for(int y=x+1;y<5;y++){ bool c=ov(q.d[x],q.d[y])||(x&&ov(q.d[x],G.d2[x][y]))||ov(q.d[y],G.d2[x][y]); for(int i=0;i<ncl;i++) if((CL[i]>>x&1)&&(CL[i]>>y&1)&&(x||which)) c=true; P[x][y]=c; }
 auto f=[&](int E){ for(int x=0;x<5;x++)for(int y=x+1;y<5;y++) if(!(E>>x&1)&&!(E>>y&1)&&!P[x][y]) return false; return true;}; for(int i=0;i<ncl;i++) if(f(which?CL[i]:CL[i]&~1))return true; for(int x=0;x<5;x++) if(f(1<<x))return true; return false;}
// Groups for the counting bound: a cell whose disc lies in B(site,GR) belongs to that site, with the cap weight(B(site,GR)); every other cell belongs to its curve.
vector<Q> SITE; vector<int> gcap; D GR=0.03; void sites(){ SITE.clear(); gcap.clear(); for(auto&c:CU)gcap.push_back(c.cap); vector<pair<D,D>> c; for(int k=1;k<=4;k++) c.push_back({mid(G.B[k].x),mid(G.B[k].y)});
 if(tl_>1.0){ D h=.8660254037844386; for(int a=-3;a<=3;a++)for(int b=-6;b<=6;b++) if((a+b)%2==0&&(a||b)){ D x=a*h,y=b*.5; if(x*x+y*y<9.5&&!(a==0&&abs(b)==2)&&!(a==1&&abs(b)==1)) c.push_back({x,y}); } }
 for(auto&p:c){ Q q; q.cx=p.first;q.cy=p.second;q.r=GR; q.cv=-4; fill(q); q.w=weight(q); if(nearE&&(&p==&c[0]||&p==&c[3]))q.w=min(q.w,1); SITE.push_back(q); gcap.push_back(q.w);} }
int gid(const Q&q){ if(CU[q.cv].n==0) return q.cv; for(size_t i=0;i<SITE.size();i++){ const Q&s=SITE[i]; D dx=q.cx-s.cx,dy=q.cy-s.cy; if((sqrt(dx*dx+dy*dy)+q.r)*(1+1e-12)<GR) return CU.size()+i; } return q.cv; }
// Bits: OB = cells certainly at distance >= .57 from O, W1 = cells of weight 1. used = number of the fixed cells (weight 1) that are in OB.
const int WN=getenv("WN")?atoi(getenv("WN")):4; /* Lemma 27(a): at most 4 points near O besides O */ vector<U> OB,W1; bool out6(const Q&q);
int bnd(const vector<Q>&v,bool no,int fa,const vector<U>&a,const vector<U>*b,const vector<vector<U>>&M,const vector<char>&al,int used=0){ int W=a.size(); int tot=0,in=0,ou=0; bool five=nearO.w==5;
 for(size_t c=0;c<gcap.size();c++){ int cap=gcap[c],s=0,so=0,si=0; for(int k=0;k<W;k++){ U m=a[k]&M[c][k]; if(b)m&=(*b)[k]; if(!m)continue; U m1=m&W1[k]; int co=__builtin_popcountll(m1&OB[k]),ca=__builtin_popcountll(m1); s+=ca;so+=co;si+=ca-co; m&=~W1[k]; while(m){int i=__builtin_ctzll(m); int w=v[i+64*k].w; m&=m-1; s+=w; if(OB[k]>>i&1)so+=w; else si+=w;} if(si>=cap&&so>=cap)break; }
  bool axc=c<CU.size()&&CU[c].n==0; tot+=min(cap,s+(axc?fa:0)); in+=min(cap,si); ou+=min(cap,so); }
 if(!no)return tot; if(!five)return nearO.w+tot; int nA=(tl_>=1.0239308&&!NOTHREE)?3:4; return max(nA+tot,min(WN+tot,WN+in+min(max(0,5-used),ou))); }
int VB=0;  vector<Q> last; long nodesT=0;
bool quadok(const Q&a,const Q&b,const Q&c,const Q*d,int x){ // 4 points in four different clusters / base
 I e[6]; auto dd=[&](const Q&p,const Q&q){I dx=pt(p.cx)-pt(q.cx),dy=pt(p.cy)-pt(q.cy); I s=sqrtI(sqr(dx)+sqr(dy)); D R=p.r+q.r; I r=mkI(-R,R)+s; if(r.m>0)r.m=0; return sqr(r);};
 e[0]=dd(a,b);e[1]=dd(a,c);e[2]=dd(b,c); if(d){e[3]=dd(a,*d);e[4]=dd(b,*d);e[5]=dd(c,*d);} else {e[3]=a.d[x];e[4]=b.d[x];e[5]=c.d[x];} for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(ov(e[i],e[j]))return true; return false;}
I qd(const Q&p,const Q&q){I dx=pt(p.cx)-pt(q.cx),dy=pt(p.cy)-pt(q.cy); I s=sqrtI(sqr(dx)+sqr(dy)); D R=p.r+q.r; I r=mkI(-R,R)+s; if(r.m>0)r.m=0; return r;}
Q BQ[5];
bool inl(const Q&q,const Q&a,const Q&b){ I ra=mkI(-(a.r+q.r),a.r+q.r),rb=mkI(-(b.r+q.r),b.r+q.r); I ax=pt(a.cx)-pt(q.cx)+ra,ay=pt(a.cy)-pt(q.cy)+ra,bx=pt(b.cx)-pt(q.cx)+rb,by=pt(b.cy)-pt(q.cy)+rb; return has0(ax*by-ay*bx);}
// cover rule: may the disc q hold two points z,z' of S, if the points F (discs) are in S? E={x in F:|zx|=|z'x|} lies on a line that meets q; every pair x,y of F
// for which {z,z',x,y} has no other possible equality meets E
bool two(const Q&q,const vector<const Q*>&F){ int n=F.size(); I zz=mkI(0,2*q.r); vector<I> d(n); for(int i=0;i<n;i++)d[i]=qd(q,*F[i]); vector<pair<int,int>> nd;
 for(int i=0;i<n;i++){ if(ov(zz,d[i]))continue; for(int j=0;j<i;j++){ if(ov(zz,d[j])||ov(d[i],d[j]))continue; I e=qd(*F[i],*F[j]); if(ov(e,d[i])||ov(e,d[j])||ov(e,zz))continue; nd.push_back({i,j});} }
 if(nd.empty())return true; for(int c:{nd[0].first,nd[0].second}){ vector<char> in(n); for(int i=0;i<n;i++)in[i]=i==c||inl(q,*F[c],*F[i]); bool ok=true; for(auto&p:nd)if(!in[p.first]&&!in[p.second]){ok=false;break;} if(ok)return true; } return false;}
// the same rule for z in p, z' in q (different discs): x in E only if |zx|=|z'x| is possible, and E lies on one line
bool two2(const Q&p,const Q&q,const vector<const Q*>&F){ int n=F.size(); I zz=qd(p,q); vector<I> a(n),b(n); for(int i=0;i<n;i++)a[i]=qd(p,*F[i]),b[i]=qd(q,*F[i]); vector<pair<int,int>> nd;
 for(int i=0;i<n;i++){ if(ov(zz,a[i])||ov(zz,b[i]))continue; for(int j=0;j<i;j++){ if(ov(zz,a[j])||ov(zz,b[j])||ov(a[i],a[j])||ov(b[i],b[j])||ov(a[i],b[j])||ov(b[i],a[j]))continue; I e=qd(*F[i],*F[j]); if(ov(e,a[i])||ov(e,a[j])||ov(e,b[i])||ov(e,b[j])||ov(e,zz))continue; nd.push_back({i,j});} }
 if(nd.empty())return true; vector<char> pos_(n); I zx=pt(p.cx)-pt(q.cx)+mkI(-(p.r+q.r),p.r+q.r),zy=pt(p.cy)-pt(q.cy)+mkI(-(p.r+q.r),p.r+q.r); Q m; m.cx=(p.cx+q.cx)/2;m.cy=(p.cy+q.cy)/2;m.r=(p.r+q.r)/2*(1+1e-12)+1e-15;
 for(int i=0;i<n;i++){ I rr=mkI(-(m.r+F[i]->r),m.r+F[i]->r); pos_[i]=ov(a[i],b[i])&&has0((pt(F[i]->cx)-pt(m.cx)+rr)*zx+(pt(F[i]->cy)-pt(m.cy)+rr)*zy); }
 for(int c:{nd[0].first,nd[0].second}) if(pos_[c]){ bool ok=true; vector<char> in(n); for(int i=0;i<n;i++)in[i]=i==c||(pos_[i]&&inl(m,*F[c],*F[i])); for(auto&p:nd)if(!in[p.first]&&!in[p.second]){ok=false;break;} if(ok)return true; } return false;}
// far axis point z=(x,0), |x|>8: w,w' may be equidistant from z only if 2x(w_x-w'_x)=|w|^2-|w'|^2 has a solution |x|>8
bool fpair(const Q&a,const Q&b){ I r=mkI(-a.r,a.r),s=mkI(-b.r,b.r); I ax=pt(a.cx)+r,ay=pt(a.cy)+r,bx=pt(b.cx)+s,by=pt(b.cy)+s; I l=pt(256)*sqr(ax-bx),q=sqr(sqr(ax)+sqr(ay)-sqr(bx)-sqr(by)); return !(lo(l)>q.h);}
// three points of S certainly without a repeated distance, with sides < 4.9, none of whose pairs can be equidistant from a far point: excluded
bool okfar(const vector<const Q*>&F0){ vector<const Q*> F; for(auto*q:F0) if((sqr(pt(q->cx))+sqr(pt(q->cy))).h<(3-q->r)*(3-q->r)) F.push_back(q); int n=F.size(); /* only points with |w|<3.0001, so |zw|>4.99 */ for(int i=0;i<n;i++)for(int j=0;j<i;j++){ if(fpair(*F[i],*F[j]))continue; I e=qd(*F[i],*F[j]); if(e.h>=4.9)continue; for(int k=0;k<j;k++){ if(fpair(*F[i],*F[k])||fpair(*F[j],*F[k]))continue; I f=qd(*F[i],*F[k]),g=qd(*F[j],*F[k]); if(f.h>=4.9||g.h>=4.9||ov(e,f)||ov(e,g)||ov(f,g))continue; return false;} } return true;}
bool FARV(const Q&q){return q.cv==-2||q.cv==-6;}
// Lemma 27(b): 1 if the disc is certainly inside B(p_0,.13), 2 if inside B(p_3,.13), else 0; only for clusters off the axis
bool nearMid(const Q&q){ if(!nearE)return false; for(int k:{2,3}){ I dx=pt(q.cx)-G.B[k].x,dy=pt(q.cy)-G.B[k].y; I s=sqrtI(sqr(dx)+sqr(dy)); if((s+pt(q.r)).h<.1299)return true;} return false;} // Lemma 27(f): such a point and a far axis point exclude each other
int nearEnd(const Q&q){ if(q.cv!=-4)return 0; for(int k:{1,4}){ I dx=pt(q.cx)-G.B[k].x,dy=pt(q.cy)-G.B[k].y; I s=sqrtI(sqr(dx)+sqr(dy)); if((s+pt(q.r)).h<.1299)return k==1?1:2;} return 0;}
// all points of the disc have distance >=.6 from O
bool out6(const Q&q){ return !FARV(q)&&q.cv!=-5&&lo(sqrtI(sqr(pt(q.cx))+sqr(pt(q.cy)))+mkI(-q.r,q.r))>.57;}
int LIST=getenv("LIST")?atoi(getenv("LIST")):0;
bool hullq(const Q&a,const Q&b,Q&q){ D dx=a.cx-b.cx,dy=a.cy-b.cy; D d=sqrt(dx*dx+dy*dy)*(1+1e-14); q=a; if(d+b.r<=a.r)q=a; else if(d+a.r<=b.r)q=b; else { D R=(d+a.r+b.r)/2; D f=(R-a.r)/d; q.cx=a.cx-dx*f;q.cy=a.cy-dy*f; q.r=R*(1+1e-13)+1e-15; } q.cv=-4; fill(q); return true; }
int clique(vector<Q>&v0){ vector<Q> v=v0; vector<char> mu; for(int x=0;x<5;x++)BQ[x]=disc(G.B[x]); { int n0=v.size(); for(int i=0;i<n0;i++) if(!FARV(v[i])&&v[i].w>1){Q q=v[i];q.w=1;v.push_back(q);} } vector<int> org; vector<array<int,3>> JC; { int n0=v0.size(),k=n0; for(int i=0;i<n0;i++){org.push_back(i);} for(int i=0;i<n0;i++) if(!FARV(v0[i])&&v0[i].w>1) org.push_back(i); }
 auto okall=[&](const vector<int>&C){ for(int c:C) if(!FARV(v[c])&&v[c].w>1){ vector<const Q*> F; for(int x=0;x<5;x++)F.push_back(&BQ[x]); for(int e:C)if(e!=c&&!FARV(v[e]))F.push_back(&v[e]); if(!two(v[c],F))return false; }
  vector<const Q*> F; for(int x=0;x<5;x++)F.push_back(&BQ[x]); bool far=false; for(int e:C)if(FARV(v[e]))far=true; else F.push_back(&v[e]); int n=F.size(); if(far&&!okfar(F))return false;
  for(int i=5;i<n;i++)for(int j=0;j<i;j++){ if(fabs(F[i]->cx-F[j]->cx)+fabs(F[i]->cy-F[j]->cy)>.4&&n>8) continue; vector<const Q*> H; for(int k=0;k<n;k++)if(k!=i&&k!=j)H.push_back(F[k]); if(!two2(*F[i],*F[j],H))return false; } return true;}; int m=v.size(); vector<char> o6(m); for(int i=0;i<m;i++)o6[i]=out6(v[i]); vector<vector<char>>A(m,vector<char>(m)); for(int i=0;i<m;i++)for(int j=0;j<i;j++){ bool c; if(org[i]==org[j]){A[i][j]=A[j][i]=0;continue;} bool fi=v[i].cv==-2||v[i].cv==-6,fj=v[j].cv==-2||v[j].cv==-6; if(fi||fj){ const Q&o=fi?v[j]:v[i]; const Q&f=fi?v[i]:v[j]; c=(fi&&fj)||o.cv==-3||o.cv==-5||(farok(o,f.cv==-6)&&!nearMid(o)); } else { c=compat(v[i],v[j]); if(c&&(v[i].w>1||v[j].w>1)) c=okall({i,j}); } A[i][j]=A[j][i]=c;} for(int i=0;i<(int)v0.size();i++)if(v0[i].cv==-3)for(int j=0;j<(int)v0.size();j++)if(v0[j].cv==-4&&!(nearE&&nearEnd(v0[j]))){ Q u; if(!hullq(v0[i],v0[j],u)||u.r>.1)continue; int W=weight(u); if(W<v0[i].w+v0[j].w)JC.push_back({i,j,W}); }
 int best=0; long nodes=0; int nlist=0;
 function<void(vector<int>,vector<int>,int)> rec=[&](vector<int>C,vector<int>R,int s0){ int s=0,ax=0,done=0,no=0,ot=0,axo=0; bool fr=false; // s, ot: points off the axis, those with o6; ax, axo: the same on the axis; no: weight of nearO
   for(int c:C){ int k=v[c].cv,w=v[c].w; if(k==-5){no=w;continue;} if(FARV(v[c])){ax+=w;fr=true;continue;} if(k==-3){ax+=w; if(o6[c])axo+=w; continue;}
     if(int e=nearE?nearEnd(v[c]):0){ w=(done&e)?0:1; done|=e; } s+=w; if(o6[c])ot+=w; }
   int cut=0,cutO=0,cutI=0; if(ax<=2)for(auto&jc:JC){ int wi=0,wj=0,oi=0,oj=0; for(int c:C){ if(org[c]==jc[0])wi=v[c].w,oi=o6[c]; if(org[c]==jc[1])wj=v[c].w,oj=o6[c]; } int d=wi+wj-jc[2]; if(wi&&wj&&d>0){ cut=max(cut,d); if(oi&&oj)cutO=max(cutO,d); if(!oi&&!oj)cutI=max(cutI,d);} }
   int a2=min(ax,2); if(no<5) s+=a2+no-cut; else { int A=(tl_>=1.0239308&&!NOTHREE?3:4)+s+a2-cut,m=min(a2,ax-axo); if(!fr) A=max(A,WN+(s-ot)+m-cutI+min(5,ot+a2-m-cutO)); s=A; } // Lemma 27(a),(c),(d)
   if(LIST&&s>gg){ nlist++; if(nlist<=LIST){printf("  LIST %d:",s);for(int c:C)printf(" (%.4f,%.4f;%.0e)%d%s",v[c].cx,v[c].cy,v[c].r,v[c].w,v[c].cv==-3?"ax":v[c].cv<=-5||v[c].cv==-2?"*":"");puts("");} if(nlist>LIST){best=999;} return; } if(LIST&&s>best)best=min(s,gg); if(s>best){best=s;if(VB>2){printf("    clique %d:",s);for(int c:C)printf(" (%.4f,%.4f)%d%s",v[c].cx,v[c].cy,v[c].w,v[c].cv==-3?"ax":"");puts("");}} if(best>gg)return; if(++nodes>300000){best=999;return;}
  vector<vector<int>> K; for(int x:R){size_t c=0;for(;c<K.size();c++){bool ok=true;for(int y:K[c])if(A[x][y]){ok=false;break;}if(ok)break;} if(c==K.size())K.push_back({});K[c].push_back(x);} int ub=s; vector<int>o,b; for(auto&k:K){int mx=0;for(int x:k){mx=max(mx,min(v[x].w,v[x].cv==-5&&v[x].w==5?WN:99));o.push_back(x);b.push_back(ub+mx);}ub+=mx;}
  for(int k=o.size()-1;k>=0;k--){ if(b[k]<=best||best>gg)return; int z=o[k]; vector<int>Z; for(int t=0;t<k;t++){int y=o[t]; if(!A[z][y])continue;  bool ok=true; if(v[z].cv!=-2&&v[y].cv!=-2&&v[z].cv!=-6&&v[y].cv!=-6) for(int c:C){ if(v[c].cv==-2||v[c].cv==-6)continue; for(int x=0;x<5&&ok;x++) ok=quadok(v[z],v[y],v[c],0,x); if(ok)for(int c2:C){if(c2==c)break; if(v[c2].cv==-2||v[c2].cv==-6)continue; if(!quadok(v[z],v[y],v[c],&v[c2],0)){ok=false;break;}} if(!ok)break;} if(ok)Z.push_back(y);} auto C2=C;C2.push_back(z); if(!okall(C2))continue; rec(C2,Z,s+v[z].w);} };
 vector<int>R; for(int i=0;i<m;i++)if(v[i].w>0)R.push_back(i); sort(R.begin(),R.end(),[&](int a,int b){return v[a].w<v[b].w;}); rec({},R,0); nodesT+=nodes; return LIST&&nlist?999:best;}
int NC=48,ML=12; size_t KMAX=9000,KLIM=9000;
int close1(){ // upper bound for the number of further points (<= gg if closed)
 vector<Q> v; for(size_t c=0;c<CU.size();c++){ int n=NC; D a=CU[c].n?0:-FX,b=CU[c].n?1:FX; if(!CU[c].n)n=2*NC; for(int i=0;i<n;i++){Q q; q.cv=c;q.u0=a+(b-a)*i/n;q.u1=a+(b-a)*(i+1)/n; v.push_back(q);} } for(auto&q:v){D m=q.u1; (void)m;}
 // drift of the window
 int best=999; D drift=5*(th_-tl_); Nposs=md>0;
 for(int L=0;L<ML;L++){ vector<Q> g; for(auto q:v) if(mk(q)){ INS_ON=0; if(CU[q.cv].n)for(int k=0;k<4;k++)if(abs(TT[k]-CU[q.cv].a)==CU[q.cv].n)INS_ON|=2<<k; q.w=min(CU[q.cv].cap,weight(q,CU[q.cv].n?mustOf(q,q):0)); g.push_back(q); }
  for(auto&q:g) if(q.w<=0){ q.w=0; } 
  { vector<Q> h; for(auto&q:g) if(q.w>0) h.push_back(q); g=h; }
  int n=g.size(),W=(n+63)/64; vector<vector<U>> A(n,vector<U>(W)),M(gcap.size(),vector<U>(W)); for(int i=0;i<n;i++)M[gid(g[i])][i/64]|=1ull<<(i%64);
  OB.assign(W,0);W1.assign(W,0); for(int i=0;i<n;i++){ if(out6(g[i]))OB[i/64]|=1ull<<(i%64); if(g[i].w==1)W1[i/64]|=1ull<<(i%64); } auto uo=[&](int i){return g[i].w==1&&(OB[i/64]>>(i%64)&1)?1:0;};
  for(int i=0;i<n;i++){ if(g[i].w>1)A[i][i/64]|=1ull<<(i%64); for(int j=0;j<i;j++) if(compat(g[i],g[j])){A[i][j/64]|=1ull<<(j%64);A[j][i/64]|=1ull<<(i%64);} }
  vector<char> al(n,1),no(n),fa(n); for(int i=0;i<n;i++){no[i]=Nposs&&compat(g[i],nearO); fa[i]=CU[g[i].cv].n==0?2:nearMid(g[i])?0:min(2,(farok(g[i],0)?2:0)+(nsp&&farok(g[i],1)?nsp:0));} bool ch=true; int rd=0; while(ch&&rd++<20){ ch=false; for(int i=0;i<n;i++)if(al[i]){ if(bnd(g,no[i],fa[i],A[i],0,M,al,uo(i))+(g[i].w>1?0:1)<=gg){al[i]=0;ch=true;for(int j=0;j<n;j++)A[j][i/64]&=~(1ull<<(i%64));fill_n(A[i].begin(),W,0ull);continue;}
    for(int j=0;j<i;j++)if(A[i][j/64]>>(j%64)&1){ if(bnd(g,no[i]&&no[j],min(fa[i],fa[j]),A[i],&A[j],M,al,uo(i)+uo(j))+(g[i].w>1?0:1)+(g[j].w>1?0:1)<=gg){A[i][j/64]&=~(1ull<<(j%64));A[j][i/64]&=~(1ull<<(i%64));ch=true;} } } }
  vector<Q> k; int offax=0; for(int i=0;i<n;i++)if(al[i]){k.push_back(g[i]);offax+=CU[g[i].cv].n>0;}
  if(VB>1){printf("  L%d in %zu single %d keep %zu\n",L,v.size(),n,k.size());fflush(stdout);}
  if(!offax&&!Nposs) return min(best,gg);
  // clusters
  if(k.size()<KMAX){ vector<Q> c=k; for(auto&q:c){ q.w=0; q.cv=CU[q.cv].n?-4:-3; if(q.cv==-3){} else fill(q); }
   for(int x=1;x<=4;x++){Q q=disc(G.B[x]); q.cv=-4; c.push_back(q);} { Q q=nearO; if(Nposs){ } }
   bool cg=true; while(cg){cg=false; for(size_t i=0;i<c.size();i++)for(size_t j=0;j<i;j++){ if(c[i].cv!=c[j].cv)continue; D dx=c[i].cx-c[j].cx,dy=c[i].cy-c[j].cy; D d=sqrt(dx*dx+dy*dy); if(d*(1-1e-14)<=(c[i].r+c[j].r)*(1+1e-14)){ Q q; if(d+c[j].r<=c[i].r)q=c[i]; else if(d+c[i].r<=c[j].r)q=c[j]; else { D R=(d+c[i].r+c[j].r)/2; D f=(R-c[i].r)/d; q.cx=c[i].cx-dx*f;q.cy=c[i].cy-dy*f; q.r=R*(1+1e-13)+1e-15;} q.cv=c[i].cv; fill(q); c[i]=q; c[j]=c.back(); c.pop_back(); cg=true; if(i>=c.size())i=c.size()-1; j=-1; } } }
   bool big=false; for(auto&q:c){ q.w=weight(q); if(q.cv==-3)q.w=min(q.w,2); else if(nearE&&nearEnd(q))q.w=min(q.w,1); if(q.r>.2)big=true; }
   if(!big){ if(Nposs)c.push_back(nearO); Q f; f.cv=-2; f.w=2; f.cx=1e9;f.cy=0;f.r=1; c.push_back(f); if(nsp){f.cv=-6;f.w=nsp;c.push_back(f);} int b=clique(c); if(b<best){best=b;last=c;} if(VB>1){printf("   clusters %zu clique %d\n",c.size(),b);} if(best<=gg)return best; } }
  D mxl=0; for(auto&q:k)mxl=max(mxl,q.r); if(mxl<drift*1.0||k.size()>KLIM) break; 
  v.clear(); for(auto q:k){ if(q.r<drift*.9){v.push_back(q);continue;} Q a=q,b=q; D m=(q.u0+q.u1)/2; a.u1=m;b.u0=m; v.push_back(a);v.push_back(b);} }
 return best;}
int main(int ac,char**av){ fesetround(FE_UPWARD); PI2={-6.283185307179586,6.283185307179587}; HC=4;LC=3;L=1;n=4; string sh=av[1]; for(int i=0;i<4;i++)TT[i]=sh[i]-'0'; int m=TT[3]==3?3:5; for(int i=0;i<4;i++)G.A[i+1]={0,2*TT[i]-m}; G.A[0]={0,0}; gg=atoi(av[2]); D a=atof(av[3]),b=atof(av[4]),mw=atof(av[5]); if(ac>6)NC=atoi(av[6]); if(ac>7)ML=atoi(av[7]); if(getenv("GR"))GR=atof(getenv("GR")); if(getenv("VB"))VB=atoi(getenv("VB"));
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++) if(TT[j]-TT[i]!=TT[k]-TT[j]) SC.push_back({i+1,j+1,k+1});
 for(int i=0;i<4;i++)for(int nn=1;nn<=4;nn++){ bool u=false; for(auto&t:SC){bool in=false,c=false; for(int x=0;x<3;x++){in|=t[x]==i+1; for(int y=0;y<x;y++)c|=abs(TT[t[x]-1]-TT[t[y]-1])==nn;} u|=in&&c;} if(u)CU.push_back({TT[i],nn,4}); } CU.push_back({0,0,2}); if(VB)printf("curves %zu\n",CU.size());
 vector<pair<D,D>> st; int n0=getenv("N0")?atoi(getenv("N0")):1; { D x=b; for(int i=n0-1;i>=0;i--){ D y=i?a+(b-a)*i/n0:a; st.push_back({y,x}); x=y; } } long bx=0,open=0; int worst=0; while(!st.empty()){auto [l,h]=st.back();st.pop_back(); tl_=l;th_=h; clock_t c0=clock(); bx++; last.clear(); int r=999; if(setT(l,h)){ setFar(); sites(); if(VB>1&&bx==1){for(auto&q:SITE)printf("site %.3f %.3f cap %d\n",q.cx,q.cy,q.w);} r=close1(); } if(VB)printf("[%.9f,%.9f] %d %.2fs\n",l,h,r,double(clock()-c0)/1e6),fflush(stdout); if(r<=gg){worst=max(worst,r);continue;} if(h-l<mw){open++; printf(" OPEN [%.10f,%.10f] %d\n",l,h,r); if(VB)for(auto&q:last)if(q.w>1)printf("  (%.4f,%.4f;%.1e)%d\n",q.cx,q.cy,q.r,q.w); continue;} D md=l+(h-l)*.4967; st.push_back({md,h}); st.push_back({l,md});}
 printf("base points off the circle not subtracted: %ld\n",INSDIFF); printf("%s |S|<=5+%d on [%.10g,%.10g]: boxes %ld worst %d open %ld %s\n",sh.c_str(),gg,a,b,bx,worst,open,open?"NOT CLOSED":"CLOSED"); return open?1:0;}

// {0,...,6} on the x-axis, S 5-free. For a point x of S on one of the 12 common circles C(0,j),C(6,j) (x off the axis) bound the number of
// y in S on the 12 common circles (y off the axis). By symmetry x in C(0,j), x above the axis, x=j(cos t,sin t), 0<t<pi.
// For a t-interval: for each y-circle choose a good triple T with x+T surely good; y must lie on one of finitely many curves
// given by T and x (each meets the y-circle in <=2 points); keep a candidate only if for every good triple T' the set T'+x+y may still be not good
// with x,y (interval arithmetic). Sum over the 12 circles is an upper bound. Bisect t until the sum is <=GOAL.
// Intervals that stay open at depth MD are collected; if all points of S on the circles lie on them or their mirror images, they are counted separately.
// usage: seven_circ        (reads iso.txt, written by isolated.py)
#include <bits/stdc++.h>
#include "sha256.h"
using namespace std; typedef double D; const D E=1e-10, PI=acos(-1.0);
// every input to acos and every squared distance is widened by E; rounding errors are below 1e-12 (values <=324, <100 operations)
struct I{D l,h;}; I w(I a){return{a.l-E,a.h+E};}
I operator+(I a,I b){return{a.l+b.l,a.h+b.h};} I operator-(I a,I b){return{a.l-b.h,a.h-b.l};}
I operator*(I a,I b){D p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return{min({p,q,r,s}),max({p,q,r,s})};}
I c(D x){return{x,x};} bool meet(I a,I b){return a.l<=b.h&&b.l<=a.h;}
I Cos(I t){ if(t.h-t.l>=2*PI)return{-1,1}; D a=cos(t.l),b=cos(t.h); I r{min(a,b),max(a,b)}; 
  if(floor(t.h/(2*PI))!=floor(t.l/(2*PI)))r.h=1; if(floor((t.h-PI)/(2*PI))!=floor((t.l-PI)/(2*PI)))r.l=-1; return{r.l-1e-13,r.h+1e-13};}
I Sin(I t){return Cos({t.l-PI/2-1e-14,t.h-PI/2+1e-14});}
struct Tr{int p[3];int d[3];}; vector<Tr> T; const int GOAL=129-29,MD=16; vector<pair<D,D>> ISO; long boxes=0; struct Arc{int j;D a,b;}; vector<Arc> ARC; bool FILT=false;
bool inarc(int cy,int k,I f){ // may the point of the circle C(cy,k) with angle f lie on one of the open arcs or their mirror images?
  for(auto&A:ARC)if(A.j==k)for(int sg=-1;sg<2;sg+=2){D a=cy==0?A.a:PI-A.b,b=cy==0?A.b:PI-A.a;if(sg<0){D q=a;a=-b;b=-q;}for(int m=-3;m<4;m++)if(f.l<=b+2*PI*m+1e-9&&f.h>=a+2*PI*m-1e-9)return true;}return false;}
bool other=false; int worst=0; D minw=9;
struct Pt{I x,y; I d[7]; int nearj=0;}; // nearj=j: x is off the axis with 2j(1-|cos t|)<1/7; then |x-p|^2=(j-p)^2+ps or (j+p)^2-ps with 0<ps<1,
// so for p>0 it is no integer square and no two |x-p| agree; |x-0|=j. Hence x+T is non-rainbow exactly if 0 in T and j in D(T).
void dist(Pt&z,int c0,int r,I t){ // squared distances from point on circle c0,r to 0..6 : r^2+(p-c0)^2-2r(p-c0)cos t
  I C=Cos(t); for(int p=0;p<7;p++){D e=p-c0; z.d[p]=w(c(r*r+e*e)+c(-2*r*e)*C);} }
// possible that x+T (or y+T) is not rainbow
bool selfbad(const Pt&z,const Tr&t){ if(z.nearj){return t.p[0]==0&&(t.d[0]==z.nearj||t.d[1]==z.nearj||t.d[2]==z.nearj);} for(int i=0;i<3;i++){for(int k=0;k<3;k++)if(meet(z.d[t.p[i]],c(t.d[k]*t.d[k])))return true;for(int k=0;k<i;k++)if(meet(z.d[t.p[i]],z.d[t.p[k]]))return true;}return false;}
bool pairbad(const Pt&x,const Pt&y,I e,const Tr&t){ if(selfbad(x,t)||selfbad(y,t))return true; for(int k=0;k<3;k++)if(meet(e,c(t.d[k]*t.d[k])))return true;
  for(int i=0;i<3;i++){if(meet(e,x.d[t.p[i]])||meet(e,y.d[t.p[i]]))return true;for(int k=0;k<3;k++)if(meet(x.d[t.p[i]],y.d[t.p[k]]))return true;}return false;}
// count candidates on y circle (cy,k) from triple t; -1 = degenerate
int cand(int j,I th,const Pt&x,int cy,int k,const Tr&t,int cap){
  vector<I> ph; bool deg=false;
  // vector from cy to x: polar (rho,al); |x-cy|^2 = x.d[cy]
  I X=c(j)*Cos(th)-c(cy), Y=c(j)*Sin(th); // Y>0 on the open interval
  I al; if(cy==0)al=th; else if(j==cy)al={PI/2+th.l/2-1e-13,PI/2+th.h/2+1e-13}; else { // angle of (X,Y), Y>=0 : corners
     if(max(0.0,Y.l)<=0&&X.l<=0&&X.h>=0)al={0,PI}; else { D yl=max(0.0,Y.l),yh=max(0.0,Y.h); D a[4]={atan2(yl,X.l),atan2(yl,X.h),atan2(yh,X.l),atan2(yh,X.h)}; al={*min_element(a,a+4)-1e-13,*max_element(a,a+4)+1e-13};} }
  auto addcos=[&](I num,I den,I base){ // cos(phi-base)=num/den
     num=w(num); if(den.l<=1e-6&&den.h>=-1e-6){ // den may vanish: no solution if |num|>|den| surely
        D m=max(fabs(den.l),fabs(den.h)); if(num.l>m+E||num.h<-m-E)return; deg=true;return;}
     D a[4]={num.l/den.l,num.l/den.h,num.h/den.l,num.h/den.h}; I q{*min_element(a,a+4)-E,*max_element(a,a+4)+E}; if(q.l>1||q.h<-1)return; q.l=max(q.l,-1.0);q.h=min(q.h,1.0);
     I u{acos(q.h)-1e-13,acos(q.l)+1e-13}; ph.push_back({base.l+u.l,base.h+u.h}); ph.push_back({base.l-u.h,base.h-u.l}); };
  I rho2=x.d[cy]; rho2.l=max(rho2.l,0.0); I rho{sqrt(rho2.l),sqrt(rho2.h)+1e-13};
  set<pair<int,int>> ex; auto addrat=[&](int n,int d){ // cos(phi)=n/d exactly; each value once
     if(d<0){n=-n;d=-d;} if(abs(n)>=d)return; int g=__gcd(abs(n),d); if(ex.insert({n/g,d/g}).second)addcos(c(double(n)/d),c(1),c(0)); };
  vector<I> vals; for(int q=0;q<3;q++){vals.push_back(c(t.d[q]*t.d[q]));vals.push_back(x.d[t.p[q]]);}
  for(int q=0;q<3;q++){ int p=t.p[q]; D e=p-cy; for(int i=0;i<6;i++){I v=vals[i]; if(i%2==0&&e!=0){int ie=p-cy;addrat(k*k+ie*ie-t.d[i/2]*t.d[i/2],2*k*ie);continue;} if(e==0){ if(meet(v,c(k*k)))deg=true; continue;} addcos(c(k*k+e*e)-v,c(2*k*e),c(0)); } }
  for(int i=0;i<6;i++){ I v=vals[i]; // |y-x|^2=v ; exact cancellation when v=k^2, and when j=cy=6, v=|x-q|^2, 6-q=k: |x-q|^2=k^2+q*rho2/6
     int q=t.p[i/2]; if(i%2==0&&t.d[i/2]==k)addcos(rho,c(2*k),al); else if(i%2==1&&j==cy&&cy-q==k)addcos(rho*c(1-q/6.0),c(2*k),al);
     else addcos(c(k*k)+rho2-v, c(2*k)*rho, al); }
  for(int q=0;q<3;q++)for(int r=0;r<q;r++) addrat(t.p[q]+t.p[r]-2*cy,2*k);
  for(int q=0;q<3;q++){ // |y-x|=|y-p|: 2 y.(x-p)=|x|^2-|p|^2 with origin cy: 2k|x-p| cos(phi-beta)=rho2-e^2, beta=angle of x-p
     int p=t.p[q]; D e=p-cy; I dd=x.d[p]; dd.l=max(dd.l,0.0); I m{sqrt(dd.l),sqrt(dd.h)+1e-13}; I Xp=c(j)*Cos(th)-c(p); I be; D yl=max(0.0,Y.l),yh=max(0.0,Y.h);
     if(yl<=0&&Xp.l<=0&&Xp.h>=0)be={0,PI}; else {D a[4]={atan2(yl,Xp.l),atan2(yl,Xp.h),atan2(yh,Xp.l),atan2(yh,Xp.h)}; be={*min_element(a,a+4)-1e-13,*max_element(a,a+4)+1e-13};}
     addcos(rho2-c(e*e),c(2*k)*m,be); }
  if(deg)return -1; int n=0;
  for(I f:ph){ if(FILT&&!inarc(cy,k,f))continue; Pt y; dist(y,cy,k,f); I e; I ex=c(cy)+c(k)*Cos(f)-c(j)*Cos(th),ey=c(k)*Sin(f)-Y; auto sq=[](I a){D m=max(a.l*a.l,a.h*a.h);return I{(a.l<=0&&a.h>=0)?0:min(a.l*a.l,a.h*a.h),m};}; e=w(sq(ex)+sq(ey));
     bool ok=true; for(auto&t2:T)if(!pairbad(x,y,e,t2)){ok=false;break;} if(ok&&++n>=cap)break; }
  return n; }
bool rec(int j,D a,D b,int dep){ boxes++;  Pt x; I th{a,b}; dist(x,0,j,th); {I C=Cos(th); if(2*j*(1-C.l)<1.0/7&&C.l>0)x.nearj=j; if(2*j*(1+C.h)<1.0/7&&C.h<0)x.nearj=j;} int tot=0; bool fail=false;
  vector<Tr> g; for(auto&t:T)if(!selfbad(x,t))g.push_back(t);
  if(g.empty())fail=true; int cy0=-1,k0=-1;
  if(!fail&&b-a<0.3)for(auto&z:ISO)for(int sg=-1;sg<2;sg+=2){ D u=z.first,vv=sqrt(z.second)*sg; Pt y; for(int p=0;p<7;p++)y.d[p]=w(c((u-p)*(u-p)+z.second));
     auto sq=[](I a){return I{(a.l<=0&&a.h>=0)?0:min(a.l*a.l,a.h*a.h),max(a.l*a.l,a.h*a.h)};}; I e=w(sq(c(j)*Cos(th)-c(u))+sq(c(j)*Sin(th)-c(vv)));
     bool ok=true; for(auto&t2:T)if(!pairbad(x,y,e,t2)){ok=false;break;} tot+=ok; } if(tot>GOAL)fail=true;
  if(!fail&&b-a<0.3)for(int cy=0;cy<7&&!fail;cy+=6)for(int k=1;k<7&&!fail;k++){ int best=INT_MAX; for(auto&t:g){int n=cand(j,th,x,cy,k,t,best);if(n>=0&&n<best)best=n; if(best==0)break;} if(best==INT_MAX||(tot+=best)>GOAL){fail=true;cy0=cy;k0=k;} } else fail=true;
  if(!fail){worst=max(worst,tot);minw=min(minw,b-a);return true;}
  if(dep>=MD){printf("  open j=%d t=[%.12f,%.12f] triples %zu circle %d,%d tot %d\n",j,a,b,g.size(),cy0,k0,tot); ARC.push_back({j,a,b}); return false;}
  D m=a+(b-a)*0.4871; bool r=rec(j,a,m,dep+1); return rec(j,m,b,dep+1)&&r; }
int main(){ if(sha256("iso.txt")!="16a05fe4b1a02482c68c1cb16de367e28f19bceeab1e972a2995288b224884b5"){puts("REFUSED: iso.txt is not the file that isolated.py writes");return 1;} {ifstream f("iso.txt");D p,q;while(f>>p>>q)ISO.push_back({p,q});}printf("isolated places %zu\n",2*ISO.size()); if(ISO.size()!=76){puts("REFUSED");return 1;} for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int d=b+1;d<7;d++)if(b-a!=d-b)T.push_back({{a,b,d},{b-a,d-b,d-a}}); 
  { // isolated places among themselves: largest number of others compatible with one
    vector<Pt> P; vector<pair<D,D>> q; for(auto&z:ISO)for(int sg=-1;sg<2;sg+=2){Pt y;for(int p=0;p<7;p++)y.d[p]=w(c((z.first-p)*(z.first-p)+z.second));P.push_back(y);q.push_back({z.first,sg*sqrt(z.second)});}
    int m=0; for(size_t a=0;a<P.size();a++){int n=0;for(size_t b=0;b<P.size();b++)if(a!=b){D u=q[a].first-q[b].first,v=q[a].second-q[b].second;I e=w(c(u*u+v*v));bool ok=true;for(auto&t:T)if(!pairbad(P[a],P[b],e,t)){ok=false;break;}n+=ok;}m=max(m,n);}
    printf("isolated: at most %d survive together\n",m+1); if(m+1>16)other=true;}
  for(int j=1;j<7;j++){boxes=0;worst=0;minw=9;bool r=rec(j,0,PI+1e-15,0);printf("j=%d %s boxes %ld largest accepted total %d smallest box %.2e\n",j,r?"DONE":"OPEN",boxes,worst,minw);fflush(stdout);}
  
  // second case: every point of S on the 12 circles lies on one of the open arcs (or images). For x on such an arc count only y on such arcs.
  if(!other){FILT=true;int top=0;for(auto&A:ARC){ int j=A.j;I th{A.a,A.b};Pt x;dist(x,0,j,th);{I C=Cos(th); if(2*j*(1-C.l)<1.0/7&&C.l>0)x.nearj=j; if(2*j*(1+C.h)<1.0/7&&C.h<0)x.nearj=j;}
    vector<Tr> g; for(auto&t:T)if(!selfbad(x,t))g.push_back(t); int tot=0;string s;
    for(int cy=0;cy<7;cy+=6)for(int k=1;k<7;k++){int na=0;for(auto&B:ARC)na+=B.j==k;int best=20;if(!na)continue;for(auto&t:g){int n=cand(j,th,x,cy,k,t,99);if(n>=0)best=min(best,n);}tot+=best;s+=" C("+to_string(cy)+","+to_string(k)+"):"+to_string(best);}
    printf("arc j=%d [%.9f,%.9f]: at most %d other points on the open arcs;%s\n",j,A.a,A.b,tot,s.c_str()); top=max(top,tot);}
    int b1=7+1+GOAL+21,b2=7+21+16+1+top; if(ARC.empty())b2=0; printf("a point of S off the open arcs: |S| <= %d; all on the open arcs: |S| <= %d\n",b1,b2); other=max(b1,b2)>129;printf("%s: |S| <= %d\n",other?"NOT CLOSED":"CLOSED",max(b1,b2));} else puts("NOT CLOSED");
  return other; }

// |K|<=GOAL sweep with live set. kb chart s0 s1 R NR GOAL mw [out]
// region M (mid): max(|x|,|h|)<R, outside the discs |y-a|<NR*gap(a). Level by level: a box is closed if |K|<=GOAL follows for y in it, counting only z that lie in a live box (or mirror image), in a disc, or outside max<R.
// Result: if |K|>GOAL then all points of K in M lie in the boxes left.
#include "kk.h"
typedef array<D,6> Bx;static D R_,NR_;
static D gapI(int i,D s0,D s1,bool mx){D o=mx?0:1e9;for(D s:{s0,s1}){D g=1e9;for(int j=0;j<5;j++)if(j!=i)g=min(g,fabs((PP[i]-PP[j])+(QQ[i]-QQ[j])*s));o=mx?max(o,g):min(o,g);}return o;}
// disc radii (Lemma 13): m=0: min(.33c,.495(1-c)); m=+-c: min(.33c,.33(1-c),.49max(|1-2c|,|1-3c|)); m=+-1: min(.495c,.33(1-c)). Then at most 28 points of K in the five discs. NR_ = factor <=1 on them. lower / upper bound over the c-interval
static D radI(int i,D s0,D s1,bool mx){D a=PP[1]?1-s1:s0,b=PP[1]?1-s0:s1;D c=mx?b:a,e=mx?1-a:1-b,G;if(i==0)G=min(.33*c,.495*e);else if(i>2)G=min(.495*c,.33*e);else{auto f=[](D x){return max(fabs(1-2*x),fabs(1-3*x));};D m=mx?max(f(a),f(b)):(a<=.4&&b>=.4)?.2:min(f(a),f(b));G=min(min(.33*c,.33*e),.49*m);}G*=NR_;return mx?G*(1+1e-12):G*(1-1e-12);}
static int FARZ=1; // 0: no point of K with max-norm >=R (far chart closed at these c with the same goal)
static D RMN=1e9;
static bool inDisc(const Bx&q){for(int i=0;i<5;i++){D X=0;for(D s:{q[0],q[1]})for(D x:{q[2],q[3]})X=max(X,fabs(x-PP[i]-QQ[i]*s));D g=radI(i,q[0],q[1],false);if(X*X+q[5]*q[5]<=g*g*(1-1e-12))return true;}return false;}
struct Grid{unordered_map<long,vector<int>>G;const vector<Bx>*B;D cs;static long key(long a,long b){return a*1000003L+b;}
 void build(const vector<Bx>&b){B=&b;G.clear();cs=0;for(auto&q:b)cs=max(cs,max(q[3]-q[2],q[5]-q[4]));cs=max(cs,R_/512);for(size_t i=0;i<b.size();i++)for(long a=(long)floor(b[i][2]/cs);a<=(long)floor(b[i][3]/cs);a++)for(long c=(long)floor(b[i][4]/cs);c<=(long)floor(b[i][5]/cs);c++)G[key(a,c)].push_back(i);}
 static void ab(const I&a,D&l,D&h){if(a.l>=0){l=a.l;h=a.h;}else if(a.h<=0){l=-a.h;h=-a.l;}else{l=0;h=max(-a.l,a.h);}}
 bool hit(const Z&z,D s0,D s1)const{D a,b,c,d;ab(z.x,a,b);ab(z.h,c,d);if(FARZ&&(b>=R_||d>=R_))return true;for(int i=0;i<5;i++){D g=radI(i,s0,s1,true);if(z.u[i].l<=g*g)return true;}
   if((b-a)*(d-c)/cs/cs>4000){for(auto&q:*B)if(q[0]<=s1&&q[1]>=s0&&q[2]<=b&&q[3]>=a&&q[4]<=d&&q[5]>=c)return true;return false;}
   for(long p=(long)floor(a/cs);p<=(long)floor(b/cs);p++)for(long r=(long)floor(c/cs);r<=(long)floor(d/cs);r++){auto f=G.find(key(p,r));if(f==G.end())continue;for(int i:f->second){auto&q=(*B)[i];if(q[0]<=s1&&q[1]>=s0&&q[2]<=b&&q[3]>=a&&q[4]<=d&&q[5]>=c)return true;}}return false;}};
static Grid*GR=0;static D QS0,QS1;static long dropd=0;
static int boundG(const Bx&q){setc(par(q[0],q[1],0));SV.cut(q[0],q[1]);setY(par(q[2],q[3],1),par(q[4],q[5],2));YH.cut(q[4],q[5]);POST=[](){if(!GR)return;vector<Z>n;n.reserve(L.size());for(auto&z:L)if(z.R==99||GR->hit(z,QS0,QS1))n.push_back(z);dropd+=L.size()-n.size();L.swap(n);};QS0=q[0];QS1=q[1];return boundK();}
static D dist(const Bx&q){D r=1e9;for(int i=0;i<5;i++){D x=1e9;for(D s:{q[0],q[1]}){D a=PP[i]+QQ[i]*s;x=min(x,a<q[2]?q[2]-a:a>q[3]?a-q[3]:0.);}r=min(r,hypot(x,q[4]));}return r;}
// last step: |K|>GOAL forces K into the live boxes and the discs. Places = connected groups of live boxes (folded into x,h>=0), one per sign pattern (signs not separated where the group touches an axis).
// A place holds at most cap=1+max over its boxes of the number of candidates z that can lie in the same place; a disc at most 4 (m=0,+-1), 8 (m=+-c) points. For y in a place: |K| <= sum over places/discs of min(cap, candidates there) (+1 for y).
static bool inD(const Z&z){for(int k=0;k<5;k++)if(z.u[k].l<=pow(radI(k,QS0,QS1,true),2))return true;return false;}
static int discClasses(const Bx&q){ // classes of the candidates that can lie in a disc
  auto sv=POST;int g=GOAL;GOAL=8;setc(par(q[0],q[1],0));SV.cut(q[0],q[1]);setY(par(q[2],q[3],1),par(q[4],q[5],2));YH.cut(q[4],q[5]);QS0=q[0];QS1=q[1];POST=[](){vector<Z>n;for(auto&z:L)if(z.R==99||inD(z))n.push_back(z);L.swap(n);};int b=boundK()-1;POST=sv;GOAL=g;return b;}
static array<D,4> PB;static int placeClasses(const Bx&q,const array<D,4>&C){ // classes of the candidates that can lie in the place C with the signs of y
  PB=C;auto sv=POST;int g=GOAL;GOAL=1;setc(par(q[0],q[1],0));SV.cut(q[0],q[1]);setY(par(q[2],q[3],1),par(q[4],q[5],2));YH.cut(q[4],q[5]);POST=[](){vector<Z>n;for(auto&z:L){D a,b,c,d;Grid::ab(z.x,a,b);Grid::ab(z.h,c,d);if(z.R==99||(PB[0]<=b&&PB[1]>=a&&PB[2]<=d&&PB[3]>=c&&(PB[0]<=1e-3||z.x.h>=0)&&(PB[2]<=1e-3||z.h.h>=0)))n.push_back(z);}L.swap(n);};int b=boundK()-1;POST=sv;GOAL=g;return b;}
static vector<Bx> RESTB;
static int finalBound(const vector<Bx>&live,bool pr){RESTB=live;int n=live.size();if(n>6000)return 999;vector<int>f(n);iota(f.begin(),f.end(),0);function<int(int)>fd=[&](int a){while(f[a]!=a)a=f[a]=f[f[a]];return a;};const D e=1e-3;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){auto&a=live[i],&b=live[j];if(a[2]<=b[3]+e&&b[2]<=a[3]+e&&a[4]<=b[5]+e&&b[4]<=a[5]+e)f[fd(i)]=fd(j);} // c is not used: coarser groups are safe
  map<int,int>id;vector<array<D,4>>C;vector<int>g(n);for(int i=0;i<n;i++){int k=fd(i);if(!id.count(k)){id[k]=C.size();C.push_back({1e9,-1e9,1e9,-1e9});}g[i]=id[k];auto&c=C[g[i]];c={min(c[0],live[i][2]),max(c[1],live[i][3]),min(c[2],live[i][4]),max(c[3],live[i][5])};}
  int m=C.size();auto key=[&](int c,int sx,int sh){if(C[c][0]<=e)sx=0;if(C[c][2]<=e)sh=0;return c*4+sx*2+sh;};vector<int>cap(m,0);vector<vector<int>>cnt(n,vector<int>(4*m+5,0));bool w=false;
  vector<int>dc(n);for(int i=0;i<n;i++){dc[i]=discClasses(live[i]);boundG(live[i]);for(auto&z:L){if(z.R==99){w=true;continue;}D a,b,c,d;Grid::ab(z.x,a,b);Grid::ab(z.h,c,d);set<int>wh;for(int k=0;k<5;k++)if(z.u[k].l<=pow(radI(k,live[i][0],live[i][1],true),2))wh.insert(4*m+k);
      for(int k=0;k<m;k++)if(C[k][0]<=b&&C[k][1]>=a&&C[k][2]<=d&&C[k][3]>=c)for(int sx=0;sx<2;sx++)for(int sh=0;sh<2;sh++){if(sx?z.x.l>0:z.x.h<0)continue;if(sh?z.h.l>0:z.h.h<0)continue;wh.insert(key(k,sx,sh));}
      for(int k:wh)cnt[i][k]++;}cap[g[i]]=max(cap[g[i]],1+min(cnt[i][key(g[i],0,0)],placeClasses(live[i],C[g[i]])));}
  for(int k=0;k<m;k++)if(C[k][0]>.249&&C[k][1]<.251&&C[k][2]>.01&&C[k][3]-C[k][2]<.005&&!PP[1]){bool ok=true;for(int i=0;i<n;i++)if(g[i]==k)ok&=live[i][0]>.4975&&live[i][1]<.5025;if(ok)cap[k]=min(cap[k],2);} // Lemma 12 (c near 1/2, place (1/4,h)): at most 2
  if(w)return 999;int best=0;for(int i=0;i<n;i++){int s=0;for(int k=0;k<4*m;k++){int c=cnt[i][k]+(k==key(g[i],0,0));s+=min(c,cap[k/4]);}int ds=0;for(int k=0;k<5;k++)ds+=min(cnt[i][4*m+k],k==0||k>2?4:8);s+=min(ds,dc[i]);best=max(best,s);}
  if(pr)RESTB.clear();if(pr){for(int k=0;k<m;k++){int mx=0;for(int i=0;i<n;i++)if(g[i]==k){int s=0;for(int q=0;q<4*m;q++)s+=min(cnt[i][q]+(q==key(g[i],0,0)),cap[q/4]);int ds=0;for(int q=0;q<5;q++)ds+=min(cnt[i][4*m+q],q==0||q>2?4:8);s+=min(ds,dc[i]);mx=max(mx,s);}printf("  place x %.6g..%.6g h %.6g..%.6g cap %d bound %d\n",C[k][0],C[k][1],C[k][2],C[k][3],cap[k],mx);if(mx>GOAL)for(int i=0;i<n;i++)if(g[i]==k)RESTB.push_back(live[i]);}}
  return best;}
int main(int c,char**v){int ch=atoi(v[1]);D s0=atof(v[2]),s1=atof(v[3]);R_=atof(v[4]);NR_=atof(v[5]);GOAL=atoi(v[6]);D mw=atof(v[7]);setup(ch);D TL=getenv("TL")?atof(getenv("TL")):1e9;D t0=clock();long n=0;int ver=getenv("V")?1:0;D KC=getenv("KC")?atof(getenv("KC")):1;
 auto wd=[&](const Bx&q,int k){D r=dist(q);r=max(r,.5*RMN);D g=1;return k==0?(q[1]-q[0])*KC:(q[2*k+1]-q[2*k])/r;};
 for(int i=0;i<5;i++)RMN=min(RMN,radI(i,s0,s1,false));if(getenv("FARZ"))FARZ=atoi(getenv("FARZ"));
 vector<Bx> live={{s0,s1,0,R_,0,R_}};bool first=true;bool tl=false;D w=getenv("W0")?atof(getenv("W0")):.1;
 // start: split down to relative width .05 without tests
 {vector<Bx>o;function<void(Bx)>f=[&](Bx q){if(inDisc(q))return;D a=wd(q,0),b=wd(q,1),d=wd(q,2),m=max(a,max(b,d));if(m<=w){o.push_back(q);return;}int k=a>=m?0:b>=m?1:2;D e=(q[2*k]+q[2*k+1])/2;Bx x=q,y=q;x[2*k+1]=e;y[2*k]=e;f(x);f(y);};f(live[0]);live=o;}
 int mxb=0;for(int lev=0;;lev++){Grid g;if(lev){g.build(live);GR=&g;}vector<Bx>nx,keep;long nl=live.size();for(auto&q:live){if((clock()-t0)/CLOCKS_PER_SEC>TL){tl=true;break;}n++;int b=boundG(q);if(b<=GOAL)continue;keep.push_back(q);}
   if(tl)break;D mwid=0;for(auto&q:keep){D a=wd(q,0),b=wd(q,1),d=wd(q,2);mwid=max(mwid,max(a,max(b,d)));}
   if(ver)fprintf(stderr,"level %d: %ld boxes, %zu stay, width %.3g, %.1f s, dropped %ld\n",lev,nl,keep.size(),mwid,(clock()-t0)/CLOCKS_PER_SEC,dropd);
   if(keep.empty()){live=keep;break;}if(mwid<=mw){if((long)keep.size()==nl){live=keep;break;}live=keep;continue;}
   for(auto&q:keep){D a=wd(q,0),b=wd(q,1),d=wd(q,2),m=max(a,max(b,d));if(m<=mw){nx.push_back(q);continue;}D e0=m*.7;vector<Bx>p={q};for(int k=0;k<3;k++)if((k==0?a:k==1?b:d)>=e0){vector<Bx>p2;for(auto&z:p){D e=(z[2*k]+z[2*k+1])/2;Bx x=z,y=z;x[2*k+1]=e;y[2*k]=e;p2.push_back(x);p2.push_back(y);}p=p2;}for(auto&z:p)if(!inDisc(z))nx.push_back(z);}live=nx;}
 int fb=-1;if(!tl&&!live.empty()){vector<Bx>R=live;while(!R.empty()){size_t o=R.size();Grid g;g.build(R);GR=&g;fb=finalBound(R,true);if(fb==999||fb<=GOAL||RESTB.size()==o)break;R=RESTB;printf("  places with bound<=%d taken away, again:\n",GOAL);}}
 if(fb>=0)printf("  final bound %d\n",fb);
 printf("K chart %d s %.17g,%.17g R %g D+ %g goal %d farz %d %s boxes %ld left %zu time %.1f\n",ch,s0,s1,R_,NR_,GOAL,FARZ,tl?"OPEN(time)":live.empty()?"closed":fb<=GOAL?"closed(places)":"OPEN",n,live.size(),(clock()-t0)/CLOCKS_PER_SEC);
 if(!tl&&fb>GOAL)for(size_t i=0;i<live.size()&&i<(getenv("SH")?atoi(getenv("SH")):5);i++){auto&q=live[i*max<size_t>(1,live.size()/5)%live.size()];printf("  left %.9g %.9g  %.7g %.7g  %.7g %.7g\n",q[0],q[1],q[2],q[3],q[4],q[5]);}
 if(!tl&&getenv("CLU")){vector<array<D,4>>C;for(auto&q:live){bool p=false;for(auto&c:C)if(q[2]<=c[1]+.02&&q[3]>=c[0]-.02&&q[4]<=c[3]+.02&&q[5]>=c[2]-.02){c={min(c[0],q[2]),max(c[1],q[3]),min(c[2],q[4]),max(c[3],q[5])};p=true;break;}if(!p)C.push_back({q[2],q[3],q[4],q[5]});}for(auto&c:C)printf("  cluster x %.5g..%.5g h %.5g..%.5g\n",c[0],c[1],c[2],c[3]);}}

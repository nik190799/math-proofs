// Search for real sets of mirrored pairs of {0,...,5} that contradict Lemma S9. Uses only sampler.h (long double, tolerance 1e-10) and the lists plane_K.txt, not linear.h, solver.h or far_solver.h.
// Start point p: an intersection of special curves, a random point of a special curve inside an open place, a random point of an open place, or a far point (four kinds). q: all points that can go with p
// (sampler.h) and that are far or in an open place. Then a search (at most 20000 steps) for the largest set of such points in which no five points (chosen among them, their images and P) are good.
// Fails if a set has more than 8 pairs, more than 7 with a far one, a far one below 50 or above 130 degrees together with a high one in the middle, or more than 4 low ones beside a far one, or if
// too few sets with a far pair are met.      usage: test_near
#include "sampler.h"
#include "../seven/sha256.h"
using namespace smp; struct Bx{double a,b,c,d;}; static vector<Bx> B;
const long STARTS=3000;
static bool inplace(P2 z){if(z.x<2.5L)z.x=5-z.x;for(auto&b:B)if(z.x>=b.a-1e-5&&z.x<=b.b+1e-5&&z.y>=b.c-1e-5&&z.y<=b.d+1e-5)return true;return false;}
static bool isfar(P2 z){return z.x>20||z.x<-15||z.y>20;} static R ang(P2 z){return atan2l(z.y,z.x-2.5L)*180/M_PIl;}
static bool mid(P2 z){R t=ang(z);return t>=50&&t<=130;} static bool high(P2 z){return (isfar(z)&&mid(z))||(!isfar(z)&&z.y>=12);} static bool side(P2 z){return isfar(z)&&!mid(z);}
int main(){mt19937_64 g(1);uniform_real_distribution<double>W(0,1);for(int k=0;k<6;k++){ifstream f("plane_"+to_string(k)+".txt");Bx b;while(f>>b.a>>b.b>>b.c>>b.d)B.push_back(b);}if(B.size()!=84){puts("REFUSED: plane files");return 1;}
 auto sp=special();long starts=0,cnt[4]={},sets=0,farp=0,farsets=0,bad=0,sizes[20]={},fsizes[20]={},lowfar=0,sh=0,sidepairs=0;size_t best=0,bestf=0;vector<P2>bs,bf;
 while(starts<STARTS){int kind=g()%4;P2 p;if(kind==0){vector<P2>o;meet2(sp[g()%39],sp[g()%39],o);if(o.empty())continue;p=o[0];p.y=fabsl(p.y);}
  else if(kind<3){auto&b=B[g()%B.size()];p={(R)(b.a+W(g)*(b.b-b.a)),(R)(b.c+W(g)*(b.d-b.c))};if(kind==1){auto&c=sp[g()%39];if(c.line)p.x=c.r;else{R h=c.r-sq(p.x-c.a);if(h<0)continue;p.y=sqrtl(h);}}if(g()&1)p.x=5-p.x;}
  else{int m=g()%4;if(m==0)p={(R)(1+g()%9)/2,(R)(20+W(g)*W(g)*300)};else if(m==1)p={(R)((g()%59)/6.0L-2.5L),(R)(20+W(g)*60)};else if(m==2){R r=20.2L+powl(10,W(g)*3),a=asinl(.5L/r)*((g()&1)?1:-1)+asinl(1.5L/r);p={r*cosl(a),r*sinl(a)};if(g()&1)p.x=5-p.x;}
   else{R r=17.5L/(W(g)+.001L),t=W(g)*M_PIl;p={2.5L+r*cosl(t),r*sinl(t)};}}
  if(p.y<1e-4||!(isfar(p)||inplace(p)))continue;auto Q=partners(p);{vector<P2>q;for(auto&z:Q)if(isfar(z)||inplace(z))q.push_back(z);Q=q;}shuffle(Q.begin(),Q.end(),g);if(Q.size()>150)Q.resize(150);starts++;cnt[kind]++;farp+=isfar(p);
  for(auto&z:Q){if((side(p)&&high(z))||(high(p)&&side(z)))sh++;if(side(p)||side(z))sidepairs++;}
  long steps=0;vector<P2>r{p},top{p};size_t topf=0;auto can=[&](P2 v){int n=r.size();for(int m=1;m<(1<<n);m++){int c=__builtin_popcount(m);if(c>4)continue;vector<P2>s{v};for(int i=0;i<n;i++)if(m>>i&1)s.push_back(r[i]);if(!ok(s))return false;}return true;};
  function<void(vector<P2>)>go=[&](vector<P2>C){sets++;if(r.size()>top.size())top=r;int nf=0,lo=0;for(auto&z:r){nf+=isfar(z);lo+=!isfar(z)&&!high(z);}if(nf){farsets++;if(r.size()>topf)topf=r.size();if(r.size()>bestf)bestf=r.size(),bf=r;if(r.size()>7)bad++;if(lo>4)lowfar++;}
   for(size_t i=0;i<C.size()&&steps<20000;i++){if(r.size()+C.size()-i<=top.size())return;steps++;vector<P2>D;r.push_back(C[i]);for(size_t j=i+1;j<C.size();j++){P2 v=C[j];if(fabsl(v.x-C[i].x)+fabsl(v.y-C[i].y)<1e-6)continue;P2 w=C[i];if(!ok({w,v}))continue;if(can(v))D.push_back(v);}go(D);r.pop_back();}};
  go(Q);sizes[top.size()]++;if(topf)fsizes[topf]++;if(top.size()>best)best=top.size(),bs=top;if(top.size()>8)bad++;}
 printf("start points %ld (%ld %ld %ld %ld; far %ld), sets %ld, with a far pair %ld; pairs with a side point %ld, side+high %ld; more than 4 low beside a far one %ld\n",starts,cnt[0],cnt[1],cnt[2],cnt[3],farp,sets,farsets,sidepairs,sh,lowfar);
 printf("largest set per start point:");for(int i=1;i<20;i++)if(sizes[i])printf(" %d:%ld",i,sizes[i]);printf("; with a far pair:");for(int i=1;i<20;i++)if(fsizes[i])printf(" %d:%ld",i,fsizes[i]);printf("\nlargest %zu:",best);for(auto&z:bs)printf(" (%.6Lf,%.6Lf)",z.x,z.y);printf("\nlargest with a far pair %zu:",bestf);for(auto&z:bf)printf(" (%.6Lf,%.6Lf)",z.x,z.y);
 bool c=!bad&&!sh&&!lowfar&&farsets>200&&sidepairs>20;puts(c?"\nCLOSED: tests":"\nNOT CLOSED: tests");return !c;}

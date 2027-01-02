// Real allowed pairs by brute force, without linear.h: q runs over all intersections of two curves that can spoil a five with p or p'.
#include <bits/stdc++.h>
using namespace std;
namespace smp{ typedef long double R;struct P2{R x,y;};struct Cv2{bool line;R a,b,r;};
static R sq(R x){return x*x;} static R d2(P2 a,P2 b){return sq(a.x-b.x)+sq(a.y-b.y);}
static bool eq(R a,R b){return fabsl(a-b)<1e-10L*(1+fabsl(a));}
static bool good(const P2*z){R d[10];int k=0;for(int i=0;i<5;i++)for(int j=0;j<i;j++){R e=d2(z[i],z[j]);for(int t=0;t<k;t++)if(eq(d[t],e))return false;d[k++]=e;}return true;}
// No good five among the points of v, their mirror images and P (v[0]: together with its image or not; the other sign of all points gives a congruent five). For more than two points only the fives that
// use every one of them: the caller has tested the smaller sets.
static bool ok(vector<P2>v){int n=v.size(),w=1;for(int i=0;i<n;i++)w*=4;for(int o=1;o<w;o++){P2 z[5];int k=0,c=0;bool f=true;for(int m=0,q=o;m<n&&f;m++,q/=4){int t=q%4;c+=t>0;if(k+(t>0)+(t==3)>5)f=false;else{if(t&1)z[k++]=v[m];if(t&2)z[k++]={v[m].x,-v[m].y};}}   // t: bit 0 the point, bit 1 its image
  if(!f||(n>2&&c!=n)||o%4==2)continue;for(int a=0;a<64;a++)if(__builtin_popcount(a)==5-k){int j=k;for(int i=0;i<6;i++)if(a>>i&1)z[j++]={(R)i,0};if(good(z))return false;}}return true;}
static void meet2(Cv2 s,Cv2 t,vector<P2>&o){if(!s.line&&!t.line)t={true,2*(t.a-s.a),2*(t.b-s.b),s.r-t.r+sq(t.a)+sq(t.b)-sq(s.a)-sq(s.b)};if(s.line&&t.line){R d=s.a*t.b-s.b*t.a;if(fabsl(d)<1e-12)return;o.push_back({(s.r*t.b-s.b*t.r)/d,(s.a*t.r-s.r*t.a)/d});return;}if(s.line)swap(s,t);R n=sq(t.a)+sq(t.b);if(n<1e-20)return;R k=(t.r-t.a*s.a-t.b*s.b)/n,h=s.r/n-k*k;if(h<-1e-15)return;h=sqrtl(max((R)0,h));o.push_back({s.a+k*t.a-h*t.b,s.b+k*t.b+h*t.a});o.push_back({s.a+k*t.a+h*t.b,s.b+k*t.b-h*t.a});}
static vector<Cv2> special(){vector<Cv2>c;for(int i=0;i<6;i++)for(int k=1;k<6;k++)c.push_back({false,(R)i,0,(R)k*k});for(int m=1;m<10;m++)c.push_back({true,1,0,m/(R)2});return c;}
static vector<P2> partners(P2 p){auto c=special();for(int i=0;i<6;i++)for(int j=0;j<6;j++)c.push_back({false,(R)j,0,d2(p,{(R)i,0})});for(int s=1;s>=-1;s-=2){P2 q{p.x,s*p.y};for(int k=1;k<6;k++)c.push_back({false,q.x,q.y,(R)k*k});for(int i=0;i<6;i++){c.push_back({false,q.x,q.y,d2(q,{(R)i,0})});c.push_back({true,2*(q.x-i),2*q.y,sq(q.x)+sq(q.y)-i*i});}}
 set<pair<long long,long long>>S;vector<P2>o,r;for(size_t a=0;a<c.size();a++)for(size_t b=0;b<a;b++){o.clear();meet2(c[a],c[b],o);for(P2 z:o){if(z.y<1e-5||z.y>1e4||fabsl(z.x)>1e4)continue;if(fabsl(z.x-p.x)+fabsl(z.y-p.y)<1e-6)continue;if(!S.insert({llroundl(z.x*1e7),llroundl(z.y*1e7)}).second)continue;if(ok({p,z}))r.push_back(z);}}return r;}
}

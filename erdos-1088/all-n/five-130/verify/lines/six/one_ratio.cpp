// Types with one free ratio t, P = a + b t: exact cover of all real t by one-sided neighbourhoods of rational numbers (exact.h). usage: one_ratio I M  (the types number I, I+M, I+2M, ... of six_one.txt)
// t runs over [-1,1], then 1/t does (P = a t + b). An interval [u,v] is settled if t=u+s or t=v-s, 0<s<=v-u, gives the bound 129 for all s; otherwise it is cut at the simplest rational number of its
// middle half, and that ratio is tested exactly. At ratios where two distances of the type coincide the set may instead be one of the sets of integers of six_sets.txt or {0,...,5}.
#include "exact.h"
#include "../seven/sha256.h"
typedef long long L; struct Q{L n,m;D v()const{return (D)n/m;}};
Q simplest(Q a,Q b){ L f=a.n/a.m; if(f*a.m==a.n)return{f,1}; if((__int128)(f+1)*b.m<=b.n)return{f+1,1}; Q r=simplest(Q{b.m,b.n-f*b.m},Q{a.m,a.n-f*a.m}); return{f*r.n+r.m,r.n};}      // in [a,b], 0<=a<b
Q middle(Q a,Q b){ if(b.n<=0){Q r=middle(Q{-b.n,b.m},Q{-a.n,a.m});return{-r.n,r.m};} if(a.n<0)return{0,1};
 __int128 d=(__int128)4*a.m*b.m,x=(__int128)3*a.n*b.m+(__int128)b.n*a.m,y=(__int128)a.n*b.m+(__int128)3*b.n*a.m;Z g=gc(gc(d,x),y);return simplest(Q{(L)(x/g),(L)(d/g)},Q{(L)(y/g),(L)(d/g)});}
set<string> sets,needed;
struct Type{ L A[6][2]; long parts=0,ratios=0,coincide=0; int worst=0,distances=0; vector<string>open; Six s;
 void at(Q x,int g){Z gg=0;for(int i=0;i<6;i++){s.P[i].n=2;s.P[i].c[0]=(Z)A[i][0]*x.m+(Z)A[i][1]*x.n;s.P[i].c[1]=(Z)A[i][1]*x.m*g;gg=gc(gg,gc(s.P[i].c[0],s.P[i].c[1]));}for(auto&p:s.P){p.c[0]/=gg;p.c[1]/=gg;trim(p);}}   // t = x+g*s
 bool side(Q x,int g,D e){EPS=e*(1+1e-12)+1e-15;at(x,g);parts++;if(!s.build()||!s.test())return false;worst=max(worst,s.bound);return true;}
 void ratio(Q x){EPS=1;at(x,0);ratios++;bool b=s.build();if(!b&&s.why=="points"){coincide++;return;}if(b&&s.test()){worst=max(worst,s.bound);return;}
  vector<L>w,r;for(auto&p:s.P)w.push_back(p.n?(L)p.c[0]:0);sort(w.begin(),w.end());L g=0,z=w[0];for(auto&a:w)a-=z,g=__gcd(g,a);for(auto&u:w)u/=g;for(int i=5;i>=0;i--)r.push_back(w[5]-w[i]);
  auto str=[](const vector<L>&v){string a;for(L u:v)a+=(a.empty()?"":" ")+to_string(u);return a;};string a=str(w),c=str(r);if(!sets.count(a))swap(a,c);
  if(s.nd<distances&&sets.count(a)){needed.insert(a);coincide++;return;} open.push_back(a+" "+s.why);}
 void cover(Q u,Q v,int dep){D e=v.v()-u.v();if(side(u,1,e)||side(v,-1,e))return;if(dep>40){open.push_back("interval near "+to_string(u.v()));return;}Q c=middle(u,v);ratio(c);if(open.size()>9)return;cover(u,c,dep+1);cover(c,v,dep+1);}
 void line(){cover({-1,1},{0,1},0);cover({0,1},{1,1},0);}
};
int main(int ac,char**av){ if(ac!=3||sha256("six_one.txt")!="cc97d4792f24bb19f7f41d776acf34cc4e7313cc06762909e600db619a682fe7"||sha256("six_sets.txt")!="32bd33cd85d1330f9b4e895df69b2e775dfd73ae6d70283a3452d9901d2101dd"){puts("REFUSED: input");return 1;}
 string l;{ifstream f("six_sets.txt");while(getline(f,l))sets.insert(l);sets.insert("0 1 2 3 4 5");}
 int I=atoi(av[1]),M=atoi(av[2]),n=0,nt=0,ok=0,top=0;ifstream f("six_one.txt");for(;getline(f,l);n++){if(n%M!=I)continue;stringstream q(l);Type t;for(auto&r:t.A)q>>r[0]>>r[1];
  EPS=1e-9;t.at({1000003,1234577},1);t.s.build();t.distances=t.s.nd;            // number of different distances of the type
  for(int x=-1;x<2;x++)t.ratio({x,1}); t.line();for(auto&r:t.A)swap(r[0],r[1]);t.ratio({0,1});t.line();
  nt++;ok+=t.open.empty();top=max(top,t.worst);printf("type %d: intervals %ld, ratios %ld, of these with coinciding points or left to the sets of integers %ld, bound %d, %s\n",n,t.parts,t.ratios,t.coincide,t.worst,t.open.empty()?"closed":"OPEN");for(auto&o:t.open)printf("  %s\n",o.c_str());fflush(stdout);}
 bool c=n==46&&nt==(46-I+M-1)/M&&ok==nt&&top<=GOAL;printf("overflows %ld, sets of integers left %zu\n%s: types %d, closed %d, |S| <= %d\n",overflows,needed.size(),c?"CLOSED":"NOT CLOSED",nt,ok,top);return !c;}

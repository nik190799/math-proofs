// Enumerate linear flats: pairs (z,z') compatible with pentagon+centre, z,z' off the axes and off the unit circle.
// unknowns: a=z.k0,b=z.k1,R=|z|^2, a',b',R', W=|zz'|^2, const.  arithmetic mod P=2^61-1
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef __uint128_t U;
#ifndef PRIME
#define PRIME ((1ULL<<61)-1)
#endif
const u P=PRIME;
inline u mul(u a,u b){return (U)a*b%P;} inline u add(u a,u b){u c=a+b;return c>=P?c-P:c;} inline u sub(u a,u b){return a>=b?a-b:a+P-b;}
u pw(u a,u e){u r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;} u inv(u a){return pw(a,P-2);}
typedef array<u,8> V; const int N=8;
struct F{int r;V m[7];int pv[7];};
u G;
bool red(const F&f,V&v){for(int i=0;i<f.r;i++){u c=v[f.pv[i]];if(c)for(int j=0;j<8;j++)v[j]=sub(v[j],mul(c,f.m[i][j]));}
 for(int j=0;j<8;j++)if(v[j])return true;return false;}
int state(const F&f,V v){ // 0 identically zero,1 impossible (const),2 open
 if(!red(f,v))return 0; for(int j=0;j<7;j++)if(v[j])return 2; return 1;}
bool addv(F&f,V v){ if(!red(f,v))return true;int p=0;while(p<7&&!v[p])p++;if(p==7)return false;u c=inv(v[p]);for(auto&x:v)x=mul(x,c);
 for(int i=0;i<f.r;i++){u c=f.m[i][p];if(c)for(int j=0;j<8;j++)f.m[i][j]=sub(f.m[i][j],mul(c,v[j]));}
 int k=f.r;while(k>0&&f.pv[k-1]>p){f.m[k]=f.m[k-1];f.pv[k]=f.pv[k-1];k--;}f.m[k]=v;f.pv[k]=p;f.r++;return true;}
V sb(V a,const V&b){for(int i=0;i<8;i++)a[i]=sub(a[i],b[i]);return a;}
V D[2][5],Rr[2],W,one,C[5][5],zero; V T[2][5];
vector<V> eqs; vector<string> nm; map<V,int> eid; vector<vector<int>> cl; vector<int> excl;
V norm(V v){for(int i=0;i<8;i++)if(v[i]){u c=inv(v[i]);for(auto&x:v)x=mul(x,c);break;}return v;}
int eq(V a,V b,string s){V v=norm(sb(a,b));auto it=eid.find(v);if(it!=eid.end())return it->second;int k=eqs.size();eid[v]=k;eqs.push_back(v);nm.push_back(s);return k;}
// symmetry: action on coordinates by substitution; image of row vector = row with coordinates replaced
vector<array<V,7>> sym; 
F act(const F&f,const array<V,7>&s,bool&ok){F g;g.r=0;ok=true;for(int i=0;i<f.r;i++){V v=zero;v[7]=f.m[i][7];for(int j=0;j<7;j++)if(f.m[i][j])for(int k=0;k<8;k++)v[k]=add(v[k],mul(f.m[i][j],s[j][k]));addv(g,v);}return g;}
typedef array<u,2> H;
H hs(const F&f){U a=0x9E3779B97F4A7C15ULL;u x=1469598103934665603ULL,y=0x123456789abcdefULL;for(int i=0;i<f.r;i++)for(int j=0;j<8;j++){x=(x^f.m[i][j])*0x9E3779B97F4A7C15ULL;x^=x>>29;y=(y+f.m[i][j])*0xBF58476D1CE4E5B9ULL;y^=y>>31;}return {x,y};}
struct HH{size_t operator()(const H&h)const{return h[0];}};
F canon(const F&f){F b=f;H hb=hs(f);bool ok;for(auto&s:sym){F g=act(f,s,ok);H h=hs(g);if(h<hb){hb=h;b=g;}}return b;}
// quadrics on a flat: point parametrised by free coords. evaluate quadric polys for dim<=1
u quad(int q,const array<u,7>&x){ // 0: 2/5 sum t^2 - R ; 1 same for ' ; 2: W-R-R'+2 z.z'
 auto t=[&](int s,int i){u r=T[s][i][7];for(int j=0;j<7;j++)r=add(r,mul(T[s][i][j],x[j]));return r;};
 static u tf=mul(2,inv(5));u s=0;int a=q==1,b=q==0?0:1;for(int i=0;i<5;i++)s=add(s,mul(t(a,i),t(b,i)));s=mul(s,tf);
 if(q<2)return sub(s,x[q?5:2]);return sub(add(x[6],add(s,s)),add(x[2],x[5]));}
array<u,7> pt(const F&f,const vector<u>&fr){array<u,7>x;x.fill(0);bool ip[7]={0};for(int i=0;i<f.r;i++)ip[f.pv[i]]=1;int k=0;for(int j=0;j<7;j++)if(!ip[j])x[j]=fr[k++];
 for(int i=0;i<f.r;i++){u v=f.m[i][7];for(int j=0;j<7;j++)if(!ip[j])v=add(v,mul(f.m[i][j],x[j]));x[f.pv[i]]=sub(0,v);}return x;}
bool dead(const F&f){ if(f.r==7){auto x=pt(f,{});for(int q=0;q<3;q++)if(quad(q,x))return true;return false;}
 if(f.r==6){vector<u> g; // gcd of three quadratics
  for(int q=0;q<3;q++){u c=quad(q,pt(f,{0})),p=quad(q,pt(f,{1})),m=quad(q,pt(f,{P-1}));u i2=(P+1)/2;u A=sub(mul(add(p,m),i2),c),B=mul(sub(p,m),i2);vector<u>h={c,B,A};while(h.size()&&!h.back())h.pop_back();
   vector<u>a=g,b=h;while(b.size()){if(a.size()<b.size()){swap(a,b);if(!b.size())break;}u c=mul(a.back(),inv(b.back()));int sft=a.size()-b.size();for(size_t i=0;i<b.size();i++)a[i+sft]=sub(a[i+sft],mul(c,b[i]));while(a.size()&&!a.back())a.pop_back();if(a.size()<b.size())swap(a,b);}
   g=a;}
  return g.size()==1;}
 return false;}
bool excluded(const F&f){for(int e:excl)if(!state(f,eqs[e]))return true;
 // z=z'
 bool same=true;for(int j=0;j<3&&same;j++){V v=zero;v[j]=1;v[j+3]=P-1;if(state(f,v))same=false;}return same;}
int main(int c,char**av){ int canr=c>1?atoi(av[1]):4;
 u s5=pw(5,(P+1)/4); if(mul(s5,s5)!=5){puts("no sqrt5");return 1;} if(c>2)s5=P-s5; G=mul(sub(s5,1),inv(2));
 zero.fill(0);one=zero;one[7]=1;W=zero;W[6]=1;
 for(int s=0;s<2;s++){Rr[s]=zero;Rr[s][3*s+2]=1;T[s][0]=zero;T[s][0][3*s]=1;T[s][1]=zero;T[s][1][3*s+1]=1;
  for(int i=2;i<5;i++)for(int j=0;j<8;j++)T[s][i][j]=sub(mul(G,T[s][i-1][j]),T[s][i-2][j]);
  for(int i=0;i<5;i++){D[s][i]=Rr[s];D[s][i][7]=1;for(int j=0;j<8;j++)D[s][i][j]=sub(D[s][i][j],add(T[s][i][j],T[s][i][j]));}}
 for(int i=0;i<5;i++)for(int j=0;j<5;j++){int d=(i-j+5)%5;C[i][j]=zero;C[i][j][7]=(d==1||d==4)?sub(2,G):add(3,G);}
 auto S=[](int i){return to_string(i);};
 string zn[2]={"d","e"},rn[2]={"r","R"};
 for(int i=0;i<5;i++)for(int j=0;j<i;j++){vector<int>v;string cn=(i-j==1||i-j==4)?"s":"f";
  v.push_back(eq(W,C[i][j],"w="+cn));for(int s=0;s<2;s++)for(int k:{i,j}){v.push_back(eq(W,D[s][k],"w="+zn[s]+S(k)));v.push_back(eq(D[s][k],C[i][j],zn[s]+S(k)+"="+cn));}
  for(int k:{i,j})for(int l:{i,j})v.push_back(eq(D[0][k],D[1][l],"d"+S(k)+"=e"+S(l)));cl.push_back(v);}
 for(int i=0;i<5;i++){vector<int>v;v.push_back(eq(W,one,"w=1"));v.push_back(eq(Rr[0],Rr[1],"r=R"));v.push_back(eq(D[0][i],D[1][i],"d"+S(i)+"=e"+S(i)));
  for(int s=0;s<2;s++){v.push_back(eq(W,Rr[s],"w="+rn[s]));v.push_back(eq(W,D[s][i],"w="+zn[s]+S(i)));v.push_back(eq(D[s][i],one,zn[s]+S(i)+"=1"));
   for(int t=0;t<2;t++)v.push_back(eq(Rr[s],D[t][i],rn[s]+"="+zn[t]+S(i)));}cl.push_back(v);}
 int ne=eqs.size();
 for(int s=0;s<2;s++){for(int i=0;i<5;i++){for(int j=0;j<i;j++)excl.push_back(eq(D[s][i],D[s][j],"X"));excl.push_back(eq(D[s][i],zero,"X"));}excl.push_back(eq(Rr[s],one,"X"));excl.push_back(eq(Rr[s],zero,"X"));}excl.push_back(eq(W,zero,"X"));
 for(int sw=0;sw<2;sw++)for(int rf=0;rf<2;rf++)for(int k=0;k<5;k++){array<V,7>a;auto pi=[&](int i){return rf?((k-i+10)%5):(i+k)%5;};for(int s=0;s<2;s++){int t=s^sw;a[3*s]=T[t][pi(0)];a[3*s+1]=T[t][pi(1)];a[3*s+2]=Rr[t];}a[6]=W;sym.push_back(a);}
 // check symmetry maps eqs to eqs
 for(auto&s:sym)for(int e=0;e<ne;e++){V v=zero;v[7]=eqs[e][7];for(int j=0;j<7;j++)for(int k=0;k<8;k++)v[k]=add(v[k],mul(eqs[e][j],s[j][k]));if(!eid.count(norm(v))){puts("sym fail");return 1;}}
 fprintf(stderr,"eqs %d\n",ne);
 vector<F> cur; F f0;f0.r=0;cur.push_back(f0); long term=0;
 for(int r=0;r<=7;r++){unordered_set<H,HH> seen;vector<F> nx;long nt=0,nd=0;
  for(auto&f:cur){vector<char> st(ne);for(int e=0;e<ne;e++)st[e]=state(f,eqs[e]);int best=-1,bn=99;
   for(auto&v:cl){bool sat=false;int n=0;for(int e:v){if(!st[e]){sat=true;break;}n+=st[e]==2;}if(sat)continue;if(n<bn){bn=n;best=&v-&cl[0];}}
   if(best<0){nt++;printf("%d |",7-f.r);for(int e=0;e<ne;e++)if(!st[e])printf(" %s",nm[e].c_str());puts("");continue;}
   for(int e:cl[best])if(st[e]==2){F g=f;if(!addv(g,eqs[e]))continue;if(g.r<=canr)g=canon(g);H h=hs(g);if(!seen.insert(h).second)continue;if(excluded(g)||dead(g)){nd++;continue;}nx.push_back(g);}
  }
  fprintf(stderr,"rank %d: flats %zu terminal %ld ; next %zu dead %ld\n",r,cur.size(),nt,nx.size(),nd);cur.swap(nx);}
}

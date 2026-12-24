// S meets a line in {0,1,2,3}. Points of S off the line and off u=3/2, at distance > 1/7 from the point of {0,1,2,3} where a free
// circle (0,r),(3,r) meets the segment, or finite points. Upper bound (clique) for their number. usage: line_far N < finite points (u h)
// A cell = u in [a,b] on one half of circle (c,r): h=+-sqrt(r^2-(u-c)^2). |z-x|^2 = r^2+(x-c)(x+c-2u), linear in u. Padding 1e-9 on every comparison
// (numbers < 40, fewer than 20 operations: rounding < 1e-12).
#include <bits/stdc++.h>
using namespace std; typedef double D; const D P=1e-9;
struct I{D l,h;}; bool ov(I a,I b){return a.l<=b.h+P&&b.l<=a.h+P;} I sq(I a){D m=max(a.l*a.l,a.h*a.h);return {a.l<=0&&a.h>=0?0:min(a.l*a.l,a.h*a.h),m};}
struct V{int c,r,s;I u,h,d[4];};
V mk(int c,int r,int s,D a,D b){V v;v.c=c;v.r=r;v.s=s;v.u={a,b};D A=max(0.,r*r-(a-c)*(a-c)),B=max(0.,r*r-(b-c)*(b-c));D lo=min(A,B),hi=(a<=c&&c<=b)?r*r:max(A,B);
 lo=sqrt(lo);hi=sqrt(hi);v.h=s>0?I{lo,hi}:I{-hi,-lo};for(int x=0;x<4;x++){D p=r*r+(x-c)*(x+c-2*a),q=r*r+(x-c)*(x+c-2*b);v.d[x]={min(p,q),max(p,q)};}return v;}
bool join(const V&p,const V&q){ bool sc=p.r&&p.c==q.c&&p.r==q.r; bool sh=sc&&p.s==q.s; // sh: same half circle, points different => u different
 I du={p.u.l-q.u.h,p.u.h-q.u.l},dh={p.h.l-q.h.h,p.h.h-q.h.l},a=sq(du),b=sq(dh),z={a.l+b.l,a.h+b.h};
 for(int x=0;x<4;x++)for(int y=x+1;y<4;y++){ if(sc&&(x==p.c||y==p.c))continue; D g=(y-x)*(y-x);I G={g,g};
  bool ok=ov(z,G); for(int t:{x,y}){ if(!sh&&ov(p.d[t],q.d[t]))ok=true; if(ov(p.d[t],G)||ov(q.d[t],G)||ov(z,p.d[t])||ov(z,q.d[t]))ok=true;}
  if(ov(p.d[x],p.d[y])||ov(q.d[x],q.d[y])||ov(p.d[x],q.d[y])||ov(p.d[y],q.d[x]))ok=true; if(!ok)return false;} return true;}
int main(int ac,char**av){int N=atoi(av[1]);vector<V>v;D near2=1/49.;D u,h;while(cin>>u>>h){V q;q.c=-1;q.r=0;q.s=0;q.u={u,u};q.h={h,h};for(int x=0;x<4;x++)q.d[x]={(u-x)*(u-x)+h*h,(u-x)*(u-x)+h*h};v.push_back(q);}
 int fin=v.size(); for(int c:{0,3})for(int r=1;r<=3;r++)for(int s:{1,-1})for(int k=0;k<N;k++){V q=mk(c,r,s,c-r*cos(M_PI*k/N),c-r*cos(M_PI*(k+1)/N)); int e=c?3-r:r; if(q.d[e].h<near2*(1-1e-9))continue; v.push_back(q);}
 // the circles r=2 (r=3) meet other points of the line only at e (0..3), so nothing else is singular
 int n=v.size(),w=(n+63)/64,self=0;vector<vector<uint64_t>>A(n,vector<uint64_t>(w));for(int i=0;i<n;i++){if(v[i].r&&join(v[i],v[i]))self++;for(int j=0;j<i;j++)if(join(v[i],v[j])){A[i][j>>6]|=1ull<<(j&63);A[j][i>>6]|=1ull<<(i&63);}}
 int best=0;vector<int>cur,bc;function<void(vector<int>&)>rec=[&](vector<int>&R){if(R.empty()){if(cur.size()>best){best=cur.size();bc=cur;}return;}
  vector<vector<uint64_t>>K;vector<vector<int>>M;for(int x:R){size_t c=0;for(;c<K.size();c++)if(!(K[c][x>>6]>>(x&63)&1))break;if(c==K.size()){K.push_back(vector<uint64_t>(w));M.push_back({});}for(int t=0;t<w;t++)K[c][t]|=A[x][t];M[c].push_back(x);}
  vector<int>o,cc;for(size_t c=0;c<M.size();c++)for(int x:M[c]){o.push_back(x);cc.push_back(c+1);}
  for(int k=o.size()-1;k>=0;k--){if((int)cur.size()+cc[k]<=best)return;vector<int>Q;for(int t=0;t<k;t++)if(A[o[k]][o[t]>>6]>>(o[t]&63)&1)Q.push_back(o[t]);cur.push_back(o[k]);rec(Q);cur.pop_back();}};
 vector<int>R(n);iota(R.begin(),R.end(),0);rec(R);printf("N %d finite %d vertices %d cells that may hold two points %d clique %d\n",N,fin,n,self,best);for(int i:bc)printf("  (%d,%d) u %.4f..%.4f h %.4f\n",v[i].c,v[i].r,v[i].u.l,v[i].u.h,v[i].h.h);
 printf("RESULT %s at most %d points\n",self?"NOT DECIDED":"OK",best); return self||best>8;}

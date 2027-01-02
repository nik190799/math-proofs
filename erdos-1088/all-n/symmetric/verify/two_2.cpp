// Second check of two rings (no code shared with two.py): all z (half sector 0<=arg<=pi/k, |z|<=1) such that two k-gons {w^i},{z w^j} can be 5-free.  Lipschitz branch and bound.
// Differences m_d-m_e vanish only on mirror axes, A_a-A_b and B_a-B_b never: off the axes they never vanish and are ignored.  Charts: bulk; z=1+eps e^{i phi}; z near 0; and the axes themselves (one parameter).
// usage: two_2 k h      exit code 0 and AS EXPECTED only if the boxes left agree with the list of Section 4 of symmetric.md
#include <bits/stdc++.h>
using namespace std; const double PI=acos(-1.0); int k,hh,NS; double w;
typedef array<int,20> Row; vector<Row> W; // 10 symbol numbers sorted, as pairs are all needed
int cd(int a,int b){int d=((a-b)%k+k)%k;return min(d,k-d);} int sA(int a){return k-1+a;} int sB(int a){return k-1+hh+a;}
vector<vector<int>> sub(int r){vector<vector<int>> o; for(int m=0;m<(1<<k);m++)if(__builtin_popcount(m)==r){vector<int> v;for(int i=0;i<k;i++)if(m>>i&1)v.push_back(i);set<int> s;int c=0;for(int i=0;i<r;i++)for(int j=0;j<i;j++){s.insert(cd(v[i],v[j]));c++;}if((int)s.size()==c)o.push_back(v);}return o;}
double Lc=15; double g[64][64]; double Aa(int a){return 2-2*cos(w*a);}
void table(double x,double y,int chart,double p,double q,int axis){ // gaps at a point (divided by the vanishing factor in the charts)
  double u=x*x+y*y; vector<double> v(NS); for(int d=0;d<k;d++)v[d]=u+1-2*(x*cos(w*d)-y*sin(w*d)); for(int a=1;a<=hh;a++){v[sA(a)]=Aa(a);v[sB(a)]=u*Aa(a);}
  for(int i=0;i<NS;i++)for(int j=0;j<i;j++)g[i][j]=fabs(v[i]-v[j]);
  for(int i=0;i<NS;i++)for(int j=0;j<i;j++){ bool mi=i<k,Ai=i>=k&&i<k+hh,Aj=j>=k&&j<k+hh,Bi=i>=k+hh,Bj=j>=k+hh; if(i<k&&j<k)g[i][j]=(axis>=0&&(i+j+axis)%k==0)?0:1e9; else if((Ai&&Aj)||(Bi&&Bj))g[i][j]=1e9;
    else if(chart==1){ double e=p,f=q; auto dm=[&](int d){return 2*cos(f)+e-2*cos(f+w*d);}; auto dB=[&](int b){return (2*cos(f)+e)*Aa(b);}; // (value - A)/eps
      int ci=mi?min(i,k-i):(Ai?i-k+1:i-k-hh+1), cj=j<k?min(j,k-j):(Aj?j-k+1:j-k-hh+1); if(ci==cj&&ci>0){auto F=[&](int s){return s<k?dm(s):(s<k+hh?0.:dB(s-k-hh+1));}; g[i][j]=fabs(F(i)-F(j));} }
    else if(chart==2&&Ai&&j<k&&fabs(Aa(i-k+1)-1)<1e-9) g[i][j]=fabs(p-2*cos(q+w*j)); }
  for(int i=0;i<NS;i++)for(int j=0;j<i;j++)g[j][i]=g[i][j]; }
bool kill(double need){ static vector<int> rec; auto ok=[&](const Row&r){for(int a=0;a<10;a++)for(int b=0;b<a;b++)if(g[r[a]][r[b]]<=need)return false;return true;};
  for(size_t q=0;q<rec.size();q++)if(ok(W[rec[q]])){if(q)swap(rec[q],rec[q/2]);return true;} for(size_t i=0;i<W.size();i++)if(ok(W[i])){rec.insert(rec.begin(),i);if(rec.size()>50)rec.pop_back();return true;} return false;}
typedef vector<array<double,3>> Cl;
Cl run(const char*nm,int chart,double p0,double p1,double q0,double q1,double h,int axis){ struct B{double p,q,hp,hq;}; vector<B> st{{(p0+p1)/2,(q0+q1)/2,(p1-p0)/2,(q1-q0)/2}}; long nb=0; vector<array<double,3>> cl; long left=0;
  while(!st.empty()){B b=st.back();st.pop_back(); double x,y; if(chart==1){x=1+b.p*cos(b.q);y=b.p*sin(b.q);}else{x=b.p*cos(b.q);y=b.p*sin(b.q);}
   if(chart==0&&hypot(x-1,y)+b.hp+b.hq<.1)continue; nb++; table(x,y,chart,b.p,b.q,axis); if(kill(Lc*hypot(b.hp,b.hq)+1e-11))continue;
   if(max(b.hp,b.hq)<h){left++;bool f=false;for(auto&c:cl)if(fabs(c[0]-b.p)<100*h&&fabs(c[1]-b.q)<100*h){c[2]++;f=true;break;}if(!f&&cl.size()<5000)cl.push_back({b.p,b.q,1});continue;}
   if(b.hp>=b.hq){B c=b;c.hp/=2;c.p=b.p-c.hp;st.push_back(c);c.p=b.p+c.hp;st.push_back(c);}else{B c=b;c.hq/=2;c.q=b.q-c.hq;st.push_back(c);c.q=b.q+c.hq;st.push_back(c);} }
  printf(" %-26s boxes %ld left %ld clusters %zu:",nm,nb,left,cl.size()); for(size_t i=0;i<cl.size()&&i<8;i++)printf(" (%.6f,%.5f)x%.0f",cl[i][0],cl[i][1],cl[i][2]); puts(""); return cl;}
int main(int c,char**v){ k=atoi(v[1]);hh=k/2;w=2*PI/k;NS=k+2*hh;
 double h=atof(v[2]); set<Row> S; for(int r=1;r<5;r++){auto X=sub(r),Y=sub(5-r);for(auto&s:X)if(s[0]==0)for(auto&t:Y){set<int> q;for(int i:s)for(int j:t)q.insert(((j-i)%k+k)%k);if((int)q.size()<r*(5-r))continue;for(int i=0;i<r;i++)for(int j=0;j<i;j++)q.insert(sA(cd(s[i],s[j])));for(int i=0;i<5-r;i++)for(int j=0;j<i;j++)q.insert(sB(cd(t[i],t[j])));Row R{};int z=0;for(int a:q)R[z++]=a;assert(z==10);S.insert(R);}}
  for(auto&r:S)W.push_back(r); printf("k=%d types %zu\n",k,W.size()); double T=PI/k;
  Cl o1=run("off axes, bulk (r,arg)",0,.05,1,0,T,h,-1),o2=run("off axes, near 1 (eps,phi)",1,0,.1,0,PI,h,-1),o3=run("off axes, near 0 (r,arg)",2,0,.05,0,T,h,-1);
  double h1=k<=10?2e-5:1e-8; fflush(stdout); Cl a=run("axis 0 bulk",0,.05,1,0,0,h1,0),a1=run("axis 0 near 1",1,0,.1,PI,PI,h1,0),a0=run("axis 0 near 0",2,0,.05,0,0,h1,0),b=run("axis pi/k bulk",0,.05,1,T,T,h1,1),b0=run("axis pi/k near 0",2,0,.05,T,T,h1,1);
  // off the axes: nothing for k>=9; for k=8 only specks at the axes, which are decided by two.py.  On the axes: k=8,9 no restriction; k=10 twist pi/10 no restriction, twist 0 two ratios; k=12 one ratio; else nothing
  bool ok=o2.empty()&&o3.empty(); for(auto&q:o1)ok=ok&&k==8&&min(q[1],T-q[1])<.005; auto at=[&](Cl&x,vector<double> L){bool g=x.size()==L.size(); for(double l:L){bool f=false;for(auto&q:x)f=f||fabs(q[0]-l)<1e-3;g=g&&f;} return g;};
  if(k==10)ok=ok&&at(a,{.6180339887,.3819660113})&&a1.empty()&&a0.empty(); else if(k>10)ok=ok&&a.empty()&&a1.empty()&&a0.empty()&&b0.empty()&&(k==12?at(b,{.5176380902}):b.empty());
  puts(ok?" AS EXPECTED":" *** DIFFERENT FROM THE EXPECTED LIST"); return !ok;
}

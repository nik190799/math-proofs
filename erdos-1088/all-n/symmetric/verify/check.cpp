// Second checks (no code shared with box.cpp, charts.py, k5.py): polar coordinates, plain outward intervals of the distances themselves (no differences, no factors).
//  check box n k t hmin R hole [LIST] : rings Z_r=exp(-s_r+i f_r), 0=s_0<=s_1<=..<=R, |f|<=pi/k; boxes inside {two rings closer than hole*(larger radius)} are skipped; the clusters of boxes left are written to LIST.
//  check axis5                 : five pentagons on common axes (exact polynomials over Z[golden]); exit 1 if not closed
//  check k5 31|111 h R hole am [list of triples]  : bulk of types 3+1 / 1+1+1, see pent()
//  check rnd n k N seed [t=3]  : N random multi-scale sets of t rings near degenerate limits (gaps 10^-0..10^-6), in __float128: an n-set with all distances different must exist.
#include <bits/stdc++.h>
#include <quadmath.h>
using namespace std; typedef __float128 F; const double PI=acos(-1.0), E=1e-12;
struct I{double l,h;}; I mk(double a,double b){return {a,b};} 
I add(I a,I b){return {a.l+b.l-E,a.h+b.h+E};} I mul(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return {min({p,q,r,s})-E,max({p,q,r,s})+E};}
I ex(I a){return {exp(a.l)*(1-E),exp(a.h)*(1+E)};} 
I cs(I a){ double lo=min(cos(a.l),cos(a.h)),hi=max(cos(a.l),cos(a.h)); if(floor(a.h/(2*PI)+1e-9)>=ceil(a.l/(2*PI)-1e-9))hi=1; if(floor((a.h-PI)/(2*PI)+1e-9)>=ceil((a.l-PI)/(2*PI)-1e-9))lo=-1; return {lo-E,hi+E};}
int n,k,t;
I dist2(I si,I fi,I sj,I fj,int d){ I nsi={-si.h,-si.l},nsj={-sj.h,-sj.l}; // |Zi-Zj w^d|^2 = (ri-rj)^2 + 2 ri rj (1-cos)
  I ri=ex(nsi),rj=ex(nsj); I df={ri.l-rj.h,ri.h-rj.l}; double m=max(fabs(df.l),fabs(df.h)),q=(df.l<=0&&df.h>=0)?0:min(fabs(df.l),fabs(df.h)); I sq={q*q-E,m*m+E};
  double w=2*PI*d/k; I a={fj.l-fi.h+w-E,fj.h-fi.l+w+E}; I c=cs(a); I o={1-c.h,1-c.l}; o.l=max(o.l,0.0); I r=mul(ri,rj); r=mul(r,o); return {sq.l+2*r.l-E,sq.h+2*r.h+E};}
// greedy/backtracking search for n points whose distance intervals are pairwise disjoint
template<class Dd,class Sep> bool rb(vector<int>&c,int from,vector<pair<int,int>>&used,const Dd&D,const Sep&sep){ if((int)c.size()==n)return true;
  for(int a=from;a<t*k;a++){ if(c.empty()&&a%k)continue; size_t u0=used.size(); bool g=true; for(int b:c){ pair<int,int> e(b,a); for(auto&x:used)if(!sep(D(x),D(e))){g=false;break;} if(!g)break; used.push_back(e);} if(g){c.push_back(a); if(rb(c,a+1,used,D,sep))return true; c.pop_back();} used.resize(u0);} return false;}
struct B{double l[6],h[6];};
// ---- five pentagons on common axes: rings = nonzero reals x_1<..<x_5 (sign = twist).  The five gaps of {0,x_1..x_5} are all > 0; sort them by size: 1, t0, t0t1, t0t1t2, t0t1t2t3, 0<t<=1.
// Exact polynomials over Z[g] (g golden), exact division by monomials (all t>0), range = P+(lo)-P-(hi) .. P+(hi)-P-(lo); no Taylor expansion, no floating zero test.
typedef array<int,4> Ex; struct Zg{long a,b; double v()const{return a+b*1.6180339887498948482;}}; typedef map<Ex,Zg> Pl;
Pl pa(const Pl&x,const Pl&y,long s=1){Pl r=x;for(auto&m:y){Zg&z=r[m.first];z.a+=s*m.second.a;z.b+=s*m.second.b;if(!z.a&&!z.b)r.erase(m.first);}return r;}
Pl pm(const Pl&x,const Pl&y){Pl r;for(auto&m:x)for(auto&q:y){Ex e;for(int i=0;i<4;i++)e[i]=m.first[i]+q.first[i];long a=m.second.a,b=m.second.b,c=q.second.a,d=q.second.b;Zg&z=r[e];z.a+=a*c+b*d;z.b+=a*d+b*c+b*d;}for(auto i=r.begin();i!=r.end();)if(!i->second.a&&!i->second.b)i=r.erase(i);else ++i;return r;}
Pl pc(long a,long b=0){Pl r;if(a||b)r[Ex{}]={a,b};return r;} Pl pv(int i){Pl r;Ex e{};e[i]=1;r[e]={1,0};return r;}
struct Fl{vector<pair<Ex,double>> c; bool zero=true;}; struct A5{ vector<array<int,10>> W; long nb=0,left=0;
  static int sym(int i,int j,int d){ d=min(d,5-d); if(i==j)return 30+5*(d-1)+i; if(i>j)swap(i,j); int p=0; for(int a=0;a<5;a++)for(int b=a+1;b<5;b++,p++)if(a==i&&b==j)return 3*p+d; return -1;}
  A5(){ set<array<int,10>> S; for(int q=0;q<3125;q++)for(int ex=-1;ex<25;ex++){ vector<pair<int,int>> p; int z=q; for(int i=0;i<5;i++,z/=5)p.push_back({i,z%5}); // one point from each ring; or ring ex/5 twice and one other ring left out
      if(ex>=0){ int r=ex/5; for(int o=0;o<5;o++)if(o!=r){auto u=p;u.erase(u.begin()+o);u.push_back({r,ex%5});put(S,u);} } else put(S,p);} W.assign(S.begin(),S.end()); }
  void put(set<array<int,10>>&S,const vector<pair<int,int>>&p){array<int,10> w;int c=0;for(int a=0;a<5;a++)for(int b=0;b<a;b++){if(p[a]==p[b])return;w[c++]=sym(p[a].first,p[b].first,((p[a].second-p[b].second)%5+5)%5);}sort(w.begin(),w.end());for(int i=1;i<10;i++)if(w[i]==w[i-1])return;S.insert(w);}
  // positive: bit i set = variable i is known to be > 0 for honest sets; hole: boxes to be skipped
  bool run(const vector<Pl>&x,vector<array<double,2>> box,int positive,const function<bool(const array<double,4>&,const array<double,4>&)>&hole,double hm){
    vector<Pl> s(40); for(int i=0;i<5;i++)for(int j=i;j<5;j++)for(int d=(i==j);d<3;d++){Pl c=d==0?pc(2):d==1?pc(-1,1):pc(0,-1); s[sym(i,j,d)]=pa(pa(pm(x[i],x[i]),pm(x[j],x[j])),pm(c,pm(x[i],x[j])),-1);}
    static vector<array<int,2>> pr; vector<Fl> D(1600); for(int i=0;i<40;i++)for(int j=0;j<i;j++){Pl d=pa(s[i],s[j],-1); Fl f; if(!d.empty()){f.zero=false;Ex m=d.begin()->first;for(auto&q:d)for(int z=0;z<4;z++)m[z]=min(m[z],q.first[z]);for(int z=0;z<4;z++)if(!(positive>>z&1))m[z]=0;for(auto&q:d){Ex e;for(int z=0;z<4;z++)e[z]=q.first[z]-m[z];f.c.push_back({e,q.second.v()});}} D[i*40+j]=f;}
    typedef pair<array<double,4>,array<double,4>> Bx; vector<Bx> st; Bx b; for(int i=0;i<4;i++){b.first[i]=box[i][0];b.second[i]=box[i][1];} st.push_back(b); list<int> rec; long l0=left; vector<signed char> mem(1600);
    while(!st.empty()){ b=st.back();st.pop_back(); if(hole(b.first,b.second))continue; if(++nb>20000000)return false; fill(mem.begin(),mem.end(),-1);
      double pl[4][10],ph[4][10];for(int i=0;i<4;i++){pl[i][0]=ph[i][0]=1;for(int e=1;e<10;e++){pl[i][e]=pl[i][e-1]*b.first[i];ph[i][e]=ph[i][e-1]*b.second[i];}}
      auto sep=[&](int i,int j){ int id=i*40+j; if(mem[id]>=0)return (bool)mem[id]; const Fl&f=D[id]; if(f.zero)return (bool)(mem[id]=0); double lo=0,hi=0; for(auto&t:f.c){double a=fabs(t.second),c=a;for(int z=0;z<4;z++){if(t.first[z]>9){fprintf(stderr,"degree");exit(1);}a*=pl[z][t.first[z]];c*=ph[z][t.first[z]];} if(t.second>0){lo+=a;hi+=c;}else{lo-=c;hi-=a;}} return (bool)(mem[id]=(lo>1e-12||hi<-1e-12)); };
      auto ok=[&](int w){for(int i=0;i<10;i++)for(int j=0;j<i;j++)if(!sep(W[w][i],W[w][j]))return false;return true;};
      bool g=false; for(auto i=rec.begin();i!=rec.end();++i)if(ok(*i)){g=true;rec.splice(rec.begin(),rec,i);break;} if(!g)for(size_t w=0;w<W.size();w++)if(ok(w)){g=true;rec.push_front(w);if(rec.size()>40)rec.pop_back();break;}
      if(g)continue; int m=0;for(int i=1;i<4;i++)if(b.second[i]-b.first[i]>b.second[m]-b.first[m])m=i; if(b.second[m]-b.first[m]<hm){if(left++-l0<2)printf("   left near %.5f %.5f %.5f %.5f\n",b.first[0],b.first[1],b.first[2],b.first[3]);continue;}
      double md=(b.first[m]+b.second[m])/2; Bx q=b;q.second[m]=md;st.push_back(q);q=b;q.first[m]=md;st.push_back(q); } return left==l0; } };
Pl subst(const Pl&x,const vector<Pl>&v){Pl r;for(auto&m:x){Pl t;t[Ex{}]=m.second;for(int i=0;i<4;i++)for(int e=0;e<m.first[i];e++)t=pm(t,v[i]);r=pa(r,t);}return r;}
int axis5(){ A5 A; printf("check axis5: rainbow types %zu\n",A.W.size()); const double DL=.03,g1=.6180339887498949; int badc=0,nch=0,nbl=0; typedef array<double,4> V4;
  // the two limit points t=(1,1/g,1,0) and (1,0,1,0): two 10-gons and a pentagon shrinking to O.  Skipped within DL and blown up: t = P + s*w, one |w|=1
  for(int z=0;z<3;z++){ int p[5]={0,1,2,3,4}; do{ vector<Pl> gap(5); Pl m=pc(1); for(int r=0;r<5;r++){gap[p[r]]=m; if(r<4)m=pm(m,pv(r));} vector<Pl> x; for(int j=0;j<6;j++){Pl s;if(j<z)for(int i=j;i<z;i++)s=pa(s,gap[i],-1);else for(int i=z;i<j;i++)s=pa(s,gap[i]);if(j!=z)x.push_back(s);}
      auto h2=[&](const V4&l,const V4&h){ if(l[0]<1-DL||l[2]<1-DL||h[3]>DL)return false; return h[1]<=DL||(l[1]>=g1-DL&&h[1]<=g1+DL);}; badc+=!A.run(x,{{0,1},{0,1},{0,1},{0,1}},15,h2,1e-3); nch++;
      bool need=!A5(A).run(x,{{1-DL,1},{g1-DL,g1+DL},{1-DL,1},{0,DL}},15,[](const V4&,const V4&){return false;},2e-3)||!A5(A).run(x,{{1-DL,1},{0,DL},{1-DL,1},{0,DL}},15,[](const V4&,const V4&){return false;},2e-3); 
      if(need){ nbl++; for(int P=0;P<2;P++)for(int i=0;i<4;i++)for(int sg=0;sg<2;sg++){ if(P==1&&sg)continue; // sg = sign of t1-1/g
          vector<Pl> v(4); for(int j=0;j<4;j++){Pl d=pv(i); if(j!=i)d=pm(d,pv(j)); int s=(j==0||j==2||(j==1&&P==0&&sg))?-1:1; v[j]=pa(j==0||j==2?pc(1):(j==1&&P==0)?pc(-1,1):Pl(),d,s);} vector<Pl> y; for(auto&q:x)y.push_back(subst(q,v));
          vector<array<double,2>> bx(4,{0,1}); bx[i]={0,DL}; badc+=!A.run(y,bx,(1<<i)|8|(P==1?2:0),[](const V4&,const V4&){return false;},1e-3); } }
    }while(next_permutation(p,p+5)); }
  printf("check axis5: %d charts, %d with blow-ups, boxes %ld, LEFT %ld, not closed %d\n",nch,nbl,A.nb,A.left,badc); return badc||nch!=360; }
// ---- pentagons not all on common axes, bulk: log radii 0=s_0<=s_1<=..<=R, plain intervals of the distances.  type "31": three rings on common axes (angle 0 or 36), one at angle p in [0,36];
// type "111": three rings at angles 0, p in [0,36], q in [-36,36].  Skipped: two rings closer than hole*(larger radius); two rings of different axes with twist (mod 36) certainly < am degrees.
int pent(const string&ty,double hm,double R,double hole,double am,const char*lst){ n=5;k=5;bool b31=ty=="31";t=b31?4:3;int nv=b31?4:4,ns=t-1; long nb=0,left=0,far=0; vector<vector<complex<double>>> Ls; if(lst){ifstream f(lst);string l;while(getline(f,l)){stringstream ss(l);double r,a;vector<complex<double>> v;while(ss>>r>>a)v.push_back(polar(r,a));if(v.size())Ls.push_back(v);}} vector<int> hit(Ls.size());
  double D=PI/180; for(int yr=0;yr<(b31?4:1);yr++)for(int sg=0;sg<(b31?4:1);sg++){ vector<double> base(t,0.);vector<int> var(t,-1); if(b31){int c=0;bool first=true;for(int i=0;i<t;i++){if(i==yr){var[i]=3;continue;} if(first){first=false;continue;} base[i]=(sg>>c&1)?36*D:0;c++;}}else{var[1]=2;var[2]=3;}
    struct X4{double l[4],h[4];}; X4 b; for(int i=0;i<ns;i++){b.l[i]=0;b.h[i]=R;} if(b31){b.l[3]=0;b.h[3]=36*D+1e-9;}else{b.l[2]=0;b.h[2]=36*D+1e-9;b.l[3]=-36*D-1e-9;b.h[3]=36*D+1e-9;} vector<X4> st{b}; vector<vector<int>> rec;
    while(!st.empty()){ b=st.back();st.pop_back(); auto S=[&](int i){return i?mk(b.l[i-1],b.h[i-1]):mk(0,0);}; auto An=[&](int i){return var[i]<0?mk(base[i],base[i]):mk(b.l[var[i]]+base[i],b.h[var[i]]+base[i]);}; bool sk=false; for(int i=1;i+1<t;i++)if(S(i).l>S(i+1).h)sk=true;
      for(int i=0;i<t&&!sk;i++)for(int j=0;j<i&&!sk;j++){ if(b31&&i!=yr&&j!=yr)continue; I x=An(i),y=An(j); double lo=x.l-y.h,hi=x.h-y.l; for(int z=-3;z<=3;z++)if(lo>z*36*D-am*D&&hi<z*36*D+am*D)sk=true; } if(sk)continue;
      vector<I> T(t*t*k); for(int i=0;i<t&&!sk;i++)for(int j=0;j<t;j++)for(int d=0;d<k;d++){ I z; if(i==j){ I r=ex(mk(-2*S(i).h,-2*S(i).l)); double c=2-2*cos(2*PI*d/k); z={r.l*c-E,r.h*c+E}; if(d==0)z={0,0}; } else z=dist2(S(i),An(i),S(j),An(j),d); T[(i*t+j)*k+d]=z; if(i<j&&z.h<hole*hole*exp(-2*S(i).h))sk=true; }
      if(sk)continue; if(++nb>30000000){puts("too many boxes");return 1;}
      auto DD=[&](pair<int,int> e){int i=e.first/k,j=e.second/k;return T[(i*t+j)*k+((e.second-e.first)%k+k)%k];}; auto sep=[&](I x,I y){return x.h<y.l||y.h<x.l;};
      bool g=false; for(size_t q=0;q<rec.size()&&!g;q++){ I v[10];int c=0; for(int a=0;a<n;a++)for(int d=0;d<a;d++)v[c++]=DD({rec[q][d],rec[q][a]}); g=true; for(int x=0;x<10&&g;x++)for(int y=0;y<x;y++)if(!sep(v[x],v[y])){g=false;break;} if(g&&q)swap(rec[q],rec[q/2]); }
      if(!g){ vector<int> c; vector<pair<int,int>> u; g=rb(c,0,u,DD,sep); if(g){rec.insert(rec.begin(),c); if(rec.size()>80)rec.pop_back();} } if(g)continue;
      int m=0;for(int i=1;i<nv;i++)if(b.h[i]-b.l[i]>b.h[m]-b.l[m])m=i; if(b.h[m]-b.l[m]<2*hm){ left++; vector<complex<double>> z; for(int i=0;i<t;i++)z.push_back(polar(exp(-(S(i).l+S(i).h)/2),(An(i).l+An(i).h)/2)); bool f=false; 
        for(size_t q=0;q<Ls.size();q++)for(int cj=0;cj<2;cj++){ vector<int> p{0,1,2}; do{ complex<double> w=(cj?conj(Ls[q][p[0]]):Ls[q][p[0]])/z[0]; w*=1/abs(w)*abs(w); bool ok=true; for(int i=1;i<3;i++){complex<double> y=(cj?conj(Ls[q][p[i]]):Ls[q][p[i]])/w;double e=9;for(int d=0;d<5;d++)e=min(e,abs(y-z[i]*polar(1.,2*PI*d/5)));if(e>max(12*hm,.003))ok=false;} if(ok){f=true;hit[q]++;} }while(next_permutation(p.begin(),p.end())); }
        if(!f&&far++<8){printf("   left, not in the list:");for(auto&y:z)printf(" %.4f@%.2f",abs(y),arg(y)/D);puts("");} continue; }
      X4 q=b;double md=(b.l[m]+b.h[m])/2;q.h[m]=md;st.push_back(q);q=b;q.l[m]=md;st.push_back(q); } }
  int un=0; for(size_t q=0;q<Ls.size();q++)if(!hit[q]){un++;printf("   listed shape %zu not seen\n",q+1);} printf("check k5 %s: boxes %ld, left %ld, not near a listed shape %ld, listed shapes %zu, not seen %d\n",ty.c_str(),nb,left,far,Ls.size(),un); return far||un; }
int main(int ac,char**av){ if(string(av[1])=="axis5")return axis5(); if(string(av[1])=="k5")return pent(av[2],atof(av[3]),atof(av[4]),atof(av[5]),atof(av[6]),ac>7?av[7]:0);
 n=atoi(av[2]);k=atoi(av[3]);
 if(string(av[1])=="box"){ t=atoi(av[4]);double hm=atof(av[5]),R=atof(av[6]),hole=atof(av[7]);int p=2*(t-1); B b; for(int i=0;i<t-1;i++){b.l[2*i]=0;b.h[2*i]=R;b.l[2*i+1]=-PI/k-1e-9;b.h[2*i+1]=PI/k+1e-9;} vector<B> st{b}; long nb=0,left=0; vector<pair<B,int>> cl; vector<vector<int>> rec;
  while(!st.empty()){ b=st.back();st.pop_back(); auto S=[&](int r){return r?mk(b.l[2*r-2],b.h[2*r-2]):mk(0,0);}; auto Fi=[&](int r){return r?mk(b.l[2*r-1],b.h[2*r-1]):mk(0,0);};
   bool sk=false; for(int r=1;r+1<t;r++)if(S(r).l>S(r+1).h)sk=true; 
   vector<I> T(t*t*k); for(int i=0;i<t&&!sk;i++)for(int j=0;j<t;j++)for(int d=0;d<k;d++){ I z; if(i==j){ I r=ex(mk(-2*S(i).h,-2*S(i).l)); double c=2-2*cos(2*PI*d/k); z={r.l*c-E,r.h*c+E}; if(d==0)z={0,0}; } else z=dist2(S(i),Fi(i),S(j),Fi(j),d); T[(i*t+j)*k+d]=z; if(i<j&&z.h<hole*hole*exp(-2*S(i).h))sk=true; }
   if(sk)continue; nb++;
   auto D=[&](pair<int,int> e){int i=e.first/k,j=e.second/k;return T[(i*t+j)*k+((e.second-e.first)%k+k)%k];}; auto sep=[&](I x,I y){return x.h<y.l||y.h<x.l;};
   bool g=false; for(size_t q=0;q<rec.size()&&!g;q++){ vector<I> v; for(int a=0;a<n;a++)for(int c=0;c<a;c++)v.push_back(D({rec[q][c],rec[q][a]})); sort(v.begin(),v.end(),[](I x,I y){return x.l<y.l;}); g=true; for(size_t z=1;z<v.size();z++)if(v[z].l<=v[z-1].h){g=false;break;} if(g&&q)swap(rec[q],rec[q/2]); }
   if(!g){ vector<int> c; vector<pair<int,int>> u; g=rb(c,0,u,D,sep); if(g){rec.insert(rec.begin(),c); if(rec.size()>60)rec.pop_back();} }
   if(g)continue; int m=0;for(int i=1;i<p;i++)if(b.h[i]-b.l[i]>b.h[m]-b.l[m])m=i; if(b.h[m]-b.l[m]<2*hm){ left++; bool f=false; for(auto&c:cl){double d=0;for(int i=0;i<p;i++)d=max(d,fabs(c.first.l[i]-b.l[i])); if(d<40*hm){f=true;c.second++;break;}} if(!f&&cl.size()<3000)cl.push_back({b,1}); continue; }
   B q=b; double md=(b.l[m]+b.h[m])/2; q.h[m]=md; st.push_back(q); q=b; q.l[m]=md; st.push_back(q); }
  if(ac>8){ofstream f(av[8]);f.precision(12);for(auto&c:cl){f<<"1 0";for(int i=0;i<t-1;i++)f<<" "<<exp(-c.first.l[2*i])<<" "<<c.first.l[2*i+1];f<<"\n";}}
  printf("check box n=%d k=%d t=%d: boxes %ld LEFT %ld clusters %zu (ratio, angle in deg)\n",n,k,t,nb,left,cl.size()); int z=0; for(auto&c:cl){ if(z++>=40)break; for(int i=0;i<t-1;i++)printf("  %.5f @%.3f",exp(-c.first.l[2*i]),c.first.l[2*i+1]*180/PI); printf("  (%d)\n",c.second);} }
 else { long N=atol(av[4]); mt19937_64 g(atoi(av[5])); uniform_real_distribution<double> U(0,1); t=ac>6?atoi(av[6]):3; long bad=0; F wr[64],wi[64]; for(int d=0;d<k;d++){F a=2*M_PIq*d/k;wr[d]=cosq(a);wi[d]=sinq(a);} 
  auto tiny=[&](){return pow(10.0,-6*U(g));}; auto ang=[&]()->F{ double u=U(g); if(u<.5)return 2*PI*U(g); F a=M_PIq/k*floor(2*k*U(g)); return u<.7?a:a+(U(g)<.5?1:-1)*tiny(); };
  for(long it=0;it<N;it++){ F X[6],Y[6]; X[0]=1;Y[0]=0; 
   for(int r=1;r<t;r++){ int ty=int(4*U(g)),s=int(r*U(g)); F a=ang(); double e=tiny(); if(ty==0){F m=e;X[r]=m*cosq(a);Y[r]=m*sinq(a);} else if(ty==1){ X[r]=X[s]+F(e)*cosq(a)*hypotq(X[s],Y[s]);Y[r]=Y[s]+F(e)*sinq(a)*hypotq(X[s],Y[s]);} else if(ty==2){ F m=hypotq(X[s],Y[s])*(1+(U(g)<.5?-1:1)*F(e)*(U(g)<.3?0:1)); X[r]=m*cosq(a);Y[r]=m*sinq(a);} else {F m=U(g);X[r]=m*cosq(a);Y[r]=m*sinq(a);} }
   vector<F> T(t*t*k); bool co=false; for(int i=0;i<t;i++)for(int j=0;j<t;j++)for(int d=0;d<k;d++){F x=X[i]-(X[j]*wr[d]-Y[j]*wi[d]),y=Y[i]-(X[j]*wi[d]+Y[j]*wr[d]);T[(i*t+j)*k+d]=x*x+y*y; if(i!=j&&x*x+y*y<1e-28Q)co=true;} if(co)continue;
   auto D=[&](pair<int,int> e){int i=e.first/k,j=e.second/k;return T[(i*t+j)*k+((e.second-e.first)%k+k)%k];}; auto sep=[&](F x,F y){return fabsq(x-y)>1e-31Q+1e-28Q*(x+y);};
   vector<int> c; vector<pair<int,int>> u; if(!rb(c,0,u,D,sep)){ if(bad++<8)printf("   no rainbow: B=(%.9g,%.9g) C=(%.9g,%.9g)\n",(double)X[1],(double)Y[1],(double)X[2],(double)Y[2]); } }
  printf("check rnd n=%d k=%d: %ld degenerate sets of %d rings, without rainbow %d-set: %ld\n",n,k,N,t,n,bad); } }

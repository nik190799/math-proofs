// Second search for k = 5, in radii and angles (no code shared with k5.py and box.cpp): 5-free triples 1, B, C of concentric regular pentagons, no two on common axes.
//  tri hleaf am sep rmin [LIST]   radii 1>=|B|,|C|>=rmin, |B|>=|C|, classes (angle mod 36) >= am degrees apart, rings >= sep apart.
//  1. branch and bound in polar coordinates: difference of two squared distances = value + gradient*h + bounded second order.
//  2. in every box left (half-width<hleaf) active-set Gauss-Newton: take a 5-set still rainbow, force one of its smallest gaps to 0, repeat; a hit has NO rainbow 5-set at 1e-9.
//  LIST replaced by the word B or A: four rings, three of them on common axes / five rings on common axes; same branch and bound, only 'left' is printed.
//  tri N 0 0 0 LIST 1 C : N Newton runs from random starts with multi-scale gaps (rings, radii, classes close: 1e-4..1); good triples not in LIST are printed.
//  3. hits are compared with LIST (shapes "r a r a r a").
#include <bits/stdc++.h>
using namespace std; typedef complex<double> C; const double PI=acos(-1.),D=PI/180; 
struct T4{double v,g[4],q;}; int id[25][25],NR=3; int rp[5]={-1,0,2},fp[5]={-1,1,3}; double f0[5]={}; double am,sepm,rmin_;
int NT=1; int S=0; struct Sy{int i,j,d;}; vector<Sy> sy;
void init(){ map<array<int,3>,int> m; for(int a=0;a<5*NR;a++)for(int b=0;b<5*NR;b++){ if(a==b){id[a][b]=-1;continue;} int i=a/5,j=b/5,d=((b-a)%5+5)%5; if(i>j){swap(i,j);d=(5-d)%5;} if(i==j)d=min(d,5-d); array<int,3> k{i,j,d}; if(!m.count(k)){m[k]=S++;sy.push_back({i,j,d});} id[a][b]=m[k]; } }
// x = r1,f1,r2,f2
void ev(const double*x,const double*h,vector<T4>&o){ double r[5],f[5],hr[5],hf[5]; for(int i=0;i<NR;i++){r[i]=rp[i]<0?1:x[rp[i]];hr[i]=rp[i]<0?0:h[rp[i]];f[i]=f0[i]+(fp[i]<0?0:x[fp[i]]);hf[i]=fp[i]<0?0:h[fp[i]];} o.assign(S,{});
  for(int s=0;s<S;s++){ auto [i,j,d]=sy[s]; T4 t{}; if(i==j){double c=2-2*cos(72*D*d); t.v=c*r[i]*r[i]; if(rp[i]>=0)t.g[rp[i]]=2*c*r[i]; t.q=c*hr[i]*hr[i];}
   else { double a=f[j]-f[i]+72*D*d,c=cos(a),n=sin(a); t.v=r[i]*r[i]+r[j]*r[j]-2*r[i]*r[j]*c; if(rp[i]>=0)t.g[rp[i]]+=2*r[i]-2*r[j]*c; if(fp[i]>=0)t.g[fp[i]]-=2*r[i]*r[j]*n; if(rp[j]>=0)t.g[rp[j]]+=2*r[j]-2*r[i]*c; if(fp[j]>=0)t.g[fp[j]]+=2*r[i]*r[j]*n;
     double A=r[i]+hr[i],B=r[j]+hr[j],e=hf[i]+hf[j]; t.q=(hr[i]+hr[j])*(hr[i]+hr[j])+2*e*(hr[i]*B+hr[j]*A)+A*B*e*e; } o[s]=t; } }
typedef unsigned long long U; vector<U> co; int ch[5];
bool dfs(int d,int from,U al){ if(d==5)return true; for(int a=from;a<5*NR;a++){ if(!d&&a%5)continue; U z=al;bool g=true; for(int j=0;j<d;j++){int s=id[ch[j]][a]; if(!(z>>s&1)){g=false;break;} z&=co[s];} if(g){ch[d]=a;if(dfs(d+1,a+1,z))return true;} } return false; }
bool val(const array<int,5>&w){ U z=~0ull; for(int a=0;a<5;a++)for(int b=0;b<a;b++){int s=id[w[a]][w[b]]; if(!(z>>s&1))return false; z&=co[s];} return true; }
double md(C a,C b){double e=9;for(int i=0;i<5;i++)e=min(e,abs(a-b*polar(1.,72*D*i)));return e;}
bool rb(const vector<T4>&t,double tol){ for(int i=0;i<S;i++){co[i]=0;for(int j=0;j<S;j++)if(fabs(t[i].v-t[j].v)>tol)co[i]|=1ull<<j;} return dfs(0,0,~0ull); }
mt19937 rg(3);
bool newton(double*x){ double z[4]={}; vector<T4> t; vector<array<int,2>> eq; for(int it=0;it<9;it++){ ev(x,z,t); if(!rb(t,1e-9))return true; double lv=0; for(double l=.02;l>1e-9;l/=1.6)if(rb(t,l)){lv=l;break;} if(!lv)rb(t,1e-9);
    vector<pair<double,array<int,2>>> g; vector<int> s; for(int a=0;a<5;a++)for(int b=0;b<a;b++)s.push_back(id[ch[a]][ch[b]]); for(int a=0;a<10;a++)for(int b=0;b<a;b++)g.push_back({fabs(t[s[a]].v-t[s[b]].v),{s[a],s[b]}}); sort(g.begin(),g.end()); eq.push_back(g[rg()%3].second);
    for(int k=0;k<12;k++){ ev(x,z,t); double M[4][5]={}; for(auto&e:eq){double r=t[e[0]].v-t[e[1]].v,q[4];for(int i=0;i<4;i++)q[i]=t[e[0]].g[i]-t[e[1]].g[i];for(int i=0;i<4;i++){for(int j=0;j<4;j++)M[i][j]+=q[i]*q[j];M[i][4]-=q[i]*r;}} for(int i=0;i<4;i++)M[i][i]+=1e-13;
      for(int i=0;i<4;i++){int p=i;for(int j=i;j<4;j++)if(fabs(M[j][i])>fabs(M[p][i]))p=j;swap(M[i],M[p]);for(int j=0;j<4;j++)if(j!=i){double c=M[j][i]/M[i][i];for(int l=i;l<5;l++)M[j][l]-=c*M[i][l];}} double st=0;for(int i=0;i<4;i++){double s=M[i][4]/M[i][i];st=max(st,fabs(s));} if(st>.05)return false; for(int i=0;i<4;i++)x[i]+=M[i][4]/M[i][i]; if(st<1e-15)break; }
    if(min(x[0],x[2])<.01)return false; } return false; }
struct B4{double x[4],h[4];}; 
int fam(bool b31,double hl){ NR=b31?4:5; long nb=0,left=0; double m=(1+rmin_)/2,h=(1-rmin_)/2; int cases=0;
 for(int lg=0;lg<(b31?2:1);lg++)for(int sg=0;sg<(b31?4:16);sg++){ cases++; for(int i=0;i<5;i++){rp[i]=fp[i]=-1;f0[i]=0;} int y=-1; 
  if(b31){ y=3; if(!lg){rp[1]=0;rp[2]=1;rp[3]=2;}else{rp[0]=0;rp[1]=1;rp[2]=2;} fp[3]=3; f0[1]=(sg&1)*36*D;f0[2]=(sg>>1)*36*D; } else for(int i=1;i<5;i++){rp[i]=i-1;f0[i]=(sg>>(i-1)&1)*36*D;}
  S=0;sy.clear();init();co.assign(S,0); B4 b; for(int i=0;i<4;i++){b.x[i]=m;b.h[i]=h;} if(b31){b.x[3]=18*D;b.h[3]=18*D;} vector<B4> st{b}; vector<T4> t; list<array<int,5>> rec;
  while(!st.empty()){ b=st.back();st.pop_back(); bool sk=false; auto lt=[&](int i,int j){if(b.x[i]+b.h[i]<b.x[j]-b.h[j])sk=true;}; if(b31){ if(!lg)lt(0,1);else{lt(0,1);lt(1,2);} if(b.x[3]+b.h[3]<am||b.x[3]-b.h[3]>36*D-am)sk=true; } else {lt(0,1);lt(1,2);lt(2,3);} if(sk)continue;
   if(++nb>300000000){puts("too many");return 1;} ev(b.x,b.h,t); for(int s=0;s<S&&!sk;s++)if(sy[s].i!=sy[s].j){double u=t[s].v+t[s].q,w=1;for(int k=0;k<4;k++)u+=fabs(t[s].g[k])*b.h[k]; if(u<sepm*sepm)sk=true;} if(sk)continue;
   for(int i=0;i<S;i++)co[i]=0; for(int i=0;i<S;i++)for(int j=0;j<i;j++){double r=t[i].q+t[j].q+1e-12;for(int k=0;k<4;k++)r+=fabs(t[i].g[k]-t[j].g[k])*b.h[k]; if(fabs(t[i].v-t[j].v)>r){co[i]|=1ull<<j;co[j]|=1ull<<i;}}
   bool g=false; for(auto i=rec.begin();i!=rec.end();++i)if(val(*i)){g=true;rec.splice(rec.begin(),rec,i);break;} if(!g&&dfs(0,0,~0ull)){g=true;rec.push_front({ch[0],ch[1],ch[2],ch[3],ch[4]});if(rec.size()>50)rec.pop_back();} if(g)continue;
   int k=0;for(int i=1;i<4;i++)if(b.h[i]>b.h[k])k=i; if(b.h[k]<hl){if(left++<5)printf("  left %d %d: %.5f %.5f %.5f %.5f\n",lg,sg,b.x[0],b.x[1],b.x[2],b31?b.x[3]/D:b.x[3]);continue;} B4 q=b;q.h[k]/=2;q.x[k]-=q.h[k];st.push_back(q);q.x[k]+=2*q.h[k];st.push_back(q); } }
 printf("type %s: %d cases, boxes %ld, left %ld\n",b31?"3+1":"5",cases,nb,left); return left>0; }
int main(int c,char**v){if(c>6)NT=atoi(v[6]); double hl=atof(v[1]);am=atof(v[2])*D;sepm=atof(v[3]);rmin_=atof(v[4]); if(c>5&&(v[5]==string("A")||v[5]==string("B")))return fam(v[5][0]=='B',hl); init();co.assign(S,0); vector<vector<C>> L; if(c>5){ifstream f(v[5]);string l;while(getline(f,l)){stringstream s(l);double r,a;vector<C> z;while(s>>r>>a)z.push_back(polar(r,a));L.push_back(z);}}
 if(c>7){ long N=atol(v[1]),hit=0,out=0,tiny=0; auto u=[&](){return rg()/4294967296.;}; auto lg=[&](){return pow(10.,-4*u());}; auto sg=[&](){return u()<.5?1.:-1.;};
  for(long q=0;q<N;q++){ double r[3]={1,0,0},f[3]={0,0,0}; for(int i=1;i<3;i++){int j=u()*i; double w=u(); r[i]=w<.3?u():w<.6?r[j]*(1+sg()*lg()*.9):r[j]*lg(); f[i]=u()<.4?72*D*u():f[j]+36*D*int(10*u())+sg()*36*D*lg(); f[i]=remainder(f[i],72*D);} double x[4]={r[1],f[1],r[2],f[2]}; if(!newton(x))continue; 
   C z[3]={1,polar(x[0],x[1]),polar(x[2],x[3])}; double M=max({1.,x[0],x[2]}),w=9; for(double a:{x[1],x[3],x[1]-x[3]})w=min(w,fabs(remainder(a,36*D))); if(w<2e-4||min(x[0],x[2])/M<1e-3||min({md(z[0],z[1]),md(z[0],z[2]),md(z[1],z[2])})<1e-3*M){tiny++;continue;} hit++; double b=9; for(auto&l:L){int p[3]={0,1,2}; do for(int cj=0;cj<2;cj++){C a=cj?conj(l[p[0]]):l[p[0]];double e=0;for(int i=1;i<3;i++)e=max(e,md(z[i],(cj?conj(l[p[i]]):l[p[i]])/a)/max(1.,M));b=min(b,e);}while(next_permutation(p,p+3));} if(b>1e-3&&out++<10)printf("  not in the list: %.9f @%.7f  %.9f @%.7f\n",x[0],x[1]/D,x[2],x[3]/D); }
  printf("corner starts %ld: good triples hit %ld, not in list %ld (not honest or too close to a limit to decide: %ld)\n",N,hit,out,tiny); return out>0; }
 struct B{double x[4],h[4];}; double m=(1+rmin_)/2,h=(1-rmin_)/2; vector<B> st,lf; 
 {B b{{m,18*D,m,0},{h,18*D,h,36*D}};st.push_back(b);} long nb=0; vector<T4> t; list<array<int,5>> rec;
 while(!st.empty()){ B b=st.back();st.pop_back(); if(b.x[2]-b.h[2]>b.x[0]+b.h[0])continue; bool sk=false; double f[3]={0,b.x[1],b.x[3]},hf[3]={0,b.h[1],b.h[3]}; for(int i=0;i<3;i++)for(int j=0;j<i;j++){double a=f[i]-f[j],q=remainder(a,36*D); if(fabs(q)+hf[i]+hf[j]<am)sk=true;}
  if(sk)continue; nb++; if(nb>400000000){puts("too many");return 1;} ev(b.x,b.h,t); 
  for(int s=0;s<S&&!sk;s++)if(sy[s].i!=sy[s].j){double u=t[s].v+t[s].q;for(int k=0;k<4;k++)u+=fabs(t[s].g[k])*b.h[k]; if(u<sepm*sepm)sk=true;} if(sk)continue;
  for(int i=0;i<S;i++)co[i]=0; for(int i=0;i<S;i++)for(int j=0;j<i;j++){double r=t[i].q+t[j].q+1e-12;for(int k=0;k<4;k++)r+=fabs(t[i].g[k]-t[j].g[k])*b.h[k]; if(fabs(t[i].v-t[j].v)>r){co[i]|=1ull<<j;co[j]|=1ull<<i;}}
  bool g=false; for(auto i=rec.begin();i!=rec.end();++i)if(val(*i)){g=true;rec.splice(rec.begin(),rec,i);break;} if(!g&&dfs(0,0,~0ull)){g=true;rec.push_front({ch[0],ch[1],ch[2],ch[3],ch[4]});if(rec.size()>50)rec.pop_back();} if(g)continue;
  int k=0;for(int i=1;i<4;i++)if(b.h[i]>b.h[k])k=i; if(b.h[k]<hl){lf.push_back(b);continue;} B q=b;q.h[k]/=2;q.x[k]-=q.h[k];st.push_back(q);q.x[k]+=2*q.h[k];st.push_back(q); }
 printf("boxes %ld, left %zu (half-width<%g)\n",nb,lf.size(),hl); fflush(stdout);
 vector<array<C,3>> H,dd; int dead=0; for(auto&b:lf){ bool f=false; int tr=lf.size()>20000?6:40; for(int q=0;q<(tr*NT);q++){ double x[4];for(int i=0;i<4;i++)x[i]=b.x[i]+b.h[i]*(rg()/2147483648.-1)*(q>0); if(!newton(x))continue; bool near=true; for(int i=0;i<4;i++)if(fabs(x[i]-b.x[i])>20*hl)near=false; if(!near)continue;
    array<C,3> z{C(1),polar(x[0],x[1]),polar(x[2],x[3])}; if(min({md(z[0],z[1]),md(z[0],z[2]),md(z[1],z[2])})<1e-3)continue; double w=9;for(double a:{x[1],x[3],x[1]-x[3]})w=min(w,fabs(remainder(a,36*D))); if(w<1e-4)continue; f=true; bool nw=true; for(auto&y:H)if((md(y[1],z[1])<1e-6&&md(y[2],z[2])<1e-6))nw=false; if(nw)H.push_back(z); } if(!f){dead++;dd.push_back({C(1),polar(b.x[0],b.x[1]),polar(b.x[2],b.x[3])});} }
 auto same=[&](const array<C,3>&z,const vector<C>&l){double best=9; int p[3]={0,1,2}; do for(int cj=0;cj<2;cj++){ C a=cj?conj(l[p[0]]):l[p[0]]; double e=0; for(int i=1;i<3;i++){C y=(cj?conj(l[p[i]]):l[p[i]])/a*z[0]; e=max(e,md(z[i],y));} best=min(best,e);} while(next_permutation(p,p+3)); return best;};
double df=0; if(L.size())for(auto&z:dd){double b=9;for(auto&l:L)b=min(b,same(z,l));df=max(df,b);}
 vector<vector<C>> sh; for(auto&z:H){bool nw=true;for(auto&l:sh)if(same(z,l)<1e-6)nw=false;if(nw)sh.push_back({z[0],z[1],z[2]});} vector<double> hit(L.size(),9); int out=0; double wm=0; for(auto&z:sh){double b=9;int k=-1;for(size_t i=0;i<L.size();i++){double e=same({z[0],z[1],z[2]},L[i]);if(e<b){b=e;k=i;}} if(b<1e-3){hit[k]=min(hit[k],b);wm=max(wm,b);}else{out++;printf("  good triple, NOT in the list: %.8f @%.6f  %.8f @%.6f (nearest %.4f)\n",abs(z[1]),arg(z[1])/D,abs(z[2]),arg(z[2])/D,b);} }
 int un=0;for(size_t i=0;i<L.size();i++)if(hit[i]>1){un++;printf("  listed, no good triple found near it: #%zu  %.6f @%.4f  %.6f @%.4f\n",i+1,abs(L[i][1]/L[i][0]),arg(L[i][1]/L[i][0])/D,abs(L[i][2]/L[i][0]),arg(L[i][2]/L[i][0])/D);}
 printf("exact good shapes found %zu, not in list %d; listed %zu, without a good triple %d, largest distance to the listed value %.1e; boxes without a hit %d, farthest of them from a listed shape %.4f\n",sh.size(),out,L.size(),un,wm,dead,df); }

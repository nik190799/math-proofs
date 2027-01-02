// t concentric regular k-gons {Z_r w^i}; Z_r=(X_r,Y_r) are polynomials in the variables a,b,c,d,e,f.  Subdivide a box of the variables; a box is
// discarded when some n points have all distances different on the WHOLE box (Taylor expansion at the centre, all terms bounded).
// Differences are first divided (exactly) by given factors which are nonzero for honest configurations; so boxes touching a degenerate limit can be discarded too.
// options: n k hmin  -v lo hi (one per variable)  -r "X;Y" (one per ring)  -f poly (factor)  -H "p;q;..:delta" (skip boxes where all |p|<=delta)
//          -c poly (skip boxes where poly<0)  -m maxboxes  -o file (dump the boxes left)  -s (sample: depth-first in random order)   numbers may contain C1,S1,.. = cos,sin(2pi j/k), T=tan(pi/k)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; const double PI=acos(-1.0);
typedef array<signed char,6> Mo; typedef map<Mo,double,greater<Mo>> Po; int n,k,t,p=0; double hmin;
bool small(double v){ double a=fabs(v); if(a<1e-10) return true; if(a<1e-6){fprintf(stderr,"zero test unclear %g\n",v);exit(1);} return false;}
void clean(Po&a){ for(auto i=a.begin();i!=a.end();) if(small(i->second)) i=a.erase(i); else ++i; }
Po add(const Po&a,const Po&b,double s=1){Po r=a; for(auto&x:b)r[x.first]+=s*x.second; clean(r); return r;}
Po mul(const Po&a,const Po&b){Po r; for(auto&x:a)for(auto&y:b){Mo m; for(int i=0;i<6;i++)m[i]=x.first[i]+y.first[i]; r[m]+=x.second*y.second;} clean(r); return r;}
Po cst(double c){Po r; if(c!=0)r[Mo{}]=c; return r;}
const char*S_; Po expr(); 
Po atom(){ if(*S_=='('){S_++;Po r=expr();S_++;return r;} if(*S_>='a'&&*S_<='f'){Mo m{};m[*S_-'a']=1;S_++;Po r;r[m]=1;return r;}
  if(*S_=='C'||*S_=='S'){bool c=*S_=='C';S_++;int j=strtol(S_,(char**)&S_,10);return cst(c?cos(2*PI*j/k):sin(2*PI*j/k));} if(*S_=='T'){S_++;return cst(tan(PI/k));}
  char*e; double v=strtod(S_,&e); if(e==S_){fprintf(stderr,"parse %s\n",S_);exit(1);} S_=e; return cst(v);}
Po term(){Po r=atom(); while(*S_=='*'){S_++;r=mul(r,atom());} return r;}
Po expr(){ double s=1; if(*S_=='-'){s=-1;S_++;} Po r=add(Po(),term(),s); while(*S_=='+'||*S_=='-'){s=*S_=='+'?1:-1;S_++;r=add(r,term(),s);} return r;}
Po parse(const string&s){S_=s.c_str();Po r=expr(); if(*S_){fprintf(stderr,"parse rest %s\n",S_);exit(1);} return r;}
bool divide(Po&a,const Po&f){ Po R=a,q; auto lf=f.begin(); while(!R.empty()){ auto l=R.begin(); Mo m; for(int i=0;i<6;i++){m[i]=l->first[i]-lf->first[i]; if(m[i]<0)return false;} double c=l->second/lf->second; q[m]+=c; Po o; o[m]=c; Mo lead=l->first; R=add(R,mul(o,f),-1); R.erase(lead);} a=q; return true;}
vector<Mo> mon; map<Mo,int> mi; int reg(const Mo&m){auto i=mi.find(m); if(i!=mi.end())return i->second; for(int j=0;j<6;j++)if(m[j]){Mo q=m;q[j]--;reg(q);} int z=mon.size(); mi[m]=z; mon.push_back(m); return z;}
struct Dn{vector<pair<int,double>> c;}; Dn dense(const Po&a){Dn d; for(auto&x:a)d.c.push_back({reg(x.first),x.second}); return d;}
struct Box{double c[6],h[6]; array<unsigned char,8> w;};
struct Sh{int to;int from;array<signed char,6> e;double bin;}; vector<Sh> sh; vector<double> hp,sv;
void setup(const Box&b){ static double pc[6][10],ph[6][10]; for(int i=0;i<p;i++){pc[i][0]=ph[i][0]=1;for(int j=1;j<10;j++){pc[i][j]=pc[i][j-1]*b.c[i];ph[i][j]=ph[i][j-1]*b.h[i];}}
  for(size_t m=0;m<mon.size();m++){double v=1;for(int i=0;i<p;i++)v*=ph[i][mon[m][i]];hp[m]=v;} for(size_t s=0;s<sh.size();s++){double v=sh[s].bin;for(int i=0;i<p;i++)v*=pc[i][sh[s].e[i]];sv[s]=v;} }
vector<vector<int>> shf; // shifts by 'from'
void range(const Dn&d,double&mid,double&rad){ static vector<double> T; T.assign(mon.size(),0); for(auto&x:d.c)for(int s:shf[x.first])T[sh[s].to]+=x.second*sv[s]; mid=T[0];rad=1e-11;for(size_t m=1;m<T.size();m++)rad+=fabs(T[m])*hp[m]; }
int P,NS; vector<vector<int>> id; vector<u64> co; vector<int> ring0;
int ch[8]; bool dfs(int d,int from,u64 al0){ if(d==n)return true; for(int a=from;a<P;a++){ if(d==0&&a%k)continue; u64 al=al0; bool g=true; for(int j=0;j<d;j++){int s=id[ch[j]][a]; if(!(al>>s&1)){g=false;break;} al&=co[s];} if(!g)continue; ch[d]=a; if(dfs(d+1,a+1,al))return true;} return false;}
template<class V> bool valid(const V&w){u64 al=~0ull; for(int a=0;a<n;a++)for(int b=0;b<a;b++){int s=id[w[a]][w[b]]; if(!(al>>s&1))return false; al&=co[s];} return true;}
int main(int ac,char**av){ n=atoi(av[1]);k=atoi(av[2]);hmin=atof(av[3]); vector<Po> X,Y,F,Cn; vector<double> lo,hi; struct Ho{vector<Dn> q;double d;}; vector<Ho> H; long mx=1e12; bool samp=false; const char*dump=0;
 for(int i=4;i<ac;i++){ string o=av[i]; if(o=="-v"){lo.push_back(atof(av[i+1]));hi.push_back(atof(av[i+2]));i+=2;} else if(o=="-r"){string s=av[++i];int q=s.find(';');X.push_back(parse(s.substr(0,q)));Y.push_back(parse(s.substr(q+1)));}
   else if(o=="-f")F.push_back(parse(av[++i])); else if(o=="-c")Cn.push_back(parse(av[++i])); else if(o=="-m")mx=atol(av[++i]); else if(o=="-s")samp=true; else if(o=="-o")dump=av[++i]; else if(o=="-H"){string s=av[++i];int q=s.find(':');Ho h;h.d=atof(s.c_str()+q+1);stringstream ss(s.substr(0,q));string u;while(getline(ss,u,';'))h.q.push_back(dense(parse(u)));H.push_back(h);} else {fprintf(stderr,"bad option %s\n",av[i]);return 1;} }
 p=lo.size(); t=X.size(); P=t*k; id.assign(P,vector<int>(P,-1)); vector<Po> sym;
 auto getsym=[&](const Po&q){ for(size_t i=0;i<sym.size();i++)if(add(sym[i],q,-1).empty())return (int)i; sym.push_back(q); return (int)sym.size()-1; };
 for(int r=0;r<t;r++)for(int s=0;s<=r;s++){ Po n2=add(add(mul(X[r],X[r]),mul(Y[r],Y[r])),add(mul(X[s],X[s]),mul(Y[s],Y[s]))); Po re=add(mul(X[r],X[s]),mul(Y[r],Y[s])), im=add(mul(Y[s],X[r]),mul(X[s],Y[r]),-1); // conj(Zr) Zs
   for(int d=0;d<k;d++){ if(r==s&&d==0)continue; double c=cos(2*PI*d/k),sn=sin(2*PI*d/k); Po q=add(n2,add(mul(re,cst(2*c)),mul(im,cst(2*sn)),-1),-1); int z=getsym(q); for(int i=0;i<k;i++){int a=r*k+i,b=s*k+(i+d)%k; id[a][b]=id[b][a]=z;} } }
 NS=sym.size(); if(NS>64){puts("too many symbols");return 1;}
 struct Pr{int i,j;Dn d;bool plain;vector<int> ex;}; vector<Pr> prs; vector<Dn> cn; for(auto&q:Cn)cn.push_back(dense(q)); for(auto&q:sym)dense(q);
 for(int i=0;i<NS;i++)for(int j=0;j<i;j++){ Po d=add(sym[i],sym[j],-1); bool pl=true,g=true; vector<int> ex(F.size(),0); while(g){g=false;for(size_t z=0;z<F.size();z++)if(d.size()&&divide(d,F[z])){g=true;pl=false;ex[z]++;}} prs.push_back({i,j,dense(d),pl,ex}); }
 { // AUDIT at 40 random points: symbols against the true distances (complex arithmetic, no polynomials), plain difference = quotient * product of the factors removed
   mt19937 g(7); auto ev=[&](const Po&q,const double*x){double v=0;for(auto&m:q){double u=m.second;for(int i=0;i<6;i++)for(int j=0;j<m.first[i];j++)u*=x[i];v+=u;}return v;}; auto evd=[&](const Dn&q,const double*x){double v=0;for(auto&m:q.c){double u=m.second;for(int i=0;i<6;i++)for(int j=0;j<mon[m.first][i];j++)u*=x[i];v+=u;}return v;};
   for(int it=0;it<40;it++){ double x[6]={};for(int i=0;i<p;i++)x[i]=lo[i]+(hi[i]-lo[i])*(g()/4294967296.0); vector<complex<double>> Z(P); for(int a=0;a<P;a++)Z[a]=complex<double>(ev(X[a/k],x),ev(Y[a/k],x))*polar(1.,2*PI*(a%k)/k);
     vector<double> sv_(NS); for(int a=0;a<P;a++)for(int b=0;b<a;b++){double v=ev(sym[id[a][b]],x);sv_[id[a][b]]=v;if(fabs(v-norm(Z[a]-Z[b]))>1e-11*(1+v)){fprintf(stderr,"AUDIT symbol");return 1;}}
     for(auto&q:prs){double d=sv_[q.i]-sv_[q.j],e=evd(q.d,x);for(size_t z=0;z<F.size();z++)for(int c=0;c<q.ex[z];c++)e*=ev(F[z],x); if(fabs(d-e)>1e-11*(1+fabs(d))){fprintf(stderr,"AUDIT difference");return 1;}} } }
 int M=mon.size(); shf.assign(M,{}); hp.assign(M,0); for(int a=0;a<M;a++)for(int b=0;b<M;b++){ bool g=true;double bin=1;Mo e{};for(int i=0;i<6;i++){int x=mon[a][i],y=mon[b][i]; if(y>x){g=false;break;} e[i]=x-y; for(int q=0;q<y;q++)bin=bin*(x-q)/(q+1);} if(g){shf[a].push_back(sh.size());sh.push_back({b,a,e,bin});} } sv.assign(sh.size(),0);
 vector<Box> st,L; Box b0{}; for(int i=0;i<p;i++){b0.c[i]=(lo[i]+hi[i])/2;b0.h[i]=(hi[i]-lo[i])/2;} for(int i=0;i<8;i++)b0.w[i]=i; st.push_back(b0);
 long nb=0,left=0,und=0; co.assign(NS,0); mt19937 rng(1); vector<double> ST(NS*M); double W0=1,done=0; for(int i=0;i<p;i++)W0*=b0.h[i]; list<array<unsigned char,8>> rec;
 while(!st.empty()&&nb<mx){ if(samp){swap(st[rng()%st.size()],st.back());} Box b=st.back();st.pop_back(); double vol=1;for(int i=0;i<p;i++)vol*=b.h[i]/b0.h[i]; setup(b); double m,r; bool skip=false;
   for(auto&q:cn){range(q,m,r); if(m+r<0){skip=true;break;}} if(!skip)for(auto&h:H){bool all=true;for(auto&q:h.q){range(q,m,r);if(fabs(m)+r>h.d){all=false;break;}} if(all){skip=true;break;}} if(skip){done+=vol;continue;}
   nb++; fill(co.begin(),co.end(),0ull); 
   for(auto&q:prs){ if(q.d.c.empty())continue; range(q.d,m,r); if(fabs(m)>r){co[q.i]|=1ull<<q.j;co[q.j]|=1ull<<q.i;} }
   bool g=valid(b.w); if(!g)for(auto i=rec.begin();i!=rec.end();++i)if(valid(*i)){b.w=*i;g=true;rec.splice(rec.begin(),rec,i);break;}
   if(!g&&dfs(0,0,~0ull)){g=true;for(int i=0;i<n;i++)b.w[i]=ch[i];rec.push_front(b.w);if(rec.size()>40)rec.pop_back();}
   if(g){done+=vol;continue;}
   int mm=0;for(int i=1;i<p;i++)if(b.h[i]>b.h[mm])mm=i; if(b.h[mm]<hmin){left++;L.push_back(b);continue;}
   Box q=b; q.h[mm]/=2; q.c[mm]=b.c[mm]-q.h[mm]; st.push_back(q); q.c[mm]=b.c[mm]+q.h[mm]; st.push_back(q); }
 printf("n=%d k=%d rings=%d symbols=%d: boxes %ld, LEFT %ld (half-width<%g), stack %zu, volume done %.6f\n",n,k,t,NS,nb,left,hmin,st.size(),done);
 if(dump){FILE*f=fopen(dump,"w");for(auto&b:L){for(int i=0;i<p;i++)fprintf(f,"%.17g ",b.c[i]);for(int i=0;i<p;i++)fprintf(f,"%.17g ",b.h[i]);fprintf(f,"\n");}fclose(f);}
 vector<pair<Box,int>> cl; for(auto&b:L){bool f=false; for(auto&c:cl){double d=0;for(int i=0;i<p;i++)d=max(d,fabs(c.first.c[i]-b.c[i])); if(d<30*hmin){f=true;c.second++;break;}} if(!f&&cl.size()<4000)cl.push_back({b,1});}
 int z=0; printf(" clusters %zu\n",cl.size()); for(auto&c:cl){ if(z++>=200)break; printf("   near"); for(int i=0;i<p;i++)printf(" %.5f",c.first.c[i]); printf("  (%d)\n",c.second);} }

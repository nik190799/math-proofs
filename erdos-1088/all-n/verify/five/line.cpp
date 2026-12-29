// Universal types of 5-free finite subsets of a line containing a rainbow R={0,2A,2B,2C}.
// All other points are among 30 further labels (midpoints and r_i +- (r_j-r_k)); relations kill sublattices of Z^3 (saturated).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<ll,3> V;
V operator+(V a,V b){return{a[0]+b[0],a[1]+b[1],a[2]+b[2]};} V operator-(V a,V b){return{a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
V neg(V a){return{-a[0],-a[1],-a[2]};} V X(V a,V b){return{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
V Z0={0,0,0}; V nrm(V a){ll g=__gcd(__gcd(llabs(a[0]),llabs(a[1])),llabs(a[2])); for(auto&x:a)x/=g; if(a<Z0)a=neg(a); return a;}
V av(V a){return a<Z0?neg(a):a;}
vector<V> lab; map<V,int> idx; int NL; vector<array<int,46>> pl; vector<array<V,3>> pm; // perms
struct St{int mode;V v;ll mask; bool operator<(const St&o)const{return tie(mode,v,mask)<tie(o.mode,o.v,o.mask);}};
V img(const St&s,V p){ if(s.mode==0)return p; if(s.mode==1)return X(p,s.v); return V{p[0]*s.v[0]+p[1]*s.v[1]+p[2]*s.v[2],0,0};}
void images(const St&s,vector<V>&I,vector<int>&rep){I.resize(NL);rep.resize(NL);map<V,int>m;for(int i=0;i<NL;i++){I[i]=img(s,lab[i]);auto it=m.emplace(I[i],i);rep[i]=it.first->second;}}
St canon(const St&s){St best;bool f=1;for(size_t k=0;k<pl.size();k++){St t;t.mode=s.mode;
  if(s.mode==0)t.v=Z0;else if(s.mode==1){V w=Z0;for(int j=0;j<3;j++)for(int c=0;c<3;c++)w[c]+=s.v[j]*pm[k][j][c];t.v=nrm(w);}
  else{ // n'(M e_j)=n(e_j): n' given by inverse perm; find by evaluating: n'_c = n(M^{-1}e_c); use inverse index
    t.v=Z0; }
  if(s.mode==2){ // new functional n' with n'(M x)=n(x): labels image: label pl[k][i] has value n(lab i) - const; get from r-points
    // the perm map x-> M x + shift ; r_i -> r_{p(i)}
    ll val[4];for(int i=0;i<4;i++){V q=lab[i];val[pl[k][i]]=q[0]*s.v[0]+q[1]*s.v[1]+q[2]*s.v[2];}
    t.v=nrm(V{val[1]-val[0],val[2]-val[0],val[3]-val[0]}); }
  ll m=0;vector<V>I;vector<int>rep;images(t,I,rep);for(int i=0;i<NL;i++)if(s.mask>>i&1)m|=1LL<<rep[pl[k][i]];t.mask=m;
  if(f||t<best)best=t,f=0;}return best;}
bool Rok(const vector<V>&I){V d[6];int c=0;for(int i=0;i<4;i++)for(int j=0;j<i;j++)d[c++]=av(I[i]-I[j]);for(int i=0;i<6;i++){if(d[i]==Z0)return 0;for(int j=0;j<i;j++)if(d[i]==d[j])return 0;}return 1;}
// resolve: state may contain rainbow 5-sets; branch.
void resolve(St s,set<St>&out,set<St>&seen){
  if(!seen.insert(s).second)return;
  vector<V>I;vector<int>rep;images(s,I,rep);if(!Rok(I))return;
  vector<int>P;for(int i=0;i<NL;i++)if(s.mask>>i&1)P.push_back(i);int n=P.size();
  {set<V>t;for(int i:P)t.insert(I[i]);if((int)t.size()<n)return;}
  int a[5];
  for(a[0]=0;a[0]<n;a[0]++)for(a[1]=a[0]+1;a[1]<n;a[1]++)for(a[2]=a[1]+1;a[2]<n;a[2]++)for(a[3]=a[2]+1;a[3]<n;a[3]++)for(a[4]=a[3]+1;a[4]<n;a[4]++){
    V d[10],e[10];int c=0;for(int i=0;i<5;i++)for(int j=0;j<i;j++){e[c]=I[P[a[i]]]-I[P[a[j]]];d[c]=av(e[c]);c++;}
    bool rb=1;for(int i=0;i<10&&rb;i++)for(int j=0;j<i;j++)if(d[i]==d[j]){rb=0;break;}
    if(!rb)continue; if(s.mode==2)return;
    set<V>rel;for(int i=0;i<10;i++)for(int j=0;j<i;j++){rel.insert(nrm(d[i]-d[j]));rel.insert(nrm(d[i]+d[j]));}
    for(V x:rel){St t;t.mode=s.mode+1;t.v=x;
      vector<V>I2;vector<int>r2;t.mask=0;images(t,I2,r2);if(!Rok(I2))continue;ll m=0;int k=0;for(int i:P){if(m>>r2[i]&1){k=1;break;}m|=1LL<<r2[i];}if(k)continue;t.mask=m;resolve(t,out,seen);}
    return;}
  out.insert(canon(s));}
int main(int ac,char**av_){int dumpm=ac>1?atoi(av_[1]):8;
  lab={V{0,0,0},V{2,0,0},V{0,2,0},V{0,0,2}};for(int i=0;i<4;i++)idx[lab[i]]=i;
  auto add=[&](V p){if(!idx.count(p)){idx[p]=lab.size();lab.push_back(p);}};vector<V>r=lab;
  for(int i=0;i<4;i++)for(int j=0;j<i;j++){V p=r[i]+r[j];for(auto&x:p)x/=2;add(p);}
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)if(j!=k)add(r[i]+r[j]-r[k]);
  NL=lab.size();fprintf(stderr,"labels %d\n",NL);
  int p[4]={0,1,2,3};do{array<V,3>M;for(int j=0;j<3;j++){V w=r[p[j+1]]-r[p[0]];for(auto&x:w)x/=2;M[j]=w;}array<int,46>q;for(int i=0;i<NL;i++){V w=r[p[0]];for(int j=0;j<3;j++)for(int c=0;c<3;c++)w[c]+=lab[i][j]*M[j][c];q[i]=idx.at(w);}pl.push_back(q);pm.push_back(M);}while(next_permutation(p,p+4));
  set<St>cur;cur.insert(St{0,Z0,15});
  for(int m=4;!cur.empty();m++){ll c[3]={0,0,0};for(auto&s:cur)c[s.mode]++;
    set<vector<ll>>Zs;for(auto&s:cur)if(s.mode==2){vector<ll>w;for(int i=0;i<NL;i++)if(s.mask>>i&1)w.push_back(img(s,lab[i])[0]);sort(w.begin(),w.end());ll g=0;for(ll x:w)g=__gcd(g,x-w[0]);vector<ll>a,b;for(ll x:w)a.push_back((x-w[0])/g);for(int i=w.size()-1;i>=0;i--)b.push_back((w.back()-w[i])/g);Zs.insert(min(a,b));}
    printf("m=%d types rank3 %lld rank2 %lld rank1 %lld ; distinct integer sets %zu\n",m,c[0],c[1],c[2],Zs.size());fflush(stdout);
    if(m>=dumpm){for(auto&w:Zs){printf("Z");for(ll x:w)printf(" %lld",x);puts("");}
      for(auto&s:cur)if(s.mode<2){printf("G mode%d v %lld %lld %lld :",s.mode,s.v[0],s.v[1],s.v[2]);for(int i=0;i<NL;i++)if(s.mask>>i&1)printf(" (%lld,%lld,%lld)",lab[i][0],lab[i][1],lab[i][2]);puts("");}}
    set<St>nx;for(auto&s:cur){vector<V>I;vector<int>rep;images(s,I,rep);set<St>seen;for(int i=0;i<NL;i++)if(rep[i]==i&&!(s.mask>>i&1)){St t=s;t.mask|=1LL<<i;resolve(t,nx,seen);}}
    cur.swap(nx);}
}

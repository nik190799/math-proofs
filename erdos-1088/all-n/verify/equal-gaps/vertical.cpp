// P = {0,...,5}. Far or high points p=(x,u) of mirrored pairs for which |pq'| has no admissible value: for each two of them the equations A, B, C of linear.h alone cover all 14 triples.
// Exhaustive growth: level n = all exact linear systems for n such points, each with the line x=m/2 on which it lies (0: none). At most three of them have the same x. Level 6 is empty.
// Ranks modulo p=2^61-1 are exact: in the coordinates x-5/2 and |p-(5/2,0)|^2 (a change of variables that is invertible modulo p) the rows are integral with norm at most 8 after multiplication
// of the equations of the lines by 2, so all minors of up to 13 rows are at most 8^13=2^39.
#include "linear.h"
static const int MX=6; typedef array<U,2*MX+1> Rw;
struct Sy{int n=0;vector<Rw>r;vector<int>pv;Rw red(Rw v)const{for(int k=0;k<n;k++)if(v[pv[k]]){U f=v[pv[k]];for(int c=0;c<=2*MX;c++)if(r[k][c])v[c]=sub(v[c],mul(f,r[k][c]));}return v;}
 int add(const Rw&w){Rw v=red(w);int c=0;while(c<2*MX&&!v[c])c++;if(c==2*MX)return v[2*MX]?-1:0;U f=inv(v[c]);for(auto&x:v)if(x)x=mul(x,f);for(int k=0;k<n;k++)if(r[k][c]){U g=r[k][c];for(int d=0;d<=2*MX;d++)if(v[d])r[k][d]=sub(r[k][d],mul(g,v[d]));}
  int q=0;while(q<n&&pv[q]<c)q++;r.insert(r.begin()+q,v);pv.insert(pv.begin()+q,c);n++;return 1;}
 int st(const Rw&w)const{Rw v=red(w);for(int c=0;c<2*MX;c++)if(v[c])return 0;return v[2*MX]?-1:1;}};
static Rw rowC(int a,int i,int b,int j){Rw v{};v[2*a]=md(-2*i);v[2*a+1]=1;v[2*b]=md(2*j);v[2*b+1]=PR-1;v[2*MX]=md(j*j-i*i);return v;} // L_i(a)=L_j(b)
static Rw rowX(int a,int b){Rw v{};v[2*a]=1;v[2*b]=PR-1;return v;} static Rw rowU(int a,int b){Rw v{};v[2*a+1]=1;v[2*b+1]=PR-1;return v;} static Rw rowL(int a,int m){Rw v{};v[2*a]=2;v[2*MX]=md(m);return v;}
struct Cf{vector<int>t;Sy s;bool operator<(const Cf&o)const{return t!=o.t?t<o.t:s.pv!=o.s.pv?s.pv<o.s.pv:s.r<o.s.r;}};
static bool cons(const Cf&c){int n=c.t.size();for(int a=0;a<n;a++){int same=1;for(int b=0;b<n;b++)if(b!=a&&c.s.st(rowX(a,b))==1){if(c.s.st(rowU(a,b))==1)return false;same++;}if(same>3)return false;for(int m=1;m<10;m++)if(m!=c.t[a]&&c.s.st(rowL(a,m))==1)return false;}return true;}
static void grow(Cf c,int a,int ti,set<Cf>&out){int b=c.t.size()-1; // choose equations for the pair (a,b) and the triples from number ti on
 for(;a<b;a++,ti=0)for(;ti<14;ti++){auto&T=NAP[ti];bool ok=false;for(int p:{c.t[a],c.t[b]})if(p)for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(T[i]+T[j]==p)ok=true;if(ok)continue;
   vector<Rw>cand;for(int i:T){for(int j:T){Rw w=rowC(a,i,b,j);int s=c.s.st(w);if(s==1){ok=true;break;}if(s==0)cand.push_back(w);}if(ok)break;}if(ok)continue;
   for(auto&w:cand){Cf d=c;if(d.s.add(w)<0||!cons(d))continue;grow(d,a,ti+1,out);}return;}
 out.insert(c);}
int main(){init();vector<Cf>L;const size_t want[7]={0,10,118,179,210,111,0};bool ok=true;FILE*o=fopen("vertical.txt","w");/* the systems: number of points, then class m and abscissa of each point; for one point the classes only */for(int t=0;t<10;t++){fprintf(o,"1 %d 0\n",t);Cf c;c.t={t};if(t)c.s.add(rowL(0,t));L.push_back(c);}
 for(int n=2;n<=MX;n++){set<Cf>out;for(auto&c:L)for(int t=c.t.back();t<10;t++){Cf d=c;d.t.push_back(t);if(t)d.s.add(rowL(n-1,t));if(!cons(d))continue;grow(d,0,0,out);}
  L.assign(out.begin(),out.end());for(auto&c:L){fprintf(o,"%d",n);for(int a=0;a<n;a++){Rw w{};w[2*a]=PR-1;Rw v=c.s.red(w);U q=v[2*MX];D x=1e9;for(int k=0;k<2*MX;k++)if(v[k])ok=false;for(int d=1;d<=5000;d++){U t=mul(q,d);D z=t<PR/2?(D)t:-(D)(PR-t);if(fabs(z)<1e6){x=z/d;break;}}fprintf(o," %d %.6f",c.t[a],x);}fprintf(o,"\n");}printf("points %d: systems %zu\n",n,L.size());if(L.size()!=want[n])ok=false;
  if(n==2){D low=1e9,high=-1e9;int free=0;for(auto&c:L)for(int a=0;a<2;a++){Rw w{};w[2*a]=PR-1;Rw v=c.s.red(w);for(int k=0;k<2*MX;k++)if(v[k]){free++;break;}    // the value of x: the fraction with small numerator and denominator is unique
    U q=v[2*MX];D x=1e9;for(int d=1;d<=5000;d++){U t=mul(q,d);D z=t<PR/2?(D)t:-(D)(PR-t);if(fabs(z)<1e6){x=z/d;break;}}low=min(low,x);high=max(high,x);}
   printf("  coordinates x not determined %d; all x lie in [%.4f,%.4f]\n",free,low,high);if(free||low!=-2.5||high!=7.5)ok=false;}}
 fclose(o); printf("%s: at most 5 such pairs\n",ok?"CLOSED":"NOT CLOSED");return !ok;}

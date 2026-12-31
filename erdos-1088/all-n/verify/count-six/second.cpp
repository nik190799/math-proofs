// All partitions of the 15 pairs of six points, by orderly generation: a partition, written as a word of 15 colours numbered in the order in which they appear, is kept if and only if no renumbering
// of the six points gives a lexicographically smaller word. For the kept ones that are models (Lemma U1) the value v(H)*2^60 is computed, rounded down. Reads the numbers of second.py.
// usage: second K      (K = 0, 1: every second one of the words of the first 8 colours)      second eval FILE   (prints v for every line of 15 colours; used by test_sets.py)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <array>
#include <map>
#include <unordered_map>
#include <algorithm>
using namespace std; typedef long long L; typedef __int128 W; typedef array<int,15> V;
[[noreturn]] static void die(const char*s){puts(s);exit(1);}
static void need(bool b,const char*s){if(!b)die(s);}
static W rdw(){static char b[64];if(scanf("%63s",b)!=1)die("bad input");W x=0;int i=b[0]=='-';for(;b[i];i++){need(b[i]>='0'&&b[i]<='9',"bad input");x=10*x+(b[i]-'0');}return b[0]=='-'?-x:x;}
static L rd(){W x=rdw();need(x==(L)x,"too large");return (L)x;}
static W fdiv(W a,W b){W q=a/b;return q*b>a?q-1:q;}                      // b>0, rounded down
static int e[6][6];static vector<array<int,6>>perm;static vector<array<int,15>>act;static vector<vector<array<int,6>>>tup(6);
static void geo(){int k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)e[i][j]=e[j][i]=k++;array<int,6>p{0,1,2,3,4,5};vector<pair<int,array<int,15>>>a;
 do{perm.push_back(p);array<int,15>x;int f=0;for(int i=0;i<6;i++){f+=p[i]!=i;for(int j=i+1;j<6;j++)x[e[i][j]]=e[p[i]][p[j]];}a.push_back({f,x});for(int s=3;s<=4;s++){bool inc=true;for(int i=s;i<5;i++)inc&=p[i]<p[i+1];if(inc)tup[s].push_back(p);}tup[5].push_back(p);}while(next_permutation(p.begin(),p.end()));
 sort(a.begin(),a.end());for(auto&x:a)act.push_back(x.second);}
static vector<int> norm(const vector<int>&x){map<int,int>m;vector<int>y;for(int c:x){m.insert({c,(int)m.size()});y.push_back(m[c]);}return y;}
static unsigned long long key(const int*x,int n){unsigned long long h=n;for(int i=0;i<n;i++)h=h*16+x[i];return h;}
struct Sq{vector<int>idx;int n;vector<L>g;int pat[6];};struct Cut{int s;L a,b,c;W y;};
static W NN,theta,lam[14];static int lb,ub;static Sq tr,pr;static vector<Sq>fo;static unordered_map<unsigned long long,vector<Cut>>cuts;
static Sq block(int size,vector<vector<L>>&r,vector<int>&code){Sq q;q.n=rd();int f=rd(),d=rd();code.clear();vector<vector<array<L,2>>>st;for(int i=0;i<q.n;i++){code.push_back(rd());int k=rd();st.push_back({});while(k--){L a=rd(),w=rd();need(a>=0&&a<f,"feature");st.back().push_back({a,w});}}
 vector<vector<L>>l(f,vector<L>(d));for(auto&x:l)for(auto&y:x)y=rd();r.assign(q.n,vector<L>(d,0));for(int i=0;i<q.n;i++)for(auto&w:st[i])for(int j=0;j<d;j++)r[i][j]+=w[1]*l[w[0]][j];
 q.idx.assign(size,-1);for(int i=0;i<q.n;i++){need(code[i]>=0&&code[i]<size&&q.idx[code[i]]<0,"code");q.idx[code[i]]=i;}
 q.g.assign((size_t)q.n*q.n,0);for(int a=0;a<q.n;a++)for(int b=0;b<=a;b++){W s=0;for(int j=0;j<d;j++)s+=(W)r[a][j]*r[b][j];need(s<((W)1<<62)&&s>-((W)1<<62),"too large");q.g[a*q.n+b]=q.g[b*q.n+a]=(L)s;}return q;}
static void read(){NN=rd();theta=rdw();for(auto&x:lam)x=rdw();lb=rd();vector<vector<L>>r;vector<int>c;tr=block(3,r,c);need(tr.n==3&&c==vector<int>({0,1,2}),"triples");pr=block(46656,r,c);need(pr.n==203,"pairs");
 for(int i=0;i<203;i++){vector<int>x(6);int h=c[i];for(int j=5;j>=0;j--)x[j]=h%6,h/=6;need(norm(x)==x,"code");auto y=norm({x[0],x[2],x[1],x[4],x[3],x[5]});h=0;for(int a:y)h=h*6+a;need(pr.idx[h]>=0&&r[i]==r[pr.idx[h]],"a feature depends on the order of the two further points");}
 int nf=rd();for(int i=0;i<nf;i++){int p[6];for(int&x:p)x=rd();fo.push_back(block(10000,r,c));copy(p,p+6,fo.back().pat);}
 int nc=rd();need(nc>=1&&nc<=1000,"number of rooted facts");for(int i=0;i<nc;i++){int m=rd();vector<int>sg(m);for(int&x:sg)x=rd();need(norm(sg)==sg&&(m==3||m==6||m==10),"pattern");int s=m==3?3:m==6?4:5;L a=rd(),b=rd(),cc=rd();W y=rd();need(y>=0,"multiplier");
  int d[5][5],q=0;for(int i=0;i<s;i++)for(int j=i+1;j<s;j++)d[i][j]=d[j][i]=sg[q++];int col=*max_element(sg.begin(),sg.end());       // the largest number of further points, computed again (Lemma 20)
  auto ok=[&](int w,L a){if(a<0)return true;if(a<64){int i=a/8,j=a%8;need(i!=j&&i<s&&j<s,"axis");return w!=i&&w!=j&&d[w][i]==d[w][j];}int i=(a-64)/16,k=(a-64)%16;need(i<s&&k<=col,"circle");return w!=i&&d[w][i]==k;};
  int n=2;need(a>=0,"condition");if(b<0)n=a<64?10:34;else if(a<64&&b<64){int i=a/8,j=a%8,k=b/8,l=b%8;need(minmax(i,j)!=minmax(k,l),"axes");if(i!=k&&i!=l&&j!=k&&j!=l)need(!(d[i][k]==d[j][l]&&d[i][l]==d[j][k]),"axes that may coincide");n=1;}else if(a>=64&&b>=64)need((a-64)/16!=(b-64)/16,"same centre");
  int lab=0;for(int w=0;w<s;w++)lab+=ok(w,a)&&ok(w,b);need(cc>=max(0,n-lab),"bound of a rooted fact");cuts[key(sg.data(),m)].push_back({s,a,b,cc,y});}
 ub=rd();need(lb>=8&&lb<=20&&ub<=60,"units");}
static W value(const V&x){int d[6][6];for(int i=0;i<6;i++)for(int j=0;j<6;j++)d[i][j]=i==j?99:x[e[i][j]];
 L c[14]={0};       // every count is over all 720 orders of the points
 for(auto&t:perm){int b=t[0],q=t[1],v=t[2],w=t[3],l=d[b][q];auto A=[&](int p){return d[p][b]==d[p][q];};
  c[0]+=d[b][q]==d[b][v];c[1]+=l==d[v][w];c[2]+=l==d[b][v]&&l==d[q][v];c[3]+=d[v][b]==l&&d[q][w]==l;
  if(A(v)){c[4]+=d[v][b]==l;if(A(w)){c[5]++;c[7]+=d[b][v]==d[b][w];}c[6]+=d[w][b]==l;}
  c[8]+=d[b][v]==l&&d[b][w]==l&&d[q][v]==d[q][w];c[9]+=d[b][v]==d[q][w]&&d[b][w]==d[q][v]&&d[b][v]!=d[b][w];c[10]+=d[b][v]==l&&d[q][w]==l&&d[b][w]==d[v][w]&&d[v][w]==d[q][v];
  bool X=d[b][v]==d[q][w]&&d[b][w]==d[q][v]&&d[b][v]!=d[b][w],side=d[b][v]==l||d[b][w]==l;c[11]+=X&&d[v][w]==l&&!side;c[12]+=X&&d[v][w]==l&&side;c[13]+=X&&d[b][v]==l;}
 static const int ch[14]={60,45,20,360,120,360,360,360,360,360,360,360,360,360};W hand=0;for(int i=0;i<14;i++){need(c[i]*ch[i]%720==0,"count");hand+=lam[i]*(c[i]*ch[i]/720);}
 W cu=0;for(int s=3;s<6;s++)for(auto&t:tup[s]){int sg[10],m[16],col[16],q=0,k=0;fill(m,m+16,-1);for(int i=0;i<s;i++)for(int j=i+1;j<s;j++){int u=d[t[i]][t[j]];if(m[u]<0){m[u]=q;col[q++]=u;}sg[k++]=m[u];}
  auto it=cuts.find(key(sg,k));if(it==cuts.end())continue;for(auto&r:it->second){auto ok=[&](int w,L a){return a<0||(a<64?d[w][t[a/8]]==d[w][t[a%8]]:d[w][t[(a-64)/16]]==col[(a-64)%16]);};int a=0;for(int i=s;i<6;i++)a+=ok(t[i],r.a)&&ok(t[i],r.b);cu+=r.y*((NN-s)*a-(W)r.c*(6-s))*(s==3?2:1);}}
 cu=fdiv(cu*((W)1<<(60-ub)),720);
 int sh=60-2*lb;auto up=[&](W a,W b){return -fdiv(-(a*((W)1<<sh)),b);};auto c2=[](W x){return x*(x-1)/2;};auto c3=[](W x){return x*(x-1)*(x-2)/6;};
 int ma[20],ty[20],n=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){int a=d[i][j],b=d[i][k],c=d[j][k];ma[n]=1<<i|1<<j|1<<k;ty[n++]=a==b&&b==c?2:a==b||a==c||b==c?1:0;}
 W w3[4]={c3(NN-3)*9,3*c2(NN-3),3*(NN-3),9},q0=0;for(int a=0;a<20;a++)for(int b=0;b<20;b++)q0+=w3[__builtin_popcount(ma[a]&ma[b])]*tr.g[ty[a]*3+ty[b]];
 W pp=c2(NN-2),w2[3]={4*(pp-1-2*(NN-4)),2*(NN-4),4},q1=0;for(int a=0;a<6;a++)for(int b=0;b<6;b++)if(a!=b){int l[6][2],z=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i!=a&&i!=b&&j!=a&&j!=b){int m[16],k=0,h=0;fill(m,m+16,-1);for(int u:{d[a][b],d[a][i],d[a][j],d[b][i],d[b][j],d[i][j]}){if(m[u]<0)m[u]=k++;h=h*6+m[u];}l[z][0]=1<<i|1<<j;l[z++][1]=pr.idx[h];}
  for(auto&u:l)for(auto&v:l)q1+=w2[__builtin_popcount(u[0]&v[0])]*pr.g[u[1]*pr.n+v[1]];}
 W q2=0;for(auto&t:tup[4]){int m[16],k=0,sg[6],r=0;fill(m,m+16,-1);for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){int u=d[t[i]][t[j]];if(m[u]<0)m[u]=k++;sg[r++]=m[u];}
  for(auto&f:fo)if(equal(sg,sg+6,f.pat)){auto st=[&](int v){int mm[16],q=6,h=0;copy(m,m+16,mm);for(int i=0;i<4;i++){int u=d[v][t[i]];if(mm[u]<0)mm[u]=q++;h=h*10+mm[u];}need(f.idx[h]>=0,"state");return f.idx[h];};int a=st(t[4]),b=st(t[5]);q2+=(W)f.g[a*f.n+a]+f.g[b*f.n+b]+2*(NN-5)*f.g[a*f.n+b];}}
 return hand+cu-up(q0,180*c3(NN))-up(q1,720*pp)-up(q2,720*(NN-4));}
// all 15 colours different, or one of the impossible equalities (I1) to (I4) of Lemma 17
static bool bad(const V&x){auto d=[&](int i,int j){return x[e[i][j]];};{int m=0;for(int c:x)m|=1<<c;if(__builtin_popcount(m)==15)return true;}
 for(auto&t:perm){int i=t[0],j=t[1],k=t[2],a=t[3],b=t[4];auto cen=[&](int z){return d(z,i)==d(z,j)&&d(z,j)==d(z,k);};bool eq=d(i,j)==d(i,k)&&d(i,j)==d(j,k);if(cen(a)&&cen(b))return true;if(eq&&cen(a)&&d(a,i)==d(i,j))return true;
  if(d(i,a)==d(i,b)&&d(j,a)==d(j,b)&&d(k,a)==d(k,b)){if(eq)return true;for(int z=0;z<6;z++)if(z!=i&&z!=j&&z!=k&&cen(z))return true;}
  int p=t[2],q=t[3],u=t[4],v=t[5];if(d(i,p)==d(i,q)&&d(j,p)==d(j,q)&&d(i,u)==d(i,v)&&d(j,u)==d(j,v)&&!(d(p,u)==d(q,v)&&d(p,v)==d(q,u)))return true;}return false;}
static int cmp(const V&x,const array<int,15>&a){int m[16],q=0;fill(m,m+16,-1);for(int i=0;i<15;i++){int c=x[a[i]];if(m[c]<0)m[c]=q++;if(m[c]<x[i])return -1;if(m[c]>x[i])return 1;}return 0;}
static string str(W x){need(x>=0,"negative");string s;do{s+=char('0'+(int)(x%10));x/=10;}while(x);reverse(s.begin(),s.end());return s;}
static long canon=0,labelled=0,models=0,words=0;static W least=(W)1<<120;
static void rec(V&x,int i,int m,int half){if(i==8&&words++%2!=half)return;if(i==15){int au=0;for(auto&a:act){int c=cmp(x,a);if(c<0)return;au+=c==0;}canon++;labelled+=720/au;if(bad(x))return;models++;least=min(least,value(x));return;}
 for(int q=0;q<=m;q++){x[i]=q;rec(x,i+1,max(m,q+1),half);}}
int main(int ac,char**av){geo();read();
 if(ac==3&&!strcmp(av[1],"eval")){FILE*f=fopen(av[2],"r");if(!f)die("no file");for(;;){V x;for(int i=0;i<15;i++)if(fscanf(f,"%d",&x[i])!=1)return 0;auto y=norm(vector<int>(x.begin(),x.end()));copy(y.begin(),y.end(),x.begin());printf("%.12Lf %d\n",(long double)value(x)/((W)1<<60),(int)bad(x));}}
 if(ac!=2||(strcmp(av[1],"0")&&strcmp(av[1],"1")))die("arguments");
 V x;rec(x,0,0,av[1][0]-'0');
 printf("partitions up to renaming %ld, with their renamings %ld, models %ld\nRESULT %ld %ld %ld %s\n",canon,labelled,models,canon,labelled,models,str(least).c_str());}

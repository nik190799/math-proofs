// Second checking program for proof-cycles-four-any-lengths.md, written separately from the first one. Integers only, all values doubled.
// g++ -O3 -march=native -std=c++17 -o check2 cycles_four_any_lengths_check2.cpp ;  ./check2 REGION file1.cert ...   (whole region: the root list is checked)
// ./check2 -s REGION files: single files only
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <map>
#include <set>
#include <algorithm>
#include <memory>
using namespace std;
typedef long long ll; typedef __int128 LL; typedef uint64_t u64; typedef uint32_t u32;
struct Bad{string m;};
static void need(bool b,const string&m){if(!b)throw Bad{m};}
static int s,J; static ll K[8][4],Bc[8],qv[8];
static const int ML=30; // label 0 = *, 1.. = a,b,..
struct Pat{uint8_t c[4]; bool operator==(const Pat&o)const{return !memcmp(c,o.c,4);} };
static inline int V(uint8_t x){return x&3;} static inline int Lb(uint8_t x){return x>>2;}
static ll kk(int j,int Z){ll r=0;for(int c=0;c<s;c++)if(Z>>c&1)r+=K[j][c];return r;}
static bool possible(int Z){for(int j=0;j<J;j++)if(qv[j]-kk(j,Z)>0)return true;return false;}
static void region(const string&R){
  vector<vector<int>> r;
  if(R=="T3"){s=3;r={{0,0,1},{0,1,1},{1,1,1}};}
  else{s=4;
   if(R=="C1")r={{0,0,0,1},{0,0,1,1},{0,1,1,1},{1,1,1,2}};
   else if(R=="C2")r={{0,0,0,1},{0,0,1,1},{0,1,1,1},{1,1,1,3},{1,1,3,3}};
   else if(R=="E")r={{0,1,1,1},{1,1,1,1},{2,2,2,3},{2,2,3,3}};
   else if(R=="M1")r={{0,1,1,1},{1,1,1,2},{1,1,2,2},{1,1,2,3},{2,2,2,3}};
   else if(R=="M2")r={{0,1,1,1},{1,1,2,2},{1,1,2,3},{1,1,3,3}};
   else throw Bad{"region"};}
  J=r.size();
  for(int j=0;j<J;j++){ll S=0;for(int c=0;c<s;c++)S+=K[j][c]=r[j][c];
   ll*k=K[j]; if(R=="T3")Bc[j]=S+k[2]; else Bc[j]=S+(R[0]=='C'?k[3]:R=="E"?k[0]+k[1]:R=="M1"?k[0]+k[2]:2*k[0]+k[1]);
   qv[j]=2*S-Bc[j];}
}
struct CB{ll t[4][ML][3]; ll m[16];};
struct Clause{unique_ptr<CB> d; int nn[4]; ll b; bool valid=false;};
struct Sum{ll t[4][ML][3]; ll m[16]; LL r[8];};
struct Node{vector<Pat>A; vector<Pat>F; int nn[4]; bool closed; size_t cl0; Pat y;};
static const char*p,*pe;
static ll nB,nSkip,nP,nX,nC,maxA;
static int rootp; static char kind; static set<string> excl; static string rootname;
static vector<Clause> cls; static vector<Node> st;
static string prof(const Pat&x){string a;for(int c=0;c<s;c++)a+="0h1"[V(x.c[c])];return a;}
static int zmask(const Pat&x){int z=0;for(int c=0;c<s;c++)if(!V(x.c[c]))z|=1<<c;return z;}
static ll num(){bool n=false;if(p<pe&&*p=='-'){n=true;p++;}need(p<pe&&*p>='0'&&*p<='9',"number");ll v=0;while(p<pe&&*p>='0'&&*p<='9'){v=v*10+(*p-'0');need(v<(1LL<<40),"big number");p++;}return n?-v:v;}
static void sp(){while(p<pe&&*p==' ')p++;}
static bool eol(){sp();return p>=pe||*p=='\n';}
static void ch(char c){need(p<pe&&*p==c,string("expected ")+c);p++;}
static void sums(Sum&S,const char*b,const char*e,const Node&N){
  memset(&S,0,sizeof S);const char*sv=p,*se=pe;p=b;pe=e;int cnt=0;
  while(!eol()){
    char k=*p++;int c=0,l=0,l2=0,z=0;
    if(k=='L'||k=='T'||k=='Q'){c=num();ch(',');l=num();}
    else if(k=='U')c=num();
    else if(k=='R'){c=num();ch(',');l=num();ch(',');l2=num();}
    else if(k=='M'||k=='Z')z=num();
    else need(k=='O',"row kind");
    ch(':');ll m=num();need(m>0,"multiplier");need(++cnt<4000,"rows");
    need(c>=0&&c<s,"colour");
    if(k=='L'||k=='T'||k=='Q'||k=='R'){need(l>=0&&l<N.nn[c],"label not in use here");l++;}
    if(k=='L'){for(int v=0;v<3;v++)S.t[c][l][v]+=v*m;for(int j=0;j<J;j++)S.r[j]+=2*(LL)m*K[j][c];}
    if(k=='T'){bool h=false;for(auto&f:N.F)if(f.c[c]==(l<<2|2))h=true;need(h,"T without hub in F");
      for(int v=0;v<3;v++)S.t[c][l][v]-=2*m;for(int j=0;j<J;j++)S.r[j]-=4*(LL)m*K[j][c];}
    if(k=='Q'){S.t[c][l][2]+=2*m;S.t[c][l][0]-=2*m;}
    if(k=='U'){S.t[c][0][2]+=2*m;S.t[c][0][0]-=2*m;}
    if(k=='R'){need(l2>=0&&l2<N.nn[c]&&l2+1!=l,"labels of R");l2++;
      for(int v=0;v<3;v++){S.t[c][l][v]-=v*m;S.t[c][l2][v]-=v*m;}for(int j=0;j<J;j++)S.r[j]-=2*(LL)m*K[j][c];}
    if(k=='M'){need(z>0&&z<(1<<s)-1,"set of M");for(int u=0;u<(1<<s);u++)if((u&z)==z)S.m[u]+=2*m;
      for(int j=0;j<J;j++){ll a=0,b=0;for(int d=0;d<s;d++)if(!(z>>d&1)){a+=K[j][d];b=max(b,K[j][d]);}S.r[j]+=2*(LL)m*(a+b);}}
    if(k=='O'){need(kind=='O',"O not allowed");
      for(int d=0;d<s;d++){int v=V(N.F[0].c[d]);
        if(v==2){S.t[d][1][0]+=2*m;S.t[d][1][2]-=4*m;for(int j=0;j<J;j++)S.r[j]-=4*(LL)m*K[j][d];}
        if(v==0){S.t[d][1][2]+=2*m;for(int j=0;j<J;j++)S.r[j]+=4*(LL)m*K[j][d];}}}
    if(k=='Z'){bool ok=false;need(z>0&&z<(1<<s),"set of Z");
      for(auto&f:N.F){bool hub=false;for(int d=0;d<s;d++)hub|=V(f.c[d])==2;if(!hub&&zmask(f)==z)ok=true;}
      if(kind=='O'){int h=0;for(int d=0;d<s;d++)if(V(N.F[0].c[d])==2)h|=1<<d;if(h==z)ok=true;}
      need(ok,"Z not allowed");for(int j=0;j<J;j++)S.r[j]+=2*(LL)m*(qv[j]-kk(j,z));}
  }
  p=sv;pe=se;
}
// each |entry| < 4000*4*2^40 < 2^54, sums of 5 fit into 64 bits
static inline ll coef(const Pat&x,const ll t[4][ML][3],const ll*m){ll b=m[zmask(x)];for(int c=0;c<s;c++)b+=t[c][Lb(x.c[c])][V(x.c[c])];return b;}
static bool isF(const Node&N,const Pat&x){for(auto&f:N.F)if(f==x)return true;return false;}
static void settle(Node&N){for(auto&f:N.F){bool in=false;for(auto&a:N.A)if(a==f){in=true;break;}if(!in){N.closed=true;return;}}}
// bit sets
static const int MW=256; static int W; 
static u64 eq[4][ML][3][MW],ge[4][ML][3][MW],zer[4][MW],alive[MW],mem[MW];
static void bits(const Node&N){size_t n=N.A.size();W=(n+63)/64;need(W<=MW,"too many patterns");
  for(int c=0;c<s;c++){for(int l=0;l<=N.nn[c];l++)for(int v=0;v<3;v++)memset(eq[c][l][v],0,8*W);memset(zer[c],0,8*W);}
  memset(alive,0,8*W);
  for(size_t i=0;i<n;i++){alive[i>>6]|=1ULL<<(i&63);for(int c=0;c<s;c++){int x=N.A[i].c[c];eq[c][Lb(x)][V(x)][i>>6]|=1ULL<<(i&63);if(!V(x))zer[c][i>>6]|=1ULL<<(i&63);}}
  for(int c=0;c<s;c++)for(int l=0;l<=N.nn[c];l++)for(int w=0;w<W;w++){ge[c][l][2][w]=eq[c][l][2][w];ge[c][l][1][w]=ge[c][l][2][w]|eq[c][l][1][w];ge[c][l][0][w]=ge[c][l][1][w]|eq[c][l][0][w];}
}
// word w of the patterns that the special case forbids together with y
static inline u64 forb(const Pat&y,int w){
  u64 a=~0ULL,b=~0ULL;
  for(int c=0;c<s;c++){int l=Lb(y.c[c]),v=V(y.c[c]);
    if(v){a&= l? ge[c][l][v][w]:0; u64 d=zer[c][w]; if(l){d|=eq[c][l][1][w];if(v==2)d|=eq[c][l][2][w];} b&=d;}
    else b&=zer[c][w];}
  return a|b;}
static void compress(Node&N){size_t k=0;for(size_t i=0;i<N.A.size();i++)if(alive[i>>6]>>(i&63)&1)N.A[k++]=N.A[i];N.A.resize(k);}
static void witness(Node&N){
  bits(N);size_t n=N.A.size();static vector<int> cw;cw.assign(n*4,-1);bool ch=true,any=false;
  while(ch){ch=false;
    for(size_t i=0;i<n;i++){if(!(alive[i>>6]>>(i&63)&1))continue;const Pat y=N.A[i];int pos=0;for(int c=0;c<s;c++)pos+=V(y.c[c])>0;
      bool ok=true;
      for(int c=0;c<s&&ok;c++){int v=V(y.c[c]),l=Lb(y.c[c]);if(!v||(v==1&&pos==1))continue;
        int&q=cw[i*4+c];if(q>=0&&(alive[q>>6]>>(q&63)&1))continue;
        ok=false;for(int w=0;w<W;w++){u64 z=eq[c][l][2-v][w]&alive[w];if(!z)continue;
          for(int d=0;d<s;d++)if(d!=c&&Lb(y.c[d]))z&=~ge[d][Lb(y.c[d])][2-V(y.c[d])][w];
          if(z)z&=~forb(y,w);
          if(z){q=w*64+__builtin_ctzll(z);ok=true;break;}}}
      if(!ok){alive[i>>6]&=~(1ULL<<(i&63));ch=any=true;}}}
  if(any){compress(N);settle(N);}
}
static void useclause(Node&N,const Clause&C){
  size_t n=N.A.size();static vector<char> m;m.assign(n,0);bool some=false;
  for(size_t i=0;i<n;i++){Pat x=N.A[i];for(int c=0;c<s;c++)if(Lb(x.c[c])>C.nn[c])x.c[c]&=3;m[i]=coef(x,C.d->t,C.d->m)<C.b;some|=m[i];}
  if(!some){N.closed=true;return;}
  for(size_t i=0;i<n;i++)if(m[i]&&isF(N,N.A[i]))return;
  bits(N);memset(mem,0,8*W);for(size_t i=0;i<n;i++)if(m[i])mem[i>>6]|=1ULL<<(i&63);
  bool any=false;
  for(size_t i=0;i<n;i++)if(!m[i]){const Pat y=N.A[i];bool ok=false;
    for(int w=0;w<W&&!ok;w++){if(!mem[w])continue;u64 z=0;for(int c=0;c<s;c++)z|=ge[c][Lb(y.c[c])][2-V(y.c[c])][w];
      z&=mem[w];if(z)z&=~forb(y,w);if(z)ok=true;}
    if(!ok){alive[i>>6]&=~(1ULL<<(i&63));any=true;}}
  if(any){compress(N);settle(N);}
}
static void exchange(Node&N,const vector<ll>&m){
  need(m.size()==N.F.size(),"number of factors");ll M=0;for(ll x:m){need(x<(1LL<<40)&&x>-(1LL<<40),"factor");M+=x;}need(M!=0,"sum of factors is 0");
  static ll t[4][ML];for(int c=0;c<s;c++)for(int l=0;l<=N.nn[c];l++)t[c][l]=0;
  for(size_t f=0;f<m.size();f++)for(int c=0;c<s;c++)t[c][Lb(N.F[f].c[c])]+=m[f]*V(N.F[f].c[c]);
  int pc[4]={0,0,0,0},pl[4];for(int c=0;c<s;c++)for(int l=1;l<=N.nn[c];l++)if(t[c][l]>0){pc[c]++;pl[c]=l;}
  for(int c=0;c<s;c++)if(pc[c]>1)return;
  size_t k=0;for(size_t i=0;i<N.A.size();i++){Pat x=N.A[i];bool del=true;
    for(int c=0;c<s&&del;c++){int l=Lb(x.c[c]);ll a=-M*V(x.c[c]);if(l)a+=t[c][l];if(a>0)del=false;if(pc[c]&&pl[c]!=l)del=false;}
    if(del&&isF(N,x))del=false;
    if(!del)N.A[k++]=x;}
  N.A.resize(k);
}
static Pat readpat(){Pat x;memset(&x,0,sizeof x);for(int c=0;c<s;c++){need(p+1<pe,"pattern");int l;if(*p=='*')l=0;else{need(*p>='a'&&*p<='z',"label");l=*p-'a'+1;}p++;int v=*p=='0'?0:*p=='h'?1:*p=='1'?2:-1;need(v>=0,"value");p++;x.c[c]=l<<2|v;}return x;}
static void file(const char*fn,const string&R,map<string,pair<char,set<string>>>&got){
  FILE*f=fopen(fn,"rb");need(f,"open");fseek(f,0,SEEK_END);size_t sz=ftell(f);rewind(f);static vector<char> buf;buf.resize(sz+1);need(fread(buf.data(),1,sz,f)==sz,"read");fclose(f);
  p=buf.data();pe=p+sz;const char*fe=pe;cls.clear();st.clear();
  auto word=[&](){sp();string w;while(p<pe&&*p!=' '&&*p!='\n')w+=*p++;return w;};
  need(word()=="H","H");need(word()==to_string(s),"s");need(word()==to_string(J),"J");
  for(int j=0;j<J;j++){for(int c=0;c<s;c++)need(word()==to_string(K[j][c]),"ray");need(word()==to_string(Bc[j]),"claim");}
  need(word()=="root","root");rootname=word();string kd=word();need(kd.size()==1&&strchr("NHOA",kd[0]),"kind");kind=kd[0];
  need((int)rootname.size()==s,"root");excl.clear();while(!eol()){string w=word();need((int)w.size()==s,"excluded");excl.insert(w);}p++;
  Node N;Pat r;memset(&r,0,sizeof r);for(int c=0;c<s;c++){int v=rootname[c]=='0'?0:rootname[c]=='h'?1:rootname[c]=='1'?2:-1;need(v>=0,"root");r.c[c]=4|v;N.nn[c]=1;}
  bool hub=rootname.find('1')!=string::npos;bool allh=rootname==string(s,'h');
  need(kind=='A'?allh:kind=='N'?(!hub&&!allh):hub,"kind of root");need(!excl.count(rootname),"root excluded");
  N.closed=false;N.cl0=0;N.F={r};N.y=r;
  int tot=1;for(int c=0;c<s;c++)tot*=6;
  for(int u=0;u<tot;u++){int q=u;Pat x;memset(&x,0,sizeof x);bool com=false,pos=false,hb=false;for(int c=0;c<s;c++){int e=q%6;q/=6;x.c[c]=(e/3)<<2|(e%3);pos|=e%3>0;hb|=e%3==2;if(e/3&&e%3+V(r.c[c])>=2)com=true;}
    if(!com||!pos)continue;string pr=prof(x);if(excl.count(pr))continue;int z=zmask(x);
    if(!hb&&z&&!possible(z))continue;if(kind=='A'&&pr!=rootname)continue;N.A.push_back(x);}
  settle(N);st.push_back(N);ll nodes=1;const char*lp=0,*lpe=0;bool end=false;Sum S;
  int skip=0;
  auto close=[&](){for(size_t i=st.back().cl0;i<cls.size();i++){cls[i].valid=false;cls[i].d.reset();}Pat y=st.back().y;st.pop_back();
    if(!st.empty()){auto&A=st.back().A;auto it=find(A.begin(),A.end(),y);need(it!=A.end(),"y");A.erase(it);}};
  ll line=1;
  try{
  while(p<fe){line++;need(!end,"line after END");char k=*p++;
    if(k=='E'&&p+1<fe&&p[0]=='N'&&p[1]=='D'){p+=2;need(eol(),"END");p++;need(st.empty()&&!skip,"tree not closed");end=true;continue;}
    need(!st.empty(),"line after the tree");
    const char*le=(const char*)memchr(p,'\n',fe-p);need(le,"line end");
    if(k=='P'){lp=p;lpe=le;}
    if(skip){if(k=='B'){skip++;nodes++;nSkip++;}else if(k=='P'||k=='X')skip--;else if(k=='C'||k=='c'){cls.emplace_back();}p=le+1;continue;}
    Node&T=st.back();maxA=max(maxA,(ll)T.A.size());
    switch(k){
    case 'B':{ch(' ');Pat y=readpat();need(eol(),"B");nodes++;bool in=false;for(auto&a:T.A)if(a==y){in=true;break;}
      for(int c=0;c<s;c++)need(Lb(y.c[c])<=T.nn[c],"unknown name");
      if(!in){skip=1;nSkip++;break;}need(!isF(T,y),"B with a type of F");
      Node U;U.F=T.F;U.closed=T.closed;U.cl0=cls.size();U.y=y;Pat z=y;for(int c=0;c<s;c++){U.nn[c]=T.nn[c];if(!Lb(y.c[c])){U.nn[c]++;need(U.nn[c]<=26,"names");z.c[c]=U.nn[c]<<2|V(y.c[c]);}}
      U.F.push_back(z);U.A.reserve(T.A.size()*2);
      for(auto&a:T.A){int ms=0;for(int c=0;c<s;c++)if(!Lb(y.c[c])&&!Lb(a.c[c]))ms|=1<<c;
        for(int m=ms;;m=(m-1)&ms){Pat x=a;for(int c=0;c<s;c++)if(m>>c&1)x.c[c]=z.c[c]&~3|V(a.c[c]);
          bool com=false;for(int c=0;c<s;c++)if(Lb(x.c[c])==Lb(z.c[c])&&V(x.c[c])+V(z.c[c])>=2)com=true;
          if(com)U.A.push_back(x);if(!m)break;}}
      settle(U);st.push_back(move(U));break;}
    case 'E':{vector<ll> m;while(!eol())m.push_back(num());exchange(T,m);break;}
    case 'W':need(eol(),"W");witness(T);break;
    case 'C':case 'c':{const char*b=p,*e=le;if(k=='c'){need(eol(),"c");need(lp,"c without P");b=lp;e=lpe;}
      sums(S,b,e,T);ll bb=1;for(int j=0;j<J;j++){LL t=S.r[j];if(t>0){LL q=(t+Bc[j]-1)/Bc[j];need(q<((LL)1<<60),"big");bb=max(bb,(ll)q);}}
      cls.emplace_back();Clause&C=cls.back();C.d.reset(new CB);memcpy(C.d->t,S.t,sizeof S.t);memcpy(C.d->m,S.m,sizeof S.m);memcpy(C.nn,T.nn,sizeof C.nn);C.b=bb;C.valid=true;nC++;p=le;break;}
    case 'N':while(!eol()){ll i=num();need(i>=0&&i<(ll)cls.size(),"clause number");need(cls[i].valid,"clause of a closed branch");if(!T.closed)useclause(T,cls[i]);}break;
    case 'P':{sums(S,p,le,T);nP++;if(!T.closed){ll b=INT64_MAX;for(auto&a:T.A)b=min(b,coef(a,S.t,S.m));
        bool ok1=b>0,ok2=b>=0;for(int j=0;j<J;j++){if(!(S.r[j]<=(LL)b*Bc[j]))ok1=false;if(!(S.r[j]<0))ok2=false;}need(ok1||ok2,"certificate does not close the node");}
      close();p=le;break;}
    case 'X':need(eol(),"X");need(T.closed,"X at an open node");nX++;close();break;
    default:throw Bad{"unknown line"};}
    need(p==le,"rest of line");p=le+1;}
  need(end,"no END");}
  catch(Bad&e){e.m+=" (line "+to_string(line)+")";throw;}
  need(!got.count(rootname),"root twice");got[rootname]={kind,excl};nB+=nodes;
}
int main(int n,char**a){
  int i=1;bool single=false;if(n>1&&!strcmp(a[1],"-s")){single=true;i++;}string R=a[i++];int bad=0;map<string,pair<char,set<string>>> got;
  try{region(R);}catch(Bad&e){puts("?");return 2;}
  for(;i<n;i++){try{file(a[i],R,got);}catch(Bad&e){printf("BAD %s: %s\n",a[i],e.m.c_str());bad++;}fflush(stdout);}
  printf("%s nodes %lld skipped %lld P %lld X %lld clauses %lld maxA %lld bad %d\n",R.c_str(),nB,nSkip,nP,nX,nC,maxA,bad);
  if(bad)return 1;if(single){puts("single files only");return 0;}
  // root list
  try{
    map<string,char> want;int tot=1;for(int c=0;c<s;c++)tot*=3;
    for(int u=0;u<tot;u++){int q=u,z=0,h=0,hf=0;string w;for(int c=0;c<s;c++){int v=q%3;q/=3;w+="0h1"[v];if(!v)z|=1<<c;if(v==1)hf|=1<<c;if(v==2)h|=1<<c;}
      if(!h&&z&&hf&&possible(z))want[w]='N';if(h&&z&&possible(h))want[w]='H';}
    string al(s,'h');want[al]='A';need(want.size()==got.size(),"number of roots "+to_string(want.size())+" / "+to_string(got.size()));string O;
    for(auto&g:got){need(want.count(g.first),"root not in list "+g.first);char w=want[g.first],k=g.second.first;
      if(k=='O'){need(w=='H'&&O.empty(),"O");O=g.first;}else need(k==w,"kind "+g.first);
      for(auto&e:g.second.second)need(want.count(e)&&e!=al,"excluded profile not a root");}
    need(!O.empty(),"no last root");need(got[O].second.size()==want.size()-2,"last root must exclude all");
    set<string> done;done.insert(al);bool ch=true;while(ch){ch=false;for(auto&g:got)if(g.first!=al&&!done.count(g.first)){bool ok=true;for(auto&e:g.second.second)ok&=done.count(e)>0;if(ok){done.insert(g.first);ch=true;}}}
    need(done.size()==want.size(),"circle in the exclusions");
    printf("PROVED %s: %zu roots\n",R.c_str(),want.size());
  }catch(Bad&e){printf("ROOT LIST BAD: %s\n",e.m.c_str());return 1;}
}

// Third program for the certificate, last part: V(H) for the models in classes.bin. usage: evaluate FOLDER classes.bin [invariance]      (FOLDER: written by third.py; invariance: compares V(H) with its value after a random
// renaming of the points, for 20000 models)
#include <bits/stdc++.h>
using namespace std; typedef __int128 I; typedef unsigned long long u64; typedef long long ll;
istream&operator>>(istream&s,I&x){string t;s>>t;bool n=t[0]=='-';x=0;for(char c:t)if(c!='-')x=x*10+(c-'0');if(n)x=-x;return s;}
int P[6][6];int main(int ac,char**av){string W=av[1];ifstream in(W+"/in.txt");I M;int X,SH;in>>M>>X>>SH;I cq[11];for(auto&x:cq)in>>x;I om[4],wp[3],wf[2];for(auto&x:om)in>>x;for(auto&x:wp)in>>x;for(auto&x:wf)in>>x;
 struct R{int c1,c2;I a,b;};int nr;in>>nr;unordered_map<u64,vector<R>>H[6];
 vector<vector<I>> dummy;
 for(int i=0;i<nr;i++){int s;in>>s;u64 h=0;for(int k=0;k<s*(s-1)/2;k++){int v;in>>v;h=h<<4|v;}R r;in>>r.c1>>r.c2>>r.a>>r.b;H[s][h].push_back(r);}
 I theta;in>>theta;ll gt[3][3];for(auto&a:gt)for(auto&x:a)in>>x;
 vector<int>ip(46656,-1);for(int i=0;i<203;i++){int c;in>>c;ip[c]=i;}
 int n4;in>>n4;vector<u64>pat4(n4);vector<vector<int>>i4(n4,vector<int>(10000,-1));vector<int>sz(n4);for(int i=0;i<n4;i++){u64 h=0;for(int k=0;k<6;k++){int v;in>>v;h=h<<4|v;}pat4[i]=h;in>>sz[i];for(int k=0;k<sz[i];k++){int c;in>>c;i4[i][c]=k;}}
 if(!in){puts("read error");return 2;}
 auto rd=[&](string f,size_t n){vector<ll>v(n);FILE*g=fopen(f.c_str(),"rb");if(!g||fread(v.data(),8,n,g)!=n)exit(3);fclose(g);return v;};
 vector<ll>gp=rd(W+"/gp.bin",203*203);vector<vector<ll>>g4;for(int i=0;i<n4;i++)g4.push_back(rd(W+"/g4_"+to_string(i)+".bin",(size_t)sz[i]*sz[i]));
 int c=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)P[i][j]=P[j][i]=c++;for(int i=0;i<5;i++)P[i][5]=P[5][i]=10+i;
 FILE*f=fopen(av[2],"rb");unsigned char w[15];long cnt=0,below=0;I mn=0;bool first=true;double un=(double)M*pow(2,SH+X);unsigned char mw[15];
 mt19937 rng(7);bool pt=ac>3;
 int tri[20][3],nt=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){tri[nt][0]=i;tri[nt][1]=j;tri[nt++][2]=k;}
 int lim=pt?20000:INT_MAX;
 while(cnt<lim&&fread(w,1,15,f)==15){
  int d[6][6];int pm[6]={0,1,2,3,4,5};I prev=0;
  for(int rep=0;rep<(pt?2:1);rep++){ if(rep)shuffle(pm,pm+6,rng);
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)d[i][j]=i==j?-1-i:w[P[pm[i]][pm[j]]];
  I V=0; long k[11]={0};
  for(int a=0;a<6;a++)for(int b=0;b<6;b++)for(int e=b+1;e<6;e++)if(a!=b&&a!=e)k[0]+=d[a][b]==d[a][e];
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int e=a+1;e<6;e++)for(int g=e+1;g<6;g++)if(e!=b&&g!=b)k[1]+=d[a][b]==d[e][g];
  for(auto&t:tri)k[3]+=d[t[0]][t[1]]==d[t[0]][t[2]]&&d[t[0]][t[1]]==d[t[1]][t[2]];
  I s2[3]={0,0,0};
  for(int b=0;b<6;b++)for(int e=0;e<6;e++)if(e!=b){int bc=d[b][e];int o[4],m=0;for(int v=0;v<6;v++)if(v!=b&&v!=e)o[m++]=v;
   for(int v:o){bool Av=d[v][b]==d[v][e],Bv=d[v][b]==bc;k[4]+=Av&&Bv;
    for(int x:o)if(x!=v){bool Ax=d[x][b]==d[x][e],Bx=d[x][b]==bc;
     k[2]+=Bv&&d[e][x]==bc;k[5]+=Av&&Ax;k[6]+=Av&&Bx;k[7]+=Av&&Ax&&d[b][v]==d[b][x];k[8]+=Bv&&Bx&&d[e][v]==d[e][x];
     k[9]+=d[b][v]==d[e][x]&&d[b][x]==d[e][v]&&d[b][v]!=d[b][x];
     k[10]+=Bv&&d[e][x]==bc&&d[b][x]==d[v][x]&&d[b][x]==d[e][v];}}
   int id[4][4];for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){int x=o[i],y=o[j];int q[6]={d[b][e],d[b][x],d[b][y],d[e][x],d[e][y],d[x][y]};int re[16];memset(re,-1,sizeof re);int z=0,code=0;for(int v:q){if(re[v]<0)re[v]=z++;code=code*6+re[v];}id[i][j]=ip[code];if(ip[code]<0){puts("missing pair code");return 4;}}
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int i2=0;i2<4;i2++)for(int j2=i2+1;j2<4;j2++){int com=(i==i2)+(i==j2)+(j==i2)+(j==j2);s2[2-com]+=gp[id[i][j]*203+id[i2][j2]];}
  }
  for(int i=0;i<11;i++)V+=cq[i]*k[i];
  int ts[20];for(int i=0;i<20;i++){int a=d[tri[i][0]][tri[i][1]],b=d[tri[i][0]][tri[i][2]],e=d[tri[i][1]][tri[i][2]];ts[i]=(a==b&&b==e)?2:(a==b||a==e||b==e)?1:0;}
  I s1[4]={0,0,0,0};for(int i=0;i<20;i++)for(int j=0;j<20;j++){int com=0;for(int a:tri[i])for(int b:tri[j])com+=a==b;s1[com]+=gt[ts[i]][ts[j]];}
  I Q=0;for(int i=0;i<4;i++)Q+=om[i]*s1[i];for(int i=0;i<3;i++)Q+=wp[i]*s2[i];
  // ordered tuples
  int t[6];I f1=0,f2=0;
  for(t[0]=0;t[0]<6;t[0]++)for(t[1]=0;t[1]<6;t[1]++)if(t[1]!=t[0])for(t[2]=0;t[2]<6;t[2]++)if(t[2]!=t[0]&&t[2]!=t[1]){
   auto run=[&](int s){int re[16];memset(re,-1,sizeof re);int inv[16],z=0;u64 h=0;for(int i=0;i<s;i++)for(int j=i+1;j<s;j++){int v=d[t[i]][t[j]];if(re[v]<0){inv[z]=v;re[v]=z++;}h=h<<4|re[v];}
    unsigned us=0;for(int i=0;i<s;i++)us|=1u<<t[i];
    auto it=H[s].find(h);if(it!=H[s].end())for(auto&r:it->second){int na=0;for(int x=0;x<6;x++)if(!(us>>x&1)){bool ok=true;for(int cd:{r.c1,r.c2})if(cd>=0){if(cd<64)ok=ok&&d[x][t[cd>>3]]==d[x][t[cd&7]];else ok=ok&&d[x][t[(cd-64)>>4]]==inv[(cd-64)&15];}na+=ok;}V+=r.a*na+r.b;}
    if(s==4)for(int i=0;i<n4;i++)if(pat4[i]==h){int ids[2],m=0;for(int x=0;x<6;x++)if(!(us>>x&1)){int r2[16];memcpy(r2,re,sizeof re);int nw=6,code=0;for(int j=0;j<4;j++){int v=d[x][t[j]];if(r2[v]<0)r2[v]=nw++;code=code*10+r2[v];}ids[m]=i4[i][code];if(ids[m++]<0){puts("missing four code");exit(5);}}
      ll*G=g4[i].data();size_t S=sz[i];f1+=(I)G[ids[0]*S+ids[0]]+G[ids[1]*S+ids[1]];f2+=G[ids[0]*S+ids[1]];}
   };
   run(3);for(t[3]=0;t[3]<6;t[3]++)if(t[3]!=t[0]&&t[3]!=t[1]&&t[3]!=t[2]){run(4);for(t[4]=0;t[4]<6;t[4]++)if(t[4]!=t[0]&&t[4]!=t[1]&&t[4]!=t[2]&&t[4]!=t[3])run(5);}
  }
  Q+=wf[0]*f1+wf[1]*f2; V-=Q<<X;
  if(rep&&V!=prev){puts("NOT INVARIANT");return 6;}prev=V;
  if(first||V<mn){mn=V;first=false;memcpy(mw,w,15);} if(V<=theta)below++;
  } cnt++;}
 bool good=below==0&&mn>theta&&cnt==(pt?20000:1858984);printf("models %ld least V %.12f theta %.12f models with V <= theta: %ld; model with the least value ",cnt,(double)mn/un,(double)theta/un,below);for(int i=0;i<15;i++)printf("%d ",mw[i]); puts("");printf("%s: theta < V(H) for %ld models%s\n",good?"CLOSED":"NOT CLOSED",cnt,pt?", and V(H) does not change if the points are renamed":"");return !good;}

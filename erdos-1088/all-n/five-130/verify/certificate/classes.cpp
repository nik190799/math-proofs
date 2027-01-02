// Third program for the certificate: the models up to renaming, each with its least word, written to classes.bin. Every pattern of five points is extended by a sixth point. The labelled models are counted in two ways:
// by the number of renamings of the five-point pattern, and by the sizes of the classes found.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char u8;
int P[6][6]; // index of pair; pairs inside {0..4} first (0..9), then i5 = 10+i
u8 w[15]; 
inline bool q(int a,int b,int c,int d){return w[P[a][b]]==w[P[c][d]];}
bool bad(int n){ // I1-I4 on points 0..n-1
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
  int eqd=0; bool mono=q(i,j,i,k)&&q(i,j,j,k);
  for(int x=0;x<n;x++)if(x!=i&&x!=j&&x!=k&&q(x,i,x,j)&&q(x,i,x,k)){eqd++; if(mono&&q(x,i,i,j))return true;}
  if(eqd>=2)return true;
  if(mono||eqd) for(int x=0;x<n;x++)if(x!=i&&x!=j&&x!=k)for(int y=x+1;y<n;y++)if(y!=i&&y!=j&&y!=k)
    if(q(i,x,i,y)&&q(j,x,j,y)&&q(k,x,k,y))return true;}
 if(n==6)for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){int r[4],m=0;for(int t=0;t<6;t++)if(t!=a&&t!=b)r[m++]=t;
  static const int M[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};
  for(auto&t:M){int p=r[t[0]],z=r[t[1]],c=r[t[2]],d=r[t[3]];
   if(q(a,p,a,z)&&q(b,p,b,z)&&q(a,c,a,d)&&q(b,c,b,d)&&!(q(p,c,z,d)&&q(p,d,z,c)))return true;}}
 return false;}
int main(int ac,char**av){int mode=0;int c=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)P[i][j]=P[j][i]=c++;for(int i=0;i<5;i++)P[i][5]=P[5][i]=10+i;
 vector<array<u8,10>>all;long tot=0;
 function<void(int,int)>rec=[&](int k,int m){if(k==10){tot++;if(m<10&&!bad(5)){array<u8,10>a;copy(w,w+10,a.begin());all.push_back(a);}return;}for(int v=0;v<=m;v++){w[k]=v;rec(k+1,max(m,v+1));}};
 rec(0,0);printf("5pt partitions %ld usable labelled %zu\n",tot,all.size());
 vector<array<u8,10>> p5;{int p[5]={0,1,2,3,4};do{array<u8,10>a;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)a[P[i][j]]=P[p[i]][p[j]];p5.push_back(a);}while(next_permutation(p,p+5));}
 vector<array<u8,15>> p6;{int p[6]={0,1,2,3,4,5};do{array<u8,15>a;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)a[P[i][j]]=P[p[i]][p[j]];p6.push_back(a);}while(next_permutation(p,p+6));}
 vector<array<u8,10>>reps;vector<long>wt;
 if(mode==1){reps=all;wt.assign(all.size(),1);}
 else{for(auto&a:all){int aut=0;bool mn=true;for(auto&p:p5){u8 r[16];memset(r,255,16);int m=0,cmp=0;for(int k=0;k<10&&!cmp;k++){u8 v=a[p[k]];if(r[v]==255)r[v]=m++;cmp=(int)r[v]-a[k];}if(cmp<0){mn=false;break;}if(!cmp)aut++;}if(mn){reps.push_back(a);wt.push_back(120/aut);}}
  printf("5pt classes %zu\n",reps.size());}
 // five-subsets without vertex f must have a repeated colour
 long lab=0,leaves=0,orb=0;unordered_set<u64>S;S.reserve(4000000);FILE*f=mode==0?fopen("classes.bin","wb"):0;
 vector<int> sub[5];for(int f0=0;f0<5;f0++)for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i!=f0&&j!=f0)sub[f0].push_back(P[i][j]);
 for(size_t t=0;t<reps.size();t++){copy(reps[t].begin(),reps[t].end(),w);int m0=*max_element(w,w+10)+1;
  function<void(int,int)>ext=[&](int k,int m){if(k<15){for(int v=0;v<=m;v++){w[k]=v;ext(k+1,max(m,v+1));}return;}
   leaves++;for(auto&s:sub){unsigned mask=0;for(int p:s)mask|=1u<<w[p];if(__builtin_popcount(mask)==10)return;}
   if(bad(6))return;lab+=wt[t];if(mode)return;
   u8 best[15];copy(w,w+15,best);for(auto&p:p6){u8 r[16],z[15];memset(r,255,16);int m=0,cmp=0;for(int k=0;k<15;k++){u8 v=w[p[k]];if(r[v]==255)r[v]=m++;z[k]=r[v];if(!cmp){cmp=(int)z[k]-best[k];if(cmp>0)break;}}if(cmp<0)copy(z,z+15,best);}
   u64 h=0;for(int k=0;k<15;k++)h=h<<4|best[k];if(S.insert(h).second){int aut=0;for(auto&p:p6){u8 r[16];memset(r,255,16);int m=0,ok=1;for(int k=0;k<15&&ok;k++){u8 v=best[p[k]];if(r[v]==255)r[v]=m++;ok=r[v]==best[k];}aut+=ok;}orb+=720/aut;fwrite(best,1,15,f);}
  };ext(10,m0);}
 if(f)fclose(f);
 bool good=reps.size()==1230&&S.size()==1858984&&lab==orb&&lab==1312306980;printf("leaves %ld, labelled models %ld, sum of the class sizes %ld\n%s: %zu models up to renaming\n",leaves,lab,orb,good?"CLOSED":"NOT CLOSED",S.size());return !good;}

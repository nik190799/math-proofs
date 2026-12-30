// Sets in the triangular lattice, squared distance of (a,b) and (c,d): u^2+uv+v^2 with u=a-c, v=b-d (integers).
// ./lattice n : builds the set for n = 6, 7, 8, 9 and searches all n-subsets for one with all distances different.
#include <bits/stdc++.h>
using namespace std;typedef bitset<256> B;int n;vector<pair<long,long>>P;vector<vector<int>>C;long leaves=0;int ch[12];
bool ext(int k,const B&used,const vector<int>&cand){if(k==n){printf("RAINBOW");for(int i=0;i<n;i++)printf(" (%ld,%ld)",P[ch[i]].first,P[ch[i]].second);puts("");return true;}
 if((int)cand.size()<n-k)return false;for(size_t i=0;i<cand.size();i++){int x=cand[i];B u=used;bool ok=true;for(int j=0;j<k;j++){int c=C[ch[j]][x];if(u[c]){ok=false;break;}u[c]=1;}if(!ok)continue;ch[k]=x;leaves++;vector<int>nc;for(size_t j=i+1;j<cand.size();j++){int y=cand[j];if(!u[C[x][y]]){bool g=true;for(int t=0;t<k&&g;t++)if(u[C[ch[t]][y]]||C[ch[t]][y]==C[x][y])g=false;if(g)nc.push_back(y);}}if(ext(k+1,u,nc))return true;}return false;}
int main(int c,char**a){if(c!=2)return 2;n=atoi(a[1]);if(n<6||n>9)return 2;
 for(long x=-12;x<=12;x++)for(long y=-12;y<=12;y++){long q=x*x+x*y+y*y,u=3*x-1,v=3*y-1,r=u*u+u*v+v*v; // r = 9 times the squared distance to the centre (1/3,1/3) of a triangle
  if((n==6&&q<=9)||(n==7&&q<=16)||(n==8&&r<=219&&r!=201)||(n==9&&q<=31))P.push_back({x,y});}
 int want[]={37,61,84,121};int N=P.size();if(N!=want[n-6]){puts("WRONG SIZE");return 1;}
 map<long,int>id;C.assign(N,vector<int>(N));for(int i=0;i<N;i++)for(int j=0;j<N;j++){long u=P[i].first-P[j].first,v=P[i].second-P[j].second,d=u*u+u*v+v*v;if(!id.count(d)){int k=id.size();id[d]=k;}C[i][j]=id[d];}
 if(id.size()>256)return 1;vector<int>all(N);iota(all.begin(),all.end(),0);bool r=ext(0,B(),all);
 printf("%s: n %d, points %d, distances %zu, nodes %ld, good subset of n points %s\n",r?"NOT CLOSED":"CLOSED",n,N,id.size()-1,leaves,r?"found":"none");return r;}

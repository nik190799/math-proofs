// brute force: all profiles, H from raw definition, minimality by raising each bottom / deleting
#include <bits/stdc++.h>
using namespace std;
int r;
bool conn(const int* b){
  auto inP=[&](int x,int y){int d=y-x; if(d<1||d>r||y>r+1||x<1) return false; return b[d]&&x>=b[d];};
  int par[40]; for(int i=0;i<=r;i++)par[i]=i;
  function<int(int)> f=[&](int x){return par[x]==x?x:par[x]=f(par[x]);};
  for(int x=1;x<=r;x++)for(int y=x+1;y<=r;y++) if(inP(x,y)) par[f(x)]=f(y);
  for(int s1=1;s1<=r;s1++)for(int s2=s1+1;s2<=r;s2++) if(inP(s1,r+1)&&inP(s2,r+1)&&inP(s1+1,s2+1)) par[f(s1)]=f(s2);
  for(int x=2;x<=r;x++) if(f(x)!=f(1)) return false; return true;}
int b[40]; long long cnt=0,cntAllMin=0;
void rec(int d){
  if(d>r){
    if(!conn(b)) return;
    for(int e=1;e<=r;e++) if(b[e]){int s=b[e]; b[e]=(s<r+1-e)?s+1:0; bool c=conn(b); b[e]=s; if(c) return;}
    cntAllMin++;
    for(int e=1;e<=r;e++) if(b[e]==1 && 2*e<=r+3) return;
    for(int p=1;p<=r;p++)for(int q=p+1;q<=r;q++) if(b[p]&&b[q]&&__gcd(p,q)==1&&max(b[p],b[q])+p+q<=r+2) return;
    cnt++; return;}
  for(int v=0;v<=r+1-d;v++){b[d]=v; rec(d+1);} b[d]=0;}
int main(int c,char**v){r=atoi(v[1]); rec(1); printf("r=%d minimal-connected=%lld caseL=%lld\n",r,cntAllMin,cnt);}

// Exhaustive search, no theory: all n-free N-subsets of {0..W} that contain 0 and W (each W separately), points added from left to right.
// After each new point y every good H-set with largest point y (H=n-1) restricts the later points to a+d.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 M; 
static int n,H,N,W; static int s[64]; static unsigned long long cnt=0,nodes=0; static bool pr;
static inline int pop(M m){return __builtin_popcountll((unsigned long long)m)+__builtin_popcountll((unsigned long long)(m>>64));}
static M FULL;
// enumerate good H-sets with max = s[k-1]; intersect allowed
static bool enumg(int from,int need,M D,int*ch,int c,M&al,int k){ // ch[0]=y
  if(need==0){M a=0;for(int i=0;i<c;i++)a|=D<<ch[i];al&=a;return pop(al)+k>=N&&(al>>W&1);}
  for(int i=from;i>=need-1;i--){M E=D;bool ok=1;for(int j=0;j<c;j++){int d=ch[j]-s[i];if(E>>d&1){ok=0;break;}E|=(M)1<<d;}
    if(!ok)continue;ch[c]=s[i];if(!enumg(i-1,need-1,E,ch,c+1,al,k))return false;}
  return true;}
static void go(int k,M al){ nodes++;
  if(k==N){cnt++;if(pr){printf("P");for(int i=0;i<k;i++)printf(" %d",s[i]);puts("");}return;}
  if(k==N-1){ if(al>>W&1){s[k]=W;go(k+1,0);}return;}
  while(al){ if(pop(al)+k<N)return; int y=(unsigned long long)al?__builtin_ctzll((unsigned long long)al):64+__builtin_ctzll((unsigned long long)(al>>64)); al&=al-1; if(y==W)return;
    s[k]=y;M a2=al;int ch[8];ch[0]=y; if(enumg(k-1,H-1,0,ch,1,a2,k+1)&&pop(a2)+k+1>=N)go(k+1,a2);}}
int main(int c,char**v){n=atoi(v[1]);H=n-1;N=atoi(v[2]);int a=atoi(v[3]),b=atoi(v[4]);pr=c>5;
 for(W=a;W<=b;W++){cnt=nodes=0;auto t=clock();s[0]=0;M al=(((M)1<<W<<1)-1)&~(M)1;go(1,al);fprintf(stderr,"n %d N %d W %d sets %llu nodes %llu %.1fs\n",n,N,W,cnt,nodes,(double)(clock()-t)/CLOCKS_PER_SEC);}}

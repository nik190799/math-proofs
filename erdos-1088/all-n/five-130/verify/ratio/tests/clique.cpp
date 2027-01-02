// clq.h against brute force: random graphs with groups, caps and L-type pairs; max size by enumeration, cqS must answer "exists" for every need<=max (soundness) and "no" above (sharpness, no node limit). SAB=1: caps one too small
#include "ke.h"
int main(int c,char**v){srand(atoi(v[1]));int N=atoi(v[2]);long sound=0,sharp=0,tot=0;int sab=getenv("SAB")?1:0;CQL=100000000;
 for(int it=0;it<N;it++){int n=6+rand()%11;int ng=1+rand()%n;double pI=.15+.6*rand()/RAND_MAX,pT=.4*rand()/RAND_MAX;CQG.assign(n,0);CQC.assign(ng,0);for(int g=0;g<ng;g++)CQC[g]=1+rand()%4;for(int i=0;i<n;i++)CQG[i]=rand()%ng;vector<char>M(n*n,0);CQI.assign(n,B2());CQT.assign(n,B2());
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){double r=(double)rand()/RAND_MAX;int t=r<pI?1:r<pI+pT?2:0;M[i*n+j]=M[j*n+i]=t;if(t==1)CQI[i].set(j),CQI[j].set(i);if(t==2)CQT[i].set(j),CQT[j].set(i);}
  int mx=0;for(int S=0;S<1<<n;S++){int k=__builtin_popcount(S);if(k<=mx)continue;vector<int> e;for(int i=0;i<n;i++)if(S>>i&1)e.push_back(i);bool ok=true;vector<int> cn(ng,0);for(int i:e)if(++cn[CQG[i]]>CQC[CQG[i]])ok=false;for(size_t a=0;a<e.size()&&ok;a++)for(size_t b=0;b<a&&ok;b++){char t=M[e[a]*n+e[b]];if(t==1)ok=false;if(t==2)for(size_t d=0;d<b;d++)if(M[e[a]*n+e[d]]==2&&M[e[b]*n+e[d]]==2)ok=false;}if(ok)mx=k;}
  B2 P;for(int i=0;i<n;i++)P.set(i);vector<int> cap=CQC;if(sab)for(int&x:cap)x=max(1,x-1);tot++;CQN=0;if(mx&&!cqS(P,cap,{},mx))sound++;CQN=0;if(cqS(P,cap,{},mx+1))sharp++;}
 printf("CLQ graphs %ld: existing set denied %ld, larger set claimed %ld (sab %d)\n",tot,sound,sharp,sab);}

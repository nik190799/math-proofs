// exact clique step: K minus y is a set T of candidates with no separated pair (M=1), no three pairwise L-type (M=2), at most cap[g] in group g.
// returns true if PROVED |T|<=need-1 (need=GOAL, so |K|<=GOAL); false = larger set exists or node limit.
typedef bitset<256> B2;static vector<char> MC_;static long CQN,CQL=getenv("CQL")?atol(getenv("CQL")):3000;static int CQ_n;static vector<B2> CQA,CQI,CQT;static vector<int> CQG,CQC;static long CQst[4];static int CQbest;
static int cqB(const B2&P,vector<int>&cap){int s=0;B2 R=P;static thread_local vector<int> cnt;int ng=cap.size();vector<int> c(ng,0);// colours per group
  while(R.any()){int i=R._Find_first();int g=CQG[i];B2 Q=R;R.reset(i);Q&=CQI[i];B2 K;for(int j=Q._Find_first();j<256;j=Q._Find_next(j))if(CQG[j]==g){R.reset(j);Q&=CQI[j];}c[g]++;}
  for(int g=0;g<ng;g++)s+=min(c[g],cap[g]);return s;}
static int cqB0(const B2&P,const vector<int>&cap){int s=0;B2 R=P;while(R.any()){int i=R._Find_first();B2 Q=R&CQI[i];R.reset(i);for(int j=Q._Find_first();j<256;j=Q._Find_next(j)){R.reset(j);Q&=CQI[j];}s++;}return s;}
// true = exists/unknown
static bool cqS(B2 P,vector<int> cap,vector<int> sel,int need){if((int)sel.size()>CQbest)CQbest=sel.size();if(need<=0)return true;if(++CQN>CQL)return true;
  for(;;){if((int)P.count()<need)return false;if(cqB0(P,cap)<need||cqB(P,cap)<need)return false;if(++CQN>CQL)return true;
    int v=-1,bd=-1;for(int i=P._Find_first();i<256;i=P._Find_next(i)){int d=(P&CQI[i]).count();if(d>bd)bd=d,v=i;}
    
    B2 N=P;N.reset(v);N&=~CQI[v];vector<int> c2=cap;int g=CQG[v];c2[g]--;if(c2[g]<=0)for(int j=N._Find_first();j<256;j=N._Find_next(j))if(CQG[j]==g)N.reset(j);
    for(int u:sel)if(CQT[v][u])N&=~(CQT[v]&CQT[u]);vector<int> s2=sel;s2.push_back(v);if(cqS(N,c2,s2,need-1))return true;P.reset(v);}}
// |T|<=need-1 for every set T without a separated pair (M[i*n+j]=1: separated)
static bool clqM(const vector<char>&M,int n,int need,const vector<int>*G=0,const vector<int>*CP=0){if(n>250)return false;CQst[0]++;CQG.resize(n);for(int i=0;i<n;i++)CQG[i]=i;CQC.assign(n,1);if(G){CQC=*CP;for(int i=0;i<n;i++)CQG[i]=(*G)[i];}CQI.assign(n,B2());CQT.assign(n,B2());for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&M[i*n+j]==1)CQI[i].set(j);B2 P;for(int i=0;i<n;i++)P.set(i);CQN=0;CQbest=0;bool r=cqS(P,CQC,{},need);CQst[r?(CQN>CQL?2:3):1]++;return !r;}

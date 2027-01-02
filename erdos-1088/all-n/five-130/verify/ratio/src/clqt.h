// exact clique step: K minus y is a set T of candidates with no separated pair (M=1), no three pairwise L-type (M=2), at most cap[g] in group g.
// returns true if PROVED |T|<=need-1 (need=GOAL, so |K|<=GOAL); false = larger set exists or node limit.
typedef bitset<512> B2;static vector<char> MC_;static long CQN,CQL=getenv("CQL")?atol(getenv("CQL")):3000;static int CQ_n;static vector<B2> CQA,CQI,CQT;static vector<int> CQG,CQC;static long CQst[4];static int CQbest;
static int cqB(const B2&P,vector<int>&cap){int s=0;B2 R=P;static thread_local vector<int> cnt;int ng=cap.size();vector<int> c(ng,0);// colours per group
  while(R.any()){int i=R._Find_first();int g=CQG[i];B2 Q=R;R.reset(i);Q&=CQI[i];B2 K;for(int j=Q._Find_first();j<512;j=Q._Find_next(j))if(CQG[j]==g){R.reset(j);Q&=CQI[j];}c[g]++;}
  for(int g=0;g<ng;g++)s+=min(c[g],cap[g]);return s;}
static int cqB0(const B2&P,const vector<int>&cap){int s=0;B2 R=P;while(R.any()){int i=R._Find_first();B2 Q=R&CQI[i];R.reset(i);for(int j=Q._Find_first();j<512;j=Q._Find_next(j)){R.reset(j);Q&=CQI[j];}s++;}return s;}
// true = exists/unknown
static bool cqS(B2 P,vector<int> cap,vector<int> sel,int need){if((int)sel.size()>CQbest)CQbest=sel.size();if(need<=0)return true;if(++CQN>CQL)return true;
  for(;;){if((int)P.count()<need)return false;if(cqB0(P,cap)<need||cqB(P,cap)<need)return false;if(++CQN>CQL)return true;
    int v=-1,bd=-1;for(int i=P._Find_first();i<512;i=P._Find_next(i)){int d=(P&CQI[i]).count();if(d>bd)bd=d,v=i;}
    B2 N=P;N.reset(v);N&=~CQI[v];vector<int> c2=cap;int g=CQG[v];c2[g]--;if(c2[g]<=0)for(int j=N._Find_first();j<512;j=N._Find_next(j))if(CQG[j]==g)N.reset(j);
    for(int u:sel)if(CQT[v][u])N&=~(CQT[v]&CQT[u]);vector<int> s2=sel;s2.push_back(v);if(cqS(N,c2,s2,need-1))return true;P.reset(v);}}
// far chart: groups = patches as in clsP (same z0, real diameter <=.05: cap 1 or 4, the patch of y one less) and the two sets of Lemma 18 (cap 12); all other candidates cap 1 each
static bool clqT(){int n=LW.size();CQst[0]++;if(n>500)return false;CQG.assign(n,-1);CQC.clear();auto ng=[&](int c){CQC.push_back(c);return (int)CQC.size()-1;};
  bool yin=false;for(int sg:{1,-1}){bool yy=inS0(YW,sg);yin|=yy;int g=-1;for(int i=0;i<n;i++)if(CQG[i]<0&&LW[i].R!=99&&inS0(LW[i],sg)){if(g<0)g=ng(yy?11:12);CQG[i]=g;}}
  for(int i=yin?0:-1;i<n;i++){if(i>=0&&CQG[i]>=0)continue;const W z=i<0?YW:LW[i];if(i>=0&&(z.R==99||!z.fine)){CQG[i]=ng(1);continue;}Hu h={1e9,-1e9,1e9,-1e9};h.add(z);if(!h.ok()){if(i>=0)CQG[i]=ng(1);continue;}vector<W> v;vector<int> id;if(i>=0)v.push_back(z),id.push_back(i);for(int j=i+1;j<n;j++)if(CQG[j]<0&&LW[j].R!=99&&LW[j].fine&&eq0(z,LW[j])){Hu k=h;k.add(LW[j]);if(k.ok())h=k,id.push_back(j),v.push_back(LW[j]);}
    int c=capT(v,i<0);if(c>90)c=999;int g=ng(i<0?c-1:c);for(int j:id)CQG[j]=g;}
  clsW();if((int)MC_.size()!=n*n)return false;CQA.assign(n,B2());CQI.assign(n,B2());CQT.assign(n,B2());for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){if(MC_[i*n+j]==1)CQI[i].set(j);if(MC_[i*n+j]==2)CQT[i].set(j);}
  B2 P;for(int i=0;i<n;i++)if(CQC[CQG[i]]>0)P.set(i);CQN=0;CQbest=0;bool r=cqS(P,CQC,{},GOAL);CQst[r?(CQN>CQL?2:3):1]++;return !r;}

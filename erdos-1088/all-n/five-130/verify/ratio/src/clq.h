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
static bool clqW(){int n=LW.size();CQst[0]++;if(n>250)return false;CQG.assign(n,-1);CQC.clear();auto ng=[&](int c){CQC.push_back(c);return (int)CQC.size()-1;};
  if(CAPR>0){D c2=CAPR*CAPR*(1-1e-12);static const int cp[3]={K0CAP,4,4},ix[3]={0,3,4};for(int k=0;k<3;k++){int g=-1;for(int i=0;i<n;i++)if(LW[i].R!=99&&LW[i].U[ix[k]].h<=c2){if(g<0)g=ng(cp[k]);CQG[i]=g;}}}
  if(PATCH){Hu Y={YW.x.l,YW.x.h,YW.h.l,YW.h.h};if(Y.ok()){vector<int> m;for(int i=0;i<n;i++)if(CQG[i]<0&&LW[i].R!=99){Hu h=Y;h.add(LW[i]);if(h.ok())Y=h,m.push_back(i);}int g=ng(Y.cap()-1);for(int i:m)CQG[i]=g;}
    if(LCAP>0)for(D m:{.5,-.5}){int g=-1;for(int i=0;i<n;i++)if(CQG[i]<0&&LW[i].R!=99&&hypot(max(fabs(LW[i].x.l-m),fabs(LW[i].x.h-m)),max(fabs(LW[i].h.l),fabs(LW[i].h.h)))<=.05*(1-1e-9)){if(g<0)g=ng(LCAP);CQG[i]=g;}}
    for(int i=0;i<n;i++){if(CQG[i]>=0||LW[i].R==99)continue;Hu h={1e9,-1e9,1e9,-1e9};h.add(LW[i]);if(!h.ok())continue;vector<int> m={i};for(int j=i+1;j<n;j++)if(CQG[j]<0&&LW[j].R!=99){Hu k=h;k.add(LW[j]);if(k.ok())h=k,m.push_back(j);}int g=ng(h.cap());for(int j:m)CQG[j]=g;}}
  for(int i=0;i<n;i++)if(CQG[i]<0)CQG[i]=ng(1);
  clsW();if((int)MC_.size()!=n*n)return false;CQA.assign(n,B2());CQI.assign(n,B2());CQT.assign(n,B2());for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){if(MC_[i*n+j]==1)CQI[i].set(j);if(MC_[i*n+j]==2)CQT[i].set(j);}
  B2 P;for(int i=0;i<n;i++)P.set(i);CQN=0;CQbest=0;bool r=cqS(P,CQC,{},GOAL);CQst[r?(CQN>CQL?2:3):1]++;
  if(r&&getenv("CDIAG")&&CQst[3]==atoi(getenv("CDIAG"))){for(size_t g=0;g<CQC.size();g++){B2 Q;int k=0;D x=0,h=0;for(int i=0;i<n;i++)if(CQG[i]==g)Q.set(i),k++,x+=LW[i].x.l,h+=LW[i].h.l;if(!k)continue;int m=0;for(;m<14;m++){CQN=0;if(!cqS(Q,vector<int>(CQC.size(),99),{},m+1))break;}printf("  group %.3f %.3f n %d cap %d clique %d\n",x/k,h/k,k,CQC[g],m);}
    int m=GOAL;CQN=0;while(m<60&&(CQN=0,cqS(P,CQC,{},m+1)))m++;printf(" y %.5f %.5f max %d (limit %d)\n",YW.x.l,YW.h.l,m,CQN>CQL);}
  return !r;}

// cover finder (engine). For each profile line "d:b ...": family search
// (k copies of a bottom-1 difference + a copies of p + c copies of q), then optional full branch-and-bound over all
// multisets on D strictly below the family best (exact mintop if it finishes within the node limit).
// usage: cover r exact(0/1) nodelimit < profiles > lines "top status d:k ... | profile"   status: exact / ub
#include <bits/stdc++.h>
using namespace std;
typedef bitset<1088> BS;
int r,T; int nd, D[80], B[80];
static int leastrun(const BS&S){ BS A=S; int len=1; while(2*len<=r){ A&=(A>>len); len*=2; } if(len<r) A&=(A>>(r-len));
  if(A.none()) return -1; return (int)A._Find_first()+r-1; }
int best; vector<int> bestk; long long nodes, LIM; bool cut;
static void bb(int i,int base,const BS&S,vector<int>&k,int tot){
  if(++nodes>LIM){cut=true;return;}
  if(base+r-1>=best) return;
  if(tot>0){ int u=leastrun(S); if(u>=0 && base+u<best){best=base+u; bestk=k;} }
  if(i>=nd) return;
  bb(i+1,base,S,k,tot);
  BS X=S; int c=0; while(base+(c+1)*B[i]+r-1<best){ c++; X|=(X<<D[i]); k[i]=c; bb(i+1,base+c*B[i],X,k,tot+c); if(cut) break; } k[i]=0; }
int main(int argc,char**argv){ r=atoi(argv[1]); T=r*(r+4)/3; int ex=atoi(argv[2]); LIM=atoll(argv[3]);
  string line; long long N=0,fails=0,cuts=0; int minm=1<<30;
  while(getline(cin,line)){ if(line.empty())continue; nd=0; {stringstream ss(line); string t; while(ss>>t){ sscanf(t.c_str(),"%d:%d",&D[nd],&B[nd]); nd++; }}
    N++; best=T; bestk.assign(nd,0);
    BS one; one[0]=1;
    for(int ni=0;ni<nd&&!(ex==2&&best<T);ni++) if(B[ni]==1) for(int pi=-1;pi<nd&&!(ex==2&&best<T);pi++){ if(pi==ni) continue; for(int qi=pi;qi<nd&&!(ex==2&&best<T);qi++){ if(qi==ni) continue; if(pi<0&&qi>=0) break; if(qi==pi&&pi>=0) continue;
      BS Sp=one; for(int a=(pi>=0);!(ex==2&&best<T);a++){ if(pi>=0&&a>0) Sp|=(Sp<<D[pi]); int bA=(pi>=0?a*B[pi]:0); if(bA+r-1>=best) break;
        BS Sq=Sp; for(int c=(qi>=0);!(ex==2&&best<T);c++){ if(qi>=0&&c>0) Sq|=(Sq<<D[qi]); int bF=bA+(qi>=0?c*B[qi]:0); if(bF+r-1>=best) break;
          BS S=Sq; for(int k=0;bF+k+r-1<best&&!(ex==2&&best<T);k++){ if(a+c+k>0){ int u=leastrun(S); if(u>=0&&bF+k+u<best){ best=bF+k+u; bestk.assign(nd,0); bestk[ni]+=k; if(pi>=0)bestk[pi]+=a; if(qi>=0)bestk[qi]+=c; } } S|=(S<<D[ni]); }
          if(qi<0) break; }
        if(pi<0) break; } } }
    string st=(ex==2)?"first":"ub";
    if(ex==2&&best>=T){ nodes=0; cut=false; vector<int> k(nd,0); bb(0,0,one,k,0); st=cut?"bb-cut":"bb"; if(cut) cuts++; }
    else if(ex==1){ nodes=0; cut=false; vector<int> k(nd,0); bb(0,0,one,k,0); st=cut?"ub-cut":"exact"; if(cut) cuts++; }
    if(best>=T){ fails++; printf("FAIL | %s\n",line.c_str()); continue; }
    minm=min(minm,T-1-best);
    printf("%d %s",best,st.c_str()); for(int i=0;i<nd;i++) if(bestk[i]) printf(" %d:%d",D[i],bestk[i]); printf(" | %s\n",line.c_str()); }
  fprintf(stderr,"r=%d T-1=%d profiles=%lld fails=%lld cuts=%lld minmargin(T-1-top)=%d\n",r,T-1,N,fails,cuts,minm);
}

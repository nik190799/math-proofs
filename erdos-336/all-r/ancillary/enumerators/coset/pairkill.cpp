// pairkill: for r, n, and every single label p / pair of labels {p,q} (p,q in [1,r], != n), take the
// profile with b_n = 1 and the MAXIMAL bottoms b_p = r+1-p, b_q = r+1-q, and search a witness multiset
// k*g_n + a*g_p + c*g_q whose sum contains an r-run with top <= T-1 (first witness, node budget).
// By the monotonicity lemma the same multiset gives a run with top <= that top for every profile with n, p, q in D
// and b_n = 1 (bottoms can only be lower). Output (cover.cpp format, checkable by cert_check.py):
//   "top first n:k p:a q:c | n:1 p:Bp q:Bq"     and on stderr a summary.
// usage: pairkill r n budget > kills.txt
#include <bits/stdc++.h>
using namespace std;
typedef bitset<1088> BS;
int r,T,n;
static int leastrun(const BS&S){ BS A=S; int len=1; while(2*len<=r){ A&=(A>>len); len*=2; } if(len<r) A&=(A>>(r-len));
  if(A.none()) return -1; return (int)A._Find_first()+r-1; }
long long budget;
// returns top or -1; fills a,c,k
static int fam(int p,int q,int&ra,int&rc,int&rk){
  int Bp=r+1-p, Bq=q>0?r+1-q:0; long long nodes=0; BS one; one[0]=1;
  BS Sp=one;
  for(int a=0;;a++){ if(a>0) Sp|=(Sp<<p); int bA=a*Bp; if(bA+r-1>=T) break;
    BS Sq=Sp;
    for(int c=0;;c++){ if(q>0&&c>0) Sq|=(Sq<<q); int bF=bA+c*Bq; if(bF+r-1>=T) break;
      BS S=Sq;
      for(int k=0;bF+k+r-1<T;k++){ if(++nodes>budget) return -2;
        if(a+c+k>0){ int u=leastrun(S); if(u>=0&&bF+k+u<T){ ra=a;rc=c;rk=k; return bF+k+u; } }
        S|=(S<<n); }
      if(q<=0) break; } }
  return -1; }
int main(int argc,char**argv){ r=atoi(argv[1]); n=atoi(argv[2]); budget=atoll(argv[3]); T=r*(r+4)/3;
  int ns=0,np=0,cut=0,tot=0;
  for(int p=1;p<=r;p++) if(p!=n) for(int q=0;q<=r;q++){ if(q==n) continue; if(q>0&&q<=p) continue; if(q==0) ; 
      tot++; int a,c,k; int top=fam(p,q,a,c,k);
      if(top==-2){cut++; continue;} if(top<0) continue;
      if(q==0) ns++; else np++;
      { map<int,int> K,Bm; Bm[n]=1; Bm[p]=r+1-p; if(q>0) Bm[q]=r+1-q; if(k) K[n]=k; if(a) K[p]=a; if(q>0&&c) K[q]=c;
        printf("%d first",top); for(auto&e:K) printf(" %d:%d",e.first,e.second); printf(" |");
        for(auto&e:Bm) printf(" %d:%d",e.first,e.second); printf("\n"); } }
  fprintf(stderr,"r=%d n=%d T-1=%d tested=%d singlekills=%d pairkills=%d budgetcuts=%d\n",r,n,T-1,tot,ns,np,cut);
}

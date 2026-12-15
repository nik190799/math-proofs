/* independent engine: even untwisted core, PC abstract model.
   For each r, even n (2n>r+3, 3n>2r-6, n<=r), odd unit A<n/2: labels = core values A,2A,n-A,n-2A and lifts +n (<=r).
   Each label absent or (b,t). Search for a state: PC (<=1 missed point), helpers (t=1 => r+2-b, r+2-b-d in D),
   no BCP (integer-coprime pairs incl n with b_n=1), a ±θ and a ±2θ edge label, and NO leaf condition.
   Env: MUT (leaf slack 3 -> 3-MUT), NOHELP (t=1 free), DROP (leaf index to drop). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int r,n,m,A,K; int val[8],cls[8],lo[8],hi[8];
int MUT=0,NOHELP=0,DROP=-1;
int nopt[8]; int ob[8][128], ot[8][128];
int pres[8]; int curb[8],curt[8];
long long wins=0, states=0; int printed=0;
int cov[4096];
int idx(int d){for(int i=0;i<K;i++) if(val[i]==d) return i; return -1;}
int inD(int d){ if(d==n) return 1; int i=idx(d); return i>=0 && pres[i]; }
int leafok(void){
  int s=3-MUT;
  int iA=idx(A), iB=idx(2*A), iAp=idx(n-A), iBp=idx(n-2*A), iL=idx(2*n-2*A);
  #define P(i) ((i)>=0 && pres[i])
  #define DL(i) (curb[i]-m)
  int A_=P(iA), B_=P(iB), Ap=P(iAp), Bp=P(iBp), L_=P(iL);
  if(DROP!=1 && B_&&Ap&&DL(iB)<=s&&DL(iAp)<=s) return 1;
  if(DROP!=3 && A_&&Bp&&DL(iA)<=s&&DL(iBp)<=A+s) return 1;
  if(DROP!=4 && B_&&Bp&&DL(iB)<=s&&DL(iBp)<=A+s) return 1;
  if(DROP!=5 && B_&&Bp&&DL(iB)<=A+s&&DL(iBp)<=A+s) return 1;
  if(DROP!=6 && A_&&DL(iA)<=s-A) return 1;
  if(DROP!=7 && B_&&DL(iB)<=s-A) return 1;
  if(DROP!=8 && Bp&&DL(iBp)<=A+s && 2*A>=n-m-2) return 1;
  if(DROP!=9 && Bp&&DL(iBp)<=s+3*A-n) return 1;
  if(DROP!=11 && L_&&curb[iL]<=m+A-n+s) return 1;
  if(DROP!=12 && Ap&&DL(iAp)<=s+A-n) return 1;
  return 0;
}
int pcok(void){
  memset(cov,0,sizeof(int)*(n+1));
  int e1=0,e2=0;
  for(int i=0;i<K;i++) if(pres[i]){
    int l=r+1+curt[i]-curb[i]-val[i]; if(l<=0) continue;
    if(cls[i]==1||cls[i]==-1) e1=1; else e2=1;
    int st[2],ns=0;
    if(cls[i]==1){st[0]=0;ns=1;} else if(cls[i]==2){st[0]=0;st[1]=A;ns=2;}
    else if(cls[i]==-1){st[0]=n-A;ns=1;} else {st[0]=n-2*A;st[1]=n-A;ns=2;}
    for(int k=0;k<ns;k++){ if(l>=n){cov[0]++;cov[n]--;continue;}
      int s=st[k], e=s+l; if(e<=n){cov[s]++;cov[e]--;} else {cov[s]++;cov[n]--;cov[0]++;cov[e-n]--;} }
  }
  if(!e1||!e2) return 0;
  int c=0,miss=0; for(int i=0;i<n;i++){c+=cov[i]; if(c==0){miss++; if(miss>1) return 0;}}
  return 1;
}
int bcp(int i,int j){ /* labels i,j (j=-1 means n) */
  int p=val[i], q=(j<0)?n:val[j]; if(gcd(p,q)!=1) return 0;
  int bq=(j<0)?1:curb[j]; int mx=curb[i]>bq?curb[i]:bq; return mx+p+q<=r+2;
}
void rec(int i){
  if(i==K){ states++;
    if(leafok()) return; if(!pcok()) return;
    wins++; if(printed<0){printed++; printf("WIN r=%d n=%d A=%d:",r,n,A);
      for(int k=0;k<K;k++) if(pres[k]) printf(" %d(b%d,t%d,l%d)",val[k],curb[k],curt[k],r+1+curt[k]-curb[k]-val[k]); printf("\n");}
    return; }
  if(!pres[i]){rec(i+1);return;}
  for(int o=0;o<nopt[i];o++){ curb[i]=ob[i][o]; curt[i]=ot[i][o];
    int bad=bcp(i,-1); for(int j=0;j<i&&!bad;j++) if(pres[j]&&bcp(i,j)) bad=1;
    if(bad) continue; rec(i+1); }
}
void addcut(int*c,int*nc,int x){c[(*nc)++]=x;}
int main(int argc,char**argv){
  int r0=atoi(argv[1]), r1=atoi(argv[2]);
  if(getenv("MUT")) MUT=atoi(getenv("MUT")); if(getenv("NOHELP")) NOHELP=1; if(getenv("DROP")) DROP=atoi(getenv("DROP"));
  for(r=r0;r<=r1;r++){ long long w0=wins, s0=states;
   for(n=2;n<=r;n+=2){ if(!(2*n>r+3 && 3*n>2*r-6)) continue; m=r-n;
    for(A=1;2*A<n;A+=2){ if(gcd(A,n)!=1) continue;
      int base[4]={A,2*A,n-A,n-2*A}, bc[4]={1,2,-1,-2}; K=0;
      for(int k=0;k<4;k++){val[K]=base[k];cls[K]=bc[k];K++;}
      for(int k=0;k<4;k++) if(base[k]+n<=r){val[K]=base[k]+n;cls[K]=bc[k];K++;}
      for(int k=0;k<K;k++){lo[k]=val[k]<n?2:1; hi[k]=r+1-val[k];}
      for(int S=1;S<(1<<K);S++){
        for(int k=0;k<K;k++) pres[k]=(S>>k)&1;
        int ok=1;
        for(int k=0;k<K;k++) if(pres[k]){
          int c[64],nc=0; int d=val[k];
          int s=3-MUT;
          if(d==A){addcut(c,&nc,m+s);addcut(c,&nc,m+s-A);}
          if(d==2*A){addcut(c,&nc,m+s);addcut(c,&nc,m+A+s);addcut(c,&nc,m+s-A);}
          if(d==n-A){addcut(c,&nc,m+s);addcut(c,&nc,m+s+A-n);}
          if(d==n-2*A){addcut(c,&nc,m+A+s);addcut(c,&nc,m+s+3*A-n);}
          if(d==2*n-2*A){addcut(c,&nc,m+A-n+s);}
          for(int j=0;j<K;j++) if(j!=k&&pres[j]) addcut(c,&nc,r+2-d-val[j]);
          addcut(c,&nc,r+2-d-n);
          int no=0;
          /* t=0 candidates */
          int cand[80],ncand=0; cand[ncand++]=lo[k];
          for(int q=0;q<nc;q++){int x=c[q]+1; if(x>lo[k]&&x<=hi[k]) cand[ncand++]=x;}
          for(int q=0;q<ncand;q++){int dup=0; for(int z=0;z<no;z++) if(ob[k][z]==cand[q]&&ot[k][z]==0) dup=1;
            if(!dup){ob[k][no]=cand[q];ot[k][no]=0;no++;}}
          /* t=1 options */
          if(NOHELP){ for(int q=0;q<ncand;q++){ int b=cand[q]; if(b>=2&&b<=hi[k]){ob[k][no]=b;ot[k][no]=1;no++;} } }
          else for(int h=1;h<=r;h++){ if(!(h==n|| (idx(h)>=0&&pres[idx(h)]))) continue;
            int h1=h+d; if(!(h1==n||(idx(h1)>=0&&pres[idx(h1)]))) continue;
            int b=r+2-h1; if(b>=2&&b>=lo[k]&&b<=hi[k]){ob[k][no]=b;ot[k][no]=1;no++;} }
          nopt[k]=no; if(no==0) ok=0;
        }
        if(!ok) continue;
        rec(0);
      }
    }
   }
   printf("r=%d states=%lld wins=%lld\n",r,states-s0,wins-w0); fflush(stdout);
  }
  return 0;
}

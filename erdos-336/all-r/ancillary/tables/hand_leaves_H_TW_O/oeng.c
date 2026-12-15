/* oeng.c : independent adversary engine for Theorem O (odd core) leaf completeness.
   For each (r, n odd, A unit < n/2) enumerate states of all core values (A,2A,n-A,n-2A and rho+n reps),
   each absent or (b,t); constraints: b range, case L (b>=2 for d<n), t=1 needs b>=2 and helpers r+2-b, r+2-b-d in D,
   no BCP on all integer-coprime pairs of D (n in D, b_n=1), both classes (+-theta, +-2theta) carry an edge label,
   PC (union of gap arcs misses <= 1 point). Report states where no leaf condition holds.
   Candidate-b reduction: for t=0 lowering b to the largest candidate <= b keeps everything (monotone); t=1 b pinned by helpers.
   usage: oeng r [mmin] [flags]  flags bit0: NOHELP (t=1 free), bit1: drop L11, bit2: drop L12, bit3: verbose */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
int r,n,m,A,flags;
int nv; int val[8], cls[8]; /* cls 0:+th 1:+2th 2:-th 3:-2th */
int nst[8]; int stb[8][1024], stt[8][1024]; /* option list; stb=-1 absent */
int curb[8], curt[8];
long long wins, leaves_checked;
int st0(int c,int k){ /* k-th arc start of class c, returns -1 if none */
  if(c==0) return k==0?0:-1;
  if(c==1) return k==0?0:(k==1?A:-1);
  if(c==2) return k==0?n-A:-1;
  return k==0?n-2*A:(k==1?n-A:-1);
}
int present(int d){ if(d==n) return 1; for(int i=0;i<nv;i++) if(val[i]==d && curb[i]>0) return 1; return 0;}
int bof(int d){ for(int i=0;i<nv;i++) if(val[i]==d && curb[i]>0) return curb[i]; return -1;}
/* leaf test on current (partial) assignment; returns 1 if some leaf holds */
int leafholds(void){
  int bA=bof(A), bB=bof(2*A), bAp=bof(n-A), bBp=bof(n-2*A), bBpn = (n-2*A<=m)?bof(2*n-2*A):-1;
#define OK(b,c) ((b)>0 && (b)<=m+(c))
  if(OK(bB,3)&&OK(bAp,3)) return 1;              /* L1 */
  if(OK(bA,3)&&OK(bBp,A+3)) return 2;            /* L3 */
  if(OK(bB,3)&&OK(bBp,A+3)) return 4;            /* L4 */
  if(OK(bB,A+3)&&OK(bBp,A+3)) return 5;          /* L5 */
  if(OK(bA,3-A)) return 6;                        /* L6 */
  if(OK(bB,3-A)) return 7;                        /* L7 */
  if(OK(bBp,A+3) && 2*A>=n-m-2) return 8;         /* L8 */
  if(OK(bBp,3+3*A-n)) return 9;                   /* L9 */
  if(!(flags&2) && bBpn>0 && bBpn<=m+A-n+3) return 11; /* L11 */
  if(!(flags&4) && OK(bAp,3+A-n)) return 12;      /* L12 */
  return 0;
}
int bcpbad(int i){ /* value i just assigned: check BCP vs n and earlier assigned j<i */
  int d=val[i], b=curb[i];
  if(gcd(d,n)==1 && (b>1?b:1)+d+n<=r+2) return 1;
  for(int j=0;j<i;j++) if(curb[j]>0){ int e=val[j]; if(gcd(d,e)==1){ int mb=b>curb[j]?b:curb[j]; if(mb+d+e<=r+2) return 1; } }
  return 0;
}
static char cov[100000];
void finalcheck(void){
  leaves_checked++;
  /* helpers */
  for(int i=0;i<nv;i++) if(curb[i]>0 && curt[i]==1 && curb[i]<2) return;
  for(int i=0;i<nv;i++) if(curb[i]>0 && curt[i]==1 && !(flags&1)){
    int e1=r+2-curb[i], e2=e1-val[i];
    if(!present(e1)||!present(e2)) return;
  }
  /* both classes carry edge labels */
  int e1c=0,e2c=0;
  for(int i=0;i<nv;i++) if(curb[i]>0){ int l=r+1-curb[i]-val[i]+curt[i]; if(l>=1){ if(cls[i]==0||cls[i]==2) e1c=1; else e2c=1; } }
  if(!e1c||!e2c) return;
  /* PC */
  memset(cov,0,n);
  for(int i=0;i<nv;i++) if(curb[i]>0){ int l=r+1-curb[i]-val[i]+curt[i]; if(l<=0) continue; if(l>n) l=n;
    for(int k=0;k<2;k++){ int s=st0(cls[i],k); if(s<0) continue; for(int x=0;x<l;x++) cov[(s+x)%n]=1; } }
  int miss=0; for(int x=0;x<n;x++) if(!cov[x]) miss++;
  if(miss>1) return;
  if(leafholds()) return;
  wins++;
  if(wins<=5 || (flags&8)){
    printf("WIN r=%d n=%d m=%d A=%d miss=%d :",r,n,m,A,miss);
    for(int i=0;i<nv;i++) if(curb[i]>0) printf(" %d[c%d]:b%d(d%d)t%d l%d",val[i],cls[i],curb[i],curb[i]-m,curt[i],r+1-curb[i]-val[i]+curt[i]);
    printf("\n");
  }
}
void dfs(int i){
  if(i==nv){ finalcheck(); return; }
  for(int k=0;k<nst[i];k++){
    curb[i]=stb[i][k]; curt[i]=stt[i][k];
    if(curb[i]>0){ if(bcpbad(i)) continue; if(leafholds()) continue; }
    dfs(i+1);
  }
  curb[i]=-1;
}
void addopt(int i,int b,int t){ for(int k=0;k<nst[i];k++) if(stb[i][k]==b&&stt[i][k]==t) return; stb[i][nst[i]]=b; stt[i][nst[i]]=t; nst[i]++; }
int main(int argc,char**argv){
  r=atoi(argv[1]); int mmin=argc>2?atoi(argv[2]):4; flags=argc>3?atoi(argv[3]):0;
  long long totwins=0, totpairs=0;
  for(n=(r+4+1)/2; n<=r; n++){
    if(n%2==0) continue; if(3*n<=2*r-6) continue; if(2*n<=r+3) continue;
    m=r-n; if(m<mmin) continue;
    for(A=1; 2*A<n; A++){
      if(gcd(A,n)!=1) continue;
      totpairs++;
      nv=0;
      int base[4]={A,2*A,n-A,n-2*A};
      for(int c=0;c<4;c++){ val[nv]=base[c]; cls[nv]=c; nv++; if(base[c]<=m){ val[nv]=base[c]+n; cls[nv]=c; nv++; } }
      /* candidate lists */
      for(int i=0;i<nv;i++){
        int d=val[i]; nst[i]=0; addopt(i,-1,0);
        int lo = d<n?2:1; if(d<n && m+3-d>lo) lo=m+3-d; int hi=r+1-d; if(lo>hi) continue;
        int cand[64], nc=0; cand[nc++]=lo; cand[nc++]=hi;
        int th[8], nt=0;
        if(d==A){th[nt++]=3; th[nt++]=3-A;}
        if(d==2*A){th[nt++]=3; th[nt++]=A+3; th[nt++]=3-A;}
        if(d==n-A){th[nt++]=3; th[nt++]=3+A-n;}
        if(d==n-2*A){th[nt++]=A+3; th[nt++]=3+3*A-n;}
        for(int k=0;k<nt;k++) cand[nc++]=m+th[k]+1;
        if(d==2*n-2*A) cand[nc++]=m+A-n+3+1;
        for(int j=0;j<nv;j++) if(j!=i && gcd(d,val[j])==1) cand[nc++]=r+3-d-val[j];
        if(flags&16){ for(int b=lo;b<=hi;b++){ addopt(i,b,0); addopt(i,b,1);} }
        else for(int k=0;k<nc;k++){ int b=cand[k]; if(b<lo) b=lo; if(b>hi) continue; addopt(i,b,0); }
        /* t=1 options */
        if(flags&16){}
        else if(flags&1){ for(int k=0;k<nc;k++){ int b=cand[k]; if(b<lo) b=lo; if(b<2||b>hi) continue; addopt(i,b,1);} }
        else for(int j=-1;j<nv;j++){ int e1 = j<0? n: val[j]; int b=r+2-e1; if(b<lo||b>hi||b<2) continue;
          int e2=e1-d; int okk = (e2==n); for(int q=0;q<nv;q++) if(val[q]==e2) okk=1; if(okk) addopt(i,b,1); }
      }
      for(int i=0;i<nv;i++) curb[i]=-1;
      long long w0=wins; dfs(0); totwins+=wins-w0; 
    }
  }
  printf("r=%d mmin=%d flags=%d pairs=%lld leafnodes=%lld wins=%lld\n",r,mmin,flags,totpairs,leaves_checked,totwins);
  return 0;
}

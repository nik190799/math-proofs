/* Own worst-case model for Lemma H' (fixer 3N), written from the definitions.
   Cases on Z/N: Nbar (K = N/g+g-2 copies, crude), Ubar (K = c'-1+ceil(N/c')-1, crude), S1bar, S2bar (exact
   least subset sums mod n, best split).  Fixer: one copy of 3N, bottom r+1-3N (worst).
   S-case reps d+ = a+jN, d- = (N-a)+jN (<= r, not == 0 mod N), l at shape minimum (S1: N-1; S2: l+ = N-a-1, l- = a
   after a -> -a symmetry; we try BOTH orientations), b = r+1+t-l-d, b >= 2 if d < n, >= 1 if d > n,
   t = 1 allowed iff HELP: (mode 0) l and l+d are <= r and == 0 or +-a mod N  [3N, N, n all allowed: conservative]
                              (mode 1) always (no helper clause).  */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
int r,n,N,T,mode; ll best;
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
ll Cof(int k,int*v,int*c,ll*bb){ static ll dist[4000],nd[4000];
  for(int i=0;i<n;i++)dist[i]=-1; dist[0]=0;
  for(int a=0;a<k;a++) for(int cc=0;cc<c[a];cc++){ for(int i=0;i<n;i++)nd[i]=dist[i];
    for(int x=0;x<n;x++) if(dist[x]>=0){int y=(x+v[a])%n; ll s=dist[x]+v[a]; if(nd[y]<0||s<nd[y])nd[y]=s;} for(int i=0;i<n;i++)dist[i]=nd[i]; }
  ll M=0; for(int i=0;i<n;i++){ if(dist[i]<0) return 1LL<<50; if(dist[i]>M)M=dist[i]; }
  ll s=0; for(int a=0;a<k;a++) s+=c[a]*bb[a]; return s+M+(M+r+n-1)/n; }
int okc(int x,int a){ if(x<1||x>r) return 0; int y=x%N; return y==0||y==a||y==N-a; }
ll bott(int d,int l,int a){ int lo=d<n?2:1; int t=0; ll b1=r+2-l-d;
  if(b1>=lo && b1>=2 && (mode==1 || (okc(l,a)&&okc(l+d,a)))) t=1;
  ll b=r+1+t-l-d; if(b<lo) return -1; return b; }
int main(int argc,char**argv){ int r0=atoi(argv[1]),r1=atoi(argv[2]); mode=atoi(argv[3]);
  for(r=r0;r<=r1;r++){ T=r*(r+4)/3; ll ws=1LL<<50; char w[160]=""; int fails=0, npairs=0;
    for(n=2;n<=r;n++){ if(n%2||2*n<=r+3) continue; N=n/2; if(3*N>r) continue; npairs++;
      int FV=3*N; ll FB=r+1-3*N; ll tg=T+n-r, C;
      for(int g=2;g<=N/2;g++) if(N%g==0){ int K=N/g+g-2; C=(ll)(K+1)*(r+1)+((ll)K*r+FV+r+n-1)/n;
        if(tg-C<ws){ws=tg-C;sprintf(w,"Nbar n=%d g=%d",n,g);} if(C>tg)fails++; }
      for(int c=2;c<=N/2;c++){ int K=c-1+(N+c-1)/c-1; C=(ll)(K+1)*(r+1)+((ll)K*r+FV+r+n-1)/n;
        if(tg-C<ws){ws=tg-C;sprintf(w,"Ubar n=%d c=%d",n,c);} if(C>tg)fails++; }
      for(int a=1;a<N;a++){ if(gcd(a,N)!=1) continue;
        for(int d=a; d<=r; d+=N){ if(d%N==0) continue; ll b=bott(d,N-1,a); if(b<0) continue;
          int v[2]={d,FV},c[2]={N-1,1}; ll bb[2]={b,FB}; C=Cof(2,v,c,bb);
          if(tg-C<ws){ws=tg-C;sprintf(w,"S1 n=%d a=%d d=%d",n,a,d);} if(C>tg)fails++; }
        if(a>N-2) continue;
        for(int dp=a; dp<=r; dp+=N) for(int dm=N-a; dm<=r; dm+=N){
          ll bp=bott(dp,N-a-1,a), bm=bott(dm,a,a); if(bp<0||bm<0) continue;
          ll Cb=1LL<<50; for(int i=0;i<=N-1;i++){ int v[3]={dp,dm,FV},c[3]={i,N-1-i,1}; ll bb[3]={bp,bm,FB}; ll C2=Cof(3,v,c,bb); if(C2<Cb)Cb=C2; }
          if(tg-Cb<ws){ws=tg-Cb;sprintf(w,"S2 n=%d a=%d d+=%d d-=%d",n,a,dp,dm);} if(Cb>tg)fails++; }
      } }
    printf("r=%d pairs=%d fails=%d minslack=%lld (%s)\n",r,npairs,fails,npairs?ws:0,w); fflush(stdout); }
}

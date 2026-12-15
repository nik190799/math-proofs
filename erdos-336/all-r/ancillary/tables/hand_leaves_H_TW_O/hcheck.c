/* hcheck.c: exact worst-case evaluation of the Lemma H and Theorem TW case covers,
   written from the case descriptions. Exact least subset sums mod n (DP), worst bottoms.
   Model: S-cases: unit a mod N, reps d+ = a + jN <= r, d- = (N-a) + jN <= r; l+ = N-a-1, l- = a (shape minimum);
   tau = r+1+t-l, t = 1 iff allowed (helpers l and l+d are labels: <= r and == 0 or +-a mod N, and b >= 2);
   b >= 2 for d < n, b >= 1 for d > n (case L); N copy: b_N = r+1-N.  Crude cases (Nbar, Ubar, Z-U): tau <= r+1, M <= sum d.
   usage: hcheck mode r0 r1   mode 0 = Lemma H, 1 = TW, 2 = Lemma H without helper clause */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int r,n,N,T; int FV,FB; /* fixer label value (N, or 3N with env FIX3N) and its bottom */ long long dist[1000],nd[1000];
long long Cof(int k,int*v,int*c,int*bb){
  for(int i=0;i<n;i++) dist[i]=-1; dist[0]=0;
  for(int a=0;a<k;a++) for(int cc=0;cc<c[a];cc++){ memcpy(nd,dist,sizeof(long long)*n);
    for(int x=0;x<n;x++) if(dist[x]>=0){int y=(x+v[a])%n; long long s=dist[x]+v[a]; if(nd[y]<0||s<nd[y]) nd[y]=s;} memcpy(dist,nd,sizeof(long long)*n);}
  long long M=0; for(int i=0;i<n;i++){ if(dist[i]<0) return 1LL<<40; if(dist[i]>M)M=dist[i]; }
  long long s=0; for(int a=0;a<k;a++) s+=(long long)c[a]*bb[a]; return s+M+(M+r+n-1)/n;
}
int mode;
int okclass(int x,int a){ if(x<1||x>r) return 0; int y=x%N; if(mode==1 && y==0) return x==n; return y==0||y==a||y==N-a; }
/* bottom of label d (residue class +-a mod N) with arc >= l, worst allowed t; returns -1 if infeasible */
int bott(int d,int l,int a){ int lo=d<n?2:1; int t=0;
  int b1=r+2-l-d; /* t=1 */ if(b1>=lo && b1>=2 && (mode==2 || (okclass(l,a)&&okclass(l+d,a)))) t=1;
  int b=r+1+t-l-d; if(b<lo) return -1; return b; }
int main(int argc,char**argv){
  mode=atoi(argv[1]); int r0=atoi(argv[2]), r1=atoi(argv[3]);
  for(r=r0;r<=r1;r++){ T=r*(r+4)/3; long long worstslack=1LL<<40; char wc[200]=""; int fails=0;
    for(n=(r+5)/2*1;n<=r;n++){ if(n%2||2*n<=r+3) continue; N=n/2; FV=N; FB=r+1-N; if(getenv("FIX3N")){ if(3*N>r) continue; FV=3*N; FB=r+1-3*N; } long long tg=T+n-r; long long C;
      /* crude cases */
      if(mode!=1){
        for(int g=2;g<=N/2;g++) if(N%g==0){ int K=N/g+g-2; C=(long long)(K+1)*(r+1)+((long long)K*r+FV+r+n-1)/n; if(tg-C<worstslack){worstslack=tg-C;sprintf(wc,"Nbar n=%d g=%d",n,g);} if(C>tg){fails++; if(fails<6)printf("FAIL r=%d n=%d Nbar g=%d C=%lld tg=%lld\n",r,n,g,C,tg);} }
        for(int c=2;c<=N/2;c++){ int K=c-1+(N+c-1)/c-1; C=(long long)(K+1)*(r+1)+((long long)K*r+FV+r+n-1)/n; if(tg-C<worstslack){worstslack=tg-C;sprintf(wc,"Ubar n=%d c'=%d",n,c);} if(C>tg){fails++; if(fails<6)printf("FAIL r=%d n=%d Ubar c'=%d C=%lld tg=%lld\n",r,n,c,C,tg);} }
      } else {
        int K=N/2+2; C=(long long)K*(r+1)+((long long)K*r+r+n-1)/n; if(tg-C<worstslack){worstslack=tg-C;sprintf(wc,"ZU n=%d",n);} if(C>tg){fails++; if(fails<6)printf("FAIL r=%d n=%d ZU C=%lld tg=%lld\n",r,n,C,tg);}
      }
      /* S cases */
      for(int a=1;a<N;a++){ if(gcd(a,N)!=1) continue;
        /* S1: one rep d = a + jN with l >= N-1 */
        for(int dp=a; dp<=r; dp+=N){ if(dp%n==0) continue; int b=bott(dp,N-1,a); if(b<0) continue;
          if(mode!=1){ int v[2]={dp,FV},c[2]={N-1,1},bb[2]={b,FB}; C=Cof(2,v,c,bb);
            if(tg-C<worstslack){worstslack=tg-C;sprintf(wc,"S1 n=%d a=%d d=%d",n,a,dp);} if(C>tg){fails++; if(fails<6)printf("FAIL r=%d n=%d S1 a=%d d=%d C=%lld tg=%lld\n",r,n,a,dp,C,tg);} }
          else { /* N copies of d + fixer of other twist: f == +-d + N (mod n), f <= r, b_f = r+1-f */
            for(int f=1;f<=r;f++){ int x=f%n; int dd=dp%n; if(x!=(dd+N)%n && x!=((n-dd)+N)%n) continue; int v[2]={dp,f},c[2]={N,1},bb[2]={b,r+1-f}; C=Cof(2,v,c,bb);
              if(tg-C<worstslack){worstslack=tg-C;sprintf(wc,"ZS1 n=%d a=%d d=%d f=%d",n,a,dp,f);} if(C>tg){fails++; if(fails<6)printf("FAIL r=%d n=%d ZS1 a=%d d=%d f=%d C=%lld tg=%lld\n",r,n,a,dp,f,C,tg);} } }
        }
        if(a>N-2) continue;
        int u=N-a, v_=a-1;
        for(int dp=a; dp<=r; dp+=N) for(int dm=N-a; dm<=r; dm+=N){ if(dp%n==0||dm%n==0) continue;
          int bp=bott(dp,N-a-1,a), bm=bott(dm,a,a); if(bp<0||bm<0) continue;
          if(mode!=1){ int v[3]={dp,dm,FV},c[3]={u,v_,1},bb[3]={bp,bm,FB}; int k=3; if(v_==0){v[1]=FV;c[1]=1;bb[1]=FB;k=2;}
            C=Cof(k,v,c,bb);
            if(getenv("BESTSPLIT")){ for(int i=0;i<=N-1;i++){ int vv[3]={dp,dm,FV},cc[3]={i,N-1-i,1},b3[3]={bp,bm,FB}; long long C2=Cof(3,vv,cc,b3); if(C2<C) C=C2; } } if(tg-C<worstslack){worstslack=tg-C;sprintf(wc,"S2 n=%d a=%d d+=%d d-=%d",n,a,dp,dm);} if(C>tg){fails++; if(fails<6)printf("FAIL r=%d n=%d S2 a=%d d+=%d d-=%d C=%lld tg=%lld\n",r,n,a,dp,dm,C,tg);} }
          else { int same = ((dp+dm)%n==0); /* d- == -d+ mod n => same twist */
            if(same){ for(int f=1;f<=r;f++){ int x=f%n; int dd=dp%n; if(x!=(dd+N)%n && x!=((n-dd)+N)%n) continue;
                int v[3]={dp,dm,f},c[3]={u+1,v_,1},bb[3]={bp,bm,r+1-f}; int k=3; if(v_==0){v[1]=f;c[1]=1;bb[1]=r+1-f;k=2;}
                C=Cof(k,v,c,bb);
                if(getenv("BESTSPLIT")){ for(int i=0;i<=N;i++){ int vv[3]={dp,dm,f},cc[3]={i,N-i,1},b3[3]={bp,bm,r+1-f}; long long C2=Cof(3,vv,cc,b3); if(C2<C) C=C2; } }
                if(tg-C<worstslack){worstslack=tg-C;sprintf(wc,"ZS2s n=%d a=%d d+=%d d-=%d f=%d",n,a,dp,dm,f);} if(C>tg){fails++; if(fails<6)printf("FAIL r=%d n=%d ZS2same a=%d d+=%d d-=%d f=%d C=%lld tg=%lld\n",r,n,a,dp,dm,f,C,tg);} } }
            else { int v[2]={dp,dm},c[2]={u+1,v_+1},bb[2]={bp,bm}; C=Cof(2,v,c,bb);
              if(getenv("BESTSPLIT")){ for(int i=1;i<=N;i++){ int vv[2]={dp,dm},cc[2]={i,N+1-i}; long long C2=Cof(2,vv,cc,bb); if(C2<C) C=C2; } } if(tg-C<worstslack){worstslack=tg-C;sprintf(wc,"ZS2d n=%d a=%d d+=%d d-=%d",n,a,dp,dm);} if(C>tg){fails++; if(fails<6)printf("FAIL r=%d n=%d ZS2diff a=%d d+=%d d-=%d C=%lld tg=%lld\n",r,n,a,dp,dm,C,tg);} }
          }
        }
      }
    }
    printf("mode=%d r=%d fails=%d worstslack=%lld at %s\n",mode,r,fails,worstslack,wc); fflush(stdout);
  }
  return 0;
}

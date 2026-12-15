#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
static long best[4096];
// least sums for x copies of p, y of q, optional fill f (fc=1)
long evalcov(int n,int r,int p,int x,int q,int y,int f,int fc,long *M){
  for(int i=0;i<n;i++) best[i]=-1;
  for(int i=0;i<=x;i++) for(int j=0;j<=y;j++) for(int t=0;t<=fc;t++){
    long s=(long)i*p+(long)j*q+(long)t*f; int res=s%n; if(best[res]<0||s<best[res]) best[res]=s; }
  long mx=0; for(int i=0;i<n;i++){ if(best[i]<0) return -1; if(best[i]>mx) mx=best[i]; }
  *M=mx; return 0;
}
static long cdiv(long a,long b){return (a+b-1)/b;}
int main(int argc,char**argv){ int r0=atoi(argv[1]),r1=atoi(argv[2]);
  long ncase=0,nbound=0,nunc=0,ntgt=0;
  for(int r=r0;r<=r1;r++){ long T=(long)r*(r+4)/3;
   for(int n=2;n<=r;n+=2){ if(2*n<r+4||3*n<2*r-5) continue; int m=r-n; long TGT=T+n-r; double nn=n;
    for(int A=1;A<=n/2-1;A+=2){ if(gcd(A,n)!=1) continue;
     int B=2*A, Ap=n-A, Bp=n-2*A;
     int fl[4]={A,n-A,A+n,2*n-A};
     for(int L=0;L<10;L++){
      // leaf: 0 L1,1 L3,2 L4,3 L5,4 L6,5 L12,6 L7,7 L11,8 L9,9 L8
      int p=0,x=0,q=0,y=0,usef=0; long bp=0,bq=0; double U=0; int ok=1;
      #define CAP(c,d) ({ long _c=(c); long _u=r+1-(d); _c<_u?_c:_u; })
      switch(L){
       case 0: p=B;x=cdiv((long)(n-1)*(n-A),2L*n); q=Ap;y=cdiv((long)(n-1)*A,n); bp=CAP(m+3,B); bq=CAP(m+3,Ap);
         U=(m+3)*((nn+A)/2+2)+ (double)A*(n-A)+n+A+nn/4+4.5; break;
       case 1: p=A;x=cdiv((long)(n-1)*(n-2*A),n); q=Bp;y=cdiv((long)(n-1)*A,n); bp=CAP(m+3,A); bq=CAP(m+A+3,Bp);
         U=(n-A+2.0)*(m+3)+(double)A*(n-A)+n+nn/8+4; break;
       case 2: case 3: p=B;x=cdiv((long)(n-1)*(n-2*A),2L*n); q=Bp;y=cdiv((long)(n-1)*A,n); bp=CAP(L==2?m+3:m+A+3,B); bq=CAP(m+A+3,Bp); usef=1;
         if(L==2) U=(nn/2+2)*(m+3)+(double)A*(n-A+1)+n+r+nn/8+7; else U=(nn/2+2)*(m+A+3)+(double)A*(n-2*A)+9*nn/8+r+7; break;
       case 4: p=A;x=n-1;bp=CAP(m+3-A,A); if(A>m+2) ok=0; U=(n-1.0)*(m+3)+m+5; break;
       case 5: p=Ap;x=n-1;bp=CAP(m+3-Ap,Ap); if(Ap>m+2) ok=0; U=(n-1.0)*(m+3)+m+5; break;
       case 6: p=B;x=n/2-1;bp=CAP(m+3-A,B);usef=1; if(A>m+2) ok=0; U=(nn/2-1)*(m+3+A)+r+A+6; break;
       case 7: p=2*n-2*A;x=n/2-1; if(p>r||A<n-m-2) ok=0; bp=CAP((long)r+3-A-p,p);usef=1; U=(nn/2-1)*(r+3-A)+r+n-A+6; break;
       case 8: p=Bp;x=n/2-1;bp=CAP(m+3+3*A-n,Bp);usef=1; U=(nn/2-1)*(m+3+A)+r+nn/2-A+6; break;
       case 9: p=Bp;x=n/2-1;bp=CAP(m+A+3,Bp);usef=1; if(2*A<n-m-2) ok=0; U=(nn/2-1)*(m+n+3-A)+r+nn/2-A+6; break;
      }
      if(!ok||bp<1||(y>0&&bq<1)) continue;
      for(int fi=0;fi<(usef?4:1);fi++){ int f=usef?fl[fi]:0; if(usef&&f>r) continue; long bf=usef?(r+1-f):0;
        long M; if(evalcov(n,r,p,x,q,y,f,usef,&M)<0){nunc++; printf("UNCOV r=%d n=%d A=%d L=%d\n",r,n,A,L); continue;}
        long C=bp*x+bq*y+bf+M+cdiv(M+r,n); ncase++;
        if(!(C<U)){nbound++; printf("BOUND r=%d n=%d A=%d L=%d C=%ld U=%.2f\n",r,n,A,L,C,U);}
        if(C>TGT){ntgt++; if(r>=40) printf("TGT r=%d n=%d A=%d L=%d C=%ld TGT=%ld\n",r,n,A,L,C,TGT);}
      }
     }
    }
   }
  }
  printf("DONE r=%d..%d cases=%ld boundfail=%ld uncovered=%ld tgtfail=%ld\n",r0,r1,ncase,nbound,nunc,ntgt);
}

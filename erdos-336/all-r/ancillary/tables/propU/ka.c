// independent: exact K(n,c), (S) classification, Prop U checks, closure counts.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
static int *nx,*pv;
int Kex(int n,int c){ // min x+y
  int g=gcd(c,n), L=n/g;
  for(int i=0;i<L;i++){nx[i]=(i+1)%L;pv[i]=(i-1+L)%L;}
  int maxgap=g; int best=(L-1)+g-1;
  for(int j=L-1;j>=1;j--){
    long p=((long)j*c)%n; int id=p/g;
    int a=pv[id], b=nx[id]; nx[a]=b; pv[b]=a;
    int gap=((b-a+L)%L)*g; if(gap==0) gap=n;
    if(gap>maxgap) maxgap=gap;
    int k=(j-1)+maxgap-1; if(k<best) best=k;
  }
  return best;
}
int isS(int n,int c){ for(int q=1;q<=3;q++) for(int s=-3;s<=3;s++){ long v=((long)q*c - s)%n; if(v<0)v+=n; if(v==0) return 1;} return 0;}
int inList(int n,int c){ // the enumerated list of h5 Prop U
  #define EQ(x) ((((long)(x))%n+n)%n==c)
  for(int s=-3;s<=3;s++) if(s && EQ(s)) return 1;
  if(n%2==0){int N=n/2; if(EQ(N)||EQ(1+N)||EQ(-1+N)) return 1;}
  else { for(int s=-3;s<=3;s+=2){ /* c = s/2 */ if(((2L*c - s)%n+n)%n==0) return 1; } }
  if(n%3){ for(int s=-2;s<=2;s++) if(s && ((3L*c-s)%n+n)%n==0) return 1; }
  else { int k=n/3; if(EQ(k)||EQ(2*k)) return 1; for(int j=1;j<=2;j++){ if(EQ(1+j*k)||EQ(-1+j*k)) return 1;} }
  return 0;
}
long TGT(long r,long m){ return (r*(r+4))/3 - m; }
long Ccount(long K,long r,long n){ return K*(r+1) + ((K+1)*r + n-1)/n; }
int main(int argc,char**argv){
  int N0=atoi(argv[1]),N1=atoi(argv[2]);
  nx=malloc(sizeof(int)*(N1+2)); pv=malloc(sizeof(int)*(N1+2));
  long listmis=0, blviol=0, ubviol=0, fail168=0; long nfailsmall=0;
  int *Kc=malloc(sizeof(int)*(N1+2));
  for(int n=N0;n<=N1;n++){
    int kmaxB=-1;
    for(int c=1;c<n;c++){
      int K=Kex(n,c); Kc[c]=K;
      int S=isS(n,c); if(S!=inList(n,c)){listmis++; if(listmis<10) printf("LISTMIS n=%d c=%d S=%d\n",n,c,S);}
      if(!S){ if(K>kmaxB)kmaxB=K; if(K> n/4.0+14.5){ubviol++; printf("UBVIOL n=%d c=%d K=%d\n",n,c,K);} }
      // BL for primitive short vectors
      for(int a=-7;a<=7;a++)for(int b=-7;b<=7;b++){ if(a*a+b*b>=64|| (a==0&&b==0)) continue;
        if((((long)a+(long)b*c)%n+n)%n) continue;
        int prim=1; int gg=gcd(a,b); for(int d=2;d<=gg;d++) if(gg%d==0 && (((long)(a/d)+(long)(b/d)*c)%n+n)%n==0) prim=0;
        if(!prim) continue; int M=abs(a)>abs(b)?abs(a):abs(b);
        double bd=(double)n/M+1.5*(abs(a)+abs(b))-2; if(K>bd+1e-9){blviol++; printf("BLVIOL n=%d c=%d u=(%d,%d) K=%d bd=%.2f\n",n,c,a,b,K,bd);} }
      // small-r m<=3 failures of non-S
      if(!S) for(int m=0;m<=3;m++){ long r=n+m; if(r<19||r>=168) continue; if(m>n-4) continue;
         if(Ccount(K,r,n)>TGT(r,m)){ nfailsmall++; printf("SMALLFAIL r=%ld n=%d m=%d c=%d K=%d C=%ld T=%ld\n",r,n,m,c,K,Ccount(K,r,n),TGT(r,m)); } }
    }
    if(kmaxB>=0) for(int m=0;m<=n-4;m++){ long r=n+m; if(r<168) continue; if(Ccount(kmaxB,r,n)>TGT(r,m)){fail168++; printf("FAIL168 r=%ld n=%d m=%d K=%d\n",r,n,m,kmaxB);} }
  }
  printf("DONE n=%d..%d listmis=%ld ubviol=%ld blviol=%ld fail168=%ld smallfail=%ld\n",N0,N1,listmis,ubviol,blviol,fail168,nfailsmall);
}

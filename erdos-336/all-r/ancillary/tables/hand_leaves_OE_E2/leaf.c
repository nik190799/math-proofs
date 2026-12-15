/* independent leaf checker for Theorem OE (even n). Builds each leaf cover explicitly at worst bottoms,
   exact least representatives, C = sum b + M + ceil((M+r)/n); target T+n-r. Worst fill over all ±θ fills. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define INF 1000000000L
static long best[5000];
int r,n; long T;
long evalF(int k,int*d,long*b,int*c){ /* up to 3 labels */
  for(int i=0;i<n;i++) best[i]=INF;
  int c0=c[0], c1=k>1?c[1]:0, c2=k>2?c[2]:0;
  for(int i=0;i<=c0;i++) for(int j=0;j<=c1;j++) for(int z=0;z<=c2;z++){
    long s=(long)i*d[0]+(k>1?(long)j*d[1]:0)+(k>2?(long)z*d[2]:0);
    int res=s%n; if(s<best[res]) best[res]=s; }
  long M=0,sb=0; for(int i=0;i<n;i++){ if(best[i]>=INF) return -1; if(best[i]>M) M=best[i]; }
  for(int i=0;i<k;i++) sb+=b[i]*c[i];
  return sb+M+(M+r+n-1)/n;
}
long capb(int d,long cap){ long w=r+1-d; return cap<w?cap:w; }
int main(int argc,char**argv){
  int rlo=atoi(argv[1]), rhi=atoi(argv[2]), step=argc>3?atoi(argv[3]):1;
  const char* nm[]={"L1","L3","L4","L5","L6","L7","L8","L9","L11","L12"};
  for(r=rlo;r<=rhi;r+=step){ T=(long)r*(r+4)/3; long worst[10]; int wn[10],wa[10]; for(int i=0;i<10;i++){worst[i]=INF;wn[i]=wa[i]=0;}
   long nfail[10]={0}; long ncase[10]={0};
   for(n=2;n<=r;n+=2){ if(!(2*n>r+3 && 3*n>2*r-6)) continue; int m=r-n; long tgt=T+n-r;
    for(int A=1;2*A<n;A+=2){ int g=n,v=A; while(v){int t=g%v;g=v;v=t;} if(g!=1) continue;
      int B=2*A, Ap=n-A, Bp=n-2*A;
      int fills[4]; int nf=0; int fc[4]={A,n-A,A+n,2*n-A}; for(int i=0;i<4;i++) if(fc[i]<=r) fills[nf++]=fc[i];
      for(int L=0;L<10;L++){
        int d[3]; long b[3]; int c[3]; int k=0, usefill=0; long cap1, cap2; double V; int kk;
        long C=-2;
        switch(L){
        case 0: /* L1 PCL (B,A') j=2,j'=1,k=2 */ cap1=capb(B,m+3); cap2=capb(Ap,m+3); if(cap1<1||cap2<1) continue;
          kk=2; V=(double)(n-1)*B*Ap/(kk*n); d[0]=B;b[0]=cap1;c[0]=(int)ceil(V/B-1e-9); d[1]=Ap;b[1]=cap2;c[1]=(int)ceil(V/Ap-1e-9); k=2; break;
        case 1: /* L3 PCL (A,B') k=1 */ cap1=capb(A,m+3); cap2=capb(Bp,m+A+3); if(cap1<1||cap2<1) continue;
          kk=1; V=(double)(n-1)*A*Bp/(kk*n); d[0]=A;b[0]=cap1;c[0]=(int)ceil(V/A-1e-9); d[1]=Bp;b[1]=cap2;c[1]=(int)ceil(V/Bp-1e-9); k=2; break;
        case 2: case 3: cap1=capb(B,L==2?m+3:m+A+3); cap2=capb(Bp,m+A+3); if(cap1<1||cap2<1) continue;
          kk=2; V=(double)(n-1)*B*Bp/(kk*n); d[0]=B;b[0]=cap1;c[0]=(int)ceil(V/B-1e-9); d[1]=Bp;b[1]=cap2;c[1]=(int)ceil(V/Bp-1e-9); k=2; usefill=1; break;
        case 4: cap1=capb(A,(long)m+3-A); if(cap1<1) continue; d[0]=A;b[0]=cap1;c[0]=n-1;k=1; break;
        case 5: cap1=capb(B,(long)m+3-A); if(cap1<1) continue; d[0]=B;b[0]=cap1;c[0]=n/2-1;k=1;usefill=1; break;
        case 6: if(2*A<n-m-2) continue; cap1=capb(Bp,(long)m+A+3); if(cap1<1) continue; d[0]=Bp;b[0]=cap1;c[0]=n/2-1;k=1;usefill=1; break;
        case 7: cap1=capb(Bp,(long)m+3+3*A-n); if(cap1<1) continue; d[0]=Bp;b[0]=cap1;c[0]=n/2-1;k=1;usefill=1; break;
        case 8: if(2*n-2*A>r) continue; cap1=capb(2*n-2*A,(long)m+A-n+3); if(cap1<1) continue; d[0]=2*n-2*A;b[0]=cap1;c[0]=n/2-1;k=1;usefill=1; break;
        case 9: cap1=capb(Ap,(long)m+3+A-n); if(cap1<1) continue; d[0]=Ap;b[0]=cap1;c[0]=n-1;k=1; break;
        }
        if(usefill){ long worstC=-1; for(int f=0;f<nf;f++){ d[k]=fills[f]; b[k]=r+1-fills[f]; c[k]=1; long Cf=evalF(k+1,d,b,c); if(Cf<0){worstC=INF+1;break;} if(Cf>worstC) worstC=Cf; } C=worstC; }
        else C=evalF(k,d,b,c);
        ncase[L]++;
        long marg = (C<0||C>INF)? -INF : tgt-C;
        if(C<0||C>INF) printf("NOCOVER r=%d n=%d A=%d leaf %s\n",r,n,A,nm[L]);
        if(marg<0) nfail[L]++;
        if(marg<worst[L]){worst[L]=marg;wn[L]=n;wa[L]=A;}
      }
    }}
   printf("r=%d",r); for(int L=0;L<10;L++) if(ncase[L]) printf(" %s:%ld(n%d,A%d)%s",nm[L],worst[L],wn[L],wa[L],nfail[L]?"FAIL":""); printf("\n");
  }
}

/* leafc.c: exact cost of each Theorem-O leaf cover at the worst bottoms allowed by the leaf condition,
   worst fill (any +-theta value f <= r with b_f = r+1-f). Exact least subset sums mod n.
   Also (mode 1) best over x,y in a window near the prescribed counts, to separate "cover too weak" from "arith slip".
   usage: leafc r0 r1 [mmin] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int r,n,m,A,T;
static long long dist[200000];
/* F given as list of (value, copies); returns M or -1 if not all residues */
long long Mof(int k,int*v,int*c){
  for(int i=0;i<n;i++) dist[i]=-1; dist[0]=0;
  for(int a=0;a<k;a++) for(int cc=0;cc<c[a];cc++){
    int d=v[a]%n; long long dv=v[a];
    /* 0/1 update: iterate residues in an order safe for single use: copy */
    static long long nd[200000]; memcpy(nd,dist,sizeof(long long)*n);
    for(int x=0;x<n;x++) if(dist[x]>=0){ int y=(x+d)%n; long long s=dist[x]+dv; if(nd[y]<0||s<nd[y]) nd[y]=s; }
    memcpy(dist,nd,sizeof(long long)*n);
  }
  long long M=0; for(int i=0;i<n;i++){ if(dist[i]<0) return -1; if(dist[i]>M) M=dist[i]; } return M;
}
long long Cof(int k,int*v,int*c,int*b){
  long long M=Mof(k,v,c); if(M<0) return 1LL<<40;
  long long s=0; for(int a=0;a<k;a++) s+=(long long)c[a]*b[a];
  return s+M+(M+r+n-1)/n;
}
int main(int argc,char**argv){
  int r0=atoi(argv[1]), r1=atoi(argv[2]); int mmin=argc>3?atoi(argv[3]):4;
  for(r=r0;r<=r1;r++){
    T=r*(r+4)/3; long long minmarg[13]; int arg[13][2]; for(int i=0;i<13;i++){minmarg[i]=1LL<<40;}
    int fails=0;
    for(n=(r+5)/2;n<=r;n++){ if(n%2==0||3*n<=2*r-6||2*n<=r+3) continue; m=r-n; if(m<mmin) continue;
      long long target=T+n-r;
      for(A=1;2*A<n;A++){ if(gcd(A,n)!=1) continue;
        int B=2*A, Ap=n-A, Bp=n-2*A;
        int fv[4], nf=0; fv[nf++]=A; fv[nf++]=Ap; if(A+n<=r) fv[nf++]=A+n; if(2*n-A<=r) fv[nf++]=2*n-A;
        for(int L=1;L<=12;L++){
          int v[3],c[3],b[3],k=0; int needfill=0; int lo;
          #define LOB(d) ((d)<n? ( (m+3-(d))>2?(m+3-(d)):2 ):1)
          #define SETB(i,d,thr) { v[i]=d; b[i]=m+(thr); if(b[i]>r+1-(d)) b[i]=r+1-(d); if(b[i]<LOB(d)) goto skip; }
          double V; int p,q,kk;
          switch(L){
          case 1: SETB(0,B,3); SETB(1,Ap,3); p=B;q=Ap;kk=2; V=(double)(n-1)*p*q/(kk*n); c[0]=(int)ceil(V/p-1e-12); c[1]=(int)ceil(V/q-1e-12); k=2; break;
          case 3: SETB(0,A,3); SETB(1,Bp,A+3); p=A;q=Bp;kk=1; V=(double)(n-1)*p*q/(kk*n); c[0]=(int)ceil(V/p-1e-12); c[1]=(int)ceil(V/q-1e-12); k=2; break;
          case 4: case 5: SETB(0,B,(L==4?3:A+3)); SETB(1,Bp,A+3); p=B;q=Bp;kk=2; V=(double)(n-1)*p*q/(kk*n); c[0]=(int)ceil(V/p-1e-12); c[1]=(int)ceil(V/q-1e-12); k=2; needfill=1; break;
          case 6: SETB(0,A,3-A); c[0]=n-1; k=1; break;
          case 7: SETB(0,B,3-A); c[0]=(n-1)/2; k=1; needfill=1; break;
          case 8: if(2*A<n-m-2) goto skip; SETB(0,Bp,A+3); c[0]=(n-1)/2; k=1; needfill=1; break;
          case 9: SETB(0,Bp,3+3*A-n); c[0]=(n-1)/2; k=1; needfill=1; break;
          case 11: if(2*n-2*A>r) goto skip; v[0]=2*n-2*A; b[0]=m+A-n+3; if(b[0]<1) goto skip; c[0]=(n-1)/2; k=1; needfill=1; break;
          case 12: SETB(0,Ap,3+A-n); c[0]=n-1; k=1; break;
          default: goto skip;
          }
          { long long worst=0;
            if(needfill){ for(int f=0;f<nf;f++){ v[k]=fv[f]; b[k]=r+1-fv[f]; c[k]=1; long long C=Cof(k+1,v,c,b); if(C>worst) worst=C; } }
            else worst=Cof(k,v,c,b);
            long long mg=target-worst;
            if(mg<minmarg[L]){minmarg[L]=mg; arg[L][0]=n; arg[L][1]=A;}
            if(mg<0){ fails++; if(fails<=10) printf("FAIL r=%d n=%d A=%d L%d C=%lld target=%lld\n",r,n,A,L,worst,target); }
          }
          skip:;
        }
      }
    }
    printf("r=%d fails=%d minmarg:",r,fails); for(int L=1;L<=12;L++) if(minmarg[L]<(1LL<<39)) printf(" L%d:%lld(n%d,A%d)",L,minmarg[L],arg[L][0],arg[L][1]); printf("\n"); fflush(stdout);
  }
  return 0;
}

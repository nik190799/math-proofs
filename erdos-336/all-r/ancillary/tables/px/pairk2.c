/* exact two-label cover count K(n,c) = min over x,y of x+y such that
   {i + k c : 0<=i<=x, 0<=k<=y} = Z/n  (alpha-coordinates, alpha a unit, gamma = c*alpha any label).
   K(n,c) = min_y [ y + maxgap({k c : k<=y}) - 1 ], computed by reverse deletion in a cyclic linked list.
   Then for each r in [r0,r1] and n with 2n>r+3, 3n>2r-6, n<=r: crude bound C <= K(r+1)+ceil((K+1)r/n)
   (labels <= r, tau <= r+1) vs target T+n-r. Prints every failing (r,n,c) with c in [2,n/2] (c ~ -c), its K,
   the min over the pair (also using gamma as the unit when gcd(c,n)=1), and a relation type.
   usage: pairk2 r0 r1 [verbose] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
static long Tf(long r){return r*(r+4)/3;}
static int nxt[100000],prv[100000],pos[100000];
static int Kexact(int n,int c){
  /* points k*c mod n for k=0..Y where Y = order-1 (all distinct points) */
  int g=gcd(c,n); int ord=n/g; int Y=ord-1;
  static char in[100000]; memset(in,0,n);
  for(int k=0;k<=Y;k++){ pos[k]=(int)((long)k*c%n); in[pos[k]]=1; }
  /* build cyclic list over present points in increasing order */
  int first=-1,last=-1;
  for(int x=0;x<n;x++) if(in[x]){ if(first<0) first=x; else { nxt[last]=x; prv[x]=last; } last=x; }
  nxt[last]=first; prv[first]=last;
  int maxgap=0; for(int x=0;x<n;x++) if(in[x]){ int d=(nxt[x]-x+n)%n; if(d==0) d=n; if(d>maxgap) maxgap=d; }
  int best=Y+maxgap-1;
  for(int k=Y;k>=1;k--){ /* delete point k*c, then set has k points 0..k-1 */
    int x=pos[k]; int a=prv[x],b=nxt[x]; nxt[a]=b; prv[b]=a;
    int d=(b-a+n)%n; if(d==0) d=n; if(d>maxgap) maxgap=d;
    int K=(k-1)+maxgap-1; if(K<best) best=K;
  }
  return best;
}
static int inv(int a,int n){ for(int x=1;x<n;x++) if((long)a*x%n==1) return x; return -1; }
static const char* rtype(int n,int c){
  /* relation type of gamma = c alpha: smallest (q,s) with q*gamma = s*alpha i.e. q c = s mod n */
  static char buf[64]; int bq=0,bs=0,bn=1<<30;
  for(int q=1;q<=8;q++) for(int s=-8;s<=8;s++){ if(((long)q*c - s)%n==0){ int nn=q*q+s*s; if(nn<bn){bn=nn;bq=q;bs=s;} } }
  if(bn>=64) return "none(>=64)";
  sprintf(buf,"%d*g=%d*a",bq,bs); return buf;
}
int main(int argc,char**argv){
  int r0=atoi(argv[1]), r1=atoi(argv[2]); int verbose=argc>3?atoi(argv[3]):1;
  int nmax=r1; int **K=malloc(sizeof(int*)*(nmax+1));
  for(int n=5;n<=nmax;n++){ K[n]=malloc(sizeof(int)*n); for(int c=0;c<n;c++) K[n][c]=(c==0)?1<<29:Kexact(n,c); }
  long totfail=0;
  for(int r=r0;r<=r1;r++){
    long tg0=Tf(r); int rfail=0;
    for(int n=(r+4)/2;n<=r;n++){
      if(2*n<=r+3 || 3*n<=2*r-6) continue;
      long tg=tg0+n-r; int m=r-n;
      for(int c=2;c<=n/2;c++){
        if(c==n-1||c==1) continue;
        int k=K[n][c]; if(K[n][n-c]<k) k=K[n][n-c];
        if(gcd(c,n)==1){ int ci=inv(c,n); int k2=K[n][ci]; if(k2<k) k=k2; }
        long C=(long)k*(r+1)+((long)(k+1)*r+n-1)/n;
        if(C>tg){ rfail++; totfail++;
          if(verbose){ int cc=c; int g=gcd(c,n);
            const char*cls;
            int ci=(g==1)?inv(c,n):-1;
            if(n%2==1 && (cc==2||cc==n-2||ci==2||ci==n-2)) cls="CORE(+-2)";
            else if(n%2==0 && (cc==n/2+1||cc==n/2-1)) cls="CORE(+-1+n/2)";
            else if(n%2==0 && g==2 && (cc==2||cc==n-2)) cls="E2core(+-2,gcd2)";
            else if(g==n/2) cls="N/2";
            else cls="OTHER";
            printf("r=%d n=%d m=%d c=%d gcd=%d K=%d C=%ld tg=%ld over=%ld rel=%s %s\n",r,n,m,c,g,k,C,tg,C-tg,rtype(n,c),cls);
          }
        }
      }
    }
    if(!verbose) printf("r=%d fails=%d\n",r,rfail);
  }
  fprintf(stderr,"total fails %ld\n",totfail);
  return 0;
}

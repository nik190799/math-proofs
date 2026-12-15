#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* K(n,c) = min over y of y + (maxgap_y - 1), points {k c mod n, k=0..y} */
int K(int n,int c){
  static int nxt[5000],prv[5000]; static char in[5000];
  memset(in,0,n);
  /* maintain maxgap via multiset counts of gaps */
  static int cnt[5000]; memset(cnt,0,sizeof(int)*(n+1));
  in[0]=1; nxt[0]=0; prv[0]=0; cnt[n]=1; int mg=n;
  int best=n-1; /* y=0: x=n-1 */
  int p=0;
  for(int y=1;y<n;y++){
    p=(p+c)%n; if(in[p]) break;
    /* find predecessor: scan backward */
    int q=p; do{ q=(q-1+n)%n; }while(!in[q]);
    int s=nxt[q]; int g=(s-q+n)%n; if(g==0) g=n;
    cnt[g]--; int g1=(p-q+n)%n, g2=(s-p+n)%n; if(g2==0)g2=n; cnt[g1]++; cnt[g2]++;
    nxt[q]=p; prv[p]=q; nxt[p]=s; prv[s]=p; in[p]=1;
    while(mg>0 && cnt[mg]==0) mg--;
    int v=y+mg-1; if(v<best) best=v;
  }
  return best;
}
int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int inv(int a,int n){for(int x=1;x<n;x++) if((long)a*x%n==1) return x; return -1;}
int main(int argc,char**argv){
  int nlo=atoi(argv[1]), nhi=atoi(argv[2]);
  long viol=0, surv=0;
  for(int n=nlo;n<=nhi;n++){ if(n%2==0||n%3==0) continue;
    int i2=inv(2,n), i3=inv(3,n);
    int R[7]={1,2,i2,3,i3,(int)(3L*i2%n),(int)(2L*i3%n)};
    for(int m=0;m<=3;m++){ int r=n+m; if(r<26) continue; long T=(long)r*(r+4)/3, TGT=T+n-r;
      for(int c=2;c<=n-2;c++){ if(gcd(c,n)!=1) continue;
        int inR=0; for(int k=0;k<7;k++) if(c==R[k]||c==n-R[k]) inR=1;
        int k=K(n,c); long C=(long)k*(r+1)+((long)(k+1)*r+n-1)/n;
        if(C>TGT){ surv++; if(!inR){ viol++; printf("survivor outside ratio set n=%d m=%d c=%d K=%d C=%ld TGT=%ld\n",n,m,c,k,C,TGT);} }
      }
    }
  }
  printf("survivors %ld outside %ld\n",surv,viol);
}

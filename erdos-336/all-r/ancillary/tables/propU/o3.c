/* O3 checks. Part A: n<=NA exact K vs (i) basis-lemma bound for every primitive short u, (ii) Gauss box bound,
   (iii) "no |.|inf<=3 relation => K <= n/4+14.5". Part B: n<=NB all c: Gauss box bound, same claim, + crude count. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static int *nx,*pv,*pos; static char *inb;
int kexact(int n,int c){ int g=n,a=c; while(a){int t=g%a;g=a;a=t;} int ord=n/g; if(ord==1) return -1;
  for(int p=0;p<n;p++) inb[p]=0;
  for(int j=0;j<ord;j++){pos[j]=(int)((ll)j*c%n); inb[pos[j]]=1;}
  int first=-1,prev=-1; for(int p=0;p<n;p++) if(inb[p]){ if(first<0) first=p; else {nx[prev]=p;pv[p]=prev;} prev=p; }
  nx[prev]=first; pv[first]=prev; int maxgap=g, best=ord-1+maxgap-1;
  for(int y=ord-1;y>=1;y--){ int p=pos[y]; int a1=pv[p],b1=nx[p]; nx[a1]=b1; pv[b1]=a1;
     int gap=(b1-a1+n)%n; if(gap==0) gap=n; if(gap>maxgap) maxgap=gap; int K=(y-1)+maxgap-1; if(K<best) best=K; }
  return best; }
static ll md(ll a,ll n){a%=n; if(a<0)a+=n; return a;}
int inlat(int n,int c,int a,int b){ return md((ll)a+(ll)b*c,n)==0; }
int small(int n,int c){ for(int q=1;q<=3;q++) for(int s=-3;s<=3;s++) if(md((ll)q*c-s,n)==0) return 1; return 0; }
/* Gauss reduce basis (n,0),(-c,1); return box bound min over v+tu */
ll gbox(int n,int c, ll *u1o, ll*u2o){ ll u1=n,u2=0,v1=-c,v2=1;
  for(;;){ ll nu=u1*u1+u2*u2, nv=v1*v1+v2*v2; if(nv<nu){ll t;t=u1;u1=v1;v1=t;t=u2;u2=v2;v2=t;ll tt=nu;nu=nv;nv=tt;}
    ll dot=u1*v1+u2*v2; if(2*llabs(dot)<=nu) break; double mu=(double)dot/nu; ll k=llround(mu); if(k==0) k=(dot>0)?1:-1; v1-=k*u1; v2-=k*u2; }
  /* now u shortest */
  ll best=1LL<<60; ll cand[12]; int nc=0; cand[nc++]=0;
  if(u1){ ll t=(-v1)/u1; cand[nc++]=t-1;cand[nc++]=t;cand[nc++]=t+1; }
  if(u2){ ll t=(-v2)/u2; cand[nc++]=t-1;cand[nc++]=t;cand[nc++]=t+1; }
  for(int i=0;i<nc;i++){ ll t=cand[i]; ll w1=v1+t*u1,w2=v2+t*u2; ll L=llabs(u1)+llabs(u2)+llabs(w1)+llabs(w2)-2; if(L<best)best=L;}
  *u1o=u1;*u2o=u2; return best; }
ll TGT(ll r,ll m){ return (r*(r+4))/3 - m; }
ll CC(ll K,ll r,ll n){ return K*(r+1) + ((K+1)*r + n-1)/n; }
int main(int argc,char**argv){ int NA=atoi(argv[1]), NB=atoi(argv[2]); int NM=NB+5;
  nx=malloc(sizeof(int)*NM);pv=malloc(sizeof(int)*NM);pos=malloc(sizeof(int)*NM);inb=malloc(NM);
  long bad1=0,bad2=0,bad3=0,cnt=0, tight1=0; double minsl1=1e9;
  for(int n=7;n<=NA;n++) for(int c=1;c<n;c++){ int K=kexact(n,c); if(K<0) continue; cnt++;
    for(int b=0;b<=7;b++) for(int a=-7;a<=7;a++){ if(a*a+b*b>=64||(a==0&&b==0)) continue; if(b==0&&a<0) continue;
       if(!inlat(n,c,a,b)) continue; int prim=1; for(int d=2;d<=7;d++) if(a%d==0&&b%d==0&&inlat(n,c,a/d,b/d)) prim=0;
       if(!prim) continue; int M=abs(a)>b?abs(a):b, S=abs(a)+b; double bd=(double)n/M+1.5*S-2;
       if(K>bd+1e-9){bad1++; if(bad1<10)printf("BL viol n=%d c=%d u=(%d,%d) K=%d bd=%.2f\n",n,c,a,b,K,bd);} 
       if(bd-K<minsl1) minsl1=bd-K; }
    ll u1,u2; ll kb=gbox(n,c,&u1,&u2); if(K>kb){bad2++; if(bad2<10)printf("box viol n=%d c=%d K=%d kb=%lld\n",n,c,K,kb);} 
    if(!small(n,c) && 4.0*K>n+58){bad3++; printf("U viol n=%d c=%d K=%d\n",n,c,K);} }
  printf("PartA n<=%d pairs=%ld basis-lemma viol=%ld (min slack %.3f) box viol=%ld U viol=%ld\n",NA,cnt,bad1,minsl1,bad2,bad3);
  /* Part B */
  long badU=0, badC=0; ll worstmarg=1LL<<60; int lastfailr=0;
  for(int n=7;n<=NB;n++){ ll Kmax=0; for(int c=1;c<n;c++){ if(small(n,c)) continue; ll u1,u2; ll kb=gbox(n,c,&u1,&u2);
       if(4*kb>n+58){badU++; if(badU<10) printf("PartB U viol n=%d c=%d kb=%lld u=(%lld,%lld)\n",n,c,kb,u1,u2);} if(kb>Kmax)Kmax=kb; }
    ll Kh=(n+58)/4; /* floor(n/4+14.5) */
    for(ll r=n; 2*n>r+3 && 3*n>2*r-6; r++){ ll m=r-n; if(m>n-4) break;
       ll mg=TGT(r,m)-CC(Kmax,r,n); ll mh=TGT(r,m)-CC(Kh,r,n);
       if(mh<0 && r>lastfailr) lastfailr=r;
       if(r>=168 && mh<0){badC++; if(badC<10) printf("count fail (hand K) n=%d r=%lld\n",n,r);} 
       if(r>=168 && mg<worstmarg) worstmarg=mg; } }
  printf("PartB n<=%d: box>n/4+14.5 among non-small c: %ld; count fails with K=floor(n/4+14.5), r>=168: %ld; last failing r (any): %d; worst margin with actual max Kbox (r>=168): %lld\n",NB,badU,badC,lastfailr,worstmarg);
}

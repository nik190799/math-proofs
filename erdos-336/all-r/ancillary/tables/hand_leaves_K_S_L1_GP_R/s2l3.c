/* Theorem S2L covers on G(n,a) with exact cover value (least subset sum per residue by DP).
   mode 0: covers (A) all i, (B), (B1), (B2) as in the proof of Theorem S2L, r in [r0,r1].
   mode 1: exhaustive cover-form minimum over multisets of G(n,a)'s labels (small r). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
typedef long long ll;
int r,n,m; ll T;
static ll cdiv(ll a,ll b){return (a+b-1)/b;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int lab[8], bot[8], nl;
static ll least[4096]; static unsigned char *S; static ll Ssz=0;
/* exact cover value of multiset cnt[] over labels; returns LLONG_MAX if not covering */
static ll coverC(const int *cnt){
  ll sb=0; static ll dist[4096], nd[4096]; for(int i=0;i<n;i++) dist[i]=LLONG_MAX; dist[0]=0;
  for(int k=0;k<nl;k++){ sb+=(ll)cnt[k]*bot[k]; int d=lab[k]%n;
    for(int c=0;c<cnt[k];c++){ memcpy(nd,dist,sizeof(ll)*n); int ch=0;
      for(int x=0;x<n;x++) if(dist[x]!=LLONG_MAX){ int y=(x+d)%n; ll v=dist[x]+lab[k]; if(v<nd[y]){nd[y]=v;ch=1;} }
      memcpy(dist,nd,sizeof(ll)*n); if(!ch) break; } }
  ll M=0; for(int i=0;i<n;i++){ if(dist[i]==LLONG_MAX) return LLONG_MAX; if(dist[i]>M) M=dist[i]; }
  return sb+M+cdiv(M+r,n);
}
static void setG(int a){ nl=0; int L[4]={a,n-a,n-1,n-1-a}; int B[4]={m+3,m+2,m+2,m+2+a};
  for(int k=0;k<4;k++){ if(L[k]<=0) continue; int f=-1; for(int j=0;j<nl;j++) if(lab[j]==L[k]) f=j;
    if(f>=0){ if(B[k]<bot[f]) bot[f]=B[k]; } else { lab[nl]=L[k]; bot[nl]=B[k]; nl++; } } }
static int idx(int d){ for(int j=0;j<nl;j++) if(lab[j]==d) return j; return -1; }
int main(int argc,char**argv){ int mode=atoi(argv[1]); int r0=atoi(argv[2]), r1=atoi(argv[3]);
  long fails=0, tested=0;
  for(r=r0;r<=r1;r++){ T=(ll)r*(r+4)/3; ll minsl=LLONG_MAX; 
    for(n=(r+4+1)/2; n<=r; n++){ if(2*n<=r+3) continue; m=r-n; if(m>n-4) continue; ll tgt=T+n-r;
      for(int a=1;a<=n-2;a++){ if(gcd(a,n)!=1) continue; setG(a); tested++; ll best=LLONG_MAX; int cnt[8];
        if(mode==0){
          int ia=idx(a), ib=idx(n-a), ih=idx(n-1);
          int x0=(int)((ll)(n-1)*(n-a)/n); for(int i=(r>40?x0-1:0);i<=(r>40?x0+2:n-1);i++){ if(i<0||i>n-1) continue; memset(cnt,0,sizeof cnt); cnt[ia]+=i; cnt[ib]+=n-1-i; ll c=coverC(cnt); if(c<best) best=c; }
          int g = a<n-a? a: n-a; int s=n-2*g; int ig=idx(g), ing=idx(n-g);
          if(s>=3){ int U1=(int)cdiv(n-g,s); memset(cnt,0,sizeof cnt); cnt[ig]+=2*(U1-1)+1; cnt[ih]+=s-1; ll c=coverC(cnt); if(c<best) best=c; }
          if(s==1){ for(int y=(g-1+1)/2; y<=(g-1+1)/2; y++){ memset(cnt,0,sizeof cnt); cnt[ig]+=1; cnt[ih]+=y; cnt[ing]+=g; ll c=coverC(cnt); if(c<best) best=c; } }
          if(s==2){ int K=(int)cdiv(n/2-3,4); if(K<0) K=0; memset(cnt,0,sizeof cnt); cnt[ig]+=2*K+1; cnt[ing]+=2*K+1; cnt[ih]+=1; ll c=coverC(cnt); if(c<best) best=c; }
        } else {
          int lim=n+2; int c0,c1,c2,c3;
          for(c0=0;c0<=lim;c0++) for(c1=0;c0+c1<=lim;c1++) for(c2=0;c0+c1+c2<=lim && (nl>2||c2==0);c2++) for(c3=0;c0+c1+c2+c3<=lim && (nl>3||c3==0);c3++){
            cnt[0]=c0;cnt[1]=c1;cnt[2]=c2;cnt[3]=c3; ll c=coverC(cnt); if(c<best) best=c; }
        }
        if(best>tgt){ fails++; if(fails<=100) printf("FAIL r=%d n=%d a=%d best C=%lld tgt=%lld (excess %lld)\n",r,n,a,best,tgt,best-tgt); }
        else if(tgt-best<minsl) minsl=tgt-best;
      } }
    if(r<=40||r%100==0) printf("r=%d min slack %lld\n",r,minsl==LLONG_MAX?-1:minsl);
  }
  printf("mode %d r=%d..%d: tested (r,n,a) %ld, fails %ld\n",mode,r0,r1,tested,fails); }

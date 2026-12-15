#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static ll md(ll a,ll n){a%=n; if(a<0)a+=n; return a;}
static int *dif;
int covers(int n,ll c,int x,int y){ if(x>=n) return 1; for(int i=0;i<=n;i++) dif[i]=0;
  for(int j=0;j<=y;j++){ int s=(int)md((ll)j*c,n); int e=s+x; if(e<n){dif[s]++;dif[e+1]--;} else {dif[s]++;dif[n]--;dif[0]++;dif[e-n+1]--;} }
  int run=0; for(int i=0;i<n;i++){run+=dif[i]; if(run<=0) return 0;} return 1; }
ll TGT(ll r,ll m){ return (r*(r+4))/3 - m; }
ll CC(ll K,ll r,ll n){ return K*(r+1) + ((K+1)*r + n-1)/n; }
ll inv(ll a,ll n){ ll t=0,nt=1,rr=n,nr=md(a,n); while(nr){ll q=rr/nr,tmp=t-q*nt;t=nt;nt=tmp;tmp=rr-q*nr;rr=nr;nr=tmp;} if(rr!=1) return -1; return md(t,n);}
int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){ int NB=atoi(argv[1]); dif=malloc(sizeof(int)*(NB+2));
  /* 1. small-type classification */
  long badcls=0;
  for(int n=12;n<=NB;n++) for(int c=1;c<n;c++){ int sm=0; for(int q=1;q<=3;q++) for(int s=-3;s<=3;s++) if(md((ll)q*c-s,n)==0) sm=1; if(!sm) continue;
     int ok=0; ll cs[]={1,-1,2,-2,3,-3}; for(int i=0;i<6;i++) if(md(c-cs[i],n)==0) ok=1;
     ll i2=inv(2,n), i3=inv(3,n);
     if(i2>=0){ if(md(c-i2,n)==0||md(c+i2,n)==0||md(c-3*i2,n)==0||md(c+3*i2,n)==0) ok=1; }
     if(i3>=0){ if(md(c-i3,n)==0||md(c+i3,n)==0||md(c-2*i3,n)==0||md(c+2*i3,n)==0) ok=1; }
     if(n%2==0){ int N=n/2; if(c==N||md(c-1-N,n)==0||md(c+1+N,n)==0) ok=1; }
     if(n%3==0){ int k=n/3; for(int j=0;j<3;j++){ if(md(c-j*k,n)==0||md(c-1-j*k,n)==0||md(c+1-j*k,n)==0) ok=1; } }
     if(!ok){badcls++; if(badcls<5) printf("unclassified small n=%d c=%d\n",n,c);} }
  printf("1. small-relation classes n in [12,%d]: unclassified %ld\n",NB,badcls);
  /* 2. coset lane cover */
  long badcov=0, badcnt=0; int lastk=0;
  for(int n=15;n<=NB;n+=3){ int k=n/3; for(int j=1;j<=2;j++) for(int e=-1;e<=1;e+=2){ ll c=md(e+(ll)j*k,n);
      ll cp = (e==1)? c : md(-c,n); int jp = (e==1)? j : 3-j; /* cp = 1 + jp k */
      int yc = (jp==1)?1:0; int y=(k+1)/2; while(y%3!=yc) y++; int x=k+1-y; if(x<2||y<2||y>k-1){printf("range n=%d\n",n);}
      if(!covers(n,c,x,y)){badcov++; if(badcov<5)printf("coset cover fails n=%d c=%lld x=%d y=%d\n",n,c,x,y);} 
      for(ll r=n; 2*n>r+3 && 3*n>2*r-6; r++){ ll m=r-n; if(m<2) continue; if(m>n-4) break; if(TGT(r,m)<CC(k+1,r,n)){ if(k>lastk) lastk=k; if(k>=5){badcnt++; if(badcnt<5) printf("coset count fail n=%d r=%lld m=%lld\n",n,r,m);}} } } }
  printf("2. coset (3,3) lane cover K=k+1, n=3k in [15,%d]: coverage failures %ld; count failures at m>=2: %ld (largest failing k %d)\n",NB,badcov,badcnt,lastk);
  /* 3. V2 helpers */
  for(int c=1;c<=9;c++){ long nn=0,bc=0,bcnt=0; int lastn=0, lastnh=0; double maxexcess=-1e9;
    for(int n=40;n<=NB;n++){ if((n+c)%3) continue; int A=(n+c)/3; if(2*A>=n||gcd(A,n)!=1) continue; nn++;
      ll h1=2*A-c-1; ll cc=md(h1*inv(A,n),n); int x,y; double hb;
      if(c==1){ x=3; y=(n-4+3)/4; hb=n/4.0+5.5; }
      else if(c==2){ x=4; y=(n+7+4)/5; hb=n/5.0+8.5; /* here cc = -5/2 in A units; cover positions i + j cc */ }
      else if(c==3){ int k=n/3; x=5; y=(k+2+1)/2; hb=n/6.0+6.5; }
      else if(c%3){ /* basis lemma u=(c+3,c): use best box via scan */ x=-1;y=-1; hb=(double)n/(c+3)+1.5*(2*c+3)-2; }
      else { int g=c/3; x=-1;y=-1; hb=(double)n/(3*(g+1))+1.5*3*(2*g+1)-2; }
      if(x<0){ /* construct cover from u (primitive) and best v: find K by trying y from the box: search min x for y in a window */
         /* exact: minimal x for given y is maxgap-1; scan y up to n/2 and take best x+y (O(n) per y is too slow) -> use box bound via verifying u in lattice */
         int a=(c%3)?(c+3):3*(c/3+1), b=(c%3)?c:3*(c/3); if(md((ll)a+(ll)b*cc,n)!=0){printf("u not in lattice c=%d n=%d\n",c,n);} 
         /* v on adjacent line minimising L1: solve a*v2 - b*v1 = n with (v1 + v2 cc) = 0 mod n: search v2 in [-n/a-20, n/a+20] */
         ll best=1LL<<60; for(ll v2=-(n/b+30); v2<=n/b+30; v2++) for(int sg=-1;sg<=1;sg+=2){ ll num=(ll)a*v2 - sg*(ll)n; if(num% b) continue; ll v1=num/b; if(md(v1+v2*cc,n)) continue; ll L=llabs(v1)+llabs(v2); if(L<best)best=L; }
         ll K=a+b+best-2; if(K>hb+1e-9){bc++; if(bc<5)printf("basis bound exceeded c=%d n=%d K=%lld hb=%.2f\n",c,n,K,hb);} x=(int)K; y=0; /* K stored in x */
         for(int m=0;m<=3;m++){ ll r=n+m; if(TGT(r,m)<CC(K,r,n)){ if(n>lastn) lastn=n;} if(TGT(r,m)<CC((ll)hb,r,n)) {if(n>lastnh) lastnh=n;} }
         continue; }
      if(!covers(n,cc,x,y)){bc++; if(bc<5)printf("explicit cover fails c=%d n=%d\n",c,n);} 
      ll K=x+y; if(K>hb+1e-9){ if(K-hb>maxexcess) maxexcess=K-hb; }
      for(int m=0;m<=3;m++){ ll r=n+m; if(TGT(r,m)<CC(K,r,n)){ if(n>lastn) lastn=n;} if(TGT(r,m)<CC((ll)hb,r,n)) {if(n>lastnh) lastnh=n;} } }
    printf("3. V2 helper c=%d: %ld n in [40,%d]; cover/bound failures %ld; K above hand bound by up to %.2f; last n failing count (explicit K) %d, (hand bound) %d\n",c,nn,NB,bc,maxexcess,lastn,lastnh); }
}

/* E3-even independent engine. Usage: pc_e3_even nlo nhi [verbose]
   even n, 6|n, m in {0,1}, r=n+m; every unit A<n/2. PC model, worst bottoms t=1, helpers unused. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 512
#define INF 1000000000
typedef long long ll;
static int n,m,r,A,TGT,nl; static int val[8],jc[8],Lmax[8];
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
/* family: labels f[0..2], k3 copies of f[2] (0..2); Pareto list of (i,j,M) */
typedef struct { int d1,d2,d3,k3; int np; int *I,*J,*M; } Fam;
static Fam fam[400]; static int nfam;
static int best[MAXN];
static void build(int d1,int d2,int d3,int k3){
  Fam *F=&fam[nfam]; F->d1=d1;F->d2=d2;F->d3=d3;F->k3=k3; F->I=malloc(sizeof(int)*(n+1));F->J=malloc(sizeof(int)*(n+1));F->M=malloc(sizeof(int)*(n+1)); F->np=0;
  int v1=val[d1],v2=val[d2],v3=(k3?val[d3]:0); int lastj=INF;
  for(int i=0;i<n;i++){ for(int p=0;p<n;p++) best[p]=INF; int cov=0; int j;
    for(j=0;j<n && j<lastj;j++){ for(int a=0;a<=i;a++) for(int c=0;c<=k3;c++){ int v=a*v1+j*v2+c*v3; int p=v%n; if(best[p]==INF){best[p]=v;cov++;} else if(v<best[p]) best[p]=v; }
      if(cov==n) break; }
    if(cov==n && j<lastj){ int M=0; for(int p=0;p<n;p++) if(best[p]>M) M=best[p]; F->I[F->np]=i;F->J[F->np]=j;F->M[F->np]=M;F->np++; lastj=j; if(j==0) break; } }
  if(F->np>0) nfam++; else {free(F->I);free(F->J);free(F->M);} }
static int bot[8], pres[8];
static int cache=-1, cachep=0; static int fullscan=0;
static ll famcost(int f,int p){ Fam*F=&fam[f]; if(!pres[F->d1]&&F->I[p]>0) return -1; if(!pres[F->d2]&&F->J[p]>0) return -1; if(F->k3&&!pres[F->d3]) return -1;
  ll c=(ll)F->I[p]*bot[F->d1]+(ll)F->J[p]*bot[F->d2]+(ll)F->k3*(F->k3?bot[F->d3]:0); int M=F->M[p]; c+=M+(M+r+n-1)/n; return c; }
static ll bestcost(int *wf,int *wp){ if(cache>=0 && !fullscan){ ll c=famcost(cache,cachep); if(c>=0&&c<=TGT){*wf=cache;*wp=cachep;return c;} }
  ll bc=(ll)1<<60; for(int f=0;f<nfam;f++) for(int p=0;p<fam[f].np;p++){ ll c=famcost(f,p); if(c>=0&&c<bc){bc=c;*wf=f;*wp=p; if(c<=TGT && !fullscan){cache=f;cachep=p;return c;}} } return bc; }
/* fallback: general triple with exact M, counts (i,j,k) brute: for failing vectors only */
static ll triple_fallback(void){ ll bc=(ll)1<<60; int P[8],np=0; for(int d=0;d<nl;d++) if(pres[d]) P[np++]=d;
  for(int x=0;x<np;x++) for(int y=0;y<np;y++) if(y!=x) for(int z=0;z<np;z++) if(z!=x&&z!=y) for(int k=1;k<=4;k++){
    int d1=P[x],d2=P[y],d3=P[z]; int v1=val[d1],v2=val[d2],v3=val[d3]; int lastj=INF;
    for(int i=0;i<n;i++){ for(int p=0;p<n;p++) best[p]=INF; int cov=0,j;
      for(j=0;j<n&&j<lastj;j++){ for(int a=0;a<=i;a++) for(int c=0;c<=k;c++){int v=a*v1+j*v2+c*v3;int p=v%n; if(best[p]==INF){best[p]=v;cov++;} else if(v<best[p])best[p]=v;} if(cov==n)break; }
      if(cov==n&&j<lastj){ int M=0; for(int p=0;p<n;p++) if(best[p]>M)M=best[p]; ll c=(ll)i*bot[d1]+(ll)j*bot[d2]+(ll)k*bot[d3]+M+(M+r+n-1)/n; if(c<bc)bc=c; lastj=j; if(j==0)break; } } }
  return bc; }

/* generic cover search over arbitrary labels (values vv, bottoms bb), pairs (all Pareto) + triples (third count 1..2) */
static int gw[6]; static ll gensearch(int nv,int*vv,int*bb){ ll bc=(ll)1<<60;
  for(int x=0;x<nv;x++) for(int y=0;y<nv;y++) if(y!=x) for(int z=-1;z<nv;z++){ if(z==x||z==y) continue; int kmax=(z<0)?0:2; if(z<0 && y<x) continue;
   for(int k=(z<0?0:1);k<=kmax;k++){ int v1=vv[x],v2=vv[y],v3=(z<0?0:vv[z]); int lastj=INF;
    for(int i=0;i<n;i++){ for(int p=0;p<n;p++) best[p]=INF; int cov=0,j;
      for(j=0;j<n&&j<lastj;j++){ for(int a=0;a<=i;a++) for(int c=0;c<=k;c++){int v=a*v1+j*v2+c*v3;int p=v%n; if(best[p]==INF){best[p]=v;cov++;} else if(v<best[p])best[p]=v;} if(cov==n)break; }
      if(cov==n&&j<lastj){ int M=0; for(int p=0;p<n;p++) if(best[p]>M)M=best[p]; ll c=(ll)i*bb[x]+(ll)j*bb[y]+(z<0?0:(ll)k*bb[z])+M+(M+r+n-1)/n; if(c<bc){bc=c; gw[0]=vv[x];gw[1]=i;gw[2]=vv[y];gw[3]=j;gw[4]=(z<0?0:vv[z]);gw[5]=(z<0?0:k);} lastj=j; if(j==0)break; } } } }
  return bc; }
static long nbranch_bcp=0;
/* refine: returns min over feasible t-branches of best cost (worst branch), i.e. max over branches of min cover */
static ll refine(int*len,int verbose){ int E[8],ne=0; for(int d=0;d<nl;d++) if(len[d]>0) E[ne++]=d; ll worst=-((ll)1<<60);
  for(int mask=0;mask<(1<<ne);mask++){ int vv[24],bb[24],nv=0; int ok=1;
    for(int e=0;e<ne;e++){ int d=E[e]; int t=(mask>>e)&1; int b=r+1+t-len[d]-val[d]; if(val[d]<n && b<2) ok=0; if(b<1) ok=0; vv[nv]=val[d]; bb[nv]=b; nv++; }
    if(!ok) continue;
    /* no-BCP among edge labels and n */
    int bcp=0; for(int x=0;x<ne;x++){ if(gcd(vv[x],n)==1 && (bb[x]>1?bb[x]:1)+vv[x]+n<=r+2) bcp=1; for(int y=x+1;y<ne;y++) if(gcd(vv[x],vv[y])==1 && (bb[x]>bb[y]?bb[x]:bb[y])+vv[x]+vv[y]<=r+2) bcp=1; }
    if(bcp){ nbranch_bcp++; if(getenv("REFCERT")) printf("RB %d BCP\n",mask); continue; }
    /* helpers */
    for(int e=0;e<ne;e++){ int d=E[e]; if(!((mask>>e)&1)) continue; int hs[2]={len[d], len[d]+val[d]};
      for(int q=0;q<2;q++){ int h=hs[q]; if(h==n||h<1||h>r) continue; int dup=0; for(int w=0;w<nv;w++) if(vv[w]==h) dup=1; if(dup) continue; vv[nv]=h; bb[nv]= r+1-h; if(h<n&&bb[nv]<2) bb[nv]=2; if(bb[nv]<1) bb[nv]=1; nv++; } }
    ll c=gensearch(nv,vv,bb); if(c>worst) worst=c; if(getenv("REFCERT")){ printf("RB %d COVER",mask); for(int w=0;w<nv;w++) printf(" %d/%d",vv[w],bb[w]); printf(" | %d %d %d %d %d %d %lld\n",gw[0],gw[1],gw[2],gw[3],gw[4],gw[5],c);}
    if(verbose && c>TGT){ printf("   branch mask=%d labels:",mask); for(int w=0;w<nv;w++) printf(" %d/%d",vv[w],bb[w]); printf(" best=%lld\n",c);} 
    if(c>TGT && !verbose) return c; }
  return worst; }
int main(int argc,char**argv){ char*da=getenv("DUMPA"); int dumpA=da?atoi(da):-1; char*cs=getenv("CERT"); if(getenv("FULL")) fullscan=1; int certev=cs?atoi(cs):0; long certc=0; int nlo=atoi(argv[1]),nhi=atoi(argv[2]); int verbose=argc>3?atoi(argv[3]):0;
  static int cnt[MAXN]; static char inW[MAXN]; static int W[MAXN], sufa[MAXN+1], sufb[MAXN+1];
  for(n=nlo;n<=nhi;n++){ if(n%6) continue; for(m=0;m<=1;m++){ r=n+m; TGT=(r*(r+4))/3-m - (getenv("DELTA")?atoi(getenv("DELTA")):0); long nvec=0,nfail=0,nfb=0,nref=0; ll minref=(ll)1<<60; ll minmar=(ll)1<<60;
    for(A=1;2*A<n;A++){ if(gcd(A,n)!=1) continue;
      nl=0; int T=(3*A)%n;
      val[nl]=A;jc[nl]=1;nl++; val[nl]=n-A;jc[nl]=-1;nl++; val[nl]=2*A;jc[nl]=2;nl++; val[nl]=n-2*A;jc[nl]=-2;nl++;
      val[nl]=T;jc[nl]=3;nl++; val[nl]=n-T;jc[nl]=-3;nl++; if(m==1&&A==1){val[nl]=n+1;jc[nl]=1;nl++;}
      for(int d=0;d<nl;d++){ Lmax[d]= val[d]<n ? r-val[d] : r+1-val[d]; if(Lmax[d]<0)Lmax[d]=0; if(abs(jc[d])==3 && Lmax[d]>2-m) Lmax[d]=2-m; }
      /* families */
      nfam=0; cache=-1;
      for(int a=0;a<nl;a++) for(int b=a+1;b<nl;b++){ build(a,b,0,0); }
      for(int f=0;f<nl;f++) if(val[f]%2==1) for(int k=1;k<=2;k++) build(2,3,f,k);
      /* enumerate */
      int LB=Lmax[2],LBp=Lmax[3],L3=Lmax[4],L3p=Lmax[5],LL=(nl>6?Lmax[6]:0);
      int len[8];
      for(int lT=0;lT<=L3;lT++) for(int lTp=0;lTp<=L3p;lTp++) for(int lL=0;lL<=LL;lL++) for(int lB=0;lB<=LB;lB++) for(int lBp=0;lBp<=LBp;lBp++){
        /* coverage by non-A arcs */
        memset(cnt,0,sizeof(int)*(n+1));
        #define ARC(s,l) { int s_=((s)%n+n)%n, l_=(l); if(l_>=n) {cnt[0]++;cnt[n]--;} else if(l_>0){ int e_=s_+l_; if(e_<=n){cnt[s_]++;cnt[e_]--;} else {cnt[s_]++;cnt[n]--;cnt[0]++;cnt[e_-n]--;} } }
        ARC(0,lB) ARC(A,lB) ARC(-2*A,lBp) ARC(-A,lBp) ARC(0,lT) ARC(A,lT) ARC(2*A,lT) ARC(-3*A,lTp) ARC(-2*A,lTp) ARC(-A,lTp) ARC(0,lL)
        int nw=0,run=0; for(int p=0;p<n;p++){ run+=cnt[p]; if(run<=0) W[nw++]=p; }
        /* suffix top-2 of dm over W (ordered by d0 = p) */
        sufa[nw]=-1; sufb[nw]=-1; for(int i=nw-1;i>=0;i--){ int dm=(W[i]+A)%n; int a=sufa[i+1],b=sufb[i+1]; if(dm>a){b=a;a=dm;} else if(dm>b) b=dm; sufa[i]=a;sufb[i]=b; }
        int lastLm=INF;
        for(int i=-1;i<nw;i++){ int L0 = (i<0)?0:W[i]+1; int Lm = sufb[i+1]+1; if(Lm<0)Lm=0; if(sufb[i+1]<0) Lm=0;
          if(Lm>=lastLm) continue; /* not Pareto-new */
          if(L0>Lmax[0] ) break; if(Lm>Lmax[1]) continue; lastLm=Lm;
          for(int var=0;var<3;var++){
          len[0]=L0; len[1]=Lm; len[2]=lB; len[3]=lBp; len[4]=lT; len[5]=lTp; if(nl>6) len[6]=lL;
          int g=n; for(int d=0;d<nl;d++) if(len[d]>0) g=gcd(g,val[d]);
          if(var==0 && g!=1) continue; if(var>0 && g==1) break;   /* var 1,2: raise A or A' to >= 1 */
          if(var==1){ if(len[0]>=1||Lmax[0]<1) continue; len[0]=1; } if(var==2){ if(len[1]>=1||Lmax[1]<1) continue; len[1]=1; }
          g=n; for(int d=0;d<nl;d++) if(len[d]>0) g=gcd(g,val[d]); if(g!=1) continue;
          for(int d=0;d<nl;d++){ pres[d]=len[d]>0; bot[d]= pres[d] ? r+2-len[d]-val[d] : 0; }
          nvec++; int wf,wp; ll c=bestcost(&wf,&wp); ll mar=TGT-c;
          if(A==dumpA){ printf("V %d",m); for(int d=0;d<nl;d++) printf(" %d",len[d]); printf("\n"); }
          if(certev && mar>=0 && (++certc % certev)==0){ Fam*F=&fam[wf]; printf("CERT %d %d %d",n,m,A); for(int d=0;d<nl;d++) printf(" %d:%d",val[d],len[d]); printf(" | %d %d %d %d %d %d %lld\n",val[F->d1],F->I[wp],val[F->d2],F->J[wp],F->k3?val[F->d3]:0,F->k3,c); }
          if(mar<0){ ll c3=triple_fallback(); if(c3<c){c=c3;mar=TGT-c;} nfb++; }
          if(mar<0 && getenv("NOREF")){ nfail++; continue; }
          if(mar<0){ if(getenv("REFCERT")){ printf("RV %d %d %d",n,m,A); for(int d=0;d<nl;d++) printf(" %d:%d",val[d],len[d]); printf("\n"); } ll c4=refine(len,verbose>1); nref++; if(verbose){ printf("REFINED n=%d m=%d A=%d len=",n,m,A); for(int d=0;d<nl;d++) printf("%d:%d ",val[d],len[d]); printf(" unref=%lld worstbranch=%lld TGT=%d\n",c,c4,TGT);} if(c4<=TGT){ mar=TGT-c4; if(mar<minref) minref=mar; mar=1<<30; } else { c=c4; mar=TGT-c; } }
          if(mar<minmar){ minmar=mar; if(getenv("SHOWMIN")){ Fam*F=&fam[wf]; printf("MIN n=%d m=%d A=%d mar=%lld len=",n,m,A,mar); for(int d=0;d<nl;d++) printf("%d:%d ",val[d],len[d]); printf(" cover %d x%d + %d x%d + %d x%d\n",val[F->d1],F->I[wp],val[F->d2],F->J[wp],F->k3?val[F->d3]:0,F->k3);} } if(verbose>2 && mar==0){ printf("ZERO A=%d m=%d len=",A,m); for(int d=0;d<nl;d++) printf("%d:%d ",val[d],len[d]); printf(" c=%lld\n",c);}
          if(mar<0){ nfail++; if(verbose) { printf("FAIL n=%d m=%d A=%d len=",n,m,A); for(int d=0;d<nl;d++) printf("%d:%d ",val[d],len[d]); printf(" best=%lld TGT=%d\n",c,TGT);} }
          }
          if(Lm==0) break; }
      }
      for(int f=0;f<nfam;f++){free(fam[f].I);free(fam[f].J);free(fam[f].M);} }
    printf("n=%d m=%d r=%d vectors=%ld fallback=%ld refined=%ld FAIL=%ld minmargin(unrefined)=%lld minmargin(refined)=%lld bcp-branches=%ld\n",n,m,r,nvec,nfb,nref,nfail,minmar,minref,nbranch_bcp); fflush(stdout); } }
}

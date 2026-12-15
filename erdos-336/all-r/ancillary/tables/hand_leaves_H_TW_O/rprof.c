/* rprof.c: real profiles. H(P) from the definition (pair edges + top edges), l_d, connectivity, BCP,
   case L, odd-core classification (all labels in {+-A,+-2A} mod n, edge labels in both classes), PC on real arcs,
   Theorem-O leaf conditions, and exact best leaf cover vs target.
   usage: rprof file r      (lines "d:b d:b ...")
          rprof rand r count seed   (random minimised odd-core profiles) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int r; int b[400]; /* b[d]=0 absent */
int par[400]; int fnd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
int inP(int x,int y){ int d=y-x; if(d<1||d>r) return 0; return b[d]>0 && x>=b[d] && y<=r+1; }
int ld[400];
int connected(void){
  for(int i=1;i<=r;i++) par[i]=i;
  for(int d=1;d<=r;d++) ld[d]=0;
  static char seen[400][400]; for(int d=1;d<=r;d++) memset(seen[d],0,r+1);
  for(int d=1;d<=r;d++) if(b[d]) for(int x=b[d];x+d<=r;x++){ par[fnd(x)]=fnd(x+d); if(!seen[d][x]){seen[d][x]=1;ld[d]++;} }
  for(int s1=1;s1<=r;s1++) if(inP(s1,r+1)) for(int s2=s1+1;s2<=r;s2++) if(inP(s2,r+1)&&inP(s1+1,s2+1)){ int d=s2-s1; par[fnd(s1)]=fnd(s2); if(!seen[d][s1]){seen[d][s1]=1;ld[d]++;} }
  int c=fnd(1); for(int i=2;i<=r;i++) if(fnd(i)!=c) return 0; return 1;
}
int hasBCP(void){ for(int p=1;p<=r;p++) if(b[p]) for(int q=p+1;q<=r;q++) if(b[q]&&gcd(p,q)==1){ int mb=b[p]>b[q]?b[p]:b[q]; if(mb+p+q<=r+2) return 1;} return 0; }
int n,m,A;
int caseL(void){ n=0; for(int d=1;d<=r;d++) if(b[d]==1){ if(2*d<=r+3) return 0; if(!n) n=d; } if(!n) return 0; m=r-n; return 1; }
int Tval(void){return r*(r+4)/3;}
long long dist[400],nd[400];
long long Cof(int k,int*v,int*c,int*bb){
  for(int i=0;i<n;i++) dist[i]=-1; dist[0]=0;
  for(int a=0;a<k;a++) for(int cc=0;cc<c[a];cc++){ memcpy(nd,dist,sizeof(long long)*n);
    for(int x=0;x<n;x++) if(dist[x]>=0){int y=(x+v[a])%n; long long s=dist[x]+v[a]; if(nd[y]<0||s<nd[y]) nd[y]=s;} memcpy(dist,nd,sizeof(long long)*n);}
  long long M=0; for(int i=0;i<n;i++){ if(dist[i]<0) return 1LL<<40; if(dist[i]>M)M=dist[i]; }
  long long s=0; for(int a=0;a<k;a++) s+=(long long)c[a]*bb[a]; return s+M+(M+r+n-1)/n;
}
long long stats[20];
/* classify; returns 0 if not odd core */
int oddcore(void){
  if(n%2==0 || 3*n<=2*r-6) return 0;
  for(A=1;2*A<n;A++){ if(gcd(A,n)!=1) continue; int ok=1, e1=0, e2=0;
    for(int d=1;d<=r;d++) if(b[d] && d!=n){ int x=d%n; if(x==A||x==n-A){ if(ld[d]>0) e1=1; } else if(x==2*A||x==n-2*A){ if(ld[d]>0) e2=1; } else {ok=0;break;} }
    if(ok){ if(e1&&e2) return 1; return 0; } }
  return 0;
}
int leaf(void){
  int bA=b[A], bB=b[2*A], bAp=b[n-A], bBp=b[n-2*A], bBpn=(2*n-2*A<=r)?b[2*n-2*A]:0;
#define OK(x,c) ((x)>0 && (x)<=m+(c))
  if(OK(bB,3)&&OK(bAp,3)) return 1; if(OK(bA,3)&&OK(bBp,A+3)) return 3; if(OK(bB,3)&&OK(bBp,A+3)) return 4;
  if(OK(bB,A+3)&&OK(bBp,A+3)) return 5; if(OK(bA,3-A)) return 6; if(OK(bB,3-A)) return 7;
  if(OK(bBp,A+3)&&2*A>=n-m-2) return 8; if(OK(bBp,3+3*A-n)) return 9; if(bBpn>0&&bBpn<=m+A-n+3) return 11; if(OK(bAp,3+A-n)) return 12;
  return 0;
}
int pcmiss(void){ static char cv[400]; memset(cv,0,n);
  for(int d=1;d<=r;d++) if(b[d]&&d!=n&&ld[d]>0){ int x=d%n, l=ld[d]>n?n:ld[d]; int st[2],ns=0;
    if(x==A) st[ns++]=0; else if(x==2*A){st[ns++]=0;st[ns++]=A;} else if(x==n-A) st[ns++]=n-A; else {st[ns++]=n-2*A; st[ns++]=n-A;}
    for(int k=0;k<ns;k++) for(int y=0;y<l;y++) cv[(st[k]+y)%n]=1; }
  int c=0; for(int i=0;i<n;i++) if(!cv[i]) c++; return c; }
/* exact cost of the leaf's cover with the profile's real bottoms (best fill among present +-theta labels) */
long long leafcost(int L){
  int v[3],c[3],bb[3],k=0,fill=0; int p,q,kk;
  auto_: ;
  switch(L){
    case 1: p=2*A;q=n-A;kk=2;break; case 3: p=A;q=n-2*A;kk=1;break; case 4: case 5: p=2*A;q=n-2*A;kk=2;fill=1;break;
    case 6: v[0]=A;c[0]=n-1;bb[0]=b[A];k=1;break; case 7: v[0]=2*A;c[0]=(n-1)/2;bb[0]=b[2*A];k=1;fill=1;break;
    case 8: case 9: v[0]=n-2*A;c[0]=(n-1)/2;bb[0]=b[n-2*A];k=1;fill=1;break; case 11: v[0]=2*n-2*A;c[0]=(n-1)/2;bb[0]=b[2*n-2*A];k=1;fill=1;break;
    case 12: v[0]=n-A;c[0]=n-1;bb[0]=b[n-A];k=1;break; default: return 1LL<<40; }
  if(L==1||L==3||L==4||L==5){ double V=(double)(n-1)*p*q/(kk*n); v[0]=p;v[1]=q;bb[0]=b[p];bb[1]=b[q]; c[0]=(int)(V/p); if(c[0]*(double)p<V-1e-9)c[0]++; c[1]=(int)(V/q); if(c[1]*(double)q<V-1e-9)c[1]++; k=2; }
  if(!fill) return Cof(k,v,c,bb);
  long long best=1LL<<40; for(int f=1;f<=r;f++) if(b[f]&&f!=n){ int x=f%n; if(x!=A&&x!=n-A) continue; v[k]=f;c[k]=1;bb[k]=b[f]; long long C=Cof(k+1,v,c,bb); if(C<best)best=C; } return best;
}
void process(int verbose){
  stats[0]++;
  if(!caseL()) return; if(!connected()) {stats[19]++; return;} if(hasBCP()) {stats[18]++; return;}
  if(!oddcore()) return; stats[1]++;
  if(m>=4) stats[2]++;
  int pm=pcmiss(); if(pm>1) stats[3]++;
  for(int d=1;d<=r;d++) if(b[d]&&d!=n&&d<2*n){ int t=ld[d]-(r+1-b[d]-d); if(t<0||t>1) stats[4]++; }
  int L=leaf(); if(!L){ stats[5]++; if(m>=4) stats[6]++; if(stats[5]<=8){ printf("NOLEAF r=%d n=%d m=%d A=%d :",r,n,m,A); for(int d=1;d<=r;d++) if(b[d]) printf(" %d:%d(l%d)",d,b[d],ld[d]); printf("\n");} return; }
  stats[7+ (L>12?0:0)]++;
  long long C=leafcost(L); long long tg=Tval()+n-r; if(C>tg){ stats[8]++; if(stats[8]<=5){printf("LEAFCOVERFAIL L%d C=%lld tg=%lld r=%d n=%d A=%d:",L,C,tg,r,n,A); for(int d=1;d<=r;d++) if(b[d]) printf(" %d:%d",d,b[d]); printf("\n");} }
  else { long long mg=tg-C; if(stats[9]==0||mg<stats[10]){stats[10]=mg;} stats[9]++; }
}
unsigned long long rs=88172645463325252ULL; unsigned rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)(rs>>11);}
int main(int argc,char**argv){
  if(strcmp(argv[1],"rand")){
    FILE*f=fopen(argv[1],"r"); r=atoi(argv[2]); char line[4096];
    while(fgets(line,sizeof line,f)){ memset(b,0,sizeof b); char*s=line; int d,bb,nn; while(sscanf(s,"%d:%d%n",&d,&bb,&nn)==2){ b[d]=bb; s+=nn; } process(0); }
  } else {
    r=atoi(argv[2]); long long cnt=atoll(argv[3]); rs^=atoll(argv[4])*0x9E3779B97F4A7C15ULL; int got=0;
    for(long long it=0; it<cnt; it++){
      memset(b,0,sizeof b);
      int nn; do{ nn=(r+4)/2 + rnd()%(r-(r+4)/2+1);}while(nn%2==0||3*nn<=2*r-6||2*nn<=r+3);
      int AA; do{AA=1+rnd()%((nn-1)/2);}while(gcd(AA,nn)!=1);
      int mm=r-nn; int vals[8],nv=0; int base[4]={AA,2*AA,nn-AA,nn-2*AA};
      for(int c=0;c<4;c++){ vals[nv++]=base[c]; if(base[c]<=mm) vals[nv++]=base[c]+nn; }
      b[nn]=1;
      for(int i=0;i<nv;i++) if(rnd()%4) { int d=vals[i]; b[d]= d<nn?2:1; }
      /* random partial raise first, then greedy raise keeping connectivity */
      if(!connected()) continue;
      int ord[8]; for(int i=0;i<nv;i++) ord[i]=i;
      for(int pass=0;pass<3;pass++){ for(int i=nv-1;i>0;i--){int j=rnd()%(i+1);int t=ord[i];ord[i]=ord[j];ord[j]=t;}
        for(int ii=0;ii<nv;ii++){ int d=vals[ord[ii]]; if(!b[d]) continue; int hi=r+1-d; int target=b[d]+ (int)(rnd()% (unsigned)(hi-b[d]+1));
          /* binary-ish: try target, else step down */
          while(target>b[d]){ int old=b[d]; b[d]=target; if(connected()) break; b[d]=old; target=b[d]+(target-b[d])/2; }
        }
      }
      /* finally maximal greedy +1 raises */
      int changed=1; while(changed){ changed=0; for(int i=0;i<nv;i++){ int d=vals[i]; if(!b[d]||b[d]>=r+1-d) continue; b[d]++; if(connected()) changed=1; else b[d]--; } }
      /* try dropping labels */
      for(int i=0;i<nv;i++){ int d=vals[i]; if(!b[d]) continue; int old=b[d]; b[d]=0; if(!connected()) b[d]=old; }
      connected(); process(0);
    }
  }
  printf("r=%d profiles=%lld caseL_conn_noBCP_oddcore=%lld (m>=4: %lld) PCfail=%lld prefixfail=%lld noleaf=%lld (m>=4: %lld) leafcoverfail=%lld ok=%lld minmargin=%lld [disconn %lld, bcp %lld]\n",
    r,stats[0],stats[1],stats[2],stats[3],stats[4],stats[5],stats[6],stats[8],stats[9],stats[10],stats[19],stats[18]);
  return 0;
}

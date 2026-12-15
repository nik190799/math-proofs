static int nxt[20000], prv[20000], ord[20000], pos[20000];
int K2(int n, int c){
  /* points kc for k=0..P-1 distinct, P = n/gcd */
  int g=n, a=c%n; { int u=n,v=a; while(v){int t=u%v;u=v;v=t;} g=u; }
  int P=n/g; static char in[20000];
  memset(in,0,n);
  for(int k=0;k<P;k++){ ord[k]=(int)((long)k*a%n); in[ord[k]]=1; }
  /* sorted list of points */
  int first=-1,last=-1;
  for(int p=0;p<n;p++) if(in[p]){ if(first<0) first=p; else { nxt[last]=p; prv[p]=last; } last=p; }
  nxt[last]=first; prv[first]=last;
  int maxgap = (P==1)? n : g; /* all gaps equal g when full coset */
  int best = (P-1) + maxgap - 1; /* y=P-1; larger y adds nothing */
  for(int y=P-1;y>=1;y--){ /* delete point ord[y], get S_{y-1} */
    int p=ord[y]; int L=prv[p], R=nxt[p];
    int gap = (R - L + n)%n; if(gap==0) gap=n;
    nxt[L]=R; prv[R]=L;
    if(gap>maxgap) maxgap=gap;
    int v=(y-1)+maxgap-1; if(v<best) best=v;
  }
  return best;
}

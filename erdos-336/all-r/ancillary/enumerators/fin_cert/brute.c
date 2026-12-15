/* FIN brute force: all profiles (each d: absent or 1..r+1-d), definitions applied literally with conn_slow.
   Also checks conn_fast == conn_slow on every profile. Usage: brute r outfile */
#include <stdio.h>
#include <stdlib.h>
#include "graph.h"
static int b[40]; static long long cnt=0, mism=0, tot=0, connc=0; static FILE *fo;
static int caseL(){ int r=R;
  for(int d=1;d<=r;d++) if(b[d]==1 && !(2*d > r+3)) return 0;
  for(int p=1;p<=r;p++) if(b[p]) for(int q=p+1;q<=r;q++) if(b[q] && gcd(p,q)==1){ int m=b[p]>b[q]?b[p]:b[q]; if(m+p+q<=r+2) return 0; }
  return 1; }
static void go(int d){
  int r=R;
  if(d>r){ tot++; int c=conn_slow(b); if(c!=conn_fast(b)) mism++; if(!c) return; connc++; if(!caseL()) return;
    for(int e=1;e<=r;e++) if(b[e]){ int o=b[e]; b[e]=(o==r+1-e)?0:o+1; int cc=conn_slow(b); b[e]=o; if(cc) return; }
    cnt++; int f=1; for(int e=1;e<=r;e++) if(b[e]){ fprintf(fo,f?"%d:%d":" %d:%d",e,b[e]); f=0;} fputc('\n',fo); return; }
  for(int v=0; v<=r+1-d; v++){ b[d]=v; go(d+1);} b[d]=0; }
int main(int argc,char**argv){ R=atoi(argv[1]); fo=fopen(argv[2],"w"); go(1); fclose(fo);
  printf("r=%d profiles=%lld connected=%lld minimalL=%lld fast/slow mismatches=%lld\n",R,tot,connc,cnt,mism); }

/* stdin: n neighbour bitmasks per line -> canonical form, hex rows; checks symmetry, no loops */
#include "nauty.h"
int main(int c,char**v){int n=atoi(v[1]);unsigned a[32];static DEFAULTOPTIONS_GRAPH(o);o.getcanon=TRUE;statsblk s;graph g[32],h[32];int l[32],p[32],r[32];
 for(;;){for(int i=0;i<n;i++) if(scanf("%u",a+i)!=1) {if(i){puts("PARTIAL LINE");return 1;} return 0;}
  for(int i=0;i<n;i++){g[i]=0;for(int j=0;j<n;j++)if(a[i]>>j&1){if(i==j||!(a[j]>>i&1)){puts("BAD GRAPH");return 1;}g[i]|=bit[j];}}
  densenauty(g,l,p,r,&o,&s,1,n,h);int e=0;for(int i=0;i<n;i++)e+=POPCOUNT(h[i]);printf("%d",e/2);for(int i=0;i<n;i++)printf(" %x",(unsigned)(h[i]>>(WORDSIZE-n)));puts("");}}

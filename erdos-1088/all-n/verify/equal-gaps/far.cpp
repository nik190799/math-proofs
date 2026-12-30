// P = {0,...,5}. Far points p = (5/2+r cos w, r sin w), r>=17.5, 0<w<50 degrees, on no line x=m/2. usage: far 0 | far 1 | far 2
// 0: which pairs of boxes of 1 degree may occur together: only pairs of boxes below 14 degrees and pairs of boxes above 19 degrees.
// 1: triples of boxes of 1 degree between 16 and 50 degrees: none is possible, except perhaps some with all three r>=40 (where the search reached its limit).
// 2: triples of boxes of half a degree with r>=40: none is possible.
#include "far_solver.h"
struct Box:FN{D r,w;};
int main(int ac,char**av){init();int part=ac==2?atoi(av[1]):-1;if(part<0||part>2){puts("REFUSED: arguments");return 1;}
 const D step=part==2?.5:1;const long lim=part==2?300000:20000;const vector<D>rb=part==2?vector<D>{40,60,100,200,500,2000}:vector<D>{17.5,20,24,30,40};vector<Box>V;
 for(size_t r=0;r<rb.size();r++)for(int k=(int)round((part?16:0)/step);k<(int)round(50/step);k++){Box n;n.s1=1/rb[r];n.s0=r+1<rb.size()?1/rb[r+1]:0;n.t0=k*step*M_PI/180;n.t1=(k+1)*step*M_PI/180;ffin(n);n.r=rb[r];n.w=k*step;V.push_back(n);}
 int n=V.size();vector<vector<char>>A(n,vector<char>(n));long low=0,high=0,mixed=0;D top=0,bottom=99;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(fsolv({&V[i],&V[j]},lim)){A[i][j]=A[j][i]=1;D a=min(V[i].w,V[j].w),b=max(V[i].w,V[j].w);if(b<16)low++,top=max(top,b+step);else if(a>=16)high++,bottom=min(bottom,a);else mixed++;}
 printf("boxes %d, possible pairs %ld below %g degrees, %ld above %g degrees, %ld mixed\n",n,low,top,high,bottom,mixed);
 if(part==0){bool ok=mixed==0&&low>0&&high>0&&top<=14&&bottom>=19;printf("%s: pairs of far boxes\n",ok?"CLOSED":"NOT CLOSED");return !ok;}
 long tr=0,possible=0,bad=0,before=shit;for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(A[i][j])for(int k=0;k<=j;k++)if(A[i][k]&&A[j][k]){tr++;if(fsolv({&V[i],&V[j],&V[k]},lim)){possible++;if(part==2||min(V[i].r,min(V[j].r,V[k].r))<40)bad++;}}
 bool ok=bad==0&&tr>0;printf("%s: triples of far boxes %ld, possible %ld (search limit reached %ld), of these with some r<40 or not to be treated again %ld\n",ok?"CLOSED":"NOT CLOSED",tr,possible,shit-before,bad);return !ok;}

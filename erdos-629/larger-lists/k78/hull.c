/* helpers of check.py, integers only.
   steps: F has rows of q1 >= q+1 numbers; out gets rows of q increments, rounded up and nonincreasing, of a concave function above F on 0..q.
   wit2: Lemma 10.  fl[(e*nw+w)*nn+node] a row of l increments, fr the same with r; value[node] = min over e of max over w of
   sum over i of d[i] * ceil(fl[..][a[i]] fr[..][b[i]] / Y2T). */
#include <stdint.h>
#include <string.h>
typedef int64_t i64; typedef __int128 L;
static i64 cd(i64 a,i64 b){return a>0?(a+b-1)/b:-((-a)/b);}
void steps(const i64*F,long rows,long q1,long q,int32_t*out){
  int h[256];i64 H[256];
  for(long r=0;r<rows;r++,F+=q1,out+=q){int c=0;
    for(int x=0;x<=q;x++){while(c>1&&(L)(F[h[c-1]]-F[h[c-2]])*(x-h[c-1])<=(L)(F[x]-F[h[c-1]])*(h[c-1]-h[c-2]))c--;h[c++]=x;}
    for(int k=0;k+1<c;k++){int i=h[k],j=h[k+1];for(int x=i;x<j;x++)H[x]=cd(F[i]*(j-x)+F[j]*(x-i),j-i);}
    H[q]=F[q];i64 m=0;for(int x=q-1;x>=0;x--){i64 d=H[x+1]-H[x];if(d>m)m=d;out[x]=m;}}
}
void wit2(const int32_t*fl,const int32_t*fr,long nw,long nn,long l,long r,long z,long e0,long e1,long ns,const i64*a,const i64*b,const i64*d,i64 Y2T,i64*val){
  for(long e=e0;e<=e1;e++){i64 mx[256];memset(mx,0,sizeof mx);
    for(long w=0;w<nw;w++)for(long t=0;t<nn;t++){       /* colours w for the left, nw-1-w for the right */
      const int32_t*x=fl+((e*nw+w)*nn+t)*l,*y=fr+(((z-e)*nw+nw-1-w)*nn+t)*r;i64 s=0;
      for(long i=0;i<ns;i++)s+=d[i]*(i64)(((uint64_t)x[a[i]]*(uint64_t)y[b[i]]+Y2T-1)/(uint64_t)Y2T);
      if(s>mx[t])mx[t]=s;}
    for(long t=0;t<nn;t++)if(mx[t]<val[t])val[t]=mx[t];}
}

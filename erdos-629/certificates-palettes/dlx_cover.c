// Enumerate all completions of the forced frame at (22 colours, 39 lists) and test each for a blocking set.
// Points: 0..11 = P (cell (i,j), i!=j, of a 4x4 grid; a-triples = rows, b-triples = columns),
//         12..19 = Q (pairs {12,13},{14,15},{16,17},{18,19} = the x_i,y_i of the four lists {a,b,x_i,y_i}),
//         20 = a, 21 = b.
// The 27 remaining lists are 4-subsets of 0..19 covering exactly once each pair not in a row, column or Q-pair.
// Exact cover by dancing links (Knuth), MRV. For each completion: search exhaustively for T (a in T) that meets
// every list and contains none ("blocking set"). A jam cannot have one. Output: counts; designs without one.
// Optional args: MODE (0 = count only, 1 = test blocking sets, 2 = write every completion), LIMIT (stop after that many solutions; 0 = none),
// SB (1 = symmetry breaking: see below).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define NP 20
int forb[NP][NP], pid[NP][NP], npairs;
int row[12], col[12];
#define MAXN 200000
int L[MAXN],R[MAXN],U[MAXN],D[MAXN],C[MAXN],S[400],blk[MAXN]; int nn;
int bl[6000][4], nb;
int sol[40]; long long nsol=0, nobs=0, nodes=0; int MODE=1; long long LIMIT=0;
uint32_t fixedmask[12]; FILE *fo;
static void cover(int c){L[R[c]]=L[c];R[L[c]]=R[c];for(int i=D[c];i!=c;i=D[i])for(int j=R[i];j!=i;j=R[j]){U[D[j]]=U[j];D[U[j]]=D[j];S[C[j]]--;}}
static void uncover(int c){for(int i=U[c];i!=c;i=U[i])for(int j=L[i];j!=i;j=L[j]){S[C[j]]++;U[D[j]]=j;D[U[j]]=j;}L[R[c]]=c;R[L[c]]=c;}
long long hist_tested=0;
static int has_blocking(uint32_t *m, int n){
  // a = bit 20 in T always (complement symmetry). iterate the other 21 bits in a scrambled order (bijection).
  for(uint32_t i=0;i<(1u<<21);i++){
    uint32_t t=(i*0x9E3779B1u)&((1u<<21)-1); // odd multiplier: bijection mod 2^21
    uint32_t T=(t&0xFFFFF)|(1u<<20)|((t>>20)<<21);
    int ok=1; for(int k=0;k<n;k++){uint32_t x=m[k]&T; if(x==0||x==m[k]){ok=0;break;}}
    if(ok) return 1;
  }
  return 0;
}
static void emit(int depth){
  nsol++;
  if(MODE){
    uint32_t m[39]; int n=0;
    for(int k=0;k<12;k++) m[n++]=fixedmask[k];
    for(int k=0;k<depth;k++){int b=sol[k]; m[n++]=(1u<<bl[b][0])|(1u<<bl[b][1])|(1u<<bl[b][2])|(1u<<bl[b][3]);}
    if(MODE==2){for(int k=0;k<n;k++) fprintf(fo,"%x ",m[k]); fprintf(fo,"\n"); fflush(fo);} else if(!has_blocking(m,n)){ nobs++; for(int k=0;k<n;k++) fprintf(fo,"%x ",m[k]); fprintf(fo,"\n"); fflush(fo);}
  }
  if((nsol&((1<<16)-1))==0){fprintf(stderr,"sol %lld noblock %lld nodes %lld\n",nsol,nobs,nodes);}
  if(LIMIT && nsol>=LIMIT){printf("LIMIT reached: solutions %lld, without blocking set %lld, nodes %lld\n",nsol,nobs,nodes);exit(0);}
}
static void search(int depth){
  if(R[0]==0){emit(depth);return;}
  int c=R[0],best=S[c]; for(int j=R[c];j!=0;j=R[j]) if(S[j]<best){best=S[j];c=j;}
  if(best==0) return;
  nodes++;
  cover(c);
  for(int r=D[c];r!=c;r=D[r]){ sol[depth]=blk[r]; for(int j=R[r];j!=r;j=R[j]) cover(C[j]); search(depth+1); for(int j=L[r];j!=r;j=L[j]) uncover(C[j]); }
  uncover(c);
}
int main(int argc,char**argv){
  if(argc>1) MODE=atoi(argv[1]); if(argc>2) LIMIT=atoll(argv[2]); int SB= argc>3?atoi(argv[3]):0;
  fo=fopen(argc>4?argv[4]:"/dev/null","w");
  int k=0; int cell[4][4];
  for(int i=0;i<4;i++)for(int j=0;j<4;j++) if(i!=j){row[k]=i;col[k]=j;cell[i][j]=k;k++;}
  for(int u=0;u<12;u++)for(int v=0;v<12;v++) if(u!=v&&(row[u]==row[v]||col[u]==col[v])) forb[u][v]=1;
  for(int q=12;q<20;q+=2){forb[q][q+1]=forb[q+1][q]=1;}
  // fixed 12 lists
  for(int i=0;i<4;i++){uint32_t ma=1u<<20, mb=1u<<21; for(int j=0;j<4;j++) if(i!=j){ma|=1u<<cell[i][j]; mb|=1u<<cell[j][i];} fixedmask[i]=ma; fixedmask[4+i]=mb; fixedmask[8+i]=(1u<<20)|(1u<<21)|(3u<<(12+2*i));}
  npairs=0; for(int u=0;u<NP;u++)for(int v=u+1;v<NP;v++) if(!forb[u][v]) {pid[u][v]=pid[v][u]=++npairs;}
  // header
  for(int c=0;c<=npairs;c++){L[c]=c-1;R[c]=c+1;U[c]=D[c]=c;C[c]=c;S[c]=0;} L[0]=npairs;R[npairs]=0; nn=npairs+1;
  for(int a=0;a<NP;a++)for(int b=a+1;b<NP;b++)for(int c=b+1;c<NP;c++)for(int d=c+1;d<NP;d++){
    if(forb[a][b]||forb[a][c]||forb[a][d]||forb[b][c]||forb[b][d]||forb[c][d]) continue;
    if(SB){ // (unused)
    }
    int p[4]={a,b,c,d}; bl[nb][0]=a;bl[nb][1]=b;bl[nb][2]=c;bl[nb][3]=d;
    int first=nn; for(int x=0;x<4;x++)for(int y=x+1;y<4;y++){int cc=pid[p[x]][p[y]]; int n=nn++; C[n]=cc; blk[n]=nb; U[n]=U[cc];D[n]=cc;D[U[cc]]=n;U[cc]=n;S[cc]++; if(n==first){L[n]=R[n]=n;} else {L[n]=n-1;R[n]=first;R[n-1]=n;L[first]=n;}}
    nb++;
  }
  fprintf(stderr,"pairs %d candidate blocks %d\n",npairs,nb);
  // optional preset lists (argv[5..], 20-bit hex masks): cover their pairs first (root neighbourhood fixed in advance)
  int d0=0;
  for(int q=5;q<argc;q++){ unsigned m=strtoul(argv[q],0,16); int f=-1; for(int b=0;b<nb;b++){unsigned mm=(1u<<bl[b][0])|(1u<<bl[b][1])|(1u<<bl[b][2])|(1u<<bl[b][3]); if(mm==m) f=b;}
    if(f<0){printf("bad preset\n");return 1;} sol[d0++]=f;
    for(int x=0;x<4;x++)for(int y=x+1;y<4;y++) cover(pid[bl[f][x]][bl[f][y]]); }
  search(d0);
  printf("DONE: solutions %lld, without blocking set %lld, nodes %lld\n",nsol,nobs,nodes);
  return 0;
}

#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){ int r1=atoi(argv[1]); int last[10]={0}; long neg63=0;
 for(int r=20;r<=r1;r++){ double G=((double)r*r+4.0*r-2)/3.0;
  for(int n=2;n<=r;n+=2){ if(2*n<r+4||3*n<2*r-5) continue; int m=r-n; double nn=n; double Gm=G-m;
   for(int A=1;A<=n/2-1;A+=2){ double U[10];
     U[0]=(m+3)*((nn+A)/2+2)+ (double)A*(n-A)+n+A+nn/4+4.5;
     U[1]=(n-A+2.0)*(m+3)+(double)A*(n-A)+n+nn/8+4;
     U[2]=(nn/2+2)*(m+3)+(double)A*(n-A+1)+n+r+nn/8+7;
     U[3]=(nn/2+2)*(m+A+3)+(double)A*(n-2*A)+9*nn/8+r+7;
     U[4]=(A<=m+2)?(n-1.0)*(m+3)+m+5:-1e18;
     U[5]=(n-A<=m+2)?(n-1.0)*(m+3)+m+5:-1e18;
     U[6]=(A<=m+2)?(nn/2-1)*(m+3+A)+r+A+6:-1e18;
     U[7]=(A>=n-m-2)?(nn/2-1)*(r+3-A)+r+n-A+6:-1e18;
     U[8]=(m+3+3*A-n>=1)?(nn/2-1)*(m+3+A)+r+nn/2-A+6:-1e18;
     U[9]=(2*A>=n-m-2)?(nn/2-1)*(m+n+3-A)+r+nn/2-A+6:-1e18;
     for(int L=0;L<10;L++) if(Gm-U[L]<0){ if(r>last[L]) last[L]=r; if(r>=63) neg63++; }
   }}}
 const char*nm[10]={"L1","L3","L4","L5","L6","L12","L7","L11","L9","L8"};
 for(int L=0;L<10;L++) printf("%s last G-U<0 at r=%d\n",nm[L],last[L]); printf("neg at r>=63: %ld\n",neg63);
}

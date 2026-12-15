// Lemma F2 (forced structure of S2') on real profiles: exhaustive r<=9 and targeted random r<=30.
#include <bits/stdc++.h>
using namespace std;
int r; int b[64]; mt19937 rng(5);
bool P(int i,int j){ if(i<1||j>r+1||i>=j) return false; int d=j-i; return b[d]&&i>=b[d]; }
bool edge(int x,int y){ int a=min(x,y),c=max(x,y); return P(a,c)||(P(a,r+1)&&P(c,r+1)&&P(a+1,c+1)); }
bool conn(){ vector<int> s(r+1,0); s[1]=1; vector<int> st={1}; int c=1; while(!st.empty()){int x=st.back(); st.pop_back(); for(int y=1;y<=r;y++) if(!s[y]&&y!=x&&edge(x,y)){s[y]=1;c++;st.push_back(y);}} return c==r; }
int ld(int d){ int l=0; for(int x=1;x+d<=r;x++) if(edge(x,x+d)) l++; return l; }
long nS2=0,fail=0,nS1=0,s1fail=0;
void check(){
  int n=0; for(int d=1;d<=r;d++) if(b[d]==1){ n=d; break; } if(!n) return;
  for(int d=1;d<=r;d++) if(b[d]==1 && 2*d<=r+3) return;          // case L: all bottom-1 > (r+3)/2
  for(int q=2;q<=r;q++) if(b[q]) for(int p=1;p<q;p++) if(b[p]&&__gcd(p,q)==1&&max(b[p],b[q])+p+q<=r+2) return; // no BCP
  if(!conn()) return;
  int m=r-n; int a=-1; bool S=true; int maxl=0; vector<pair<int,int>> el;
  for(int d=1;d<=r;d++) if(b[d]&&d!=n){ int l=ld(d); if(l==0) continue; int res=d%n; if(__gcd(res,n)!=1){S=false;break;}
     if(a<0) a=res; else if(res!=a && res!=n-a){S=false;break;} maxl=max(maxl,l); el.push_back({d,l}); }
  if(!S||a<0) return;
  if(maxl>=n-1){ nS1++; // S1': n-1 copies of that label: C <= n(r+3-n) <= T+n-r for r>=9
     for(auto [d,l]:el) if(l>=n-1){ long tau=b[d]+d; if(tau>m+3) s1fail++; } return; }
  nS2++;
  auto ok=[&](int A){ if(A<1||A>n-2) return false; if(b[A]!=m+3) return false; if(ld(A)!=n-A-1) return false;
     if(!b[n-A]||b[n-A]>m+2) return false; if(!b[n-1]||b[n-1]>m+2) return false; if(n-1-A<1||!b[n-1-A]||b[n-1-A]>m+2+A) return false; return true; };
  if(!ok(a) && !ok(n-a)){ fail++; if(fail<6){ printf("F2 fail r=%d n=%d a=%d:",r,n,a); for(int d=1;d<=r;d++) printf(" %d",b[d]); puts(""); } }
}
void rec(int d){ if(d>r){check();return;} for(int v=0;v<=r+1-d;v++){b[d]=v;rec(d+1);} }
int main(int argc,char**argv){ r=atoi(argv[1]);
  if(argc==2) rec(1);
  else { long N=atol(argv[2]); for(long k=0;k<N;k++){ int n=(r+4+1)/2+rng()%(r-(r+4+1)/2+1); if(2*n<=r+3) continue; int m=r-n; if(m>n-4) continue;
      int a; do a=1+rng()%(n-1); while(__gcd(a,n)!=1);
      for(int d=1;d<=r;d++) b[d]=0; b[n]=1;
      for(int d: {a,n-a,n+a,2*n-a}) if(d>=1&&d<=r&&d!=n&&rng()%3) b[d]= max(1,m+1+(int)(rng()%4)) <= r+1-d ? max(1,m+1+(int)(rng()%4)) : r+1-d;
      int h=rng()%4; for(int i=0;i<h;i++){ int d=1+rng()%r; if(d!=n&&!b[d]) b[d]=max(1,r+1-d-(int)(rng()%3)); }
      check(); } }
  printf("r=%d: S1' profiles %ld (tau>m+3: %ld); S2' profiles %ld, F2 failures %ld\n",r,nS1,s1fail,nS2,fail); }

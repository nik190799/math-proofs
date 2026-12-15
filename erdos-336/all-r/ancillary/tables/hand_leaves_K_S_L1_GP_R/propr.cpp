// Prop R. Exact two-label K(n,c) = min_y ( y + maxgap({kc: k<=y}) - 1 ) for every n in [N0,N1],
// every unit c with a short relation qc = s (mod n), 0<q^2+s^2<64; split core / non-core.
#include <bits/stdc++.h>
using namespace std;
int K(int n,int c){ set<int> pts; multiset<int> gaps; pts.insert(0); gaps.insert(n); int best=INT_MAX;
  for(int y=0;y<=n;y++){ if(y>0){ int p=(int)((long)y*c%n); if(pts.count(p)) break; auto it=pts.lower_bound(p);
        int nx = (it==pts.end())? *pts.begin()+n : *it; int pv = (it==pts.begin())? *prev(pts.end())-n : *prev(it);
        gaps.erase(gaps.find(nx-pv)); gaps.insert(p-pv); gaps.insert(nx-p); pts.insert(p); }
    int x=*gaps.rbegin()-1; best=min(best,y+x); if(y>best) break; }
  return best; }
int main(int argc,char**argv){ int N0=atoi(argv[1]),N1=atoi(argv[2]); long nonc=0,fail=0,corefail=0,ncore=0; double worst=-1e9; int wn=0,wc=0;
  for(int n=N0;n<=N1;n++){ set<int> core; core.insert(1); core.insert(n-1);
    if(n%2){ core.insert(2); core.insert(n-2); int h=(n+1)/2; core.insert(h); core.insert(n-h); }
    else { core.insert((1+n/2)%n); core.insert(((n-1)+n/2)%n); }
    set<int> cs;
    for(int q=-7;q<=7;q++) for(int s=-7;s<=7;s++){ if(q*q+s*s>=64||q*q+s*s==0) continue; if(__gcd(abs(q),n)!=1) { /* q not unit: c solutions may be several */ }
       for(int c=1;c<n;c++) if(__gcd(c,n)==1 && ((long)q*c - s)%n==0) cs.insert(c); }
    for(int c:cs){ int k=K(n,c); if(core.count(c)){ ncore++; if(2*k<n) corefail++; } else { nonc++; if(3*k>n+5){ fail++; if(fail<5) printf("PropR fail n=%d c=%d K=%d\n",n,c,k);} if(k-(n+5)/3.0>worst){worst=k-(n+5)/3.0;wn=n;wc=c;} } } }
  printf("n=%d..%d: non-core short-related unit pairs %ld, K>(n+5)/3: %ld (max K-(n+5)/3=%.3f at n=%d c=%d); core pairs %ld, K<n/2: %ld\n",N0,N1,nonc,fail,worst,wn,wc,ncore,corefail); }

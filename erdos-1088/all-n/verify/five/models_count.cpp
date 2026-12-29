// Second check that models.cpp lists every model (Lemma 14), by a direct count of the labelled ones. Reads codes.txt. structure = bad 3-sets + bad 4-sets on 6 vertices, 4-set bad only if contains no bad 3-set, each 5-set contains a bad one.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 LL; typedef unsigned long long u;
struct H{bool b[64];};           // indexed by vertex mask
vector<int> M3,M4;               // increasing masks, the bit order used in codes.txt
H dec(u c){H h;memset(&h,0,sizeof h);for(size_t i=0;i<M3.size();i++)h.b[M3[i]]=c>>i&1;for(size_t i=0;i<M4.size();i++)h.b[M4[i]]=c>>(20+i)&1;return h;}
u enc(const H&h){u c=0;for(size_t i=0;i<M3.size();i++)if(h.b[M3[i]])c|=1ull<<i;for(size_t i=0;i<M4.size();i++)if(h.b[M4[i]])c|=1ull<<(20+i);return c;}
string word(const H&h,const int*v,int n){string s;for(int m=1;m<1<<n;m++){int k=__builtin_popcount(m);if(k!=3&&k!=4)continue;int r=0;for(int i=0;i<n;i++)if(m>>i&1)r|=1<<v[i];s+=h.b[r]?'1':'0';}return s;}
int main(){for(int m=0;m<64;m++){if(__builtin_popcount(m)==3)M3.push_back(m);if(__builtin_popcount(m)==4)M4.push_back(m);}
 vector<array<int,6>>S;array<int,6>p={0,1,2,3,4,5};do S.push_back(p);while(next_permutation(p.begin(),p.end()));
 // completeness: orbits of listed codes, disjoint and admissible; compare with number of labelled admissible structures counted differently
 vector<u>C;{ifstream f("codes.txt");u c;while(f>>c)C.push_back(c);} set<u>all;ll dup=0,badm=0;
 auto adm=[&](const H&h){for(int q:M4)if(h.b[q])for(int t:M3)if((t&~q)==0&&h.b[t])return false;for(int x=0;x<6;x++){int f=63^(1<<x);bool ok=0;for(int m=0;m<64;m++)if(h.b[m]&&(m&~f)==0)ok=1;if(!ok)return false;}return true;};
 for(u c:C){H h=dec(c);if(!adm(h))badm++;set<u>o;for(auto&s:S){H g;memset(&g,0,sizeof g);for(int m=0;m<64;m++)if(h.b[m]){int r=0;for(int i=0;i<6;i++)if(m>>i&1)r|=1<<s[i];g.b[r]=1;}o.insert(enc(g));}for(u x:o)if(!all.insert(x).second)dup++;}
 // labelled count: for each 3-graph, inclusion-exclusion over 5-sets F_x (x missing vertex) with no bad 3-set: number of subsets of free 4-sets hitting each such F
 ll tot=0;for(int g=0;g<1<<20;g++){int fr=0;ll n=0;bool cov[64];vector<int>fre;for(int j=0;j<15;j++){bool h=0;for(int i=0;i<20&&!h;i++)if((g>>i&1)&&!(M3[i]&~M4[j]))h=1;if(!h)fre.push_back(M4[j]);}
   vector<int>need;for(int x=0;x<6;x++){int F=63^(1<<x);bool h=0;for(int i=0;i<20&&!h;i++)if((g>>i&1)&&!(M3[i]&~F))h=1;if(!h)need.push_back(F);}
   for(int e=0;e<1<<need.size();e++){int c=0;for(int q:fre){bool in=0;for(size_t i=0;i<need.size();i++)if(e>>i&1&&!(q&~need[i]))in=1;if(!in)c++;}n+=(__builtin_popcount(e)&1?-1:1)*(1ll<<c);}tot+=n;}
 printf("listed models %zu inadmissible %lld duplicate %lld; labelled structures in orbits %zu, counted directly %lld\n",C.size(),badm,dup,all.size(),tot);
 bool ok=C.size()==7420&&!badm&&!dup&&(ll)all.size()==tot;puts(ok?"CLOSED: list of models complete":"NOT CLOSED");return !ok;}

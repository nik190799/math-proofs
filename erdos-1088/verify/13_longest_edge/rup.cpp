// rup CNF PROOF: forward check of a DRUP proof (deletions ignored, which is sound). Prints VERIFIED and exits 0 iff the empty clause is derived.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; vector<V> c; vector<vector<int>> w; vector<signed char> a; vector<int> tr; size_t qh=0; 
int ix(int l){return l>0?2*l:-2*l+1;} int val(int l){int v=a[abs(l)];return l>0?v:-v;}
void set1(int l){a[abs(l)]=l>0?1:-1;tr.push_back(l);}
bool prop(){while(qh<tr.size()){int f=-tr[qh++];auto&W=w[ix(f)];size_t j=0;for(size_t i=0;i<W.size();i++){V&k=c[W[i]];if(k[0]==f)swap(k[0],k[1]);
 if(val(k[0])==1){W[j++]=W[i];continue;}bool m=false;for(size_t t=2;t<k.size();t++)if(val(k[t])!=-1){swap(k[1],k[t]);w[ix(k[1])].push_back(W[i]);m=true;break;}
 if(m)continue;W[j++]=W[i];if(val(k[0])==-1){for(i++;i<W.size();i++)W[j++]=W[i];W.resize(j);return false;}set1(k[0]);}W.resize(j);}return true;}
bool addc(V k){sort(k.begin(),k.end());k.erase(unique(k.begin(),k.end()),k.end());stable_sort(k.begin(),k.end(),[](int x,int y){return val(x)>val(y);});
 if(k.empty()||val(k[0])==-1)return false; if(k.size()==1||val(k[1])==-1){if(val(k[0])==0)set1(k[0]);if(k.size()>1){c.push_back(k);w[ix(k[0])].push_back(c.size()-1);w[ix(k[1])].push_back(c.size()-1);}return prop();}
 c.push_back(k);w[ix(k[0])].push_back(c.size()-1);w[ix(k[1])].push_back(c.size()-1);return true;}
int main(int n,char**v){ifstream f(v[1]),p(v[2]);string s;int nv,nc;f>>s>>s>>nv>>nc;a.assign(nv+1,0);w.resize(2*nv+2);bool ok=true;for(int i=0;i<nc;i++){V k;int l;while(f>>l&&l)k.push_back(l);if(!addc(k)){puts("UNSAT by input propagation");return 0;}}
 string L;long cnt=0;while(getline(p,L)){if(L.empty()||L[0]=='d')continue;stringstream z(L);V k;int l;while(z>>l&&l)k.push_back(l);cnt++;size_t mark=tr.size(),q0=qh;bool conf=false;
  for(int l:k){if(val(l)==1){conf=true;break;}if(val(l)==0)set1(-l);}if(!conf)conf=!prop();for(size_t i=mark;i<tr.size();i++)a[abs(tr[i])]=0;tr.resize(mark);qh=min(q0,mark);
  if(!conf){printf("LEMMA %ld NOT RUP\n",cnt);return 1;}if(!addc(k)){printf("VERIFIED after %ld lemmas\n",cnt);return 0;}}
 printf("NO EMPTY CLAUSE, %ld lemmas\n",cnt);return 2;}

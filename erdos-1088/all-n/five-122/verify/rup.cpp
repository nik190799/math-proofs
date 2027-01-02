// forward RUP proof checker . usage: rup f.cnf f.drat   Every added clause must follow by unit propagation; the check ends at the first contradiction at root level; deletions of reason clauses are ignored.
#include <bits/stdc++.h>
using namespace std;
vector<int> A;struct C{int s,n;bool dead;};vector<C> cl;vector<vector<int>> W;vector<signed char> val;vector<int> tr,why;size_t qh=0;
inline int ix(int l){return l>0?2*l:-2*l+1;}inline int V(int l){int v=val[abs(l)];return l>0?v:-v;}
void setl(int l,int r){val[abs(l)]=l>0?1:-1;why[abs(l)]=r;tr.push_back(l);}
bool prop(){ // true = conflict
 while(qh<tr.size()){int f=-tr[qh++];auto&w=W[ix(f)];size_t j=0;bool cf=false;
  for(size_t i=0;i<w.size();i++){int c=w[i];if(cl[c].dead)continue;if(cf){w[j++]=c;continue;}int*a=&A[cl[c].s];int n=cl[c].n;if(a[0]==f)swap(a[0],a[1]);
   if(V(a[0])==1){w[j++]=c;continue;}int k=2;while(k<n&&V(a[k])==-1)k++;
   if(k<n){swap(a[1],a[k]);W[ix(a[1])].push_back(c);continue;}
   w[j++]=c;if(V(a[0])==-1)cf=true;else setl(a[0],c);}
  w.resize(j);if(cf)return true;}
 return false;}
bool done=false;unordered_map<string,vector<int>> H;
string key(vector<int> c){sort(c.begin(),c.end());return string((char*)c.data(),c.size()*sizeof(int));}
void addc(vector<int> c){ // at root level
 sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());for(int l:c)if(binary_search(c.begin(),c.end(),-l))return;
 string k=key(c);stable_partition(c.begin(),c.end(),[](int l){return V(l)!=-1;});int id=cl.size();cl.push_back({(int)A.size(),(int)c.size(),false});A.insert(A.end(),c.begin(),c.end());H[k].push_back(id);
 if(c.size()>=2){W[ix(c[0])].push_back(id);W[ix(c[1])].push_back(id);}
 if(c.empty()||V(c[0])==-1){done=true;return;}
 if(c.size()==1||V(c[1])==-1){if(V(c[0])==0)setl(c[0],id);if(prop())done=true;}}
int main(int n,char**v){ifstream f(v[1]),g(v[2]);string s;int nv=0,nc=0;f>>s>>s>>nv>>nc;W.resize(2*nv+2);val.assign(nv+1,0);why.assign(nv+1,-1);
 vector<int> c;int x;long r=0;while(f>>x){if(x)c.push_back(x);else{if(!done)addc(c);c.clear();r++;}}if(r!=nc){puts("bad cnf");return 1;}
 long ad=0,de=0,line=0;while(!done&&getline(g,s)){line++;bool d=s[0]=='d';stringstream q(d?s.substr(1):s);c.clear();while(q>>x&&x){if(abs(x)>nv){puts("new variable");return 1;}c.push_back(x);}
  if(d){auto it=H.find(key(c));if(it==H.end()||it->second.empty())continue;int id=it->second.back();bool rs=false;for(int l:c)if(V(l)==1&&why[abs(l)]==id)rs=true;if(rs)continue;it->second.pop_back();cl[id].dead=true;de++;continue;}
  size_t t0=tr.size();bool ok=false;for(int l:c){if(V(l)==1){ok=true;break;}if(V(l)==0)setl(-l,-1);}
  if(!ok)ok=prop();while(tr.size()>t0){val[abs(tr.back())]=0;why[abs(tr.back())]=-1;tr.pop_back();}qh=t0;
  if(!ok){printf("line %ld NOT RUP\n",line);return 1;}ad++;addc(c);}
 printf("%s %s: %ld added clauses checked, %ld deleted, line %ld\n",done?"VERIFIED UNSAT":"NO CONTRADICTION",v[2],ad,de,line);return !done;}

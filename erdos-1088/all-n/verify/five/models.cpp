// 6-vertex models: 3-sets marked bad (b3), 4-sets without bad 3-subset possibly marked bad (b4), every 5-set contains a bad 3- or 4-set.
// Output: models with densities and flag product coefficients. types on s labelled vertices, flags on (6+s)/2 vertices, s=0,2,4.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int idT[64],idQ[64];vector<int>T,Q,P;
typedef unsigned long long code; // bits 0..19 T, 20..34 Q
int main(){for(int m=0;m<64;m++){int c=__builtin_popcount(m);if(c==3){idT[m]=T.size();T.push_back(m);}if(c==4){idQ[m]=Q.size();Q.push_back(m);}if(c==5)P.push_back(m);}
 vector<array<int,6>>S;{array<int,6>p={0,1,2,3,4,5};do S.push_back(p);while(next_permutation(p.begin(),p.end()));}
 vector<array<int,35>>act;for(auto&p:S){array<int,35>a;auto mp=[&](int m){int r=0;for(int i=0;i<6;i++)if(m>>i&1)r|=1<<p[i];return r;};for(int i=0;i<20;i++)a[i]=idT[mp(T[i])];for(int i=0;i<15;i++)a[20+i]=20+idQ[mp(Q[i])];act.push_back(a);}
 unordered_set<code>vis;vis.reserve(8000000);vector<code>M;
 for(int g=0;g<1<<20;g++){auto has=[&](int s){for(int i=0;i<20;i++)if(g>>i&1&&(T[i]&~s)==0)return true;return false;};
  int fr=0;for(int i=0;i<15;i++)if(!has(Q[i]))fr|=1<<i;vector<int>need;for(int p:P)if(!has(p)){int m=0;for(int i=0;i<15;i++)if((Q[i]&~p)==0)m|=1<<i;need.push_back(m);}
  for(int s=fr;;s=(s-1)&fr){bool ok=1;for(int m:need)if(!(m&s)){ok=0;break;}
   if(ok){code c=(code)g|((code)s<<20);if(!vis.count(c)){M.push_back(c);for(auto&a:act){code d=0;for(int i=0;i<35;i++)if(c>>i&1)d|=1ULL<<a[i];vis.insert(d);}}}
   if(!s)break;}}
 // substructure code on ordered vertex list: bits for triples, quads in lexicographic mask order
 auto sub=[&](code c,const vector<int>&v){string r;int n=v.size();for(int m=0;m<1<<n;m++){int k=__builtin_popcount(m);if(k<3||k>4)continue;int r0=0;for(int i=0;i<n;i++)if(m>>i&1)r0|=1<<v[i];bool b=k==3?(c>>idT[r0]&1):(c>>(20+idQ[r0])&1);r+=b?'1':'0';}return r;};
 // flags: labelled s, unlabelled f-s : canonical min over perms of unlabelled
 auto flag=[&](code c,vector<int>v,int s){string b;sort(v.begin()+s,v.end());do{string r=sub(c,v);if(b.empty()||r<b)b=r;}while(next_permutation(v.begin()+s,v.end()));return b;};
 map<string,int>typ[3];map<pair<int,string>,int>fid[3];vector<vector<int>>cnt(3);
 FILE*f=fopen("models.txt","w");fprintf(f,"%zu\n",M.size());
 map<string,string>canT; // labelled type -> canonical rep over relabelings
 for(code c:M){int i3=__builtin_popcountll(c&((1<<20)-1)),i4=__builtin_popcountll(c>>20);
  map<array<int,4>,int>co;
  for(int k=0;k<3;k++){int s=2*k,fs=(6+s)/2,e=fs-s;
   // ordered s-tuples x ordered split
   vector<int>v={0,1,2,3,4,5};
   set<vector<int>>seen;
   for(auto&p:S){ // use p as ordering: first s labelled, next e first flag, next e second flag; e! symmetric
     bool ok=1;for(int i=s;i+1<6;i++)if(i+1!=s+e&&p[i]>p[i+1])ok=0; if(!ok)continue;
     vector<int>l(p.begin(),p.begin()+s);string t=sub(c,l);
     if(s==4){auto it=canT.find(t);if(it==canT.end()){string b=t;vector<int>q=l;sort(q.begin(),q.end());do{b=min(b,sub(c,q));}while(next_permutation(q.begin(),q.end()));it=canT.emplace(t,b).first;}if(it->second!=t)continue;}
     int ti=typ[k].emplace(t,typ[k].size()).first->second;if((int)cnt[k].size()<=ti)cnt[k].resize(ti+1);
     vector<int>a=l,b=l;for(int i=0;i<e;i++)a.push_back(p[s+i]),b.push_back(p[s+e+i]);
     auto gid=[&](vector<int>w){auto key=make_pair(ti,flag(c,w,s));auto it=fid[k].find(key);if(it!=fid[k].end())return it->second;int id=cnt[k][ti]++;fid[k][key]=id;return id;};
     int x=gid(a),y=gid(b);if(x>y)continue; co[{k,ti,x,y}]++; }}
  fprintf(f,"%d %d %zu",i3,i4,co.size());for(auto&z:co)fprintf(f," %d %d %d %d %d",z.first[0],z.first[1],z.first[2],z.first[3],z.second);fprintf(f,"\n");}
 fclose(f);printf("models %zu\n",M.size());{FILE*h=fopen("codes.txt","w");for(code c:M)fprintf(h,"%llu\n",c);fclose(h);}for(int k=0;k<3;k++)for(auto x:cnt[k])printf("s=%d flags %d\n",2*k,x);}

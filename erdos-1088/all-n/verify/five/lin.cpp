// extra linear data: for ordered (pair | u1,u2,u3 | x): flag g=(pair;u1..u3), counts c_g(H) and c_g,bad(H) (pair+x bad)
// and for ordered (rainbow triple A | u,v | x): flag h=(A;u,v), counts and counts with A+x a bad 4-set (no bad triple).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long code;
int idT[64],idQ[64];vector<int>T,Q;
int main(){for(int m=0;m<64;m++){int c=__builtin_popcount(m);if(c==3){idT[m]=T.size();T.push_back(m);}if(c==4){idQ[m]=Q.size();Q.push_back(m);}}
 FILE*f=fopen("codes.txt","r");FILE*o=fopen("lin.txt","w");unsigned long long c;map<string,int>id;vector<array<int,6>>S;{array<int,6>p={0,1,2,3,4,5};do S.push_back(p);while(next_permutation(p.begin(),p.end()));}
 auto sub=[&](code c,const vector<int>&v){string r;int n=v.size();for(int m=0;m<1<<n;m++){int k=__builtin_popcount(m);if(k<3||k>4)continue;int r0=0;for(int i=0;i<n;i++)if(m>>i&1)r0|=1<<v[i];bool b=k==3?(c>>idT[r0]&1):(c>>(20+idQ[r0])&1);r+=b?'1':'0';}return r;};
 while(fscanf(f,"%llu",&c)==1){map<int,array<int,2>>co;
  for(int s:{2,3})for(auto&p:S){bool ok=1;for(int i=s;i<4;i++)if(p[i]>p[i+1])ok=0;for(int i=0;i+1<s;i++)if(p[i]>p[i+1])ok=0;if(!ok)continue;
   if(s==3&&(c>>idT[1<<p[0]|1<<p[1]|1<<p[2]]&1))continue;
   vector<int>v(p.begin(),p.begin()+5);string b;vector<int>w=v;sort(w.begin(),w.begin()+s);do{sort(w.begin()+s,w.end());do{string r=sub(c,w);if(b.empty()||r<b)b=r;}while(next_permutation(w.begin()+s,w.end()));}while(next_permutation(w.begin(),w.begin()+s));
   b=char('0'+s)+b;int g=id.emplace(b,id.size()).first->second;int x=p[5];
   bool bad=s==2?(c>>idT[1<<p[0]|1<<p[1]|1<<x]&1):(c>>(20+idQ[1<<p[0]|1<<p[1]|1<<p[2]|1<<x])&1);
   co[g][0]++;co[g][1]+=bad;}
  fprintf(o,"%zu",co.size());for(auto&z:co)fprintf(o," %d %d %d",z.first,z.second[0],z.second[1]);fprintf(o,"\n");}
 fclose(o);FILE*k=fopen("linkinds.txt","w");vector<string>nm(id.size());for(auto&z:id)nm[z.second]=z.first;for(auto&s:nm)fprintf(k,"%c\n",s[0]);fclose(k);{FILE*z=fopen("linstr.txt","w");for(auto&s:nm)fprintf(z,"%s\n",s.c_str());fclose(z);}
 // repeat.txt: 1 if a pair flag could come from a repeated point (all three triples pair+u bad), 0 otherwise (0 for triple flags)
 {FILE*z=fopen("repeat.txt","w");for(auto&s:nm){int pos=1;bool all=1;for(int m=0;m<32;m++){int k=__builtin_popcount(m);if(k<3||k>4)continue;if(k==3&&(m&3)==3&&s[pos]=='0')all=0;pos++;}fprintf(z,"%d\n",s[0]=='2'&&all?1:0);}fclose(z);}
 printf("lin flags %zu\n",id.size());}

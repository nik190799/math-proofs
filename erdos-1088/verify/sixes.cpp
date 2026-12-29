// all patterns of six points whose fives are all in the list written by fives.py. usage: sixes FIVES OUT. line: pattern, colours, fives with at most 4 colours, fives with at most 4 colours or undecided, hub, axis
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int ID[6][6];u rg(const int*c,int n){int m[16];memset(m,-1,sizeof m);int k=0;u r=1;for(int i=0;i<n;i++){if(m[c[i]]<0)m[c[i]]=k++;r=r<<4|m[c[i]];}return r;}
u rel(const int*c,const int*v,int n){int d[15],q=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++)d[q++]=c[ID[v[i]][v[j]]];return rg(d,q);}
int main(int,char**a){for(int j=1;j<6;j++)for(int i=0;i<j;i++)ID[i][j]=ID[j][i]=j*(j-1)/2+i;
 int c[15];
 unordered_map<u,int> lab;vector<vector<int>> par;auto put=[&](string s,int t){for(int i=0;i<10;i++)c[i]=s[i]-'0';if(1)par.push_back(vector<int>(c,c+10));int v[5]={0,1,2,3,4};do lab[rel(c,v,5)]=t;while(next_permutation(v,v+5));};
 {ifstream f(a[1]);string l,v;while(f>>l>>v)put(l,v=="few"?1:0);}
 if(par.size()!=866)return 1;
 
 unordered_map<u,array<int,5>> six;long star=0,bis=0;for(auto&p:par){int k0=0;for(int i=0;i<10;i++){c[i]=p[i];k0=max(k0,c[i]+1);}function<void(int,int)>go=[&](int i,int k){if(i==5){int nr=0,nc=0,HS=0,HB=0;for(int d=0;d<6;d++){int v[5],q=0;for(int x=0;x<6;x++)if(x!=d)v[q++]=x;auto it=lab.find(rel(c,v,5));if(it==lab.end())return;nr+=it->second>0;nc+=it->second==2;}
   for(int x=0;x<6;x++){set<int>s;for(int y=0;y<6;y++)if(y!=x)s.insert(c[ID[x][y]]);if(s.size()==1)HS=1;}
   for(int x=0;x<6;x++)for(int y=0;y<x;y++){int e=0;for(int z=0;z<6;z++)if(z!=x&&z!=y)e+=c[ID[x][z]]==c[ID[y][z]];if(e==4)HB=1;}
   star+=HS;bis+=HB;
   int v[6]={0,1,2,3,4,5};u b=~0ull;do b=min(b,rel(c,v,6));while(next_permutation(v,v+6));six[b]={k,nr,nc,HS,HB};return;}for(int x=0;x<=k;x++){c[10+i]=x;go(i+1,max(k,x+1));}};go(0,k0);}
 map<array<int,2>,int> H;for(auto&s:six)H[{s.second[0],s.second[1]==s.second[2]}]++;
 printf("sixes %zu (labelled drops star %ld bisector %ld)\n",six.size(),star,bis);for(auto&h:H)printf("colours %d only-curved %d : %d\n",h.first[0],h.first[1],h.second);
 ofstream o(a[2]);vector<u> z;for(auto&s:six)z.push_back(s.first);sort(z.begin(),z.end());for(u b:z){for(int i=14;i>=0;i--)o<<"0123456789abcdef"[b>>(4*i)&15];auto&q=six[b];o<<" "<<q[0]<<" "<<q[1]<<" "<<q[2]<<" "<<q[3]<<" "<<q[4]<<"\n";}}

// P = {0,...,5}. All mirrored pairs lie in the places left open by plane.cpp (or in their images under x -> 5-x), or are far: x>20, x<-15 or y>20.
// This program: at most 8 pairs lie in the open places (strip next to x=5/2 included, up to y=20). usage: near
// Two nodes are joined if the pair test and the solver allow them; three nodes are tested in the same way; for more of them the fives with three to five outside points and with no or one point of P
// are tested with intervals.
#include "nodes.h"
int main(){init();vector<Nd>V;if(!nodes(V))return 1;
 int n=V.size();vector<vector<char>>A(n,vector<char>(n));long e=0,self=0;for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(!(i==j&&V[i].ex)&&pairok(V[i],V[j])){A[i][j]=A[j][i]=1;if(i!=j)e++;else self++;}
 printf("nodes %d, joined pairs %ld, nodes that may hold two pairs %ld\n",n,e,self);if(self){puts("NOT CLOSED: two pairs in one node");return 1;}
 long a=0,b=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(A[i][j]){a++;if(!solv({&V[i],&V[j]})){A[i][j]=A[j][i]=0;b++;}}printf("joined pairs %ld, removed by the solver %ld\n",a,b);
 vector<vector<int>>nb(n);for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(A[a][b])nb[a].push_back(b);
 map<array<int,3>,bool>TM;auto tri=[&](int a,int b,int c){array<int,3>k{a,b,c};sort(k.begin(),k.end());auto it=TM.find(k);if(it!=TM.end())return it->second;return TM[k]=tripok(V[a],V[b],V[c])&&solv({&V[k[0]],&V[k[1]],&V[k[2]]});};
 size_t best=0;vector<int>R,bR;long cnt=0,tt=0,tf=0;
 // five points among the chosen ones and their images (sign +, -, or both), or four of them and one point of P (then no point together with its image): true if for some choice the ten distances are surely different
 long mt=0,mf=0;auto good=[&](const vector<int>&O){int c=O.size(),w=1;for(int i=0;i<c;i++)w*=3;for(int z=0;z<w;z++){vector<pair<int,int>>L;int q=z;for(int i=0;i<c;i++,q/=3){if(q%3!=1)L.push_back({O[i],1});if(q%3)L.push_back({O[i],-1});}int l=L.size();if(l!=5&&!(l==4&&c==4))continue;
   I e[10];int k=0;for(int i=0;i<l;i++)for(int j=0;j<i;j++)e[k++]=dist(V[L[i].first].b,V[L[j].first].b,L[i].second*L[j].second);for(int t=0;t<(l==5?1:6);t++){if(l==4)for(int i=0;i<4;i++)e[6+i]=V[L[i].first].d[t];
   bool g=true;for(int i=0;i<10&&g;i++)for(int j=0;j<i;j++)if(meet(e[i],e[j])){g=false;break;}if(g)return true;}}return false;};
 map<vector<int>,bool>QM;auto many=[&](int v){int r=R.size();for(int m=0;m<(1<<r);m++){int c=__builtin_popcount(m);if(c<2||c>4)continue;vector<int>O{v};for(int i=0;i<r;i++)if(m>>i&1)O.push_back(R[i]);sort(O.begin(),O.end());auto it=QM.find(O);if(it==QM.end())mt++,it=QM.insert({O,good(O)}).first;if(it->second){mf++;return false;}}return true;};
 function<void(vector<int>&)>go=[&](vector<int>&C){cnt++;if(R.size()>best){best=R.size();bR=R;}
  if(R.size()+C.size()<=best||C.empty())return;vector<pair<int,int>>ord;{vector<vector<int>>col;for(int v:C){size_t q=0;for(;q<col.size();q++){bool f=true;for(int u:col[q])if(A[u][v]){f=false;break;}if(f)break;}if(q==col.size())col.push_back({});col[q].push_back(v);}for(size_t q=0;q<col.size();q++)for(int v:col[q])ord.push_back({(int)q+1,v});}
  for(int k=ord.size()-1;k>=0;k--){if(R.size()+ord[k].first<=best)return;int v=ord[k].second;vector<int>D2;for(int q=0;q<k;q++){int u=ord[q].second;if(!A[u][v])continue;bool f=true;for(int r:R){tt++;if(!tri(r,u,v)){tf++;f=false;break;}}if(f)D2.push_back(u);}if(!many(v))continue;R.push_back(v);go(D2);R.pop_back();}};
 for(int v=n-1;v>=0;v--){vector<int>D2=nb[v];R={v};go(D2);R.clear();}
 const size_t most=8;bool ok=best<=most&&best>0;
 printf("solver calls %ld, impossible %ld, limit reached %ld; search nodes %ld, triples tested %ld, excluded %ld; fours and fives tested %ld, excluded %ld; a largest set:",sc,sno,shit,cnt,tt,tf,mt,mf);for(int v:bR)printf(" %s",V[v].nm.c_str());
 printf("\n%s: at most %zu mirrored pairs in the open places, %zu allowed\n",ok?"CLOSED":"NOT CLOSED",best,most);return !ok;}

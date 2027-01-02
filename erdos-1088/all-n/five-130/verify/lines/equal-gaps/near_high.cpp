// P = {0,...,5}. There is a far pair, and no far pair is seen from (5/2,0) under an angle below 50 or above 130 degrees. Let H be the set of the pairs that are far or lie in a strip with y>=12.
// By vertical.cpp H is one of the systems of vertical.txt, or has one element. This program: H and the pairs that are in the open places below y=12 (strip) or outside the strips are at most 7 together.
// A far p of class m (m=1,...,9: p on x=m/2; m=0: on no such line) allows only a few nodes c: |p-i|>=15>|c-j|, so |pc|=|p-i| and |pc'|=|p-i'| with |p-i|!=|p-i'| are the only possible equalities of
// type C or D, except |pc|=|c-j| for c in the strip. For p=(a,y), a=m/2, the sum and the difference of the two equations are (x_c-a)^2+y_c^2=((i-a)^2+(i'-a)^2)/2 and 4 y y_c=(i'-a)^2-(i-a)^2<=20.25,
// y>=17, so y_c<0.3. c must be allowed for all far members of H. The line x=5/2 contains at most 6 points of S, so at most 3 pairs of H and c together.
// Also: with at most 3 of them on x=5/2, a single far p of class 0 allows at most 4 nodes c (used when there is no member of H).   usage: near_high     (reads vertical.txt)
#include "nodes.h"
int main(){init();vector<Nd>V;if(!nodes(V))return 1;if(sha256("vertical.txt")!="28c1a51dc35035b1dda12ee29ab0d51f8814a8cd85ef1f1895f09287581bf786"){puts("REFUSED: vertical.txt");return 1;}int n=V.size();vector<vector<char>>A(n,vector<char>(n));
 vector<int>M(n,0);for(int m=0;m<10;m++){  D a=m/2.;int A0=m?CVcov[30+m-1]:0;for(size_t u=0;u<V.size();u++){auto&c=V[u];if(c.nm[0]!='S'&&c.b.y1>=9){puts("NOT CLOSED: high place");return 1;}for(int i=0;i<6;i++)if(c.b.y0<12&&c.d[i].h>=12.3){puts("NOT CLOSED: |c-j|");return 1;}if(c.nm[0]!='S'){/* 17.5-|c-(5/2,0)|>|c-j| for all j, or c is next to (10,0) or (-5,0) */D mx=0;for(int i=0;i<6;i++)mx=max(mx,c.d[i].h);I h=hyp(c.b.x0-2.5,c.b.x1-2.5,c.b.y0,c.b.y1);if(17.5-h.h<=mx&&hyp(fabs(c.b.x0-2.5)-7.5,fabs(c.b.x1-2.5)-7.5,c.b.y0,c.b.y1).h>.2){puts("NOT CLOSED: |c-j|");return 1;}}if(c.b.y0>=12)continue;int base=A0;for(int e=0;e<39;e++)if(c.t>>e&1)base|=CVcov[e];bool ok=base==FULL;
   vector<pair<int,int>>cl;for(int i=0;i<6;i++){int w=CK[i];if(m)for(int j=0;j<6;j++)if(i+j==m)w|=CK[j];if((base|w)==FULL)cl.push_back({i,w});}
   for(auto&x:cl)for(auto&y:cl)if(x.second!=y.second){if(!m)ok=true;else if(c.b.y0<.3){D q=((x.first-a)*(x.first-a)+(y.first-a)*(y.first-a))/2;I h=hyp(c.b.x0-a,c.b.x1-a,c.b.y0,c.b.y1);if(h.l*h.l<=q&&h.h*h.h>=q)ok=true;}}
   if(!m&&c.nm[0]=='S'&&cl.size())ok=true;
   if(ok)M[u]|=1<<m;}}
 bool ok=true;const int want[10]={12,5,4,8,5,20,5,8,4,5};for(int m=0;m<10;m++){int z=0;for(int x:M)z+=x>>m&1;printf("class %d: nodes %d\n",m,z);if(z!=want[m])ok=false;}
 {vector<Nd>W;vector<int>K;for(int u=0;u<n;u++)if(M[u])W.push_back(V[u]),K.push_back(M[u]);V=W;M=K;n=V.size();for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pairok(V[i],V[j])&&solv({&V[i],&V[j]}))A[i][j]=A[j][i]=1;}
 map<array<int,3>,bool>TM;auto tri=[&](int a,int b,int c){array<int,3>k{a,b,c};sort(k.begin(),k.end());auto it=TM.find(k);if(it!=TM.end())return it->second;return TM[k]=tripok(V[a],V[b],V[c])&&solv({&V[k[0]],&V[k[1]],&V[k[2]]});};
 // the largest number of nodes that are allowed for all classes in S and occur together, at most lim5 of them on x=5/2
 map<pair<int,int>,int>TB;auto most=[&](int lim5,int S){auto it=TB.find({lim5,S});if(it!=TB.end())return it->second;vector<int>C,R,bR;for(int u=0;u<n;u++)if((M[u]&S)==S)C.push_back(u);size_t best=0;
  function<void(vector<int>)>go=[&](vector<int>C){if(R.size()>best)best=R.size(),bR=R;while(!C.empty()){if(R.size()+C.size()<=best)return;int v=C.back();C.pop_back();if(V[v].t>>34&1){int z=0;for(int r:R)z+=V[r].t>>34&1;if(z>=lim5)continue;}vector<int>D2;for(int u:C)if(A[u][v]){bool f=true;for(int r:R)if(!tri(r,u,v)){f=false;break;}if(f)D2.push_back(u);}R.push_back(v);go(D2);R.pop_back();}};
  go(C);return TB[{lim5,S}]=(int)best;};
 int top=0;string l,arg;long ns=0;{ifstream f("vertical.txt");while(getline(f,l)){stringstream q(l);int k,t,S=0,five=0;D x;q>>k;for(int i=0;i<k;i++){q>>t>>x;if(t==5){five++;continue;}if(t==0&&k>1&&fabs(x-2.5)<.01)ok=false;/* t!=5: not in a strip, so far */S|=1<<t;}
  if(!q||five>3)ok=false;ns++;if(!S)S=five?1<<5:1;/* some member is far */int w=k+most(3-five,S);if(w>top)top=w,arg=l;}}
 int alone=most(3,1);printf("systems %ld, classes and limits %zu, largest sum %d, for: %s ; beside one far pair of class 0 at most %d\n",ns,TB.size(),top,arg.c_str(),alone);ok=ok&&ns==628&&top==7&&alone==4;
 printf("%s: at most %d pairs if no far pair is seen under an angle below 50 or above 130 degrees\n",ok?"CLOSED":"NOT CLOSED",top);return !ok;}

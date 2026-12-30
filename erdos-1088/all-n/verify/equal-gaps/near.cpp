// P = {0,...,5}. All mirrored pairs lie in the places left open by plane.cpp (or in their images under x -> 5-x), or are far: x>20, x<-15 or y>20.
// usage: near       at most 9 pairs lie in the open places (strip next to x=5/2 included, up to y=20)
//        near M     M=0,...,5: at most 4 pairs lie in the open places with y<12 if there is also a far pair p on the line x=M/2 (M=0: p on no line x=m/2). M=6,...,9 follow by symmetry.
// Nodes are pairs (box, type); the type says on which special curves the point lies: none, exactly one, or an exact intersection point. Two nodes are joined if the pair test and the solver allow them.
#include "solver.h"
#include "../seven/sha256.h"
int main(int ac,char**av){init();const D SY=.02;const int far=ac>1?atoi(av[1]):-1;if(ac>2||far>5||(ac>1&&far<0)){puts("REFUSED: arguments");return 1;}vector<Nd>V;string s;vector<Bx>B;
 const char*H[6]={"4a402694bf7e3659a37586ebe0064b0d77d55e3e06dc84f91d43dcd84a37615d","fd5853894fc714cf2353fda78b800b5d417c582150e2dd5bb8a1cdb2b2eea863","e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","4bf2f5215b18f5a8276fad3b63ace3f1c4e49337eadb97327605ba9d1eafdde0","b4c70f27aaaa82405b9aea244f72c09473f06bf9ef40adcb396905f45d70e166"};int strips=0;
 for(int f=0;f<6;f++){string nm="plane_"+to_string(f)+".txt";if(sha256(nm)!=H[f]){printf("REFUSED: %s\n",nm.c_str());return 1;}ifstream in(nm);D a,b,c,d;while(in>>a>>b>>c>>d){
  if(a<=2.5&&b<2.503){strips++;if(b>2.5+(d<=8?.00197:.0005)-1e-5||(d>8&&c<8)){puts("REFUSED: strip");return 1;}continue;}B.push_back({a-1e-5,b+1e-5,max(0.,c-1e-5),d+1e-5});}}      // the strips next to x=5/2 are added below
 int raw=B.size();for(int i=0;i<raw;i++){Bx b=B[i];B.push_back({5-b.x1,5-b.x0,b.y0,b.y1});}
 // merge components closer than 0.02
 for(bool ch=true;ch;){ch=false;for(size_t i=0;i<B.size()&&!ch;i++)for(size_t j=0;j<i;j++){D g=.02;if(B[i].x0<B[j].x1+g&&B[j].x0<B[i].x1+g&&B[i].y0<B[j].y1+g&&B[j].y0<B[i].y1+g){B[j]={min(B[i].x0,B[j].x0),max(B[i].x1,B[j].x1),min(B[i].y0,B[j].y0),max(B[i].y1,B[j].y1)};B.erase(B.begin()+i);ch=true;break;}}}
 int cl=0;char buf[99];for(auto b:B){Nd n;n.b=b;snprintf(buf,99,"[%.4f %.4f|%.4f %.4f]",n.b.x0,n.b.x1,n.b.y0,n.b.y1);n.nm=buf;n.cl=cl++;fin(n);V.push_back(n);}
 int nd=V.size();printf("components %d and %d strips, after merging and mirroring %zu\n",raw,strips,B.size());if(raw!=82||strips!=2||B.size()!=128){puts("NOT CLOSED: components");return 1;}
 for(D y=0;y<20.01;y+=SY){Nd n;D w=y<8.01?.00197:.0005;n.b={2.5-w,2.5+w,y,y+SY};snprintf(buf,99,"S[%.4f]",y);n.nm=buf;n.cl=cl;fin(n);V.push_back(n);}
 {vector<Nd>W;for(int i=0;i<(int)V.size();i++){if(i==nd)nd=-(int)W.size();types(V[i],W);}if(nd<0)nd=-nd;else nd=W.size();V=W;}if(V.size()!=2604){puts("NOT CLOSED: nodes");return 1;}
 int n=V.size();vector<vector<char>>A(n,vector<char>(n));long e=0,self=0;for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(!(i==j&&V[i].ex)&&pairok(V[i],V[j])){A[i][j]=A[j][i]=1;if(i!=j)e++;else self++;}
 printf("nodes %d, joined pairs %ld, nodes that may hold two pairs %ld\n",n,e,self);if(self){puts("NOT CLOSED: two pairs in one node");return 1;}
 if(far>=0){ // keep only the nodes that can occur with a far pair p. Here |pc|=|p-i| and |pc'|=|p-i'| with |p-i|!=|p-i'| are the only possible equalities of type C or D, except |pc|=|c-j| for c in the strip.
  // For p=(a,y), a=M/2, the sum and the difference of the two equations are (x_c-a)^2+y_c^2=((i-a)^2+(i'-a)^2)/2 and 4 y y_c=(i'-a)^2-(i-a)^2<=20.25, y>=17, so y_c<0.3.
  int m=far;D a=m/2.;int A0=m?CVcov[30+m-1]:0;vector<Nd>W;for(auto&c:V){if(c.b.y0>=12)continue;int base=A0;for(int e=0;e<39;e++)if(c.t>>e&1)base|=CVcov[e];bool ok=base==FULL;
   vector<pair<int,int>>cl;for(int i=0;i<6;i++){int w=CK[i];if(m)for(int j=0;j<6;j++)if(i+j==m)w|=CK[j];if((base|w)==FULL)cl.push_back({i,w});}
   for(auto&x:cl)for(auto&y:cl)if(x.second!=y.second){if(!m)ok=true;else if(c.b.y0<.3){D q=((x.first-a)*(x.first-a)+(y.first-a)*(y.first-a))/2;I h=hyp(c.b.x0-a,c.b.x1-a,c.b.y0,c.b.y1);if(h.l*h.l<=q&&h.h*h.h>=q)ok=true;}}
   if(!m&&c.nm[0]=='S'&&cl.size())ok=true;
   if(ok)W.push_back(c);}
  V=W;n=V.size();for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=A[j][i]=0;e=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pairok(V[i],V[j]))A[i][j]=A[j][i]=1,e++;printf("far pair of type %d: nodes that can occur with it %d\n",m,n);}
 long a=0,b=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(A[i][j]){a++;if(!solv({&V[i],&V[j]})){A[i][j]=A[j][i]=0;b++;}}printf("joined pairs %ld, removed by the solver %ld\n",a,b);
 vector<vector<int>>nb(n);for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(A[a][b])nb[a].push_back(b);
 map<array<int,3>,bool>TM;auto tri=[&](int a,int b,int c){array<int,3>k{a,b,c};sort(k.begin(),k.end());auto it=TM.find(k);if(it!=TM.end())return it->second;return TM[k]=tripok(V[a],V[b],V[c])&&solv({&V[k[0]],&V[k[1]],&V[k[2]]});};
 size_t best=0;vector<int>R,bR;long nodes=0,tt=0,tf=0;
 function<void(vector<int>&)>go=[&](vector<int>&C){nodes++;if(R.size()>best){best=R.size();bR=R;}
  if(R.size()+C.size()<=best||C.empty())return;vector<pair<int,int>>ord;{vector<vector<int>>col;for(int v:C){size_t q=0;for(;q<col.size();q++){bool f=true;for(int u:col[q])if(A[u][v]){f=false;break;}if(f)break;}if(q==col.size())col.push_back({});col[q].push_back(v);}for(size_t q=0;q<col.size();q++)for(int v:col[q])ord.push_back({(int)q+1,v});}
  for(int k=ord.size()-1;k>=0;k--){if(R.size()+ord[k].first<=best)return;int v=ord[k].second;vector<int>D2;for(int q=0;q<k;q++){int u=ord[q].second;if(!A[u][v])continue;bool f=true;for(int r:R){tt++;if(!tri(r,u,v)){tf++;f=false;break;}}if(f)D2.push_back(u);}R.push_back(v);go(D2);R.pop_back();}};
 for(int v=n-1;v>=0;v--){vector<int>D2=nb[v];R={v};go(D2);R.clear();}
 const size_t most=far<0?9:4;const int want[6]={12,5,4,8,5,20};bool ok=best<=most&&best>0&&(far<0||n==want[far]);
 printf("solver calls %ld, impossible %ld, limit reached %ld; search nodes %ld, triples tested %ld, excluded %ld; a largest set:",sc,sno,shit,nodes,tt,tf);for(int v:bR)printf(" %s",V[v].nm.c_str());
 printf("\n%s: at most %zu mirrored pairs in the open places%s, %zu allowed\n",ok?"CLOSED":"NOT CLOSED",best,far<0?"":" beside the far pair",most);return !ok;}

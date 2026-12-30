// P = {0,...,5} on the x-axis, S contains a point p=(x,y), x>=5/2, y>=0, and its mirror image. usage: plane K   (K=0,...,5: the six regions below, which cover 5/2<=x<=20, 0<=y<=20)
// Every square of the region is shown to give |S|<=139 for every p in it, or it is cut into four. Squares that are left at the last level are collected in connected components, whose enclosing
// boxes are written to plane_K.txt. All coordinates are doubled in the program.
#include "../six/interval.h"
struct Region{D x0,x1,y0,y1;int levels;}; const Region G[6]={{2.75,4.5,0,8,9},{4.5,10.5,0,8,9},{10.5,20,0,20,8},{2.75,10.5,8,20,8},{2.5,2.75,0,8,8},{2.5,2.75,8,20,8}}; const int GOAL=139;
int main(int ac,char**av){int k=ac==2?atoi(av[1]):-1;if(k<0||k>5){puts("REFUSED: region");return 1;}fesetround(FE_UPWARD);Core K;for(int i=0;i<6;i++)K.P[i]=c(2*i),K.L[i][0]=2*i;K.set();
 long boxes=0;struct Sq{D x,y,w;int l;};vector<Sq>st,O;const D w0=.25;for(D x=2*G[k].x0;x<2*G[k].x1;x+=w0)for(D y=2*G[k].y0;y<2*G[k].y1;y+=w0)st.push_back({x,y,w0,0});
 while(!st.empty()){auto b=st.back();st.pop_back();boxes++;Q p=K.mk({iv(b.x,b.x+b.w),iv(b.y,b.y+b.w)});if(K.bound(p,GOAL)<=GOAL)continue;if(b.l==G[k].levels){O.push_back(b);continue;}D h=b.w/2;for(int i=0;i<4;i++)st.push_back({b.x+(i&1)*h,b.y+(i>>1)*h,h,b.l+1});}
 map<pair<long,long>,int>id;D w=O.empty()?1:O[0].w;for(size_t i=0;i<O.size();i++)id[{lround(O[i].x/w),lround(O[i].y/w)}]=i;vector<int>f(O.size());iota(f.begin(),f.end(),0);auto F=[&](int a){while(f[a]!=a)a=f[a]=f[f[a]];return a;};
 for(auto&z:id)for(int a=-1;a<2;a++)for(int b=-1;b<2;b++){auto it=id.find({z.first.first+a,z.first.second+b});if(it!=id.end())f[F(z.second)]=F(it->second);}
 map<int,array<D,4>>C;for(size_t i=0;i<O.size();i++){auto&b=O[i];auto it=C.find(F(i));if(it==C.end())C[F(i)]={b.x,b.x+w,b.y,b.y+w};else{auto&a=it->second;a[0]=min(a[0],b.x);a[1]=max(a[1],b.x+w);a[2]=min(a[2],b.y);a[3]=max(a[3],b.y+w);}}
 fesetround(FE_TONEAREST);bool io=true;FILE*o=fopen(("plane_"+to_string(k)+".txt").c_str(),"w");if(!o){puts("NOT CLOSED: file");return 1;}for(auto&z:C){auto&a=z.second;if(fprintf(o,"%.5f %.5f %.5f %.5f\n",a[0]/2,a[1]/2,a[2]/2,a[3]/2)<0)io=false;}if(fclose(o))io=false;
 const size_t want[6]={54,22,0,0,7,1};bool c=io&&C.size()==want[k];printf("%s: region [%g,%g]x[%g,%g], |S| <= %d outside of the places left open; squares %ld, left %zu in %zu components%s\n",c?"CLOSED":"NOT CLOSED",G[k].x0,G[k].x1,G[k].y0,G[k].y1,GOAL,boxes,O.size(),C.size(),io?"":", file not written");return !c;}

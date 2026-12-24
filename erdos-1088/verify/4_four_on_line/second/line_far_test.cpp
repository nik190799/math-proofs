// Test of line_far.cpp: cells round true compatible pairs must be joined.
#define main main0
#include "line_far.cpp"
#undef main
// random pairs: fix z on a free circle, find z' on another free circle (1-parameter) where all 6 pairs repeat a distance (tolerance scan by roots of one pair)
int main(){ mt19937_64 g(5); uniform_real_distribution<D> U(0,1); long n=0,lost=0,selfn=0; int cs[2]={0,3};
 auto val=[&](D u,D h,int x){return (u-x)*(u-x)+h*h;};
 auto okp=[&](D u,D h,D a,D b){ D z=(u-a)*(u-a)+(h-b)*(h-b); for(int x=0;x<4;x++)for(int y=x+1;y<4;y++){D e[6]={val(u,h,x),val(u,h,y),val(a,b,x),val(a,b,y),z,(D)(x-y)*(x-y)};bool k=false;for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(fabs(e[i]-e[j])<1e-7)k=true;if(!k)return false;}return true;};
 // special u-values: multiples of 1/12 and conjugate roots; compatible pairs live at isolated or mirror positions
 vector<array<D,5>> P; for(int c:cs)for(int r=1;r<=3;r++)for(int s:{1,-1}){ for(int k=1;k<24*r;k++){D u=c-r+k/12.;D q=r*r-(u-c)*(u-c);if(q>1e-9)P.push_back({(D)c,(D)r,(D)s,u,s*sqrt(q)});} for(int k=0;k<60;k++){D t=M_PI*U(g);P.push_back({(D)c,(D)r,(D)s,c+r*cos(t),s*r*sin(t)});P.push_back({(D)c,(D)r,(D)-s,c+r*cos(t),-s*r*sin(t)});P.push_back({(D)3-c,(D)r,(D)s,3-c-r*cos(t),s*r*sin(t)});} }
 for(auto&p:P)for(auto&q:P){ if(&p==&q||hypot(p[3]-q[3],p[4]-q[4])<1e-6||!okp(p[3],p[4],q[3],q[4]))continue; for(int k=0;k<5;k++){ auto cell=[&](array<D,5>&p){D w=pow(10,-1-3*U(g));D a=p[3]-w*U(g),b=p[3]+w*U(g);a=max(a,p[0]-p[1]);b=min(b,p[0]+p[1]);return mk(p[0],p[1],p[2],a,b);}; V v=cell(p),w=cell(q); n++; if(!join(v,w))lost++; } }
 printf("compatible pairs x cells %ld lost %ld\n",n,lost); return lost!=0;}

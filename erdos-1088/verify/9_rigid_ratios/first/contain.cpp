// test: points and pairs found by brute force (contain_points.py) must survive build() and compat() for random boxes containing them
#define NOMAIN
#include "cells.cpp"
int main(){int a,b,c,d;double t,x,y,u,v;mt19937_64 rg(1);auto U=[&](){return uniform_real_distribution<double>(0,1)(rg);};long np=0,miss=0,pairs=0,pm=0,ax=0,cut=0;int last=-1;
 while(scanf("%d%d%d%d%lf%lf%lf%lf%lf",&a,&b,&c,&d,&t,&x,&y,&u,&v)==9){char s[40];sprintf(s,"%d,%d,%d,%d",a,b,c,d);if(d!=last){cur.clear();nfA.clear();nfB.clear();setup(s);last=d;}
  for(int rep=0;rep<3;rep++){double w=pow(10,-1-5*U()),dt=w*U();Glob G=mk(t-dt*U(),t+dt*U());double mid=(d==3?1.5:2.5)*t;
  auto reps=[&](double x,double y,bool&axis){vector<V> r;axis=fabs(-sin(mid)*x+cos(mid)*y)<1e-8;
   for(size_t q=0;q<cur.size();q++){double px=cos(cur[q].a*t),py=sin(cur[q].a*t),R=2*sin(cur[q].n*t/2);if(fabs(hypot(x-px,y-py)-R)>1e-9)continue;
     double s=atan2(y-py,x-px)-cur[q].a*t-PI/2;V z;z.c=q;double l=w*U();z.s0=s-l;z.s1=s-l+w;if(l<1e-9||w-l<1e-9)z.s0-=1e-9,z.s1+=1e-9;if(build(z,G))r.push_back(z);}return r;};
  bool A1,A2;auto r=reps(x,y,A1);auto q=reps(u,v,A2);bool same=hypot(x-u,y-v)<1e-9;
  if(same){np++;if(A1)ax++;else if(r.empty()){miss++;if(miss<9)printf("MISS point T3=%d t=%.9f z=%.9f %.9f\n",d,t,x,y);}}
  else if(!A1&&!A2)for(auto&k:r)for(auto&m:q){pairs++;if(!compat(k,m,G)||!compat(m,k,G)){pm++;if(pm<9)printf("MISS pair t=%.9f (%d,%d;%f)(%d,%d;%f) w=%g\n",t,cur[k.c].a,cur[k.c].n,k.s0,cur[m.c].a,cur[m.c].n,m.s0,w);}}
 }}
 printf("points %ld (axis %ld) missing %ld; pair tests %ld missing %ld\n",np,ax,miss,pairs,pm);}

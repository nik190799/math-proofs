// random cluster lists (weights, places, joint bounds); the program's clique() must be >= the true maximum of points under the constraints of the rules (brute force). usage: count_test SEED LISTS CLUSTERS
#define main main_ap
#include AP
#undef main
int main(int ac,char**av){ fesetround(FE_UPWARD); PI2={-6.283185307179586,6.283185307179587}; HC=4;LC=3;L=1;n=4; string sh="0123"; for(int i=0;i<4;i++)TT[i]=i; for(int i=0;i<4;i++)G.A[i+1]={0,2*TT[i]-3}; G.A[0]={0,0}; mt19937 rg(atoi(av[1])); auto U=[&](D a,D b){return a+(b-a)*(rg()/4294967296.0);}; auto R=[&](int k){return int(rg()%k);}; long N=atol(av[2]),bad=0,eq=0,jc=0,five=0,fm=0; gg=50;
 for(long it=0;it<N;it++){ D t; int kind=R(4); if(kind==0)t=U(.51,.535); else if(kind==1)t=U(1.0139,1.0238); else if(kind==2)t=U(1.024,1.0471); else t=U(.6,1.0); if(kind==1&&R(4)==0)t=1.01380001; tl_=th_=t; if(!setT(t,t)){continue;} setFar();
  struct C{D x,y;int w,ty;}; vector<C> c; int na=R(4),nb=1+R(atoi(av[3])); vector<Q> v; vector<int> T; bool late=t>=1.0138;
  auto add=[&](D x,D y,int w,int cv,int ty){ Q q; q.cx=x;q.cy=y;q.r=1e-6;q.cv=cv;q.w=w;fill(q);v.push_back(q);T.push_back(ty);}; // ty bits: 1 axis, 2 out, 4 near p0, 8 near p3, 16 near p1/p2, 32 far, 64 near O
  vector<D> ax; for(int i=0;i<na;i++){ D x=R(2)?U(.25,.55):U(.6,1.9); ax.push_back(x); add(x,0,1+R(2),-3,1|(x>.571?2:0)); }
  for(int i=0;i<nb;i++){ int k=R(8); D a=U(0,6.28); if(k<4&&na){ D x=ax[R(na)]+U(-.05,.05),y=U(.02,.15); D h=hypot(x,y); if(fabs(h-.57)<1e-3)continue; bool nm=false; for(int q:{2,3}) nm|=hypot(x-mid(G.B[q].x),y-mid(G.B[q].y))<.14; for(int q:{1,4}) nm|=hypot(x-mid(G.B[q].x),y-mid(G.B[q].y))<.14; if(nm)continue; add(x,y,1+R(4),-4,h>.57?2:0);} else { int q=1+R(4); D d=U(.01,.28); if(d>.125&&d<.135)continue; bool nr=d<.13; D x=mid(G.B[q].x)+d*cos(a),y=mid(G.B[q].y)+d*sin(a); if(hypot(x,y)<.6)continue; add(x,y,(late&&nr&&(q==1||q==4))?1:1+R(3),-4,2|(late&&nr?(q==1?4:q==4?8:16):0)); } }
  bool nO=md&&R(4); int nA=(t>=.51&&t<=.535)?3:late&&nearO.w==5?(t>=1.0239308?3:4):4; bool h5=nO&&nearO.w==5; if(nO){v.push_back(nearO);T.push_back(64);} if(R(2)){ Q f; f.cv=-2;f.w=1+R(2);f.cx=1e9;f.cy=0;f.r=1; v.push_back(f);T.push_back(33);} 
  int m=v.size(); memset(FW,0,sizeof FW); vector<array<int,3>> P; for(int i=0;i<m;i++)if(v[i].cv==-3)for(int j=0;j<m;j++)if(v[j].cv==-4){ int W=max(1,v[i].w+v[j].w-R(4)); FW[i][j]=W; P.push_back({i,j,W}); if(hypot(v[i].cx-v[j].cx,v[i].cy-v[j].cy)<.19&&W<v[i].w+v[j].w)jc++; }
  // brute force
  int best=0; bool usefm=false; vector<int> c_(m); function<void(int)> go=[&](int i){ if(i==m){ int s=0,a=0,o=0,e0=0,e3=0,mi=0,fa=0,O=0; for(int k=0;k<m;k++){ int q=c_[k]; s+=q; if(T[k]&1)a+=q; if((T[k]&2)&&!(T[k]&32))o+=q; if(T[k]&4)e0+=q; if(T[k]&8)e3+=q; if(T[k]&16)mi+=q; if(T[k]&32)fa+=q; if(T[k]&64)O+=q; }
     if(a>2||e0>1||e3>1||(mi&&fa))return; for(auto&p:P)if(c_[p[0]]&&c_[p[1]]&&c_[p[0]]+c_[p[1]]>p[2])return; if(h5){ bool A=O<=nA,B=O<=4&&!fa&&o<=5; if(!A&&!B)return; } if(s>best)best=s; return; }
     int w=v[i].w; if(T[i]&64)w=min(w,5); for(int q=0;q<=w;q++){c_[i]=q;go(i+1);} c_[i]=0; }; go(0);
  auto v2=v; int r=clique(v2); five+=h5; if(r<best){ bad++; if(bad<=2&&getenv("SHOW")){printf("t %.5f got %d true %d :",t,r,best);for(int k=0;k<m;k++)printf(" (%.2f,%.2f)w%d ty%d",v[k].cx,v[k].cy,v[k].w,T[k]);puts("");} } eq+=r==best; }
 printf("lists %ld too small %ld equal %ld | pairs with a joint bound %ld, lists with the weight-5 object %ld\n",N,bad,eq,jc,five); return bad!=0; }

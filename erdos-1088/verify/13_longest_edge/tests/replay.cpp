// replay.cpp: the search program must not close a box about a position found by special_positions.cpp when the target is the size of the exact set found there (pair rules in force).
// replay SEED < lines E;  -DSRC="edge_search.cpp (maybe with a planted error)"
#define main search_main
#include SRC
#undef main
int main(int ac,char**av){mt19937 g(atoi(av[1]));init();char s[4000];map<pair<int,int>,array<int,2>>H;int bad=0,n=0;double v[3];while(fgets(s,4000,stdin)){if(s[0]!='E')continue;int c,m;Box q;if(sscanf(s,"E %d %d %lf %lf %lf box %ld %ld %ld %ld %ld %ld",&c,&m,v,v+1,v+2,q.a,q.a+1,q.a+2,q.a+3,q.a+4,q.a+5)!=11)continue;
if(now()>atof(av[2]))goto end; CHART=c;PAIRF=c==4?0:7;MINCD=c==4?0:.0454;NODES=100000000;
 for(int t=0;t<3;t++){Box b=q;if(t){long w=1L<<(g()%(t==1?6:12)+1);for(int i=0;i<3;i++){long l=(long)floor(v[i]*ONE-(g()%1000)/1000.*w);l=max(l,(long)ceil(v[i]*ONE)-w);/* the box must contain v */b.a[2*i]=max(l,q.a[2*i]);b.a[2*i+1]=min(l+w,q.a[2*i+1]);if(b.a[2*i+1]<=b.a[2*i])b.a[2*i+1]=b.a[2*i]+1;}}
  double lim=ac>2?pow(10,-(double)(g()%300)/100):.25;bool cl=false;for(int o=0;o<2;o++){OWN=o;cl|=closed(b,m,lim);}n++;H[{c,m}][cl]++;if(cl){bad++;if(bad<4)printf("WRONGLY CLOSED why %c try %d %s",WHY,t,s);}}}
end: printf("boxes %d WRONGLY CLOSED %d;",n,bad);for(auto&h:H)printf(" chart%d/size%d:%d+%d",h.first.first,h.first.second,h.second[0],h.second[1]);puts("");}

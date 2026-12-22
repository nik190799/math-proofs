// For every pair (i,j) in PAIRS: all placements of graph j disjoint from graph i, up to symmetry, with an exact
// count certificate; for each placement decide whether the uncovered lines split as A + D, both free of 6-cycles, |A| >= amin.
// usage: check GRAPHS PAIRS need amin part parts LOG [count seed]     (need = 3, amin = 43  or  need = 2, amin = 42)
// log line: i j placements hits seconds ok|BAD ...
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <chrono>
#include <random>
#include "place.hpp"
static double now(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
int main(int c,char**v){
  if(c<8){puts("check GRAPHS PAIRS need amin part parts LOG [count seed]");return 2;}
  std::vector<Adj> L;FILE*f=fopen(v[1],"r");Adj g;for(;;){int i=0;for(;i<19&&fscanf(f,"%u",&g.a[i])==1;i++);if(i<19)break;L.push_back(g);}fclose(f);
  std::vector<std::pair<int,int>> P,Q;f=fopen(v[2],"r");int a,b;while(fscanf(f,"%d %d",&a,&b)==2)P.push_back({a,b});fclose(f);
  int need=atoi(v[3]),amin=atoi(v[4]),part=atoi(v[5]),parts=atoi(v[6]);
  if(c>9){std::mt19937 r(atoi(v[9]));std::shuffle(P.begin(),P.end(),r);P.resize(std::min<size_t>(P.size(),atoi(v[8])));}
  for(size_t i=0;i<P.size();i++)if((int)(i%parts)==part)Q.push_back(P[i]);
  FILE*o=fopen(v[7],"w");Placer pl;Splitter sp;u64 tot=0,hit=0,bad=0;double T0=now();
  for(auto&pr:Q){int i=pr.first,j=pr.second;double t0=now();
    pl.setH(L.at(i));pl.setG(L.at(j));pl.enumerate();double t1=now();
    dpmax=0;i128 N=countDP(pl.H,pl.G);double t2=now();
    bool cert=N==pl.orbitsum;
    u64 h=0;sp.nodes=sp.pairsN=0;
    for(auto&q:pl.cls){Adj R;for(int x=0;x<19;x++){if(q.a[x]&pl.H.a[x]){puts("overlap");return 4;}R.a[x]=0x7ffff&~(1u<<x)&~q.a[x]&~pl.H.a[x];}
      if(sp.run(R,amin,need)){h++;fprintf(o,"HIT %d %d R",i,j);for(int x=0;x<19;x++)fprintf(o," %u",R.a[x]);fprintf(o," A");for(int x=0;x<19;x++)fprintf(o," %u",sp.sol.a[x]);fprintf(o,"\n");}}
    double t3=now();tot+=pl.cls.size();hit+=h;bad+=!cert;
    fprintf(o,"%d %d %zu %llu %.3f %s N=%.0f leaves=%llu dp=%llu nodes=%llu t=%.3f/%.3f/%.3f\n",i,j,pl.cls.size(),(unsigned long long)h,t3-t0,cert?"ok":"BAD",(double)N,(unsigned long long)pl.leaves,(unsigned long long)dpmax,(unsigned long long)sp.nodes,t1-t0,t2-t1,t3-t2);fflush(o);}
  fprintf(o,"DONE pairs=%zu placements=%llu hits=%llu badcert=%llu sec=%.1f\n",Q.size(),(unsigned long long)tot,(unsigned long long)hit,(unsigned long long)bad,now()-T0);fclose(o);return 0;}

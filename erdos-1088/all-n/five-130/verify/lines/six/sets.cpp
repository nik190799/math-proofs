// The 129 sets of integers of six_sets.txt: exact places, common curves, and the bound by classes of incompatible places. Writes the sets with a bound above 129 to sets_left.txt.
#include "exact.h"
#include "../seven/sha256.h"
int main(){ if(sha256("six_sets.txt")!="32bd33cd85d1330f9b4e895df69b2e775dfd73ae6d70283a3452d9901d2101dd"){puts("REFUSED: six_sets.txt");return 1;}
 ifstream f("six_sets.txt");ofstream left("sets_left.txt");string l;int n=0,ok=0,top=0;while(getline(f,l)){stringstream q(l);Six s;string nm;for(int i=0;i<6;i++){long long x;q>>x;nm+=(i?",":"")+to_string(x);s.P[i].n=1;s.P[i].c[0]=x;trim(s.P[i]);}
  if(!s.build()){printf("%s: %s\n",nm.c_str(),s.why.c_str());return 1;}bool t=s.test();n++;ok+=t;if(t)top=max(top,s.bound);else left<<nm<<"\n";printf("%s common curves hold %d, places %zu, bound %d%s\n",nm.c_str(),s.caps,2*s.pl.size(),s.bound,t?"":", left for curves.cpp");}
 bool c=n==129&&ok==106&&overflows==0;printf("%s: sets %d, with |S| <= %d proved %d, left %d\n",c?"CLOSED":"NOT CLOSED",n,top,ok,n-ok);return !c;}

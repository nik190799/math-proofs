// Integer DP. For every centre type a: max over multisets of D labelled neighbours (u,x) passing the residual test of y0*D+y1*r+sum w(label).
// stdin: M K ; per type: D r k4free ; K*(M+1) req(a,M') (least admissible rho, >=10^9 = never) ; y0 y1 ;
//        per type: number of labels, then per label: u inc inT w  (inc = r_u - x) ; want
// stdout: "a m best [label indices]" for every m = number of neighbours that can lie in a triangle through the centre
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll NEG=LLONG_MIN/4;
static ll rd(){ll v; if(scanf("%lld",&v)!=1){fprintf(stderr,"input\n");exit(1);} return v;}
struct Lab{int u,inc,t;ll w;};
int main(){int M=rd(),K=rd(); vector<int>D(K),R(K),kf(K); for(int i=0;i<K;i++){D[i]=rd();R[i]=rd();kf[i]=rd();}
 vector<ll> req(K*(M+1)); for(auto&x:req)x=rd(); ll y0=rd(),y1=rd(); vector<vector<Lab>> L(K);
 for(int a=0;a<K;a++){int n=rd(); for(int i=0;i<n;i++){Lab l; l.u=rd();l.inc=rd();l.t=rd();l.w=rd();L[a].push_back(l);}} int want=rd();
 const ll INF=1000000000;
 #pragma omp parallel for schedule(dynamic) num_threads(2)
 for(int a=0;a<K;a++){int d=D[a]; int cap=0; for(int m=0;m<=M;m++) if(req[a*(M+1)+m]<INF) cap=max(cap,(int)req[a*(M+1)+m]);
  int E=2*M+1+2*((d*d)/4),W=cap+1; vector<int>A,B; for(int i=0;i<(int)L[a].size();i++)(L[a][i].t?A:B).push_back(i);
  string out; vector<vector<ll>> f(d+1);
  for(int m=0;m<=d;m++){ if(m&&A.empty())break; if(m<d&&B.empty())continue;
   // edges inside the neighbourhood: t <= (1/2) sum min(m-1,D_u-1) ; if no K4 passes through a then t <= m^2/4 (Mantel)
   bool tur=kf[a]&&m>=3; int base=tur?2*(m*m/4):0;
   auto es=[&](int k,int u){return (k<m&&!tur)?2*D[u]-min(m-1,D[u]-1):2*D[u];};
   f[0].assign((size_t)E*W,NEG); f[0][0]=0; int hi=0;
   for(int k=0;k<d;k++){ auto&F=f[k];auto&G=f[k+1];G.assign((size_t)E*W,NEG); int nh=0;
     for(int l:(k<m?A:B)){int e=es(k,L[a][l].u),q=L[a][l].inc;ll c=L[a][l].w; for(int i=0;i<=hi&&i+e<E;i++){nh=max(nh,i+e);const ll*p=&F[(size_t)i*W];ll*g=&G[(size_t)(i+e)*W];
        for(int j=0;j<W;j++)if(p[j]>NEG){int t=min(cap,j+q); if(p[j]+c>g[t])g[t]=p[j]+c;}}} hi=nh;}
   ll best=NEG;int bi=0,bj=0; for(int i=0;i<E&&i<=2*M+base;i++){int Mp=min(M,(2*M+base-i)/2); ll rq=req[a*(M+1)+Mp]; if(rq>=INF)continue; for(int j=rq;j<W;j++) if(f[d][(size_t)i*W+j]>best){best=f[d][(size_t)i*W+j];bi=i;bj=j;}}
   if(best==NEG)continue; ll val=best+y0*d+y1*R[a]; out+=to_string(a)+" "+to_string(m)+" "+to_string(val);
   if(want){int i=bi,j=bj;ll v=best; for(int k=d-1;k>=0;k--){bool fd=false; for(int l:(k<m?A:B)){int e=es(k,L[a][l].u),q=L[a][l].inc;ll c=L[a][l].w; if(i<e)continue; for(int jj=0;jj<W&&!fd;jj++) if(min(cap,jj+q)==j&&f[k][(size_t)(i-e)*W+jj]>NEG&&f[k][(size_t)(i-e)*W+jj]+c==v){out+=" "+to_string(l);i-=e;j=jj;v-=c;fd=true;} if(fd)break;} if(!fd){fprintf(stderr,"backtrack\n");exit(1);}}}
   out+="\n";}
  #pragma omp critical
  fputs(out.c_str(),stdout);
 }}

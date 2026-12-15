// Independent reach-pattern engine for Theorem O / Ta (odd n, 3∤n, core edge labels, arbitrary helpers).
// Written from the definitions (Lemma PC, Prefix Lemma).
#include <bits/stdc++.h>
using namespace std;
int n,A,m,r; long TGT;
struct Lab{int d; int cls; vector<int> st;};
vector<Lab> LB;
int gcdi(int a,int b){return b?gcdi(b,a%b):a;}
int md(long x){x%=n; if(x<0)x+=n; return (int)x;}
bool isCoreRes(int v){ v=md(v); return v==A||v==n-A||v==md(2*A)||v==md(n-2*A);}
// C-closure residue test
vector<pair<int,int>> Cq={{1,1},{2,1},{1,2},{3,1},{1,3},{3,2},{2,3}};
long inv(long a){ long t=0,nt=1,rr=n,nr=md(a); while(nr){long q=rr/nr; long x=t-q*nt; t=nt; nt=x; x=rr-q*nr; rr=nr; nr=x;} return rr==1? md(t): -1;}
bool inC(long x){ for(auto&c:Cq) for(int s=-1;s<=1;s+=2){ long v=md((long)s*c.first*inv(c.second)); if(v==md(x)) return true;} return false;}
bool OPT_NEWLEAVES=true;
long cnt_pat=0, cnt_noleaf=0, nonP=0;
map<string,long> sig, sig2;
long survivorsClosure=0, survivorsCoreOnly=0;
int main(int argc,char**argv){
  int n0=atoi(argv[1]), n1=atoi(argv[2]); OPT_NEWLEAVES=atoi(argv[3]); int verbose=argc>4?atoi(argv[4]):0;
  for(n=n0;n<=n1;n+=2){ int k3=(n%3==0)?n/3:-1; int N=n/2;
   for(m=0;m<=3;m++){ r=n+m; long T=(long)r*(r+4)/3; TGT=T+n-r;
    for(A=1;A<n/2;A++){ if(gcdi(A,n)!=1) continue;
      LB.clear();
      int vals[4]={A,2*A,n-A,n-2*A}; int cl[4]={1,2,-1,-2};
      for(int i=0;i<4;i++) for(int k=0;k<=1;k++){ int d=vals[i]+k*n; if(d>r) continue;
        Lab L; L.d=d; L.cls=cl[i];
        if(cl[i]==1) L.st={0}; else if(cl[i]==-1) L.st={n-A}; else if(cl[i]==2) L.st={0,A}; else L.st={n-2*A,n-A};
        LB.push_back(L);}
      int K=LB.size();
      // segments
      vector<int> S={0,A,n-2*A,n-A}; sort(S.begin(),S.end());
      vector<int> segS(4),segE(4); for(int i=0;i<4;i++){segS[i]=S[i]; segE[i]=md(S[(i+1)%4]-1+ (i==3?0:0)); if(i==3) segE[i]=n-1;}
      // candidate points
      vector<int> pts; for(int i=0;i<4;i++){pts.push_back(segE[i]); if(segE[i]!=segS[i]) pts.push_back(md(segE[i]-1));}
      // candidate l per label: 0 (absent), -1 (helper-only: present, l=0), 1, and L to each point from each start
      vector<vector<int>> cand(K);
      for(int i=0;i<K;i++){ set<int> c={0,-1,1}; for(int s:LB[i].st) for(int P:pts) c.insert(md(P-s)+1); for(int x:c) cand[i].push_back(x);}
      vector<int> lv(K), tv(K);
      // recursive enumeration
      function<void(int)> rec=[&](int i){
        if(i==K){
          // coverage
          auto cov=[&](int P){ for(int j=0;j<K;j++) if(lv[j]>0) for(int s:LB[j].st) if(md(P-s)<lv[j]) return true; return false;};
          int missed=-1;
          for(int sg=0;sg<4;sg++){ if(!cov(segE[sg])){ if(missed>=0) return; missed=sg; if(segE[sg]!=segS[sg] && !cov(md(segE[sg]-1))) return; } }
          // not S'
          bool c1=false,c2=false; for(int j=0;j<K;j++) if(lv[j]>0){ if(abs(LB[j].cls)==1) c1=true; else c2=true;}
          if(!c1||!c2) return;
          // enumerate t choices
          for(int mask=0;mask<(1<<K);mask++){
            bool okm=true; map<int,long> ub; // value -> ub of b
            vector<int> helpers;
            for(int j=0;j<K;j++){ if(lv[j]==0){ if(mask>>j&1){okm=false;break;} continue;}
              int d=LB[j].d; int t=(mask>>j)&1; long b;
              if(lv[j]==-1){ if(t){okm=false;break;} b=r+1-d; }
              else { b=r+1+t-lv[j]-d; if(t){ int h1=lv[j], h2=lv[j]+d; if(h1>r||h2>r){okm=false;break;} helpers.push_back(h1); helpers.push_back(h2);} }
              long lo = d<n?2:1; if(b<lo){okm=false;break;}
              ub[d]=b; }
            if(!okm) continue;
            bool noncore=false; vector<int> nch;
            for(int h:helpers){ if(h==n) continue; long hb=r+1-h; if(h<n && hb<2){okm=false;break;}
              if(ub.count(h)) ub[h]=min(ub[h],hb); else ub[h]=hb;
              if(!isCoreRes(h)){noncore=true; nch.push_back(h);} }
            if(!okm) continue;
            ub[n]=1;
            // BCP prune
            bool bcp=false; vector<pair<int,long>> V(ub.begin(),ub.end());
            for(size_t a=0;a<V.size()&&!bcp;a++) for(size_t b2=a+1;b2<V.size();b2++){ int p=V[a].first,q=V[b2].first; if(gcdi(p,q)!=1) continue; if(max(V[a].second,V[b2].second)+p+q<=r+2){bcp=true;break;} }
            if(bcp) continue;
            cnt_pat++;
            auto del=[&](int v,long &out)->bool{ if(!ub.count(v)) return false; out=ub[v]-m; return true;};
            long dA,dB,dAp,dBp,x; bool hA=del(A,dA),hB=del(2*A,dB),hAp=del(n-A,dAp),hBp=del(n-2*A,dBp);
            bool leaf=false;
            if(hB&&hAp&&dB<=3&&dAp<=3) leaf=true;                 //L1
            if(hA&&hBp&&dA<=3&&dBp<=A+3) leaf=true;               //L3
            if(hB&&hBp&&dB<=3&&dBp<=A+3) leaf=true;               //L4
            if(hB&&hBp&&dB<=A+3&&dBp<=A+3) leaf=true;             //L5
            if(hA&&dA<=3-A) leaf=true;                            //L6
            if(hB&&dB<=3-A) leaf=true;                            //L7
            if(hBp&&dBp<=A+3&&2*A>=n-m-2) leaf=true;              //L8
            if(hBp&&dBp<=3+3*A-n) leaf=true;                      //L9
            if(ub.count(2*n-2*A)&&ub[2*n-2*A]<=m+A-n+3) leaf=true;//L11
            if(hAp&&dAp<=3+A-n) leaf=true;                        //L12
            if(OPT_NEWLEAVES){
              if(hA&&hAp&&dA<=3&&dAp<=3) leaf=true;               //L2*
              if(hA&&(long)(n-1)*(dA+m+A)+A+2<=TGT) leaf=true;    //LS
              if(n==4*A+1&&hA&&hBp&&dA<=A+3&&dBp<=A+2) leaf=true;  //LQ
              if(2*A==n-1&&hBp&&dBp<=A+3) leaf=true;               //LH
            }
            // Ta-even leaves: L2*, LS (exact single A), LN3 (generalized)
            bool tl=false; string tlname;
            if(!leaf && hA&&hAp&&dA<=3&&dAp<=3){tl=true; tlname="L2*";}
            if(!leaf && !tl && hA && (long)(n-1)*(ub[A]+A)+ ((long)(n-1)*A + r + n-1)/n <= TGT){tl=true; tlname="LS";}
            if(!leaf && !tl && k3>0){ for(int g: {k3,2*k3}) if(ub.count(g)) for(auto&p:V){ int d=p.first; if(d==n||d==g) continue; int dm=md(d)%k3; if(dm==0||gcdi(dm,k3)!=1) continue;
                   long M=(long)(k3-1)*d+2*g; long C=(long)(k3-1)*(p.second+d)+2*(ub[g]+g)+(M+r+n-1)/n; if(C<=TGT){tl=true; tlname="LN3";} } }
            if(leaf) continue;
            cnt_noleaf++;
            // nonP check (only P1/P2/P3 tight reaches) done below; closure analysis:
            { bool closed=false; string why;
              vector<int> units, g2;
              for(auto&p:V){ int v=p.first; if(v==n) continue; int g=gcdi(md(v),n);
                if(g==1) units.push_back(v); else if(g==2) g2.push_back(v);
                else if(g==N){closed=true; why="H";}
                else if(g>=4 && g<=n/4){closed=true; why="GPN";}
                else if((g==3||g==k3) && m>=2){closed=true; why="A2";} }
              if(!closed) for(int a:g2) for(int b:g2) if(md(a)!=md(b) && md(a)!=md(-b)){closed=true; why="E";}
              auto eqm=[&](long a,long b){return md(a-b)==0;};
              bool tw=false;
              if(!closed){ for(int a:units) for(auto&p:V){ int b=p.first; if(b==n||b==a) continue; int g=gcdi(md(b),n); bool ok=false;
                   for(int sg=-1;sg<=1;sg+=2){
                     if(g==1){ if(eqm(b,sg*a)) ok=true; if(eqm(b,(long)sg*a+N)){ok=true; tw=true;}
                               if(eqm(b,3L*sg*a)||eqm(3L*b,(long)sg*a)) ok=true;
                               if(k3>0) for(int kk=1;kk<=2;kk++) if(eqm(b,(long)sg*a+(long)kk*k3)) ok=true; }
                     else if(g==2){ if(eqm(b,2L*sg*a)) ok=true; if(N%2==1 && eqm(b,(long)sg*a*(N+1))) {ok=true; tw=true;} if(eqm(3L*b,2L*sg*a)) ok=true; }
                     else if(g==3 && k3>0){ if(eqm(b,3L*sg*a)||eqm(3L*b,3L*sg*a)) ok=true; }
                     else if(g==k3) ok=true;
                     else ok=true; }
                   if(!ok){closed=true; why="PXpair";} } }
              string key = closed? ("closed:"+why) : (tl? ("leaf:"+tlname) : (tw? "TWprofile":"OPEN"));
              if(key=="OPEN" && verbose){ printf("OPEN n=%d m=%d A=%d:",n,m,A); for(auto&p:V) printf(" %d/%ld",p.first,p.second); printf("\n"); }
              sig2[key]++; }
            { bool pt=false; string mn = missed<0?"":(segE[missed]==n-A-1?"seamA":segE[missed]==n-1?"seam0":segE[missed]==md(n-2*A-1)?"Q":"x");
              for(int j=0;j<K;j++) if(mask>>j&1){ int d=LB[j].d,l=lv[j];
                if(d==A&&mn=="seamA"&&l==n-A-1) pt=true; if(d==n-A&&mn=="seam0"&&l==A-1) pt=true;
                if(d==A&&mn=="Q"&&l==n-2*A-1) pt=true; if(d==n-2*A&&mn=="seamA"&&l==A-1) pt=true; }
              if(!pt){ nonP++; if(nonP<=40){ printf("NONP n=%d m=%d A=%d miss=%s:",n,m,A,mn.c_str()); for(int j=0;j<K;j++) printf(" %d:l%d t%d",LB[j].d,lv[j],(mask>>j)&1); printf(" helpers:"); for(int h:helpers) printf(" %d",h); printf("\n");} } }
            // signature
            string missedName = missed<0?"none":(segE[missed]==n-A-1?"seamA":segE[missed]==n-1?"seam0":segE[missed]==md(n-2*A-1)?"Q":"A-1");
            string spec = A==1?"A=1":(3*A==n-1?"A=(n-1)/3":(2*A==n-1?"A=(n-1)/2":(4*A==n-1?"A=(n-1)/4":"gen")));
            string s=spec+" miss="+missedName+" tight:";
            for(int j=0;j<K;j++) if(mask>>j&1){ int d=LB[j].d; int h1=lv[j],h2=lv[j]+d; if((h1!=n&&!isCoreRes(h1))||(h2!=n&&!isCoreRes(h2))){ string nm = d==A?"A":d==2*A?"B":d==n-A?"A'":d==n-2*A?"B'":("("+to_string(d)+")"); s+=nm+"[L="+(h1==n?string("n"):to_string(md(h1)==md(n-A-1)?-1:md(h1)==md(n-2*A-1)?-2:md(h1)==md(A-1)?-3:md(h1)==n-1?-4:h1))+"] ";}}
            s+= noncore? " NONCORE":" ALLCORE";
            // C-closure over present labels
            bool clos=true; if(noncore){ for(auto&p:V){ if(p.first==n) continue; if(gcdi(md(p.first),n)!=1){clos=false;break;} }
               if(clos) for(auto&p:V) for(auto&q:V){ if(p.first==n||q.first==n||p.first==q.first) continue; long ratio=md((long)md(q.first)*inv(p.first)); if(!inC(ratio)){clos=false;} } }
            s+= noncore? (clos?" CLOSUREPASS":" closurefail"):"";
            sig[s]++;
            if(!noncore) survivorsCoreOnly++;
            if(noncore&&clos){ survivorsClosure++; if(verbose) { printf("n=%d m=%d A=%d %s  lv:",n,m,A,s.c_str()); for(int j=0;j<K;j++) printf(" %d:%d/%ld",LB[j].d,lv[j],ub.count(LB[j].d)?ub[LB[j].d]:-1); printf(" helpers:"); for(int h:helpers) printf(" %d",h); printf("\n"); } }
          }
          return; }
        for(int c:cand[i]){ lv[i]=c; rec(i+1);} };
      rec(0);
    }}}
  printf("nonP %ld\n",nonP); printf("patterns(no BCP) %ld, no leaf %ld, allcore-noleaf %ld, noncore+closure-pass %ld\n",cnt_pat,cnt_noleaf,survivorsCoreOnly,survivorsClosure);
  for(auto&p:sig2) printf("%8ld  %s\n",p.second,p.first.c_str());
}

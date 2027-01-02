    // FIXV: for every place v (cell of a special curve or crossing) that S may still use: suppose S has a point there; only the places compatible with v are kept, they are halved RV times,
    // and the points of S in them are bounded (groupr.h with the extra point v). Bound <=CAP: no point of S in v. Cells v that fail are halved (DV times).
    const int KR=E_("KR",4),RV=E_("RV",5),DV=E_("DV",4),MXV=E_("MXV",2500);
#ifdef TEST
#include "tests/dump.h"
#endif
    auto fixloop=[&](D a,D b,Stt al)->int{D t3=now();al.ce[cx0].clear();al.tl[cx0]=0;const int CR=CX.size();{int nd=0;for(int h=0;h<CR;h++)if(al.cr[h]&&CRC[h].cr<0)nd++;if(nd)printf("  crossings without item: %d\n",nd);}struct Tk{int cr,c;D p,q;int dep;Itm it;};struct Gc{int c;D p,q;Itm it;};vector<Gc> GC;
      {Stt q=al;fill(q.cr.begin(),q.cr.end(),0);VMODE=5;V4cr=-1;V4c=-1;solve(a,b,q);for(auto&t:Zs)GC.push_back({t.curve,t.ua,t.ub,t});VMODE=0;}
#ifdef TEST
      if(getenv("FCHK")){vector<Itm> g0;for(auto&g:GC)g0.push_back(g.it);fchk(a,b,al,g0,atoi(getenv("FCHK")));return -1;}
#endif
      vector<char> dead(GC.size(),0);vector<Tk> Q_;
      // A and the set of places are symmetric in x=0: mc curve, mcr crossing, mce cell = mirror image; of a couple of places one is treated, both are removed together (so the set stays symmetric)
      vector<int> mc(X.size(),-1),mcr(CR,-1),mce(GC.size(),-1);auto ne_=[&](int i){for(int j=0;j<5;j++)if((PT[i]+PT[j]).zero())return j;return -1;};
      for(size_t c=0;c<X.size();c++)for(size_t k=0;k<X.size();k++)if(X[c].C.t==X[k].C.t){const Crv&p=X[c].C,&q=X[k].C;if(p.t?(ne_(p.i)==q.i&&dcl[p.j][p.k]==dcl[q.j][q.k]):(PT[p.i]+PT[p.j]+PT[q.i]+PT[q.j]).zero())mc[c]=k;}
      for(int h=0;h<CR;h++)for(int k=0;k<CR;k++)if((CX[h].X*CX[k].W+CX[k].X*CX[h].W).zero()&&(CX[h].N0*CX[k].W-CX[k].N0*CX[h].W).zero())mcr[h]=k;
      {map<tuple<int,long,long>,int> id;auto rk=[](D x){return lround(x*(1<<26));};for(size_t i=0;i<GC.size();i++)id[{GC[i].c,rk(GC[i].p),rk(GC[i].q)}]=i;for(size_t i=0;i<GC.size();i++){int c=GC[i].c;D p=GC[i].p,q=GC[i].q;if(mc[c]<0)continue;if(X[c].C.t){if(p>50){int j=(int)floor((p+q)/200+.5)-1,j2=-1;for(size_t k=0;k<ZP[mc[c]].size();k++)if(ZP[mc[c]][k]==-ZP[c][j])j2=k;if(j2<0)continue;D o=100*(j+1),o2=100*(j2+1);D p2=o2-(q-o),q2=o2-(p-o);p=p2;q=q2;}else{D t=p;p=-q;q=-t;}}
        auto it=id.find({mc[c],rk(p),rk(q)});if(it!=id.end()){const I&x1=GC[i].it.x,&x2=GC[it->second].it.x;if(fabs(x1.l+x2.h)+fabs(x1.h+x2.l)<1e-9*(1+fabs(x1.l)+fabs(x1.h)))mce[i]=it->second;}}}
      if(getenv("NOSYM"))fill(mcr.begin(),mcr.end(),-1),fill(mce.begin(),mce.end(),-1);int nom=0;for(int h=0;h<CR;h++)if(al.cr[h]&&(mcr[h]<0||!al.cr[mcr[h]]))nom++;for(size_t i=0;i<GC.size();i++)nom+=mce[i]<0;bool SYM=nom==0;if(!SYM)fill(mcr.begin(),mcr.end(),-1),fill(mce.begin(),mce.end(),-1);printf("  symmetric: %d (without partner %d)\n",SYM,nom);
      // RES=file: places taken out by an earlier run of the same strip with the same grid and the same or smaller CAP (lines DEAD)
      if(getenv("RES")){ifstream f(getenv("RES"));string l;int k=0;while(getline(f,l)){int h,c;double p,q;if(sscanf(l.c_str(),"DEAD cross %d",&h)==1){al.cr[h]=0;if(mcr[h]>=0)al.cr[mcr[h]]=0;k++;}else if(sscanf(l.c_str(),"DEAD c%d %lf %lf",&c,&p,&q)==3){for(size_t i=0;i<GC.size();i++)if(GC[i].c==c&&fabs(GC[i].p-p)<2e-4&&fabs(GC[i].q-q)<2e-4){dead[i]=1;if(mce[i]>=0)dead[mce[i]]=1;k++;}}}printf("  RESUMED: %d places taken out before\n",k);}
      for(int h=0;h<CR;h++)if(al.cr[h]&&(mcr[h]<0||mcr[h]>=h))Q_.push_back({h,-1,0,0,0,CRC[h]});for(size_t i=0;i<GC.size();i++)if(!dead[i]&&(mce[i]<0||mce[i]>=(int)i))Q_.push_back({-1,(int)i,GC[i].p,GC[i].q,0,GC[i].it});
      if(getenv("VCR")){vector<Tk> t2;for(auto&t:Q_)if(t.cr>=0&&t.cr==atoi(getenv("VCR")))t2.push_back(t);Q_=t2;}if(getenv("VCC")){vector<Tk> t2;for(auto&t:Q_)if(t.cr<0&&t.it.curve==atoi(getenv("VCC"))&&(!getenv("VPR")||fabs(t.p-atof(getenv("VPR")))<.01))t2.push_back(t);Q_=t2;}
      long nq=0,ncl=0,nst=0,ncn=Q_.size();map<int,int> left_;vector<Tk> st_;const int SMP=E_("SMP",0);mt19937 r3(E_("SEED",5));if(SMP){shuffle(Q_.begin(),Q_.end(),r3);if((int)Q_.size()>SMP)Q_.resize(SMP);}
      printf("  FIXV: places %ld (crossings %ld)\n",ncn,ncn-(long)GC.size());fflush(stdout);
      // parts of a cell still to do: count per global cell
      vector<int> open_(GC.size(),0);for(auto&t:Q_)if(t.cr<0)open_[t.c]++;reverse(Q_.begin(),Q_.end());
      vector<Tk> N_,W_;long wcl=-1;int lev=0;const int LV[6]={250,450,800,1300,2000,99999};while(Q_.size()||N_.size()||(W_.size()&&ncl!=wcl)){if(Q_.empty()&&N_.empty()){wcl=ncl;N_.swap(W_);lev=4;nst=0;if(verb)printf("  RETRY %zu\n",N_.size());}if(Q_.empty()){lev=min(lev+1,5);Q_.swap(N_);if(verb)printf("  LEVEL %d: tasks %zu, closed so far %ld, t %.1f\n",lev,Q_.size(),ncl,now()-t3),fflush(stdout);}Tk v=Q_.back();Q_.pop_back();Stt q=al;q.ce.assign(X.size(),{});q.cr.assign(CR,0);int nc=0;
        auto cm=[&](const Itm&z){bool scu=v.it.curve>=0&&v.it.curve==z.curve;CEN=scu?(X[z.curve].C.t?X[z.curve].C.i:9):9;return !incx(v.it,z,true,false,0)||!incx(v.it,z,false,false,0);};
        for(int h=0;h<CR;h++)if(al.cr[h]&&h!=v.cr&&cm(CRC[h]))q.cr[h]=1,nc++;for(size_t i=0;i<GC.size();i++)if(!dead[i]&&cm(GC[i].it))q.ce[GC[i].c].push_back({GC[i].p,GC[i].q}),nc++;
        if(nc>(v.cr>=0&&lev<4?LV[lev]/2:LV[lev])){N_.push_back(v);continue;}nq++;const int nc_=nc;string tr; // refinement with v alone
        for(int k=0;k<KR;k++){vector<Itm> cur;Stt w=al;fill(w.cr.begin(),w.cr.end(),0);w.ce.assign(X.size(),{});int n0=0;for(size_t c=0;c<X.size();c++)for(auto&z:q.ce[c]){D h=(z[0]+z[1])/2;w.ce[c].push_back({z[0],h});w.ce[c].push_back({h,z[1]});n0++;}if(!n0)break;
          VMODE=5;V4cr=V4c=-1;solve(a,b,w);VMODE=0;int n1=0;vector<vector<array<D,2>>> ne(X.size());for(auto&t:Zs)if(cm(t))ne[t.curve].push_back({t.ua,t.ub}),n1++;if(n1>1.35*n0&&n1>150)break;q.ce=ne;tr+=" /"+to_string(n1);}
        VMODE=4;V4cr=v.cr;V4c=v.cr<0?v.it.curve:-1;V4i=v.it;V4i.K=0;V4i.free=0;V4i.per=0;int r=9999;EXON=true;EX2=false;D t4=now();int pn=1<<30;for(int rr=0;rr<=RV;rr++){LL0=0;int nc0=0;for(auto&w:q.ce)nc0+=w.size();r=solve(a,b,q);
#ifdef TEST
          dumpv(r,a,b,v.cr);
#endif
          int nc1=0;for(auto&w:q.ce)nc1+=w.size();tr+=" "+to_string(r)+"("+to_string(nc0)+">"+to_string(nc1)+")";if(r<=CAP||r==9997)break;if(rr==(wcl<0?RV:RV+2)||2*nc1>MXV||(rr&&nc1>.9*pn&&v.cr<0&&v.dep<DV))break;
          pn=nc1;
          for(auto&w:q.ce){vector<array<D,2>> w2;for(auto&z:w){D h=(z[0]+z[1])/2;w2.push_back({z[0],h});w2.push_back({h,z[1]});}w=w2;}}
        VMODE=0;bool ok=r<=CAP;
        if(verb>1||(verb&&nq%50==0)){printf("   v %s%d x %.5g y %.3g [%.4f,%.4f] dep %d: near %d:%s %s t %.2f total %.1f todo %zu\n",v.cr>=0?"cross":"c",v.cr>=0?v.cr:v.it.curve,(v.it.x.l+v.it.x.h)/2,v.it.y.h,v.p,v.q,v.dep,nc,tr.c_str(),ok?"closed":"OPEN",now()-t4,now()-t3,Q_.size());fflush(stdout);}
        if(now()-t3>UTL){printf("   FIXV TIME LIMIT, %zu tasks left\n",Q_.size()+N_.size()+1);return 99999;}if(ok){ncl++;auto kill=[&]{printf("DEAD c%d %.6f %.6f\n",GC[v.c].c,GC[v.c].p,GC[v.c].q);dead[v.c]=1;if(mce[v.c]>=0)dead[mce[v.c]]=1;};if(SMP)continue;if(v.cr>=0){printf("DEAD cross %d\n",v.cr);al.cr[v.cr]=0;if(mcr[v.cr]>=0)al.cr[mcr[v.cr]]=0;}else if(--open_[v.c]==0)kill();continue;}
        if(verb>2){map<string,int> h;for(int i=0;i<CR;i++)if(q.cr[i]){char u[80];snprintf(u,80,"X(%.2f,%.2f)",(CRC[i].x.l+CRC[i].x.h)/2,CRC[i].y.h);h[u]++;}for(size_t c=0;c<X.size();c++)for(auto&z:q.ce[c]){double m=(z[0]+z[1])/2;int g=m>50?(int)m:fabs(m)<1?0:(int)(m*2);char u[80];snprintf(u,80,"%s%d,%d%d:%d",X[c].C.t?"C":"L",X[c].C.i,X[c].C.j,X[c].C.k,g);h[u]++;}printf("      LEFT");for(auto&z:h)printf(" %s=%d",z.first.c_str(),z.second);puts("");if(getenv("WHYC")){map<int,int> sn;for(auto&t:Zs)if(t.cr<0&&t.curve>=0&&fabs(t.ua)<50&&t.ua<-1){int kk=t.curve*100+(int)(-2*t.ua);if(sn[kk]++)continue;for(int sm=0;sm<2;sm++){CEN=9;if(v.it.curve!=t.curve&&!incx(v.it,t,sm,false,0)){printf("      c%d(C%d,%d%d) [%.3f,%.3f] same %d:",t.curve,X[t.curve].C.i,X[t.curve].C.j,X[t.curve].C.k,t.ua,t.ub,sm);DBG=true;incx(v.it,t,sm,false,0);DBG=false;puts("");}}}}}
        if(v.cr<0&&v.dep<DV){Stt w=al;w.ce.assign(X.size(),{});fill(w.cr.begin(),w.cr.end(),0);D h=(v.p+v.q)/2;w.ce[v.it.curve]={{v.p,h},{h,v.q}};V4cr=V4c=-1;VMODE=5;solve(a,b,w);VMODE=0;open_[v.c]--;for(auto&t:Zs)(lev<5?N_:Q_).push_back({-1,v.c,t.ua,t.ub,v.dep+1,t}),open_[v.c]++;if(open_[v.c]==0&&!SMP){dead[v.c]=1;if(mce[v.c]>=0)dead[mce[v.c]]=1;}continue;}
        nst++;W_.push_back(v);printf("   STUCK %s%d x %.6g y %.4g [%.5f,%.5f]%s\n",v.cr>=0?"cross":"c",v.cr>=0?v.cr:v.it.curve,(v.it.x.l+v.it.x.h)/2,v.it.y.h,v.p,v.q,tr.c_str());fflush(stdout);if(now()-t3>UTL){}if(now()-t3>UTL){printf("   FIXV TIME LIMIT, %zu tasks left\n",Q_.size()+N_.size()+W_.size());return 99999;}}
      // everything closed: S lies in A, the line x=0 and the far parts of the other lines: at most 5+5+8*6=58 points
      printf("  FIXV: tasks %ld closed %ld stuck %ld t %.1f\n",nq,ncl,nst,now()-t3);return SMP||getenv("VCC")||getenv("VCR")?-1:nst;};

// FIXV (Lemma 11): places = cells of the common curves and crossings that are still alive (al). For every place v: suppose S has a point there; only the places compatible with v are kept,
// they are halved (KR times by v alone, then RV times with the full bound), and |S| is bounded with v as an extra point. Bound <= CAP: S has no point in v, v is taken out. Cells v that fail are halved (DV times).
// Returns 0 if every place is taken out, else the number of stuck places (99999: time limit).
const int KR=E_("KR",4),RV=E_("RV",3),DV=E_("DV",4),MXV=E_("MXV",2500),FFA=E_("FFA",8),FPS=E_("FPS",2),FRM=E_("FRM",3);
auto fixloop=[&](D a,D b,Stt al)->int{D t3=now();al.lp=false;const int CR=CX.size();struct Tk{int cr,c;D p,q;int dep;Itm it;};struct Gc{int c;D p,q;Itm it;};vector<Gc> GC;
  for(int h=0;h<CR;h++)if(al.cr[h]&&CRC[h].cr<0)al.cr[h]=0;
  {Stt q=al;fill(q.cr.begin(),q.cr.end(),0);VMODE=5;V4cr=-1;V4c=-1;solve(a,b,q);for(auto&t:Zs)GC.push_back({t.curve,t.ua,t.ub,t});VMODE=0;}
#ifdef TEST
  if(getenv("FCHK")){vector<Itm> g0;for(auto&g:GC)g0.push_back(g.it);fchk(a,b,al,g0,atoi(getenv("FCHK")));return 88888;}
#endif
  vector<char> dead(GC.size(),0);vector<Tk> Q_;int SMP=E_("SMP",0);
  for(int h=0;h<CR;h++)if(al.cr[h])Q_.push_back({h,-1,0,0,0,CRC[h]});for(size_t i=0;i<GC.size();i++)Q_.push_back({-1,(int)i,GC[i].p,GC[i].q,0,GC[i].it});
  long nq=0,ncl=0,nst=0,ncn=Q_.size();vector<int> open_(GC.size(),0);for(auto&t:Q_)if(t.cr<0)open_[t.c]++;if(SMP){mt19937 r3(5);shuffle(Q_.begin(),Q_.end(),r3);if((int)Q_.size()>SMP)Q_.resize(SMP);}else reverse(Q_.begin(),Q_.end());
  if(verb)printf("  FIXV: places %ld (crossings %ld)\n",ncn,ncn-(long)GC.size()),fflush(stdout);
  vector<Tk> N_,W_;long wcl=-1;int lev=0;const int LV[6]={250,450,800,1300,2000,99999};
  while(Q_.size()||N_.size()||(W_.size()&&ncl!=wcl)){if(Q_.empty()&&N_.empty()){wcl=ncl;N_.swap(W_);lev=4;nst=0;if(verb)printf("  RETRY %zu\n",N_.size());}
    if(Q_.empty()){lev=min(lev+1,5);Q_.swap(N_);if(verb)printf("  LEVEL %d: tasks %zu, closed so far %ld, t %.1f\n",lev,Q_.size(),ncl,now()-t3),fflush(stdout);}
    Tk v=Q_.back();Q_.pop_back();Stt q=al;q.ce.assign(X.size(),{});q.cr.assign(CR,0);int nc=0;
    auto cm=[&](const Itm&z){bool scu=v.it.curve>=0&&v.it.curve==z.curve;CEN=scu?(X[z.curve].C.t?X[z.curve].C.i:9):9;return !incx(v.it,z,true,false,0)||!incx(v.it,z,false,false,0);};
    for(int h=0;h<CR;h++)if(al.cr[h]&&h!=v.cr&&cm(CRC[h]))q.cr[h]=1,nc++;for(size_t i=0;i<GC.size();i++)if(!dead[i]&&cm(GC[i].it))q.ce[GC[i].c].push_back({GC[i].p,GC[i].q}),nc++;
    if(nc>(v.cr>=0&&lev<4?LV[lev]/2:LV[lev])&&!SMP){N_.push_back(v);continue;}nq++;ntask++;string tr;
    for(int k=0;k<KR;k++){vector<Itm> cur;Stt w=al;fill(w.cr.begin(),w.cr.end(),0);w.ce.assign(X.size(),{});int n0=0;for(size_t c=0;c<X.size();c++)for(auto&z:q.ce[c]){D h=(z[0]+z[1])/2;w.ce[c].push_back({z[0],h});w.ce[c].push_back({h,z[1]});n0++;}if(!n0)break;
      VMODE=5;V4cr=V4c=-1;solve(a,b,w);VMODE=0;int n1=0;vector<vector<array<D,2>>> ne(X.size());for(auto&t:Zs)if(cm(t))ne[t.curve].push_back({t.ua,t.ub}),n1++;if(n1>1.35*n0&&n1>150)break;q.ce=ne;tr+=" /"+to_string(n1);}
    const int fa0=FA,ps0=PS,rm0=RM;FA=FFA;PS=FPS;RM=FRM;VMODE=4;V4cr=v.cr;V4c=v.cr<0?v.it.curve:-1;V4i=v.it;V4i.K=0;V4i.free=0;V4i.per=0;int r=9999;bool ex0=EXON;EXON=true;D t4=now();int pn=1<<30;
    for(int rr=0;rr<=RV+2;rr++){LL0=0;int nc0=0;for(auto&w:q.ce)nc0+=w.size();r=solve(a,b,q);int nc1=0;for(auto&w:q.ce)nc1+=w.size();tr+=" "+to_string(r)+"("+to_string(nc0)+">"+to_string(nc1)+")";if(r<=CAP||r==9999)break;if(rr==(wcl<0?RV:RV+2)||2*nc1>MXV||(rr&&nc1>.9*pn&&v.cr<0&&v.dep<DV))break;pn=nc1;
      for(auto&w:q.ce){vector<array<D,2>> w2;for(auto&z:w){D h=(z[0]+z[1])/2;w2.push_back({z[0],h});w2.push_back({h,z[1]});}w=w2;}}
    VMODE=0;EXON=ex0;FA=fa0;PS=ps0;RM=rm0;bool ok=r<=CAP;
    if(verb>1||(verb&&nq%50==0)||SMP){printf("   v %s%d x %.5g y %.3g [%.4f,%.4f] dep %d: near %d:%s %s t %.2f total %.1f todo %zu\n",v.cr>=0?"cross":"c",v.cr>=0?v.cr:v.it.curve,(v.it.x.l+v.it.x.h)/2,v.it.y.h,v.p,v.q,v.dep,nc,tr.c_str(),ok?"closed":"OPEN",now()-t4,now()-t3,Q_.size());fflush(stdout);}
    if(SMP){ncl+=ok;continue;}
    if(ok){ncl++;if(v.cr>=0)al.cr[v.cr]=0;else if(--open_[v.c]==0)dead[v.c]=1;}
    else if(v.cr<0&&v.dep<DV){Stt w=al;w.ce.assign(X.size(),{});fill(w.cr.begin(),w.cr.end(),0);D h=(v.p+v.q)/2;w.ce[v.it.curve]={{v.p,h},{h,v.q}};V4cr=V4c=-1;VMODE=5;solve(a,b,w);VMODE=0;open_[v.c]--;for(auto&t:Zs)(lev<5?N_:Q_).push_back({-1,v.c,t.ua,t.ub,v.dep+1,t}),open_[v.c]++;if(open_[v.c]==0)dead[v.c]=1;}
    else{nst++;W_.push_back(v);if(verb)printf("   STUCK %s%d x %.6g y %.4g [%.5f,%.5f]%s\n",v.cr>=0?"cross":"c",v.cr>=0?v.cr:v.it.curve,(v.it.x.l+v.it.x.h)/2,v.it.y.h,v.p,v.q,tr.c_str()),fflush(stdout);}
    if(now()-t2f>UTL&&Q_.size()+N_.size()+W_.size()){if(verb)printf("   FIXV TIME LIMIT, %zu tasks left\n",Q_.size()+N_.size()+W_.size());return 99999;}}
  // all places taken out: S lies in A and the far parts of the lines: at most 5+6*(number of lines) <= 65 points
  if(verb)printf("  FIXV: tasks %ld closed %ld stuck %ld t %.1f\n",nq,ncl,nst,now()-t3);return SMP?88888:nst;};

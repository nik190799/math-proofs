// fdeg.h: field F_{p^2} as in field.h, PLUS bookkeeping of a proved bound for the polynomial behind each value.
// Each value is v = P / (Delta * prod F_f^{m_f}) with P in Z[zeta144][x,E,y][sigma_1..] (sigma_s^2 = given polynomial),
// Delta = prod of small primes^ex, F_f = numerators of inverted quantities (factor table), E = e^{i(.)/24} (factor 0).
// dg = doubled weighted total degree bound of P, ln = log2 bound of the length (sum of |coefficients|, |zeta|=1) of P.
typedef unsigned long long u6; typedef __uint128_t u12;
static u6 Pm=0,NR=0,IU=0,Z144=0;
static u6 mm(u6 a,u6 b){return (u12)a*b%Pm;} static u6 pw(u6 a,u6 e){u6 r=1;while(e){if(e&1)r=mm(r,a);a=mm(a,a);e>>=1;}return r;}
static bool isp(u6 n){ if(n%2==0)return false; u6 s=Pm;Pm=n; u6 d=n-1;int r=0;while(d%2==0){d/=2;r++;} bool ok=true; for(u6 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u6 x=pw(a,d);if(x==1||x==n-1)continue;bool c=false;for(int i=1;i<r;i++){x=mm(x,x);if(x==n-1){c=true;break;}} if(!c){ok=false;break;}} Pm=s;return ok;}
static u6 urnd(){ static FILE*f=fopen("/dev/urandom","rb"); u6 x; if(fread(&x,8,1,f)!=1)abort(); return x;}
static bool initp(){ // RANDP: p uniform among primes = 1 mod 144 in [2^61,2^62) (rejection sampling; Miller-Rabin with bases<=37 is exact below 3.3e24)
 if(getenv("RANDP")){ while(true){ u6 n=((u6)1<<61)+urnd()%((u6)1<<61); n=n/144*144+1; if(n<((u6)1<<61))continue; if(isp(n)){Pm=n;break;} } }
 else { u6 n=((u6)1<<61)/144*144+1+144*(u6)(getenv("PS")?atoi(getenv("PS")):0); while(!isp(n))n+=144; Pm=n; }
 for(NR=2;pw(NR,(Pm-1)/2)==1;NR++); for(u6 g=2;;g++){Z144=pw(g,(Pm-1)/144); if(pw(Z144,72)!=1&&pw(Z144,48)!=1)break;} IU=pw(Z144,36); fprintf(stderr,"PRIME %llu\n",(unsigned long long)Pm); return true;}
static bool ini_=initp();
static const int PR8[8]={2,3,5,7,11,13,17,19}; static const double LP8[8]={1,1.5849625007,2.3219280949,2.8073549221,3.4594316186,3.7004397181,4.0874628413,4.2479275134};
static vector<int> Fdg; static vector<double> Fln; static vector<int> Sdg; static vector<double> Sln; static long NFAIL=0,NBAD=0;
static double DGMAX=0,LNMAX=0; static int NSMAX=0;
static const int NFM=40;
struct I{ u6 a,b; D h=1; int dg; double ln; short ex[8]; unsigned short fid[NFM]; unsigned short fm[NFM]; unsigned char nf; unsigned short sg[3]; unsigned char ns; bool zero,bad,exact; long long cn;
 void clr(){dg=0;ln=0;memset(ex,0,sizeof ex);nf=0;ns=0;zero=false;bad=false;exact=false;cn=0;}
 I(D v=0){ clr(); b=0; if(!(fabs(v)<1e300)){bad=true;a=0;return;} if(v==1./3){a=pw(3,Pm-2);exact=true;cn=1;ex[1]=1;return;} if(v==1./5){a=pw(5,Pm-2);exact=true;cn=1;ex[2]=1;return;} if(v==2./5){a=mm(2,pw(5,Pm-2));exact=true;cn=2;ex[2]=1;ln=1;return;}
  if(v==0){a=0;zero=true;exact=true;cn=0;return;}
  bool s=v<0; v=fabs(v); int e; D m=frexp(v,&e); u6 k=(u6)ldexp(m,53); e-=53; a=k%Pm; a=mm(a,e>=0?pw(2,e):pw(pw(2,Pm-2),-e)); if(s&&a)a=Pm-a;
  while(k%2==0&&e<0){k/=2;e++;} if(e>0){ if(e<9){k<<=e;e=0;} else {bad=true;return;} } exact=true; cn=s?-(long long)k:(long long)k; ex[0]=-e; ln=log2((double)k); }
 I(D l,D hh){*this=I(0.5*(l+hh));}
 D lo()const{return 1;} bool z()const{return a==0&&b==0;} };
static I mk(u6 a,u6 b=0){I r;r.a=a;r.b=b;r.zero=false;r.exact=false;return r;} // raw field value: caller sets the bookkeeping
static I var(u6 a){I r=mk(a);r.dg=2;r.ln=0;return r;}
static double dlog(const I&x){double s=0;for(int q=0;q<8;q++)s+=x.ex[q]*LP8[q];return s;}
static double l2add(double a,double b){double m=max(a,b);return m+log2(exp2(a-m)+exp2(b-m));}
static void addS(I&r,const I&x){ for(int i=0;i<x.ns;i++){bool f=false;for(int j=0;j<r.ns;j++)if(r.sg[j]==x.sg[i])f=true; if(!f){ if(r.ns>=3){r.bad=true;return;} r.sg[r.ns++]=x.sg[i];}}}
static int mult(const I&x,int id){for(int i=0;i<x.nf;i++)if(x.fid[i]==id)return x.fm[i];return 0;}
static I addI(const I&x,const I&y,u6 fa,u6 fb){ if(x.zero){I r=y;r.a=fa;r.b=fb;return r;} if(y.zero){I r=x;r.a=fa;r.b=fb;return r;}
 I r=mk(fa,fb); r.bad=x.bad||y.bad;
 if(x.exact&&y.exact){ __int128 c=0; short e[8]; bool ok=true; __int128 sx=x.cn,sy=y.cn; for(int q=0;q<8;q++){e[q]=max(x.ex[q],y.ex[q]); for(int k=x.ex[q];k<e[q];k++){sx*=PR8[q]; if(sx>((__int128)1<<100)||sx<-((__int128)1<<100))ok=false;} for(int k=y.ex[q];k<e[q];k++){sy*=PR8[q]; if(sy>((__int128)1<<100)||sy<-((__int128)1<<100))ok=false;}}
   c=sx+sy; if(ok&&c<((__int128)1<<62)&&c>-((__int128)1<<62)){ r.exact=true; r.cn=(long long)c; memcpy(r.ex,e,sizeof e); if(c==0){r.zero=true;r.ln=0;return r;} r.ln=log2(fabs((double)c)); return r;} }
 // general: lcm of denominators
 double sx=0,sy=0; int dx=0,dy=0; for(int q=0;q<8;q++){r.ex[q]=max(x.ex[q],y.ex[q]); sx+=(r.ex[q]-x.ex[q])*LP8[q]; sy+=(r.ex[q]-y.ex[q])*LP8[q];}
 // factor lists are kept sorted by id: linear merge (the result does not depend on the order)
 r.nf=0; { int p=0,q=0; while(p<x.nf||q<y.nf){ int ix=p<x.nf?x.fid[p]:1<<30,iy=q<y.nf?y.fid[q]:1<<30,id=min(ix,iy),mx=0,my=0; if(ix==id)mx=x.fm[p++]; if(iy==id)my=y.fm[q++]; int m=max(mx,my);
   if(r.nf>=NFM){r.bad=true;break;} r.fid[r.nf]=id; r.fm[r.nf++]=m; int ex_=m-mx,ey=m-my; dx+=ex_*Fdg[id]; dy+=ey*Fdg[id]; sx+=ex_*Fln[id]; sy+=ey*Fln[id]; } }
 r.dg=max(x.dg+dx,y.dg+dy); r.ln=l2add(x.ln+sx,y.ln+sy); addS(r,x); addS(r,y); return r; }
static inline I operator+(I x,I y){return addI(x,y,(x.a+y.a)%Pm,(x.b+y.b)%Pm);}
static inline I operator-(I x){I r=x; r.a=x.a?Pm-x.a:0; r.b=x.b?Pm-x.b:0; if(r.exact)r.cn=-r.cn; return r;}
static inline I operator-(I x,I y){return x+(-y);}
static inline I operator*(I x,I y){ u6 fa,fb; if(!x.b&&!y.b){fa=mm(x.a,y.a);fb=0;} else {fa=(mm(x.a,y.a)+mm(NR,mm(x.b,y.b)))%Pm; fb=(mm(x.a,y.b)+mm(x.b,y.a))%Pm;}
 if(x.zero||y.zero){I r=I(0.); return r;}
 I r=mk(fa,fb); r.bad=x.bad||y.bad;
 if(x.exact&&y.exact){ __int128 c=(__int128)x.cn*y.cn; if(c<((__int128)1<<62)&&c>-((__int128)1<<62)){ r.exact=true; r.cn=(long long)c; for(int q=0;q<8;q++)r.ex[q]=x.ex[q]+y.ex[q]; r.ln=c?log2(fabs((double)c)):0; return r;} }
 for(int q=0;q<8;q++)r.ex[q]=x.ex[q]+y.ex[q]; r.dg=x.dg+y.dg; r.ln=x.ln+y.ln; r.nf=0;
 { int p=0,q=0; while(p<x.nf||q<y.nf){ int ix=p<x.nf?x.fid[p]:1<<30,iy=q<y.nf?y.fid[q]:1<<30,id=min(ix,iy),m=0; if(ix==id)m+=x.fm[p++]; if(iy==id)m+=y.fm[q++];
   if(r.nf>=NFM){r.bad=true;break;} if(m>60000){fprintf(stderr,"MULTIPLICITY\n");exit(3);} r.fid[r.nf]=id; r.fm[r.nf++]=m; } }
 addS(r,x); addS(r,y); return r; }

// --- Non-residue witnesses that no radicand, and no product of two radicands of a
// compared pair, is a square in K' = Q(zeta)(x,E,y). A square in K' specialises to a square in F_p at every
// point where numerator and denominator are nonzero (all inverted quantities are checked nonzero at runtime,
// and a zero radicand is reported). So a Legendre symbol -1 at one sample is a PROOF of non-squareness.
// chi(r_a r_b) = chi(r_a) chi(r_b), so a pair is witnessed by a sample where the two symbols differ.
// One record() call = one sample point; a chart gives thousands of samples per edge.
static const int SQNM=200; static vector<array<signed char,SQNM>> SQS[2]; static int SQROW=-1,SQED=0; static long SQZERO=0,NZANG=0;
static void sqnew(int ed){ SQED=ed; array<signed char,SQNM> z; z.fill(0); SQS[ed].push_back(z); SQROW=SQS[ed].size()-1; }
static void sqnote(int k,u6 rad){ if(SQROW<0||k>=SQNM)return; if(rad==0){SQZERO++;return;} SQS[SQED][SQROW][k]= (pw(rad,(Pm-1)/2)==1)? 1 : -1; }
static void sqreport(){ for(int ed=0;ed<2;ed++){ auto&V=SQS[ed]; if(V.empty())continue; int nk=0; for(auto&r:V)for(int k=0;k<SQNM;k++)if(r[k])nk=max(nk,k+1);
  int nr=0,sr=0,np=0,sp=0; string bad;
  for(int k=0;k<nk;k++){ bool seen=false,w=false; for(auto&r:V){ if(r[k]){seen=true; if(r[k]<0)w=true;} } if(!seen)continue; nr++; if(w)sr++; else {bad+=" rad"+to_string(k);} }
  for(int k=0;k<nk;k++)for(int j=k+1;j<nk;j++){ bool seen=false,w=false; for(auto&r:V){ if(r[k]&&r[j]){seen=true; if(r[k]*r[j]<0)w=true;} } if(!seen)continue; np++; if(w)sp++; else {bad+=" prod"+to_string(k)+"_"+to_string(j);}}
  if(getenv("SQDUMP")){ FILE*h=fopen(getenv("SQDUMP"),"a"); for(auto&r:V){ fprintf(h,"S %d",ed); for(int k=0;k<nk;k++)fprintf(h," %d",r[k]); fputc('\n',h);} fclose(h); }
  fprintf(stderr,"SQREPORT edge %d samples %zu radicands %d witnessed %d products %d witnessed %d zeroradicand %ld%s%s\n",ed,V.size(),nr,sr,np,sp,SQZERO,bad.empty()?" ALLOK":" NOWITNESS:",bad.c_str()); } }
static int newF(int dg,double ln){Fdg.push_back(dg);Fln.push_back(ln);return Fdg.size()-1;}
// Angle inverses (Appendix A.4): sc() sets ANGKEY = (context, lattice coordinates) of the angle; the lattice
// coordinates are unique at the point (runtime check in sc) and the angle is identically n1*GW0+n2*GW1, so the same key
// means the same rational function theta. The first inverse's bookkeeping (Delta*Q / F, F = its numerator) is then valid for every
// later angle with that key, whatever its own representation, and it is reused. FRESHANG=1: a fresh factor for every angle inverse.
static int ACTX=0; static long long ANGKEY=-1; static map<long long,I> ANGC; static long NANGHIT=0,NANGNEW=0;
static I inv_(I x,bool angle){ u6 n=(mm(x.a,x.a)+Pm-mm(NR,mm(x.b,x.b)))%Pm; if(n==0){fprintf(stderr,"INVERSE OF ZERO\n");exit(3);} u6 k=pw(n,Pm-2); u6 fa=mm(x.a,k),fb=mm(x.b?Pm-x.b:0,k);
 if(x.ns){fprintf(stderr,"INVERSE OF A SQRT-VALUE\n");exit(3);}
 I r=mk(fa,fb); r.bad=x.bad;
 if(x.exact){ long long c=x.cn; int e[8]={0}; long long a=llabs(c); for(int q=0;q<8;q++)while(a%PR8[q]==0){a/=PR8[q];e[q]++;}
   if(a==1){ __int128 num=c<0?-1:1; bool ok=true; for(int q=0;q<8;q++)for(int k2=0;k2<x.ex[q];k2++){num*=PR8[q]; if(num>((__int128)1<<62)||num<-((__int128)1<<62))ok=false;}
     if(ok){ r.exact=true; r.cn=(long long)num; for(int q=0;q<8;q++)r.ex[q]=e[q]; r.ln=log2(fabs((double)num)); return r;} } }
 // general: 1/(P/(Delta Q)) = Delta Q / P
 static bool fresh=getenv("FRESHANG")!=0; bool share=angle&&!fresh;
 if(share){ if(ANGKEY<0){fprintf(stderr,"ANGLE KEY MISSING\n");exit(3);} auto it=ANGC.find(ANGKEY); if(it!=ANGC.end()){ I c=it->second; c.a=fa; c.b=fb; c.bad=c.bad||x.bad; NANGHIT++; ANGKEY=-1; return c; } }
 int id=newF(x.dg,x.ln);
 r.dg=0; r.ln=dlog(x); for(int i=0;i<x.nf;i++){r.dg+=x.fm[i]*Fdg[x.fid[i]]; r.ln+=x.fm[i]*Fln[x.fid[i]];} r.nf=1; r.fid[0]=id; r.fm[0]=1;
 if(share){ ANGC[ANGKEY]=r; NANGNEW++; ANGKEY=-1; } return r; }
static inline I inv(I x){return inv_(x,false);}
static u6 sqp(u6 a){ if(!a)return 0; u6 q=Pm-1;int s=0;while(q%2==0){q/=2;s++;} u6 c=pw(NR,q),r=pw(a,(q+1)/2),t=pw(a,q);int m=s; while(t!=1){int i=0;u6 x=t;while(x!=1){x=mm(x,x);i++;} u6 b=c;for(int j=0;j<m-i-1;j++)b=mm(b,b); r=mm(r,b);c=mm(b,b);t=mm(t,c);m=i;} return r;}
static inline I isqrt(I x){ assert(x.b==0); if(x.a==0){fprintf(stderr,"SQRT OF ZERO\n");exit(3);} if(x.ns){fprintf(stderr,"NESTED SQRT\n");exit(3);}
 I r= pw(x.a,(Pm-1)/2)==1? mk(sqp(x.a)) : mk(0,sqp(mm(x.a,pw(NR,Pm-2))));
 // sqrt(P/(Delta Q)) = sigma/(Delta Q), sigma^2 = P*Delta*Q
 int dq=0; double lq=0; for(int i=0;i<x.nf;i++){dq+=x.fm[i]*Fdg[x.fid[i]]; lq+=x.fm[i]*Fln[x.fid[i]];}
 Sdg.push_back((x.dg+dq)/2); Sln.push_back((x.ln+dlog(x)+lq)/2); if((x.dg+dq)%2){fprintf(stderr,"ODD\n");exit(3);}
 r.bad=x.bad; r.dg=Sdg.back(); r.ln=Sln.back(); memcpy(r.ex,x.ex,sizeof r.ex); r.nf=x.nf; memcpy(r.fid,x.fid,sizeof r.fid); memcpy(r.fm,x.fm,sizeof r.fm); r.ns=1; r.sg[0]=Sdg.size()-1; return r; }
// a compared coefficient: bound for the norm N(P) in Z[zeta][x,E,y]: degree <= 2^ns * dg/2, log2 length <= 2^ns * ln
static void noteC(const I&c){ if(c.bad){NBAD++;return;} if(c.zero)return; int k=1<<c.ns; DGMAX=max(DGMAX,k*c.dg/2.0); LNMAX=max(LNMAX,k*c.ln); NSMAX=max(NSMAX,(int)c.ns);}
static inline I clampI(I r){return r;} static inline bool nanI(I){return false;} static inline I cap(I a,I){return a;} static inline I pad(D v,D){return I(v);}
static I GW[2]; static u6 GE[2]; static bool GEV[2]={false,false}; static map<u6,u6> cache; static int EFID=-1;
static void setang(I L,I LC,int kind){
 u6 i24=pw(24,Pm-2); auto rnd=[&](u6 l){auto it=cache.find(l); if(it!=cache.end())return it->second; u6 v; if(getenv("RANDE")){do v=urnd()%Pm; while(v==0);} else {mt19937_64 g(l*7+3); v=g()%(Pm-2)+1;} return cache[l]=v;};
 GEV[0]=GEV[1]=false;
 if(kind==3&&atoi(getenv("LCV"))==120){ GW[0]=mk(mm(LC.a,i24)); GE[0]=Z144; I d=L-LC; GW[1]=mk(mm(d.a,i24)); GE[1]=d.a?rnd(d.a):1; GEV[1]=d.a!=0; if(EFID<0)EFID=newF(2,0); return; } // L0=pi/3, structure of kind 1
 if(kind==3){ u6 q=atoi(getenv("LCV")); GW[0]=mk(mm(mm(LC.a,15),pw(q,Pm-2))); GE[0]=pw(Z144,3); I d=L-LC; GW[1]=mk(mm(d.a,i24)); GE[1]=d.a?rnd(d.a):1; GEV[1]=d.a!=0; if(EFID<0)EFID=newF(2,0); return; } // as in field.h: L = L0 + x on an edge T = 0 at a spot, angles in Z 15L0/q + Z x/24, E = e^{ix/24} random
 if(kind){ GW[0]=mk(mm(LC.a,i24)); GE[0]=kind==1?pw(Z144,2):pw(Z144,3); I d=L-LC; GW[1]=mk(mm(d.a,i24)); GE[1]=d.a?rnd(d.a):1; GEV[1]=d.a!=0; } else { GW[0]=mk(mm(L.a,i24)); GE[0]=L.a?rnd(L.a):1; GEV[0]=L.a!=0; GW[1]=mk(0);GE[1]=1; }
 if(EFID<0)EFID=newF(2,0); }

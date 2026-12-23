# summarize.py LOGDIR [NPR_log2]: per chart, D = max degree bound, Lambda = max log2 length bound, runs, positive entries,
# rejected, and P(some accepted stored order exceeds the true order) as a function of N_pr (number of primes
# = 1 mod 144 in [2^61,2^62)).  Appendix A.7:  eps1(N_pr) = 1.25*D/2^61 + 48*Lambda/(61*N_pr); a run fails for a given
# entry if it is unclean for it (<= 10 polynomials) or is spoiled by a spurious zero angle (<= NANG angles), so
# P_chart <= positive * ((10 + NANG)*eps1)^R,  P_total = sum over charts.  The mixed cases (some of the R runs spoiled
# by an angle, the rest by the entry) are the reason for the sum 10 + NANG; the sharper bound
# sum_t C(R,t) (NANG*eps1)^t * min(1, positive*(10*eps1)^(R-t)) is printed as well.
import re,glob,math,sys,os
from math import comb
LOG=sys.argv[1]; del sys.argv[1]
R={}
# run_s*.txt: the charts whose runs are recorded there; only in logs/earlier/ also run_a.txt .. run_d.txt: the charts 77 to 84, whose entries
# REPLACE an earlier record of the same chart (the runs of these charts were repeated).
for f in sorted(glob.glob(LOG+'/run_s*.txt'))+sorted(glob.glob(LOG+'/run_[a-d].txt')):
    if os.path.basename(f)[4] in 'abcd':
        for l in open(f):
            m=re.match(r'(\d+) interval rc',l)
            if m: R.pop(int(m[1]),None)
    for l in open(f):
        m=re.match(r'(\d+) \S+ run (\d+) rc (\d+) .*degmax ([\d.]+) log2lenmax ([\d.]+) nsmax (\d) badcoef (\d+)',l)
        if m:
            d=R.setdefault(int(m[1]),{'D':0,'L':0,'runs':0,'pos':0,'rej':0,'rc':0,'bad':0,'ns':0,'chk':-1})
            d['D']=max(d['D'],float(m[4])); d['L']=max(d['L'],float(m[5])); d['ns']=max(d['ns'],int(m[6]))
            d['bad']=max(d['bad'],int(m[7])); d['rc']|=int(m[3]); d['runs']=max(d['runs'],int(m[2]))
        m=re.match(r'(\d+) CHECK rc (\d+) runs (\d+) positive (\d+) rejected (\d+)',l)
        if m:
            d=R.setdefault(int(m[1]),{'D':0,'L':0,'runs':0,'pos':0,'rej':0,'rc':0,'bad':0,'ns':0,'chk':-1})
            d['chk']=int(m[2]); d['pos']=int(m[4]); d['rej']=int(m[5]); d['runs']=int(m[3])
NANG=160   # at most this many distinct angles per run per chart (Appendix A.6, event 3; lattice_claim.py: <= 147 taus)
def total(npr,rows,sharp=False):
    t=0
    for k,d in rows.items():
        if d['runs']==0 or d['chk']!=0: continue   # only charts that finished and were checked
        e=1.25*d['D']/2**61+48*d['L']/61/npr; Rn=d['runs']
        if sharp:   # t runs spoiled by an angle, the other R-t unclean for the entry itself
            t+=sum(comb(Rn,j)*min(1,NANG*e)**j*min(1,d['pos']*min(1,10*e)**(Rn-j)) for j in range(Rn+1))
        else:
            t+=d['pos']*min(1,(10+NANG)*e)**Rn
    return t
# charts 62, 65 and 66 reject on the U edge at NU=8 (truncation, see Appendix A.4 and README); logs/earlier/nu12.txt holds their
# four runs with -DNU=12 -DNT=12, where they are accepted.  D and Lambda are taken from those runs.
try:
    pend=None
    for l in open(LOG+'/nu12.txt'):
        m=re.match(r'(\d+) cert_deg\S* rc 0 .*degmax ([\d.]+) log2lenmax ([\d.]+) nsmax (\d) badcoef (\d+)',l)
        if m:
            k=int(m[1]); d=R.setdefault(k,{'D':0,'L':0,'runs':0,'pos':0,'rej':0,'rc':0,'bad':0,'ns':0,'chk':-1})
            d['D']=max(d['D'],float(m[2])); d['L']=max(d['L'],float(m[3])); d['bad']=int(m[5]); d['nu12']=1
        m=re.search(r'^positive (\d+) rejected (\d+) \|',l)
        if m: pend=(int(m[1]),int(m[2]))          # the counts of the CHECK line that follows
        m=re.match(r'(\d+) CHECK exit (\d+)',l)
        if m:
            d=R[int(m[1])]; d['chk']=int(m[2]); d['runs']=4
            if pend: d['pos'],d['rej']=pend; pend=None
except FileNotFoundError: pass

if __name__=='__main__':
    print('%3s %4s %8s %9s %9s %4s %4s %6s %s'%('ch','runs','D','log2len','positive','rej','chk','badcf','log2 P(fail), N_pr=2^49'))
    for k in sorted(R):
        d=R[k]; e=1.25*d['D']/2**61+48*d['L']/61/2**49; pf=d['pos']*min(1,(10+NANG)*e)**d['runs'] if d['runs'] else 1
        print('%3d %4d %8.0f %9.1f %9d %4d %4d %6d %8.1f%s'%(k,d['runs'],d['D'],d['L'],d['pos'],d['rej'],d['chk'],d['bad'],
              math.log2(pf) if pf>0 else -999,'' if d['rej']==0 and d['rc']==0 and d['chk']==0 else '   REJECTED/ERROR'))
    done=[k for k,d in R.items() if d['runs']>0 and d['chk']==0]
    print('charts with runs %d, CHECK exit 0 %d, positive entries %d, rejected %d, max nsmax %d'
          %(len([k for k,d in R.items() if d['runs']>0]),len(done),sum(d['pos'] for d in R.values()),
            sum(d['rej'] for d in R.values()),max([d['ns'] for d in R.values()]+[0])))
    print('\nP(fail) over all charts run, as a function of N_pr  (R = runs per chart, see the table):')
    for e in (35,40,44,45,46,48,49,50):
        t=total(2.0**e,R); u=total(2.0**e,R,True)
        print('  N_pr = 2^%-3d  P(fail) <= 2^%.1f   (sharper form 2^%.1f)'
              %(e,math.log2(t) if t>0 else -999,math.log2(u) if u>0 else -999))
    print('\nsmallest N_pr that gives P(fail) <= 2^-80 over these charts:')
    lo,hi=2.0**20,2.0**60
    for _ in range(200):
        mid=(lo*hi)**.5
        if total(mid,R)<=2**-80: hi=mid
        else: lo=mid
    print('  N_pr >= 2^%.1f'%math.log2(hi))

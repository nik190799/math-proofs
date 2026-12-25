# Lemma 34, second program: main search.   python3 search.py WORK [SECONDS]
# For each of the six types of class sizes of 8 points: solve the clauses of encoding.py; refute the model found by the angles at z (angles.py),
# by an impossible pattern on 4, 5 or 6 of the 9 points (patterns.py), or by placing the points one by one (extend.py); add the refutation as a
# lemma in all its images; repeat until the clauses are unsatisfiable.  A model that is not refuted is written down as left over and blocked;
# last_patterns.py treats what is left.  Time limits of a single decision can only make a pattern "not refuted", never "refuted".
# Exit status 0 iff all six types are finished; the lemmas and the patterns left are stored in WORK/lemmas.pkl.
import sys, itertools as it, time, pickle, signal
from encoding import Enc
from angles import Pat, refute, images, syms, canon as pcanon, block
import patterns as alg, extend as ext
from pysat.solvers import Cadical153
SIZES=[(2,2,2,1,1),(3,2,1,1,1),(3,2,2,1),(2,2,2,2),(3,3,1,1),(3,3,2)]
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM,_h)
CACHE={}; MAXK={4:3,5:4,6:4}        # largest number of different distances that is tried on 4, 5, 6 points
def test(col,m,big,tl):
    c=alg.canon(col,m,big)
    if (c,m,big) in CACHE: return c,CACHE[c,m,big]
    signal.setitimer(signal.ITIMER_REAL,tl)
    try: r=alg.refuted(c,m,big)
    except (TO,OverflowError): r='timeout'
    finally: signal.setitimer(signal.ITIMER_REAL,0)
    CACHE[c,m,big]=r; return c,r
SV={}
def getsurv(col,m,big):
    c=alg.canon(col,m,big)
    if (c,m,big) not in SV:
        signal.setitimer(signal.ITIMER_REAL,3)
        try: r=alg.survivors(c,m,big)
        except (TO,OverflowError): r=None
        finally: signal.setitimer(signal.ITIMER_REAL,0)
        SV[c,m,big]=r
    r=SV[c,m,big]; return None if r is None else (c,r)
def alg_images(c,m,big,enc):
    """clauses: no injection of the m points (last = z if big) realises exactly pattern c"""
    n=enc.n; pr=list(it.combinations(range(m),2)); k=max(c)+1
    rep=[c.index(i) for i in range(k)]; out=set()
    lits=[(pr[i],pr[rep[c[i]]],1) for i in range(len(pr)) if rep[c[i]]!=i]+[(pr[rep[i]],pr[rep[j]],0) for i,j in it.combinations(range(k),2)]
    for f in it.permutations(range(n),m-1 if big else m):
        f=f+(n,) if big else f; cl=[]; ok=True
        for (a,b),(x,y),s in lits:
            a,b,x,y=f[a],f[b],f[x],f[y]
            z1=n in(a,b); z2=n in(x,y)
            if z1 and z2:
                p=a if b==n else b; q=x if y==n else y
                if (enc.cl[p]==enc.cl[q])!=bool(s): ok=False; break
            elif z1 or z2:
                if s: ok=False; break
            else:
                v=enc.E(a,b,x,y); cl.append(-v if s else v)
        if ok: out.add(tuple(sorted(cl)))
    return out
def fullcol(P):
    n=P.enc.n; d={(a,b):P.L(a,b) for a,b in P.enc.pairs}
    for p in range(n): d[p,n]=100+P.enc.cl[p]
    return d
def lemmas(P,m,tl,maxk):
    n=P.enc.n; d=fullcol(P); found={}
    for Q in it.combinations(range(n+1),m):
        big=Q[-1]==n
        col=alg.relabel([d[e] for e in it.combinations(Q,2)])
        if max(col)+1>maxk: continue
        c,r=test(col,m,big,tl)
        if r is True: found[c,m,big]=1
    return list(found)
def main(work,tot):
    T0=time.time(); lp=[]; ap=[]; res={}; refd=[]; cut={}; ok=True
    for sz in SIZES:
        t0=time.time(); enc=Enc(sz); s=Cadical153(bootstrap_with=enc.C); Sy=syms(enc)
        for l,c in lp:
            for x in images(l,c,enc): s.add_clause(list(x))
        for a in ap:
            for x in alg_images(*a,enc): s.add_clause(list(x))
        left=[]; nm=0; done=True; placed=0
        while s.solve():
            if time.time()-t0>tot: done=False; break
            nm+=1; P=Pat(enc,s.get_model()); l=refute(P); L=[]
            if l:
                lp.append((l,enc.cl))
                for x in images(l,enc.cl,enc): s.add_clause(list(x))
            for m in (4,5,6):
                L=[a for a in lemmas(P,m,3,MAXK[m]) if a not in ap]
                if L: break
            for a in L:
                ap.append(a)
                for x in alg_images(*a,enc): s.add_clause(list(x))
            if l or L: continue
            d=fullcol(P); u,why=ext.refute_full(d,enc.n+1,enc.n,getsurv)
            if u:
                placed+=1; Q=sorted(u)
                if len(Q)<=6:
                    big=Q[-1]==enc.n; a=(alg.canon(alg.relabel([d[e] for e in it.combinations(Q,2)]),len(Q),big),len(Q),big); ap.append(a)
                    for x in alg_images(*a,enc): s.add_clause(list(x))
                    continue
                refd.append((sz,pcanon(P,Sy)))
            else: left.append(pcanon(P,Sy))
            for c in block(P,Sy,enc): s.add_clause(c)
        res[sz]=left; cut[sz]=(len(lp),len(ap)); ok&=done      # cut: the lemmas known when this type was finished
        print('sizes',sz,'models',nm,'lemmas from angles',len(lp),'impossible patterns',len(ap),'refuted by placing points',placed,'left',len(left),
              'finished' if done else 'NOT FINISHED','seconds',round(time.time()-T0),flush=True)
    pickle.dump((lp,ap,res,refd,cut),open(work+'/lemmas.pkl','wb'))
    print('decisions stopped by the time limit:',sum(v=='timeout' for v in CACHE.values()))
    print('RESULT search',' '.join('%s: %d left;'%(z,len(v)) for z,v in res.items()),'all six types finished' if ok else 'NOT FINISHED')
    return 0 if ok else 1
if __name__=='__main__': sys.exit(main(sys.argv[1],float(sys.argv[2]) if len(sys.argv)>2 else 3600))

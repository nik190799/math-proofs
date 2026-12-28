# recheck.py FILE: all refuted vectors of the file (lines "R k x y c ...") are refuted again with the encoding of unions/third.py and CaDiCaL; the isosceles rule is used only where 45 R < D,
# and the caps of Lemma 58 and Lemma 39 are stated again here.  Shares no code with server.py.  Last line "RESULT all refuted".
import sys,math,random,time,os,hashlib
here=os.path.dirname(os.path.abspath(__file__)); src=open(here+'/../unions/third.py').read()
a="        if cl[q[0]] == cl[q[2]]: some("; assert src.count(a)==1
src=src.replace(a,"        if cl[q[0]] == cl[q[2]] and ISO[cl[q[0]]]: some(").split('def main(')[0]
exec(src)
def far(p): return max(math.dist(p,(0,0)),math.dist(p,(1,0)))
def decide(R,P,v):
    global ISO
    D=[far(p) for p in P]; ISO=[45*R<d for d in D]
    assert all(math.dist(P[i],P[j])>2*R for i in range(len(P)) for j in range(i))
    cap=[5 if (45*R<d or 17*R<d) else 6 if (9*R<d or R<=.0555) else 7 if 3*R<d else 99 for d in D]
    if any(x>c for x,c in zip(v,cap)): return 'cap'
    for i in range(len(P)):
        for j in range(len(P)):
            if i!=j and v[i]>=5 and v[j]>=4 and ISO[i] and 2*R/math.dist(P[i],P[j])<=math.sin(math.radians(17.8)): return 'L39'
    return 'sat' if refuted(P,R,v,'cadical153',()) else 'OPEN'
if __name__=='__main__':
    data=open(sys.argv[1],'rb').read(); L=sorted(set(tuple(l.split()) for l in data.decode().split('\n') if l.strip())); T0=time.time(); r=random.Random(5); res={}
    def pv(f):
        k=int(f[1]); assert len(f)==2+3*k; return float(f[0]),[(float(f[2+3*i]),float(f[3+3*i])) for i in range(k)],[int(f[4+3*i]) for i in range(k)]
    print('vectors',len(L),'sha256',hashlib.sha256(data).hexdigest(),flush=True); o=0; S=r.sample(L,min(60,len(L)))
    for f in S: R,P,v=pv(f); i=r.randrange(len(v)); v[i]-=1; o+=decide(R,P,v)=='OPEN'
    print('control: one point removed: satisfiable',o,'of',len(S),flush=True)
    for f in L:
        a=decide(*pv(f)); res[a]=res.get(a,0)+1
        if a=='OPEN': print('OPEN',' '.join(f),flush=True)
    print('refuted by SAT',res.get('sat',0),'by Lemma 39',res.get('L39',0),'by a cap of Lemma 58',res.get('cap',0),'open',res.get('OPEN',0),'%.0f s'%(time.time()-T0)); print('RESULT','all refuted' if not res.get('OPEN') else 'OPEN VECTORS'); sys.exit(bool(res.get('OPEN')))

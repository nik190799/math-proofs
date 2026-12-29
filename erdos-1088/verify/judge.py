# Claims C2 and C3 for the patterns of six points. usage: judge.py TABLE OUTDIR PIECES GROW [first piece] [step]
# TABLE: pattern, verdict E Z P, number of real shapes, method, pair e0. Every E and Z is computed again with the method and the pair named there; P (undecided) claims nothing.
# Every real shape is extended by the program GROW. Piece k writes OUTDIR/k.txt: counts and the patterns that must stay allowed. Finished pieces are skipped, so the command can be repeated.
import sys,os,lzma,json,subprocess,fcntl,hashlib
import core
from core import *
from shapes import lines
core.XLIM=600
def one(S,p,v,nr,m,b):
    for k in range(4):
        r=decide(S,p,[(m,600,None)],base=(int(b[0]),int(b[1]))) if k<3 else decide(S,p,[('std',900,None),('fac',900,None)])
        if r['v']!='T': break
    if r['v']!=v or r.get('nrx',0)!=nr: raise SystemExit('DIFFERENT %s: table %s %d, now %s'%(p,v,nr,{k:r[k] for k in r if k!='F'}))
    r['p']=p; return r
def main():
    T=[l.split() for l in lzma.open(sys.argv[1],'rt')]; O=sys.argv[2]; K=int(sys.argv[3]); G=sys.argv[4]; f=int(sys.argv[5]) if len(sys.argv)>5 else 0; st=int(sys.argv[6]) if len(sys.argv)>6 else 1
    os.makedirs(O,exist_ok=True); S=Sing(); tag=stamp(T,os.path.dirname(os.path.abspath(__file__)))
    for k in range(f,K,st):
        o='%s/%05d.txt'%(O,k)
        if os.path.exists(o): continue
        lk=open('%s/.%05d'%(O,k),'a')
        try: fcntl.flock(lk,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError: continue
        if os.path.exists(o): continue
        n=Counter(); L=[]; t=time.time()
        for p,v,nr,m,b in T[k::K]:
            n[v]+=1; nr=int(nr)
            if v=='P': continue
            r=one(S,p,v,nr,m,b)
            if nr: L+=lines(r); n['R']+=1
        i=o+'.in'; g=o+'.grow'; open(i,'w').writelines(L)
        a=subprocess.run([G,i,g],capture_output=True,text=True)
        if a.returncode or int(re.search(r': shapes (\d+)',a.stdout)[1])!=len(L): raise SystemExit('grow failed '+o+a.stderr[-300:])
        keep=sorted({l.split()[0] for l in open(g) if bad(l)}); mx=Counter()
        for l in a.stdout.split('\n')[1:]:
            if ' : ' in l: q,c=l.rsplit(' : ',1); mx[q.strip()]+=int(c)
        if sum(mx.values())!=len(L): raise SystemExit('shapes lost '+o)
        with open(o+'.tmp','w') as w:
            w.write(json.dumps({'stamp':tag,'piece':k,'of':K,'lines':len(T[k::K]),'E':n['E'],'Z':n['Z'],'P':n['P'],'rigid':n['R'],'shapes':len(L),'max':mx,'keep':keep,'seconds':round(time.time()-t)})+'\n')
        os.replace(o+'.tmp',o); os.remove(i); os.remove(g)
    S.kill()
def stamp(T,d):                                # check sum of the table and of the programs that the result depends on
    h=hashlib.sha256()
    for w in T: h.update((' '.join(w)+'\n').encode())
    for f in('core.py','shapes.py','judge.py','grow.cpp'): h.update(open(d+'/'+f,'rb').read())
    return h.hexdigest()[:24]
def bad(l):                                    # the bound 12 is not shown for this shape
    w=l.split(); return 'plane' in l or 'precision' in l or 'base' in l or w[3]!='free' or int(w[4])>0 or int(w[8])>12
if __name__=='__main__': main()

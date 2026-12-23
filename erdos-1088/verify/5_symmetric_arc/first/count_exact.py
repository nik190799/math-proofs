# Upper bound for N at each candidate with NO numerical identification: a ball containing 0 always counts against us,
# and two z are merged only if equal as rational functions modulo the curve (exact division).
import count; from count import *
C={str(P(k)):dedupe(v,P(k)) for k,v in cur.items() if k not in NOZERO and k not in SPECIAL}
F=[(P(k),str(P(k))) for k in cur if k not in NOZERO and k not in SPECIAL]
H=collections.Counter(); top=[]; ns=0; bad=[]
for k,a,b in cands():
    pa=[acb(1)];pb=[acb(1)]
    for i in range(40): pa.append(pa[-1]*a); pb.append(pb[-1]*b)
    e=lambda f: sum((int(c)*pa[i]*pb[j] for (i,j),c in f.to_dict().items()),acb(0))
    L=[]; n=0
    for f,s in F:
        if e(f).contains(0): L+=C[s]; n+=1
    m=len(L); un=[]
    for s,z,q in PS:
        if all(e(x).contains(0) for x in q):
            V,w,wb,D=z
            if (w-wb).is_zero() or V.is_zero(): continue
            if any((w*o[3]-o[1]*D).is_zero() for _,o in L): continue
            L.append((s,z))
    sp=any(e(P(x)).contains(0) for x in SPECIAL)
    A0,B0=[math.degrees(math.atan2(float(x.imag.mid()),float(x.real.mid()))) for x in (a,b)]
    if sp: ns+=1; bad.append((len(L),k,round(A0,5),round(B0,5))); continue
    H[len(L)]+=1; top.append((len(L),m,n,round(A0,6),round(B0,6)))
print('ball touches special curve',ns,'hist',sorted(H.items())); top.sort(reverse=True)
for t in top[:12]: print(t)
for t in bad: print('SP',t)

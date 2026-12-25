import itertools as I
def pat(P):
    d=[abs(P[a]-P[b])**2 for a,b in I.combinations(range(len(P)),2)]; s=sorted(set(d)); lab={}; k=0; prev=None; M=max(d)
    for v in s:
        if prev is not None:
            g=(v-prev)/M
            if 1e-9<g<1e-6: return None
            if g>=1e-6: k+=1
        lab[v]=k; prev=v
    r=[lab[v] for v in d]; h={}; return [h.setdefault(c,len(h)) for c in r]

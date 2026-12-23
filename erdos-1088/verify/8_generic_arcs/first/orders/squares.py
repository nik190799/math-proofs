# squares.py LOGDIR: aggregate the Legendre symbols of the radicands over ALL samples (all runs, all sample points) of a chart.
# chi(r) = -1 at one sample is a PROOF that r is not a square in K' = Q(zeta)(x,E,y) (a square specialises to a square
# at every point where the representation is defined, which the runtime checks guarantee).  chi(r_a r_b) = chi(r_a)chi(r_b),
# so a pair is proved by a sample where the two symbols differ.  No witness after S samples => r (or r_a r_b) is a square
# with "probability 1 - 2^-S" of the alternative being missed; such a component is treated by Lemma N of Appendix A, second case.
import glob,re,sys,collections
out=[]; TOT=collections.Counter()
for fn in sorted(glob.glob(sys.argv[1]+'/sq_*.txt'),key=lambda s:int(re.search(r'sq_(\d+)',s).group(1))):
    k=int(re.search(r'sq_(\d+)',fn).group(1)); rows={0:[],1:[]}
    for l in open(fn):
        p=l.split()
        if p[0]!='S': continue
        rows[int(p[1])].append([int(x) for x in p[2:]])
    for ed,V in rows.items():
        if not V: continue
        nk=max(len(r) for r in V); V=[r+[0]*(nk-len(r)) for r in V]
        ids=[i for i in range(nk) if any(r[i] for r in V)]
        sq=[i for i in ids if all(r[i]>=0 for r in V)]                       # never a non-residue: square (or missed)
        pr=[(i,j) for a,i in enumerate(ids) for j in ids[a+1:]
            if not any(r[i]*r[j]<0 for r in V)]
        out.append('chart %2d edge %d samples %3d radicands %3d proved-nonsquare %3d SQUARE %3d | pairs %5d proved %5d SQUARE %4d'
                   %(k,ed,len(V),len(ids),len(ids)-len(sq),len(sq),len(ids)*(len(ids)-1)//2,len(ids)*(len(ids)-1)//2-len(pr),len(pr)))
        TOT['rad']+=len(ids); TOT['radsq']+=len(sq); TOT['pair']+=len(ids)*(len(ids)-1)//2; TOT['pairsq']+=len(pr); TOT['samp']+=len(V)
print('\n'.join(out))
print('TOTAL over all edges of all charts: radicands %d, of which square %d; pairs %d, of which square %d; samples %d'
      %(TOT['rad'],TOT['radsq'],TOT['pair'],TOT['pairsq'],TOT['samp']))

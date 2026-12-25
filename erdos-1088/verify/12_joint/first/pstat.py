# summary of the mirror-shape points off the special lines (output of joint on p.in)
import collections,re
H=collections.Counter();N=collections.Counter();big=[];sep=9;gap=9;pr=collections.Counter();fr=0
for l in open('p.out'):
    k=l.split()[0]; v={a:float(b) for a,b in (x.split('=') for x in l.split()[1:])}; sp=float(k.split(':')[2])
    if sp<1e-12: H['onspecial']+=1; continue
    H[v['total']]+=1; N[v['off']]+=1; sep=min(sep,v['sep']);gap=min(gap,v['gap']); fr+=v['free']>0; pr[6+v['pair']]+=1
    if v['total']>=10: big.append((v['total'],v['off'],k))
print('points',sum(H.values()),sorted((str(k),v) for k,v in H.items())); print('off',sorted(N.items()),'pair-only totals',sorted(pr.items()),'free',fr,'sep',sep,'gap',gap); print(sorted(big)[-5:])

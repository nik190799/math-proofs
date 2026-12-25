import sys,re,collections
for f in sys.argv[1:]:
    c={'S':collections.Counter(),'G':collections.Counter()}; ms=9;mg=9;pc={'S':0,'G':0};best={'S':[], 'G':[]};nt=0
    for l in open(f):
        k=l[0]
        if k not in 'SG' or 'total=' not in l: continue
        d=dict(x.split('=') for x in l.split()[1:]); t=int(d['total']); c[k][t]+=1; pc[k]=max(pc[k],t-int(d['full'])+int(d['pair'])); best[k].append((t,l.split()[0],d['pair'],d['free'])); ms=min(ms,float(d['sep']));mg=min(mg,float(d['gap']));nt+=d['tameP']!='1'
    print(f,'special totals',sorted(c['S'].items()),'pair-only',pc['S'],'| between',sorted(c['G'].items()),'pair-only',pc['G'],'| sep',ms,'gap',mg,'nontame',nt)
    for k in 'SG': print('   ',k,sorted(best[k],reverse=True)[:3])

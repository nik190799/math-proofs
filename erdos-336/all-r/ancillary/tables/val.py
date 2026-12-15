import sys,gzip
# usage: val.py r n killfile certfile finlist.gz
r,n=int(sys.argv[1]),int(sys.argv[2])
kills=set()
for line in open(sys.argv[3]):
    prof=line.split('|')[0].split()
    ds=sorted(int(t.split(':')[0]) for t in prof if int(t.split(':')[0])!=n)
    kills.add(tuple(ds))
mine=set()
for line in open(sys.argv[4]):
    prof=line.split('|')[0].split()
    mine.add(tuple(sorted((int(a),int(b)) for a,b in (t.split(':') for t in prof))))
fin=set()
for line in gzip.open(sys.argv[5],'rt'):
    t=[tuple(map(int,x.split(':'))) for x in line.split()]
    b=dict(t)
    ones=[d for d in b if b[d]==1]
    if not ones or min(ones)!=n: continue
    labs=sorted(d for d in b if d!=n)
    if any((p,) in kills for p in labs): continue
    if any((labs[i],labs[j]) in kills for i in range(len(labs)) for j in range(i+1,len(labs))): continue
    fin.add(tuple(sorted(t)))
print("r",r,"n",n,"mine",len(mine),"FIN-filtered",len(fin),"only-mine",len(mine-fin),"only-FIN",len(fin-mine))
for x in list(mine-fin)[:3]: print("only-mine",x)
for x in list(fin-mine)[:6]: print("only-FIN",x)

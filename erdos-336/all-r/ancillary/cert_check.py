# Independent certificate checker. Reads the profile list and the cover-engine output; for every profile checks
# that a witness multiset k is given (k_d > 0 only for d in D, sum k >= 1), builds the Minkowski sum
# S = sum_d k_d * {b_d, b_d + d} from the definition (Python sets), and checks [top-r+1, top] subset S with top <= T-1.
# usage: python3 cert_check.py r profiles.txt engine_out.txt
import sys
r=int(sys.argv[1]); T=r*(r+4)//3
prof=set(l.strip() for l in open(sys.argv[2]) if l.strip())
seen=set(); bad=0; worst=None
for l in open(sys.argv[3]):
    if '|' not in l: continue
    w,p=l.split('|'); p=p.strip(); w=w.split()
    if w[0]=='FAIL': bad+=1; continue
    top=int(w[0]); b=dict(tuple(map(int,t.split(':'))) for t in p.split())
    k=dict(tuple(map(int,t.split(':'))) for t in w[2:])
    ok = sum(k.values())>=1 and all(d in b and c>0 for d,c in k.items()) and top<=T-1
    S={0}
    for d,c in k.items():
        for _ in range(c): S={s+x for s in S for x in (b[d],b[d]+d)}
    ok = ok and all(t in S for t in range(top-r+1,top+1))
    if not ok: bad+=1; print("BAD",l.strip())
    else:
        seen.add(p)
        if worst is None or top>worst[0]: worst=(top,p)
missing=prof-seen
print(f"r={r} T-1={T-1} profiles={len(prof)} certified={len(seen&prof)} missing={len(missing)} bad={bad} max_top={worst[0]} margin={T-1-worst[0]} worst={worst[1]}")

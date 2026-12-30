# normal forms (u,w) of families -> input of families.cpp: "k:m" with a basis change k -> u + c*w that makes the k-range per level small; both signs of t
import sys
for l in open(sys.argv[1]):
    w=l.split();D=int(w[0]);S=[tuple(map(int,x.split(','))) for x in w[1:]]
    best=min(range(-12,13),key=lambda c:(max(a+c*b for a,b in S)-min(a+c*b for a,b in S),abs(c)))
    S=[(a+best*b,b) for a,b in S]
    assert D==1
    for s in (1,-1): print(*('%d:%d'%(a,s*b) for a,b in S))

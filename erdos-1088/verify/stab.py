import itertools as I
def ix(i,j): return j*(j-1)//2+i if i<j else i*(i-1)//2+j
def rgs(s):
    m={};return ''.join('0123456789abcdefghijklmnop'[m.setdefault(c,len(m))] for c in s)
def stab(q): return [v for v in I.permutations(range(6)) if rgs([q[ix(v[i],v[j])] for j in range(6) for i in range(j)])==q]
def canon(p,St):
    return min(rgs([p[ix(v[i],v[j])] for j in range(6) for i in range(j)]+[p[15+v[i]] for i in range(6)]) for v in St)
if __name__=='__main__':
    tot=0
    for p in list(range(67,86)):
        L=[l.strip() for l in open('c7_%d.txt'%p)];St=stab(L[0][:15]);c={canon(x,St) for x in L};tot+=len(c);print(p,L[0][:15],len(L),len(St),len(c))
    print(tot)

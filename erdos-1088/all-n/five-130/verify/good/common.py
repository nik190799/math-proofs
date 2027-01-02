# The list of strips of Part B, the program tag, and the corners and algebraic points of Part A. Used by drive.py and count.py.
import os,glob,re,hashlib
from fractions import Fraction as Q
D=os.path.dirname(os.path.abspath(__file__))
FLAGS='-std=gnu++17 -O3 -march=x86-64-v3 -ffp-contract=off -fno-math-errno -fno-trapping-math -w'
def tag():   # names one version of the programs in src with their options; every result line ends with it
    h=hashlib.sha256(FLAGS.encode())
    for f in sorted(glob.glob(D+'/src/*')+glob.glob(D+'/src/golden/*')):
        if os.path.isfile(f) and not f.endswith('.pyc'): h.update(os.path.relpath(f,D).encode()+b'\0'+open(f,'rb').read())
    return 'g'+h.hexdigest()[:12]
def strips():   # (name, class, a, b, seconds), a and b as exact fractions
    o=[]
    for l in open(D+'/strips.txt'):
        if l[0]=='#': continue
        q=l.split()
        for i in range(2,len(q)-2,2): o.append((q[0],q[1],Q(q[i]),Q(q[i+2]),float(q[i+1].strip('[]'))))
    return o
DELTA=Q(1,2**12)            # the squares round the corners
E0=Q(1,1024)                # the neighbourhoods of the algebraic points
# charts with an algebraic point (s0,0): the integer polynomial q = k2 s^2 + k1 s + k0 with q(s0) = 0
GOLD={'M7.0+':(1,1,-1),'M25.0+':(1,1,-1),'I16.1-':(1,1,-1),'I0.0+':(4,2,-1),'I8.1-':(4,-2,-1),'I13.0-':(4,-2,-1),'I14.0+':(4,-2,-1),'I24.1+':(4,-2,-1),'I26.1-':(4,-2,-1)}
CORNERS=((0,0),(0,1),(1,0))
def parts(c):   # the parts of the blow-up of a corner (names as in corner.cpp): (order, e1, e2)
    s=1 if c[0]==0 else -1;r=1 if c[1]==0 else -1
    P=['0%+d%+d'%(s,r),'1%+d%+d'%(s,r)]
    if c[0]==1: P.append('1+0%+d'%r)      # the segment s = 1
    if c[1]==1: P.append('0%+d+0'%s)      # the segment r = 1
    return P
def corner_of(b):   # the corner whose square contains the box b = (s0,s1,r0,r1)
    for c in CORNERS:
        if max(abs(b[0]-c[0]),abs(b[1]-c[0]),abs(b[2]-c[1]),abs(b[3]-c[1]))<=DELTA: return c
def in_gold(u,b):   # is the box inside |q(s)| <= E0, 0 <= r <= E0 and next to the root of q in (0,1)?  (q increases on [s0,s1]: exact)
    if u not in GOLD: return False
    k2,k1,k0=GOLD[u];q=lambda s:k2*s*s+k1*s+k0
    return b[0]>=0 and k1+2*k2*b[0]>0 and abs(q(b[0]))<=E0 and abs(q(b[1]))<=E0 and b[3]<=E0
def boxes(line):   # the open boxes of a chart line; None if the list is not complete
    if 'TIMEOUT' in line: return None
    return [tuple(Q(float(x)) for x in z.split()[:4]) for z in re.findall(r'\[([^\]]*)\]',line)]
def lines(out,t):   # all result lines with the right tag
    for f in sorted(glob.glob(out+'/part-*.txt')):
        for l in open(f):
            q=l.split()
            if len(q)>4 and q[-1]==t and l.endswith('\n'): yield l,q

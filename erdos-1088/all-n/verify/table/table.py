# The table of Section 1 for n = 7..12: T from Lemma 5, Q from Lemma 6 (exact, bounds.py), recursion of Lemmas 7 and 8 (rec.cpp, roundings upwards, 1200 cells, 800 pairs).
import sys
sys.argv=['x','./rec']; sys.path.insert(0,'v/table'); from bounds import Tmax,Qmax,rec
want={7:(2378,21),8:(7672,43),9:(15137,None),10:(26155,None),11:(42573,None),12:(66046,None)}   # n: (N, at most L points on a line); the value for n = 6 is in the folder count-six
def ok(N,n,L): T=Tmax(N,L); return rec([(N,n,T,Qmax(N,T))],1200,800)[0]>0
bad=0
for n,(N,L) in want.items():
    a=ok(N,n,L); print(n,"line cap",L,"N =",N,"closed" if a else "NOT CLOSED",flush=True); bad+=not a
    if ok(N-1,n,L): print("  (N-1 closes, too)")
print("CLOSED: table" if not bad else "NOT CLOSED"); sys.exit(bad>0)

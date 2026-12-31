# The table of Section 1 for n = 9..15: T from Lemma 5, Q from Lemma 6 (exact, bounds.py), recursion of Lemmas 7 and 8 (rec.cpp, roundings upwards, 1200 cells, 800 pairs).
import sys
sys.argv=['x','./rec']; sys.path.insert(0,'v/table'); from bounds import Tmax,Qmax,rec
want={9:15137,10:26155,11:42573,12:66046,13:98528,14:142335,15:200017}   # the values for n = 6 and for n = 7, 8 are in the folders count-six and count-seven-eight
def ok(N,n): T=Tmax(N); return rec([(N,n,T,Qmax(N,T))],1200,800)[0]>0
bad=0
for n,N in want.items():
    a=ok(N,n); print(n,"N =",N,"closed" if a else "NOT CLOSED",flush=True); bad+=not a
    if ok(N-1,n): print("  (N-1 closes, too)")
print("CLOSED: table" if not bad else "NOT CLOSED"); sys.exit(bad>0)

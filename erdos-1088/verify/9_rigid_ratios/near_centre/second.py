import numpy as np, itertools, math
# Finite list in the proof of Lemma 27(a), second enumeration: the points a, b of the two figures, from the curves of the pairs {x,y'}, {x',y} (double precision; near6.py uses {x,y}, {x,y'})
g=(1+5**.5)/2; figs={'square':[0+1j,0-1j,2+1j,2-1j],'pent4':[g*1j,-g*1j,math.sqrt(4-(g-1)**2)+1j,math.sqrt(4-(g-1)**2)-1j]}
E=1e-7
iso=lambda a,b,c:min(abs(abs(a-b)-abs(a-c)),abs(abs(a-b)-abs(b-c)),abs(abs(a-c)-abs(b-c)))<E
def cv(p,q): r=abs(p-q); return [('l',(p+q)/2,(q-p)*1j/r),('c',p,r),('c',q,r)]
def it(A,B):
    if A[0]=='c' and B[0]=='c':
        d=abs(A[1]-B[1])
        if d<1e-12: return []
        x=(d*d+A[2]**2-B[2]**2)/2/d; h=A[2]**2-x*x
        if h<-1e-12: return []
        h=math.sqrt(max(h,0)); u=(B[1]-A[1])/d; return [A[1]+u*(x+1j*h),A[1]+u*(x-1j*h)]
    if A[0]=='l' and B[0]=='l':
        c=(np.conj(A[2])*B[2]).imag
        if abs(c)<1e-12: return []
        s=(np.conj(B[1]-A[1])*B[2]).imag/c; return [A[1]+s*A[2]]
    if A[0]=='c': A,B=B,A
    w=(B[1]-A[1])/A[2]; h=B[2]**2-w.imag**2
    if h<-1e-12: return []
    h=math.sqrt(max(h,0)); return [A[1]+A[2]*(w.real+h),A[1]+A[2]*(w.real-h)]
num={}
for n,(x,x1,y,y1) in figs.items():
    S=[]
    for A in cv(x,y1):          # the two triples of curves have no curve in common
        for B in cv(x1,y):
            for z in it(A,B):
                if min(abs(z-w) for w in(x,x1,y,y1))>1e-6 and iso(z,x,y1) and iso(z,x1,y) and iso(z,x,y) and iso(z,x1,y1) and all(abs(z-w)>1e-6 for w in S): S.append(z)
    print(n,'singles',np.round(S,5),'pairs a,b compatible:',[(np.round(a,4),np.round(b,4)) for a,b in itertools.combinations(S,2) if all(iso(a,b,w) for w in(x,x1,y,y1))])
    num[n]=(len(S),sum(all(iso(a,b,w) for w in(x,x1,y,y1)) for a,b in itertools.combinations(S,2)))
ok=num=={'square':(5,0),'pent4':(2,1)}
print('RESULT','ok' if ok else 'UNEXPECTED',num); raise SystemExit(0 if ok else 1)

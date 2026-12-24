# independent float check: all points z compatible with P (five points) at given angles; own code, no list of systems.
import numpy as np, itertools, math, networkx as nx, sys
def brute(ang,eps=1e-9):
    P=[complex(math.cos(math.radians(a)),math.sin(math.radians(a))) for a in ang]; n=len(P)
    prs=list(itertools.combinations(range(n),2)); ch=sorted({round(abs(P[i]-P[j]),9):abs(P[i]-P[j]) for i,j in prs}.values())
    tri=[t for t in itertools.combinations(range(n),3)]
    C=[('L',P[i]+P[j] if abs(P[i]+P[j])>1e-6 else 1j*P[i]) for i,j in prs]+[('C',p,r) for p in P for r in ch]
    pts=[]
    for a,b in itertools.combinations(C,2):
        if a[0]=='L' and b[0]=='L': continue
        if a[0]=='L':
            u=a[1]/abs(a[1]); c,r=b[1],b[2]; h=(c*u.conjugate()).real; q=r*r-abs(c-h*u)**2
            if q<-1e-12: continue
            q=math.sqrt(max(q,0)); pts+=[(h+q)*u,(h-q)*u]
        else:
            c,r,d,s=a[1],a[2],b[1],b[2]; L=abs(d-c)
            if L<1e-9: continue
            x=(L*L+r*r-s*s)/(2*L); q=r*r-x*x
            if q<-1e-12: continue
            q=math.sqrt(max(q,0)); u=(d-c)/L; pts+=[c+u*(x+1j*q),c+u*(x-1j*q)]
    z=np.unique(np.round(np.array(pts),10)); z=z[(abs(z)>1e-7)]
    PP=np.array(P); d=abs(z[:,None]-PP[None,:]); ok=np.ones(len(z),bool); rep=lambda l:np.any([abs(x-y)<eps for x,y in itertools.combinations(l,2)],axis=0)
    for i,j,k in tri:
        ok&=rep([d[:,i],d[:,j],d[:,k],np.full(len(z),abs(P[i]-P[j])),np.full(len(z),abs(P[i]-P[k])),np.full(len(z),abs(P[j]-P[k]))])
    z=z[ok]; o=[]
    for x in z:
        if abs(abs(x)-1)<1e-7 or abs(x.imag)<1e-7 or any(abs(x-y)<1e-7 for y in o): continue
        o.append(x)
    E=[]
    for u,v in itertools.combinations(range(len(o)),2):
        x,y=o[u],o[v]
        if all(any(abs(s-t)<eps for s,t in itertools.combinations([abs(x-y),abs(x-P[i]),abs(x-P[j]),abs(y-P[i]),abs(y-P[j]),abs(P[i]-P[j])],2)) for i,j in prs): E.append((u,v))
    G=nx.Graph(); G.add_nodes_from(range(len(o))); G.add_edges_from(E)
    return len(o),max((len(c) for c in nx.find_cliques(G)),default=0)
if __name__=='__main__':
    for t in (20,100,140,30,156,12,104.477512186,157.7273170,160): print('AP',t,brute([0,t,-t,2*t,-2*t],1e-7))
    for t in (20,100,140): print('T3',t,brute([0,t,-t,3*t,-3*t]))
    print('PI',brute([0,141.331718,-141.331718,38.668282,-38.668282],1e-6))
    for t in (10,33.3): print('AP gen',brute([0,t,-t,2*t,-2*t]))

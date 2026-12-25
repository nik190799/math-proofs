# diameter_graph.py: a check of the graph argument in the proof of Proposition 44.  All graphs with at most 7 vertices, no isolated vertex and degrees <= 3, and all
# cycles with some leaves attached (at most 17 vertices) are tested against these facts:
# (d3) a vertex of degree 3 has a neighbour of degree 1;  (ev) no even cycle;  (ex) an edge with at most 2 extras is good and has exactly 2;
# (cl) at a vertex of degree 3 the two outer neighbours are not good vertices;  (an) no component is a cycle of length >= 5 (angles).
# No graph may be left; each of ex, cl, ev, an is needed (d3 follows from the others for these graphs).
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
def bad(G,drop):
    d=dict(G.degree()); gd=set()
    for u,v in G.edges():
        e=(set(G[u])|set(G[v]))-{u,v}
        if len(e)<=2:
            if len(e)<2 and drop!='ex': return 'ex'
            gd|={u,v}
    for v in G:
        if d[v]==3:
            lf=[u for u in G[v] if d[u]==1]
            if not lf and drop!='d3': return 'd3'
            for_mid=lf or list(G[v])
            if drop!='cl' and not any(all(x not in gd for x in G[v] if x!=m) for m in for_mid): return 'cl'
    if drop!='ev' and any(len(c)%2==0 for c in nx.simple_cycles(G)): return 'ev'
    if drop!='an' and any(len(C)>=5 and all(d[x]==2 for x in C) for C in nx.connected_components(G)): return 'an'
base=[G for G in graph_atlas_g() if G.number_of_nodes()>1 and min(dict(G.degree()).values())>=1 and max(dict(G.degree()).values())<=3]
# larger ones: subdivided/leafed cycles up to 17 vertices
for m in range(3,14):
    C=nx.cycle_graph(m)
    for mask in range(1<<m):
        if m+bin(mask).count('1')<=17:
            H=C.copy(); H.add_edges_from((i,m+i) for i in range(m) if mask>>i&1); base.append(H)
ok=True
for dr in (None,'ex','d3','cl','ev','an'):
    left=[G for G in base if not bad(G,dr)]
    ok=ok and (len(left)==0)==(dr in (None,'d3')); print('dropped',dr,'graphs',len(base),'left',len(left),[sorted(dict(G.degree()).values()) for G in left[:2]])
print('RESULT','no graph left' if ok else 'FAILED'); import sys; sys.exit(0 if ok else 1)

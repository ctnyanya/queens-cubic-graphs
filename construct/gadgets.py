"""The exceptional blocks (closure K4 or K3,3) as one side of a 2-edge cut: find a colouring and cut colours k1 != k2 such that
 G+ = block + new vertex v (joined to a1 with k1 and to a2 with k2) is faithful [equivalently: the block is faithful and has property (P3)].
One pair (k1,k2) of each type (same class / mixed). Also checks the bridge-side blocks (K4 and K3,3 with one edge subdivided)."""
from faithful import *
def side_gadget(name,n,edges,a1,a2):
    found={}
    for col in colorings(n,edges):
        E=[(u,v,c) for (u,v),c in zip(edges,col)]
        used1={c for (u,v,c) in E if a1 in (u,v)}; used2={c for (u,v,c) in E if a2 in (u,v)}
        for k1 in set((1,2,3,4))-used1:
            for k2 in set((1,2,3,4))-used2:
                if k1==k2: continue
                t=ptype(k1,k2)
                if t in found: continue
                v=n; Ep=E+[(a1,v,k1),(a2,v,k2)]
                if faithful(n+1,Ep): found[t]=(E,k1,k2)
        if len(found)==2: break
    print(name,'pairs of both types:',{t:(x[1],x[2]) for t,x in found.items()}, 'all found' if len(found)==2 else 'MISSING')
    return found
# diamond K4-e: a1=0, a2=1 non-adjacent; 2 and 3 adjacent and joined to 0 and 1
side_gadget('diamond K4-e',4,[(0,2),(0,3),(1,2),(1,3),(2,3)],0,1)
# K3,3 - e: sides {0,1,2} and {3,4,5}, edge 0-3 removed
K33=[(i,j) for i in (0,1,2) for j in (3,4,5) if (i,j)!=(0,3)]
side_gadget('K3,3 minus an edge',6,K33,0,3)
def bridge_gadget(name,n,edges,a):
    for col in colorings(n,edges):
        E=[(u,v,c) for (u,v),c in zip(edges,col)]
        if faithful(n,E):
            print(name,'faithful colouring found, free colours at the interface:',set((1,2,3,4))-{c for (u,v,c) in E if a in (u,v)}); return
    print(name,'NONE!')
# K4 with edge 0-1 subdivided by vertex 4
bridge_gadget('K4 with a subdivided edge',5,[(0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(1,4)],4)
bridge_gadget('K3,3 with a subdivided edge',7,[e for e in K33]+[(0,6),(3,6)],6)
# K4 and K3,3 themselves are faithful
for name,n,ed in (('K4',4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),('K3,3',6,[(i,j) for i in (0,1,2) for j in (3,4,5)])):
    ok=any(faithful(n,[(u,v,c) for (u,v),c in zip(ed,col)]) for col in colorings(n,ed)); print(name,'has a faithful colouring:',ok)

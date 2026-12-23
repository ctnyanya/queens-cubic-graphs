"""Graphs with bridges, 2-edge cuts, ladders, or several components: colourings assembled by the rules of the proof,
then checked pair by pair with verify/exact_coords.py (exact rationals, independent code).
Writes mixed_certs.txt (lines "graph6 colouring")."""
import random,sys,io,contextlib,networkx as nx
with contextlib.redirect_stdout(io.StringIO()):
    from test_lemmas import D4,pool,miss,shift,subdivide
from faithful import proper
rng=random.Random(11); out=[]
def emit(N,G):
    g=nx.Graph(); g.add_nodes_from(range(N)); g.add_edges_from((u,v) for u,v,c in G)
    assert proper(N,G) and all(d==3 for _,d in g.degree())
    s=nx.to_graph6_bytes(g,header=False).decode().strip()
    col={frozenset((u,v)):c for u,v,c in G}
    E=sorted((min(u,v),max(u,v)) for u,v in g.edges())
    out.append(s+' '+''.join(str(col[frozenset(e)]) for e in E))
def pick():
    n,E=rng.choice(pool); return n,E[:]
for t in range(40):
    kind=t%4
    if kind==0:   # bridge
        nA,EA=pick(); nB,EB=pick()
        nA2,EA2=subdivide(nA,EA,rng.randrange(len(EA))); a=nA2-1
        nB2,EB2=subdivide(nB,EB,rng.randrange(len(EB))); b=nB2-1
        fa={1,2,3,4}-{c for (u,v,c) in EA2 if a in (u,v)}; fb={1,2,3,4}-{c for (u,v,c) in EB2 if b in (u,v)}
        sig=next(s for s in D4 if fa & {s[c] for c in fb}); k=min(fa & {sig[c] for c in fb})
        emit(nA2+nB2, EA2+shift(EB2,nA2,sig)+[(a,b+nA2,k)])
    elif kind==1: # 2-edge cut, equal cut colours
        nA,EA=pick(); nB,EB=pick(); i=rng.randrange(len(EA)); j=rng.randrange(len(EB))
        a1,a2,kA=EA[i]; b1,b2,kB=EB[j]; sig=next(s for s in D4 if s[kB]==kA)
        emit(nA+nB, EA[:i]+EA[i+1:]+shift(EB[:j]+EB[j+1:],nA,sig)+[(a1,b1+nA,kA),(a2,b2+nA,kA)])
    elif kind==2: # ladder (good blocks at both ends, parallel sides of equal colour)
        nA,EA=pick(); nC,EC=pick(); i=rng.randrange(len(EA)); j=rng.randrange(len(EC)); r=rng.randint(1,3)
        a1,a2,kA=EA[i]; c1,c2,kC=EC[j]
        while True:
            s=[kA]+[rng.randint(1,4) for _ in range(r)]
            x=[rng.randint(1,4) for _ in range(r)]
            if all(s[q]!=s[q+1] for q in range(r)) and all(x[q] not in (s[q],s[q+1]) for q in range(r)): break
        sig=next(g for g in D4 if g[kC]==s[r]); o=nA; p=[o+2*q for q in range(r)]; qq=[o+2*q+1 for q in range(r)]; oc=nA+2*r
        G=EA[:i]+EA[i+1:]+shift(EC[:j]+EC[j+1:],oc,sig)+[(a1,p[0],s[0]),(a2,qq[0],s[0])]
        for q in range(r):
            G.append((p[q],qq[q],x[q]))
            if q+1<r: G+=[(p[q],p[q+1],s[q+1]),(qq[q],qq[q+1],s[q+1])]
        G+=[(p[r-1],c1+oc,s[r]),(qq[r-1],c2+oc,s[r])]
        emit(nA+2*r+nC,G)
    else:         # disconnected: two small graphs side by side
        nA,EA=pick(); nB,EB=pick(); emit(nA+nB, EA+shift(EB,nA))
open('mixed_certs.txt','w').write('\n'.join(out)+'\n')
print('wrote',len(out),'graphs')

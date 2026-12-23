"""The construction of Theorem 1 (3-connected, n >= 20): three disjoint induced cycles -> Lemma B (Euler tour, then fix odd cycles) -> Lemma A (explicit colouring of each cycle).
The colouring is checked with faithful.py: faithful and no redundant constraint."""
import random,sys,networkx as nx
from faithful import *
from fractions import Fraction as Fr
def shortest_cycle(G,avoid=frozenset()):
    best=None
    H=G.subgraph([v for v in G if v not in avoid])
    for s in H:
        par={s:None}; dep={s:0}; q=[s]
        for x in q:
            for y in H[x]:
                if y not in dep: dep[y]=dep[x]+1; par[y]=x; q.append(y)
                elif par[x]!=y:
                    L=dep[x]+dep[y]+1
                    if best is None or L<len(best):
                        a=[x];b=[y]
                        while a[-1]!=b[-1]:
                            if dep[a[-1]]>=dep[b[-1]]: a.append(par[a[-1]])
                            else: b.append(par[b[-1]])
                        cyc=a+b[-2::-1]
                        if len(set(cyc))==len(cyc): best=cyc
    return best
def make_induced(G,c):
    S=set(c)
    while True:
        chord=None
        for i,u in enumerate(c):
            for v in G[u]:
                if v in S and v not in (c[i-1],c[(i+1)%len(c)]): chord=(i,c.index(v)); break
            if chord: break
        if not chord: return c
        i,j=sorted(chord); c=c[i:j+1]; S=set(c)
def three_cycles(G):
    C1=make_induced(G,shortest_cycle(G)); R=set(C1)
    C2=make_induced(G,shortest_cycle(G,frozenset(R))); R|=set(C2)
    C3=make_induced(G,shortest_cycle(G,frozenset(R)))
    return [C1,C2,C3]
def euler_two_color(edges,nodes):
    """Two-colours the edges of a multigraph so that every vertex of degree >= 3 sees both colours"""
    from collections import defaultdict
    adj=defaultdict(list); deg=defaultdict(int)
    for i,(u,v) in enumerate(edges): adj[u].append((v,i)); adj[v].append((u,i)); deg[u]+=1; deg[v]+=1
    odd=[v for v in nodes if deg[v]%2]; E2=list(edges); X='__X__'
    for v in odd: E2.append((X,v))
    adj=defaultdict(list)
    for i,(u,v) in enumerate(E2): adj[u].append((v,i)); adj[v].append((u,i))
    used=[False]*len(E2); color=[None]*len(edges)
    comps=[]; seen=set()
    for s in list(adj):
        if s in seen: continue
        st=[s]; seen.add(s); comp=[]
        while st:
            x=st.pop(); comp.append(x)
            for y,_ in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        comps.append(comp)
    for comp in comps:
        start=X if X in comp else max(comp,key=lambda v:len(adj[v]))
        # Hierholzer
        ptr={v:0 for v in comp}; stack=[(start,None)]; circ=[]
        while stack:
            v,e=stack[-1]
            while ptr[v]<len(adj[v]) and used[adj[v][ptr[v]][1]]: ptr[v]+=1
            if ptr[v]==len(adj[v]): circ.append(e); stack.pop()
            else:
                w,i=adj[v][ptr[v]]; used[i]=True; stack.append((w,i))
        circ=[e for e in reversed(circ) if e is not None]
        for k,i in enumerate(circ):
            if i<len(edges): color[i]=k%2
    return color
def construct(G):
    cyc=three_cycles(G); U=set().union(*map(set,cyc)); cid={v:t for t,c in enumerate(cyc) for v in c}
    cyc_edges={frozenset((c[i],c[(i+1)%len(c)])) for c in cyc for i in range(len(c))}
    Hedges=[(u,v) for u,v in G.edges() if frozenset((u,v)) not in cyc_edges]
    node=lambda v: ('Z',cid[v]) if v in U else v
    cls=euler_two_color([(node(u),node(v)) for u,v in Hedges],[node(v) for v in G])
    # fix monochromatic odd cycles
    while True:
        fixed=False
        for X in (0,1):
            S=nx.Graph(); S.add_nodes_from(G); S.add_edges_from((u,v) for (u,v),c in zip(Hedges,cls) if c==X)
            for comp in nx.connected_components(S):
                sub=S.subgraph(comp)
                if len(comp)>=3 and all(d==2 for _,d in sub.degree()) and len(comp)%2==1:
                    c=nx.cycle_basis(sub)[0]
                    O=nx.Graph(); O.add_nodes_from(G); O.add_edges_from((u,v) for (u,v),cc in zip(Hedges,cls) if cc==1-X)
                    comp_of={v:i for i,cp in enumerate(nx.connected_components(O)) for v in cp}
                    for i in range(len(c)):
                        a,b=c[i],c[(i+1)%len(c)]
                        if comp_of[a]!=comp_of[b]:
                            k=next(k for k,(u,v) in enumerate(Hedges) if {u,v}=={a,b}); cls[k]=1-X; fixed=True; break
                    break
            if fixed: break
        if not fixed: break
    col={}
    for X,(c0,c1) in ((0,(1,2)),(1,(3,4))):
        S=nx.Graph(); S.add_edges_from((u,v) for (u,v),c in zip(Hedges,cls) if c==X)
        for comp in nx.connected_components(S):
            sub=S.subgraph(comp); ends=[v for v,d in sub.degree() if d==1]
            start=ends[0] if ends else next(iter(comp))
            walk=[start]; prev=None
            while True:
                nx_=[w for w in sub[walk[-1]] if w!=prev and frozenset((walk[-1],w)) not in col]
                if not nx_: break
                prev=walk[-1]; walk.append(nx_[0]); col[frozenset((walk[-2],walk[-1]))]=None
            for i in range(len(walk)-1): col[frozenset((walk[i],walk[i+1]))]=(c0,c1)[i%2]
            if not ends and len(walk)>1 and walk[0]!=walk[-1]:
                col[frozenset((walk[-1],walk[0]))]=(c0,c1)[(len(walk)-1)%2]
    # Lemma A
    for c in cyc:
        L=len(c); o=[]
        for i,v in enumerate(c):
            off=[w for w in G[v] if w not in (c[i-1],c[(i+1)%L])][0]; o.append(col[frozenset((v,off))])
        A={1,2}; cl=['A' if x in A else 'B' for x in o]; cc=[None]*L
        for i in range(L):
            j=(i+1)%L
            if cl[i]=='A' and cl[j]=='B': cc[i]=({3,4}-{o[j]}).pop()
            if cl[i]=='B' and cl[j]=='A': cc[i]=({1,2}-{o[j]}).pop()
        for s in [i for i in range(L) if cl[i]!=cl[i-1]]:
            e=s
            while cl[(e+1)%L]==cl[s]: e=(e+1)%L
            idx=[];k=s
            while k!=e: idx.append(k); k=(k+1)%L
            nxt=cc[e]
            for t in reversed(idx):
                lst=[x for x in (1,2,3,4) if x not in (o[t],o[(t+1)%L],nxt)]
                if t==idx[0]: lst=[x for x in lst if x!=cc[(t-1)%L]]
                cc[t]=lst[0]; nxt=cc[t]
        for i in range(L): col[frozenset((c[i],c[(i+1)%L]))]=cc[i]
    return cyc,col
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); stats={}
    for t in range(int(sys.argv[2])):
        n=rng.choice(range(20,62,2)); G=nx.random_regular_graph(3,n,seed=rng.randrange(10**9))
        if nx.node_connectivity(G)<3: continue
        G=nx.convert_node_labels_to_integers(G)
        cyc,col=construct(G); E=[(u,v,col[frozenset((u,v))]) for u,v in G.edges()]
        ok=proper(n,E) and faithful(n,E) and selfstress_free(n,E)
        stats[ok]=stats.get(ok,0)+1
        if not ok: print('FAILED',n,nx.to_graph6_bytes(G,header=False)); break
    print('Theorem 1 construction on random 3-connected graphs:',stats)

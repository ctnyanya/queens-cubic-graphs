"""Independent check for large graphs (no code shared with faithful.py): FLINT computes the null space mod p,
a random point is taken, and every pair is checked: aligned <=> adjacent with the right colour.
This is a probabilistic check (error probability about n^2/p), used only to test the construction program."""
import sys,random,time,networkx as nx,flint
from theorem1 import construct
P=(1<<61)-1
def check(G,col,rng):
    V=list(G); idx={v:i for i,v in enumerate(V)}; n=len(V); E=list(G.edges())
    F={1:(1,0),2:(0,1),3:(1,1),4:(1,P-1)}
    M=flint.nmod_mat(len(E),2*n,P)
    for r,(u,v) in enumerate(E):
        a,b=F[col[frozenset((u,v))]]
        M[r,2*idx[u]]=a; M[r,2*idx[u]+1]=b; M[r,2*idx[v]]=(P-a)%P; M[r,2*idx[v]+1]=(P-b)%P
    X,nul=M.nullspace()
    rank=2*n-nul
    coef=[rng.randrange(P) for _ in range(nul)]
    pt=[sum(int(X[i,j])*coef[j] for j in range(nul))%P for i in range(2*n)]
    ec={}
    for u,v in E: ec[(idx[u],idx[v])]=ec[(idx[v],idx[u])]=col[frozenset((u,v))]
    key={k:{} for k in F}
    for i in range(n):
        x,y=pt[2*i],pt[2*i+1]
        for k,(a,b) in F.items(): key[k].setdefault((a*x+b*y)%P,[]).append(i)
    bad=0
    for k in F:
        for grp in key[k].values():
            for s in range(len(grp)):
                for t in range(s+1,len(grp)):
                    if ec.get((grp[s],grp[t]))!=k: bad+=1
    # every edge is aligned in its colour (automatic) and in no other direction
    return rank==len(E), bad
rng=random.Random(int(sys.argv[1]))
for n in map(int,sys.argv[2].split(',')):
    t0=time.time()
    while True:
        G=nx.random_regular_graph(3,n,seed=rng.randrange(10**9))
        if nx.is_connected(G) and nx.node_connectivity(G)>=3: break
    G=nx.convert_node_labels_to_integers(G); cyc,col=construct(G)
    full,bad=check(G,col,rng)
    print(f'n={n}: cycle lengths {[len(c) for c in cyc]}, full rank {full}, extra alignments {bad}, {time.time()-t0:.0f}s',flush=True)

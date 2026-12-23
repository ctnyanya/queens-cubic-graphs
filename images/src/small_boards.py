# Placements of small graphs on the smallest board: aligned iff adjacent, no three queens on a line
import itertools, json, networkx as nx
def al(p,q): return p[0]==q[0] or p[1]==q[1] or p[0]-p[1]==q[0]-q[1] or sum(p)==sum(q)
def kind(p,q): return 0 if p[0]==q[0] else 1 if p[1]==q[1] else 2 if p[0]-p[1]==q[0]-q[1] else 3
def fits(G,P,exact=True):
    n=len(P); bad=[(i,j) for i in range(n) for j in range(i) if al(P[i],P[j])!=G.has_edge(i,j)]
    line=any(kind(P[v],P[a])==kind(P[v],P[b]) for v in G for a,b in itertools.combinations(G[v],2) if al(P[v],P[a]) and al(P[v],P[b]))
    return bad,line
def solve(G,N,extra=0):
    # place one queen at a time; extra = number of extra alignments allowed (exactly)
    order=list(nx.bfs_tree(G,0)); cells=[(x,y) for x in range(N) for y in range(N)]; P={}
    def rec(k,ex):
        if k==len(order): return ex==extra
        v=order[k]
        for c in cells:
            if c in P.values(): continue
            e=ex; ok=True
            for u in P:
                if al(c,P[u])!=G.has_edge(u,v):
                    if G.has_edge(u,v): ok=False;break
                    e+=1
                    if e>extra: ok=False;break
            if not ok: continue
            if any(G.has_edge(u,v) and G.has_edge(w,v) and kind(P[u],c)==kind(P[w],c) for u,w in itertools.combinations(P,2)): continue
            if any(G.has_edge(u,v) and any(G.has_edge(u,w) and kind(P[u],c)==kind(P[u],P[w]) for w in P if w!=u) for u in P): continue
            P[v]=c
            if rec(k+1,e): return True
            del P[v]
        return False
    return [P[i] for i in range(len(order))] if rec(0,0) else None
def main():
    gs={'k4':nx.complete_graph(4),'prism':nx.circular_ladder_graph(3),'cube':nx.circular_ladder_graph(4)}
    out={}
    for name,G in gs.items():
        for N in range(2,9):
            P=solve(G,N)
            if P: assert fits(G,P)==([],False); out[name]=dict(N=N,P=P,E=list(G.edges)); print(name,N,P); break
    G=gs['prism']
    for N in range(3,7):
        P=solve(G,N,1)
        if P: print('near miss',N,P,fits(G,P)); out['bad']=dict(N=N,P=P,E=list(G.edges),x=fits(G,P)[0]); break
    json.dump(out,open('small-boards.json','w'))
if __name__=="__main__": main()

"""General checks modulo the prime 2^61-1 (a certificate over Q, by the rank argument in PROOF.md):
a graph is n vertices and a list of edges [(u,v,colour)], colour 1 vertical, 2 horizontal, 3 (x+y), 4 (x-y).
faithful(n,E): for every pair (u,w) and direction k, unless uw is an edge of colour k, f_k(p_u)-f_k(p_w) is not in the row space of the constraints.
selfstress_free(n,E): the constraints have full row rank.
"""
P=(1<<61)-1
FX={1:1,2:0,3:1,4:1}; FY={1:0,2:1,3:1,4:P-1}
def rowspace(n,E):
    N=2*n; B=[]; piv=[]
    for (u,v,c) in E:
        r=[0]*N; r[2*u]=FX[c]; r[2*u+1]=FY[c]; r[2*v]=(-FX[c])%P; r[2*v+1]=(-FY[c])%P
        for b,pc in zip(B,piv):
            f=r[pc]
            if f: r=[(x-f*y)%P for x,y in zip(r,b)]
        pc=next((j for j in range(N) if r[j]),None)
        if pc is None: continue
        iv=pow(r[pc],P-2,P); r=[x*iv%P for x in r]
        for i in range(len(B)):
            f=B[i][pc]
            if f: B[i]=[(x-f*y)%P for x,y in zip(B[i],r)]
        B.append(r); piv.append(pc)
    return B,piv
def in_span(vec,B,piv):
    r=vec[:]
    for b,pc in zip(B,piv):
        f=r[pc]
        if f: r=[(x-f*y)%P for x,y in zip(r,b)]
    return not any(r)
def faithful(n,E,return_bad=False):
    B,piv=rowspace(n,E); col={}
    for (u,v,c) in E: col[(u,v)]=c; col[(v,u)]=c
    bad=[]
    for u in range(n):
        for w in range(u+1,n):
            for k in (1,2,3,4):
                if col.get((u,w))==k: continue
                vec=[0]*(2*n); vec[2*u]=FX[k]; vec[2*u+1]=FY[k]; vec[2*w]=(vec[2*w]-FX[k])%P; vec[2*w+1]=(vec[2*w+1]-FY[k])%P
                if in_span(vec,B,piv):
                    if not return_bad: return False
                    bad.append((u,w,k))
    return bad if return_bad else True
def selfstress_free(n,E):
    B,piv=rowspace(n,E); return len(B)==len(E)
def proper(n,E):
    seen={}
    for (u,v,c) in E:
        for x in (u,v):
            if c in seen.setdefault(x,set()): return False
            seen[x].add(c)
    return True
def colorings(n,edges):
    """All proper 4-edge-colourings (for small graphs)"""
    m=len(edges); out=[]; col=[0]*m; used=[set() for _ in range(n)]
    def rec(i):
        if i==m: out.append(col[:]); return
        u,v=edges[i]
        for c in (1,2,3,4):
            if c in used[u] or c in used[v]: continue
            col[i]=c; used[u].add(c); used[v].add(c); rec(i+1); used[u].discard(c); used[v].discard(c)
    rec(0); return out
SAME={frozenset((1,2)),frozenset((3,4))}
def ptype(a,b): return 'same' if frozenset((a,b)) in SAME else 'mixed'

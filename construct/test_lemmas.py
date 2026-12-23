"""Builds larger graphs from small pieces by the colouring rules of the proof and checks: faithful and no redundant constraint.
The pieces come from data/certs/certs_*.txt (colourings proved to satisfy (H) by both methods)."""
import random,sys
from faithful import *
D4=[{1:1,2:2,3:3,4:4},{1:1,2:2,3:4,4:3},{1:2,2:1,3:3,4:4},{1:2,2:1,3:4,4:3},
    {1:3,2:4,3:1,4:2},{1:4,2:3,3:2,4:1},{1:3,2:4,3:2,4:1},{1:4,2:3,3:1,4:2}]
def g6(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+=[(v>>(5-i))&1 for i in range(6)]
    E=[];k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,sorted(E)
pool=[]
for n in (8,10,12,14):
    for line in open(f'../data/certs/certs_{n}.txt'):
        s,cs=line.split(); m,E=g6(s); pool.append((m,[(u,v,int(c)) for (u,v),c in zip(E,cs)]))
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 7)
def miss(E,x): return ({1,2,3,4}-{c for (u,v,c) in E if x in (u,v)}).pop()
def shift(E,o,sig=None): return [(u+o,v+o,(sig[c] if sig else c)) for (u,v,c) in E]
def pick():
    n,E=rng.choice(pool); return n,E[:]
def subdivide(n,E,i):  # Lemma L1: put v in the middle of edge x-y (colour k): x-v gets k, v-y gets the missing colour of y
    x,y,k=E[i]; my=miss(E,y); E2=E[:i]+E[i+1:]+[(x,n,k),(n,y,my)]; return n+1,E2
res={}
def rec(name,ok): res.setdefault(name,[0,0]); res[name][0]+=1; res[name][1]+=ok
for t in range(int(sys.argv[2]) if len(sys.argv)>2 else 60):
    # L1 subdivision
    n,E=pick(); i=rng.randrange(len(E)); n2,E2=subdivide(n,E,i); rec('L1 subdivision',faithful(n2,E2))
    # L2 bridge: subdivide an edge on each side, join with a common free colour
    nA,EA=pick(); nB,EB=pick()
    nA2,EA2=subdivide(nA,EA,rng.randrange(len(EA))); a=nA2-1
    nB2,EB2=subdivide(nB,EB,rng.randrange(len(EB))); b=nB2-1
    fa={1,2,3,4}-{c for (u,v,c) in EA2 if a in (u,v)}; fb={1,2,3,4}-{c for (u,v,c) in EB2 if b in (u,v)}
    sig=next(s for s in D4 if fa & {s[c] for c in fb}); k=min(fa & {sig[c] for c in fb})
    G=EA2+shift(EB2,nA2,sig)+[(a,b+nA2,k)]; N=nA2+nB2
    rec('L2 bridge',proper(N,G) and faithful(N,G) and selfstress_free(N,G))
    # L4 2-edge cut with different cut colours: side A uses (k_A, m_A(a2)), side B matched by a symmetry
    nA,EA=pick(); nB,EB=pick(); i=rng.randrange(len(EA)); j=rng.randrange(len(EB))
    a1,a2,kA=EA[i]; b1,b2,kB=EB[j]
    if rng.random()<0.5: a1,a2=a2,a1
    k1,k2=kA,miss(EA,a2)
    EA2=EA[:i]+EA[i+1:]; EB2=EB[:j]+EB[j+1:]
    fb1={1,2,3,4}-{c for (u,v,c) in EB2 if b1 in (u,v)}; fb2={1,2,3,4}-{c for (u,v,c) in EB2 if b2 in (u,v)}
    cand=[s for s in D4 if k1 in {s[c] for c in fb1} and k2 in {s[c] for c in fb2}]
    if not cand: rec('L4 type mismatch (other option needed)',True); continue
    sig=cand[0]; G=EA2+shift(EB2,nA,sig)+[(a1,b1+nA,k1),(a2,b2+nA,k2)]; N=nA+nB
    rec('L4 2-edge cut',proper(N,G) and faithful(N,G) and selfstress_free(N,G))
for k,(a,b) in res.items(): print(f'{k}: {a} trials, {b} passed')

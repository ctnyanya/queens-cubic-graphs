"""Ladder-side lemma L5 together with L4: G = A + r rungs + E. Each end may be a good block (closure has (H)) or an exceptional one (diamond, K3,3-e).
Colouring: good E -> both cut edges get the closure colour; exceptional E -> its pair of different colours. Any proper colouring inside the ladder.
End A: good -> (k_A, m_A(a2)); exceptional -> its pair. The free set at the ladder interface is matched by type and a symmetry."""
import random,sys
from faithful import *
from test_lemmas import D4,pool,miss,shift
from gadgets import side_gadget
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    GAD=[(4,[(0,2),(0,3),(1,2),(1,3),(2,3)],0,1),(6,[(i,j) for i in (0,1,2) for j in (3,4,5) if (i,j)!=(0,3)],0,3)]
    GADC=[(n,ed,a1,a2,side_gadget('',n,ed,a1,a2)) for n,ed,a1,a2 in GAD]
rng=random.Random(int(sys.argv[1]))
def good_end():
    n,E=rng.choice(pool); E=E[:]; i=rng.randrange(len(E)); x,y,k=E[i]
    return dict(n=n,E=E[:i]+E[i+1:],at=(x,y),pairs=[('same',k,k)], mpair=(k,miss(E,y)))
def bad_end():
    n,ed,a1,a2,found=rng.choice(GADC); t=rng.choice(list(found)); E,k1,k2=found[t]
    return dict(n=n,E=E,at=(a1,a2),pairs=[('diff',k1,k2)],mpair=(k1,k2))
res={}
for t in range(int(sys.argv[2])):
    A=rng.choice([good_end,bad_end])(); Eend=rng.choice([good_end,bad_end])(); r=rng.randint(1,4)
    # ladder side S = rungs + E; first the colours of the cut edges at E
    _,e1,e2=Eend['pairs'][0]
    # ladder vertices p_i, q_i (i=0..r-1); p_{r-1}-c1 has colour e1, q_{r-1}-c2 has colour e2
    k1,k2=A['mpair']; built=False
    # as in the proof: parallel sides of equal colour; the first rung colour x0 is chosen so that the free set matches (k1,k2) up to symmetry
    for attempt in range(400):
        s=[rng.randint(1,4) for _ in range(r-1)]; s2=s[:]; x=[rng.randint(1,4) for _ in range(r)]
        cp=lambda i: ([s[i-1]] if i>0 else [])+([s[i]] if i<r-1 else [e1])+[x[i]]
        cq=lambda i: ([s2[i-1]] if i>0 else [])+([s2[i]] if i<r-1 else [e2])+[x[i]]
        if not all(len(set(cp(i)))==len(cp(i)) and len(set(cq(i)))==len(cq(i)) for i in range(1,r)): continue
        for x0 in (1,2,3,4):
            x[0]=x0
            if len(set(cp(0)))<len(cp(0)) or len(set(cq(0)))<len(cq(0)): continue
            F=sorted({1,2,3,4}-set(cp(0))); Fq=sorted({1,2,3,4}-set(cq(0)))
            cand=[g for g in D4 if k1 in {g[c] for c in F} and k2 in {g[c] for c in Fq}]
            if cand: g=cand[0]; built=True; break
        if built: break
    if not built: res['no match by the rule']=res.get('no match by the rule',0)+1; continue
    nA=A['n']; o=nA; p=[o+2*i for i in range(r)]; q=[o+2*i+1 for i in range(r)]; oE=o+2*r
    S=[(p[i],q[i],x[i]) for i in range(r)]+[(p[i],p[i+1],s[i]) for i in range(r-1)]+[(q[i],q[i+1],s2[i]) for i in range(r-1)]
    c1,c2=Eend['at']; S+=[(p[r-1],c1+oE,e1),(q[r-1],c2+oE,e2)]+shift(Eend['E'],oE)
    S=[(u,v,g[c]) for (u,v,c) in S]
    a1,a2=A['at']; G=A['E']+S+[(a1,p[0],k1),(a2,q[0],k2)]; N=oE+Eend['n']
    ok=proper(N,G) and faithful(N,G) and selfstress_free(N,G)
    key=('A good' if 'same' in A['pairs'][0][0] else 'A exceptional')+' + '+('E good' if Eend['pairs'][0][0]=='same' else 'E exceptional')
    res.setdefault(key,[0,0]); res[key][0]+=1; res[key][1]+=ok
print(res)

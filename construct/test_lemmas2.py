import random,sys
from faithful import *
from test_lemmas import D4,pool,miss,shift,subdivide
rng=random.Random(int(sys.argv[1]))
def pick():
    n,E=rng.choice(pool); return n,E[:]
res={}
def rec(name,ok): res.setdefault(name,[0,0]); res[name][0]+=1; res[name][1]+=bool(ok)
def check(N,G): return proper(N,G) and faithful(N,G) and selfstress_free(N,G)
for t in range(int(sys.argv[2])):
    # L3 2-edge cut with equal cut colours k (a symmetry makes the closure edges agree)
    nA,EA=pick(); nB,EB=pick(); i=rng.randrange(len(EA)); j=rng.randrange(len(EB))
    a1,a2,kA=EA[i]; b1,b2,kB=EB[j]; sig=next(s for s in D4 if s[kB]==kA)
    G=EA[:i]+EA[i+1:]+shift(EB[:j]+EB[j+1:],nA,sig)+[(a1,b1+nA,kA),(a2,b2+nA,kA)]
    rec('L3 2-edge cut (equal colours)',check(nA+nB,G))
    # L4 fallback: side A uses (m(a1), k)
    k1,k2=miss(EA,a1),kA
    EB2=shift(EB[:j]+EB[j+1:],0)
    fb1={1,2,3,4}-{c for (u,v,c) in EB2 if b1 in (u,v)}; fb2={1,2,3,4}-{c for (u,v,c) in EB2 if b2 in (u,v)}
    cand=[s for s in D4 if k1 in {s[c] for c in fb1} and k2 in {s[c] for c in fb2}]
    if cand:
        G=EA[:i]+EA[i+1:]+shift(EB2,nA,cand[0])+[(a1,b1+nA,k1),(a2,b2+nA,k2)]; rec('L4 fallback (m(a1),k)',check(nA+nB,G))
    # ladder between two good closures (equal cut colours on each side)
    r=rng.randint(1,4)
    nC,EC=pick(); j=rng.randrange(len(EC)); c1,c2,kC=EC[j]
    s=[None]*(r+1); s[0]=kA
    kp=rng.choice([c for c in (1,2,3,4) if c!=kA]); sig=next(x for x in D4 if x[kC]==kp); s[r]=kp
    for i2 in range(1,r):
        s[i2]=rng.choice([c for c in (1,2,3,4) if c!=s[i2-1] and (i2!=r-1 or c!=s[r])])
    if r>=1 and s[r-1]==s[r]: rec('ladder: construction skipped',True); continue
    x=[rng.choice([c for c in (1,2,3,4) if c not in (s[i2-1],s[i2])]) for i2 in range(1,r+1)]
    o=nA; p=[o+2*i2 for i2 in range(r)]; q=[o+2*i2+1 for i2 in range(r)]; oc=nA+2*r
    G=EA[:i]+EA[i+1:]+shift(EC[:j]+EC[j+1:],oc,sig)
    G+=[(a1,p[0],s[0]),(a2,q[0],s[0])]
    for i2 in range(r):
        G.append((p[i2],q[i2],x[i2]))
        if i2+1<r: G+=[(p[i2],p[i2+1],s[i2+1]),(q[i2],q[i2+1],s[i2+1])]
    G+=[(p[r-1],c1+oc,s[r]),(q[r-1],c2+oc,s[r])]
    rec(f'ladder between two good ends',check(nA+2*r+nC,G))
    # L6 triangle: replace a vertex t by a triangle, coloured by Lemma A (its third colours are distinct)
    n0,E0=pick(); tt=rng.randrange(n0)
    inc=[(u,v,c) for (u,v,c) in E0 if tt in (u,v)]; rest=[e for e in E0 if tt not in e[:2]]
    nb=[(v if u==tt else u,c) for (u,v,c) in inc]   # the three outer neighbours x_i and colours c_i
    T=[tt,n0,n0+1]; G=rest+[(T[i2],nb[i2][0],nb[i2][1]) for i2 in range(3)]
    oc_=[nb[i2][1] for i2 in range(3)]
    # try the triangle colourings, take one with rho != 1 (exists by Lemma A), then check
    from fractions import Fraction as Fr
    H={1:{2:Fr(1),3:Fr(1),4:Fr(-1)},2:{1:Fr(1),3:Fr(1),4:Fr(1)},3:{1:Fr(1),2:Fr(-1),4:Fr(1,2)},4:{1:Fr(1),2:Fr(1),3:Fr(1,2)}}
    done=False
    for e01 in (1,2,3,4):
        for e12 in (1,2,3,4):
            for e20 in (1,2,3,4):
                cs=[e01,e12,e20]
                if any(cs[i2] in (oc_[i2],oc_[(i2+1)%3]) for i2 in range(3)) or len(set(cs))<3: continue
                rho=Fr(1)
                for i2 in range(3): rho*=H[oc_[i2]][cs[i2]]/H[oc_[(i2+1)%3]][cs[i2]]
                if rho!=1 and not done:
                    G2=G+[(T[0],T[1],e01),(T[1],T[2],e12),(T[2],T[0],e20)]; rec('L6 triangle',check(n0+2,G2)); done=True
    if not done: rec('L6 no rho != 1 found',False)
for k,(a,b) in res.items(): print(f'{k}: {a} trials, {b} passed')

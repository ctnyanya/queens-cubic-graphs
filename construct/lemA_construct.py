# Checks the explicit construction of Lemma A: for random cyclic sequences of third colours with both classes,
# the constructed edge colouring is valid and the 2-adic valuation of the product equals the number of axis blocks.
import random
from fractions import Fraction as Fr
H={1:{2:Fr(1),3:Fr(1),4:Fr(-1)},2:{1:Fr(1),3:Fr(1),4:Fr(1)},3:{1:Fr(1),2:Fr(-1),4:Fr(1,2)},4:{1:Fr(1),2:Fr(1),3:Fr(1,2)}}
A={1,2}; B={3,4}
def construct(o):
    L=len(o); cls=['A' if x in A else 'B' for x in o]
    c=[None]*L   # c[i] = colour of edge x_i x_{i+1}
    for i in range(L):
        j=(i+1)%L
        if cls[i]=='A' and cls[j]=='B': c[i]=({3,4}-{o[j]}).pop()        # axis->diagonal: the diagonal colour not used at the diagonal end
        if cls[i]=='B' and cls[j]=='A': c[i]=({1,2}-{o[j]}).pop()        # diagonal->axis: the axis colour not used at the axis end
    # inside each block: greedy, from the end of the block backwards
    starts=[i for i in range(L) if cls[i]!=cls[i-1]]
    for s in starts:
        e=s
        while cls[(e+1)%L]==cls[s]: e=(e+1)%L
        # block = vertices s..e, inner edges s..e-1; exit edge c[e] and entry edge c[s-1] are fixed
        idx=[]; k=s
        while k!=e: idx.append(k); k=(k+1)%L
        nxt=c[e]
        for t in reversed(idx):
            lst=[x for x in (1,2,3,4) if x not in (o[t],o[(t+1)%L],nxt)]
            if t==idx[0]: lst=[x for x in lst if x!=c[(t-1)%L]]
            c[t]=lst[0]; nxt=c[t]
    return c
def check(o,c):
    L=len(o)
    for i in range(L):
        if c[i] in (o[i],o[(i+1)%L]) or c[i]==c[(i+1)%L]: return None
    p=Fr(1)
    for i in range(L): p*=H[o[i]][c[i]]/H[o[(i+1)%L]][c[i]]
    v=0
    while p.numerator%2==0: p/=2; v+=1
    while p.denominator%2==0: p*=2; v-=1
    return v
rng=random.Random(1); bad=0; T=0
for t in range(200000):
    L=rng.randint(3,40); o=[rng.randint(1,4) for _ in range(L)]
    if not (set(o)&A and set(o)&B): continue
    T+=1; c=construct(o); v=check(o,c)
    blocks=sum(1 for i in range(L) if o[i] in A and o[i-1] in B)
    if v!=blocks: bad+=1; print('COUNTEREXAMPLE',o,c,v,blocks); break
print('random sequences checked:',T,'mismatches:',bad)

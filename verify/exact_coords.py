"""Method 2 (shares no code with Method 1): exact rational arithmetic.
Reads lines "graph6 colouring". For each graph:
 1) checks that the colouring is a proper 4-edge-colouring;
 2) computes the exact rank of the constraint matrix and checks rank = number of edges (no redundant constraint / no self-stress);
 3) computes an exact basis of the solution space, takes a random integer combination, clears denominators to get integer coordinates;
 4) checks every pair directly: two queens share a row, column or diagonal iff the vertices are adjacent, and the direction is the colour of that edge; no two queens coincide.
 If a random point fails, another one is tried (a failure only means the point was not generic enough).
Usage: python3 exact_coords.py certificate_file [output_coordinate_file]
"""
import sys, random
from fractions import Fraction
from math import gcd
def g6(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+= [(v>>(5-i))&1 for i in range(6)]
    E=[]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,sorted(E)
DIR={1:(1,0),2:(0,1),3:(1,1),4:(1,-1)}   # coefficients of the form of direction k: equal a*x+b*y means aligned
def nullspace(M,ncols):
    M=[[Fraction(x) for x in r] for r in M]; piv=[]; r=0
    for c in range(ncols):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; inv=1/M[r][c]; M[r]=[x*inv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    rank=r; free=[c for c in range(ncols) if c not in piv]; basis=[]
    for fc in free:
        v=[Fraction(0)]*ncols; v[fc]=Fraction(1)
        for i,pc in enumerate(piv): v[pc]=-M[i][fc]
        basis.append(v)
    return rank,basis
def realize(n,E,col,rng):
    M=[]
    for (u,v),c in zip(E,col):
        a,b=DIR[c]; r=[0]*(2*n); r[2*u]=a; r[2*u+1]=b; r[2*v]=-a; r[2*v+1]=-b; M.append(r)
    rank,basis=nullspace(M,2*n)
    for attempt in range(20):
        coef=[rng.randint(-10**6,10**6) for _ in basis]
        x=[sum(c*b[i] for c,b in zip(coef,basis)) for i in range(2*n)]
        den=1
        for q in x: den=den*q.denominator//gcd(den,q.denominator)
        P=[(int(x[2*i]*den),int(x[2*i+1]*den)) for i in range(n)]
        ec={}
        for (u,v),c in zip(E,col): ec[(u,v)]=c
        ok=True
        for i in range(n):
            for j in range(i+1,n):
                if P[i]==P[j]: ok=False; break
                al=[k for k,(a,b) in DIR.items() if a*P[i][0]+b*P[i][1]==a*P[j][0]+b*P[j][1]]
                want=[ec[(i,j)]] if (i,j) in ec else []
                if al!=want: ok=False; break
            if not ok: break
        if ok: return rank,P
    return rank,None
def main():
    rng=random.Random(2026); src=sys.argv[1]; out=open(sys.argv[2],'w') if len(sys.argv)>2 else None
    tot=good=0; bad=[]
    for line in open(src):
        line=line.strip()
        if not line: continue
        s,cs=line.split(); n,E=g6(s); col=[int(ch) for ch in cs]; tot+=1
        assert len(col)==len(E)==3*n//2
        for v in range(n):   # proper colouring
            cv=[c for (a,b),c in zip(E,col) if v in (a,b)]
            assert len(cv)==3 and len(set(cv))==3, s
        rank,P=realize(n,E,col,rng)
        if rank==len(E) and P is not None:
            good+=1
            if out: out.write(s+' '+' '.join(f'{x},{y}' for x,y in P)+'\n')
        else: bad.append((s,rank,P is not None))
    print(f'{src}: {tot} graphs, {good} passed the exact check, {len(bad)} failed', bad[:5])
main()

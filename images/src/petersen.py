# 10 queens on an N x N board whose attack graph is exactly the Petersen graph
from ortools.sat.python import cp_model
import networkx as nx, sys
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
G=nx.petersen_graph()
def solve(N,T):
    M=cp_model.CpModel(); n=10; x=[M.NewIntVar(0,N-1,'') for _ in range(n)]; y=[M.NewIntVar(0,N-1,'') for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if G.has_edge(i,j):
                b=[M.NewBoolVar('') for _ in range(4)]; M.AddBoolOr(b)
                for k,(p,q) in enumerate(((x[i],x[j]),(y[i],y[j]),(x[i]-y[i],x[j]-y[j]),(x[i]+y[i],x[j]+y[j]))): M.Add(p==q).OnlyEnforceIf(b[k])
            else:
                M.Add(x[i]!=x[j]);M.Add(y[i]!=y[j]);M.Add(x[i]-y[i]!=x[j]-y[j]);M.Add(x[i]+y[i]!=x[j]+y[j])
            M.AddForbiddenAssignments([x[i],y[i],x[j],y[j]],[]) if False else None
    for i in range(n):
        for j in range(i): 
            d=M.NewBoolVar(''); M.Add(x[i]!=x[j]).OnlyEnforceIf(d); M.Add(y[i]!=y[j]).OnlyEnforceIf(d.Not())
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=T; s.parameters.num_workers=4
    r=s.Solve(M); return [(s.Value(a),s.Value(b)) for a,b in zip(x,y)] if r in (2,4) else None
for N in (9,10,11,12):
    P=solve(N,12)
    if P: break
print(N,P)
def al(p,q): return p[0]==q[0] or p[1]==q[1] or p[0]-p[1]==q[0]-q[1] or sum(p)==sum(q)
assert all(al(P[i],P[j])==G.has_edge(i,j) for i in range(10) for j in range(i)) and len(set(P))==10
fig,ax=plt.subplots(1,2,figsize=(10,5),facecolor='white'); col=['#2a78d6','#1f9d6b','#e07b1a','#8a4fd0']
pos=nx.shell_layout(G,[range(5),range(5,10)][::-1],rotate=0); 
def kind(p,q): return 0 if p[0]==q[0] else 1 if p[1]==q[1] else 2 if p[0]-p[1]==q[0]-q[1] else 3
for i,j in G.edges:
    c=col[kind(P[i],P[j])]; ax[0].plot(*zip(pos[i],pos[j]),color=c,lw=2.4,zorder=1); ax[1].plot(*zip(P[i],P[j]),color=c,lw=2.4,zorder=2)
for a in range(N):
    for b in range(N): ax[1].add_patch(plt.Rectangle((a-.5,b-.5),1,1,color='#f4f0e6' if (a+b)%2 else '#e3dccb',zorder=0))
for i in range(10):
    for A,p in ((ax[0],pos[i]),(ax[1],P[i])):
        A.scatter(*p,s=330,color='#222',zorder=3); A.text(*p,str(i),color='white',ha='center',va='center',fontsize=11,zorder=4)
for A in ax: A.set_aspect('equal'); A.axis('off')
plt.tight_layout(); plt.savefig('petersen-queens.png',dpi=160)

import sys, itertools
import numpy as np
from gadget_search import parse_g6
from signed_search import spanning_tree
from bundle_search import Cw
def g(S,Q,D,T):
    M=S.astype(float).copy(); C=Cw(T,3); C=D[:,None]*C*D[None,:]
    M[np.ix_(Q,Q)]-=C
    return np.linalg.eigvalsh(M)[0]+T
def thr(S,Q,D,lo=2.0,hi=2.2):
    if g(S,Q,D,hi)<=0: return np.inf
    for _ in range(40):
        mid=(lo+hi)/2
        if g(S,Q,D,mid)>0: hi=mid
        else: lo=mid
    return hi
bound=float(sys.argv[1]); maxcyc=int(sys.argv[2])
best=None
for line in sys.stdin:
    if line.startswith('>') or not line.strip(): continue
    n,A=parse_g6(line)
    edges=[(i,j) for i in range(n) for j in range(i+1,n) if A[i,j]]
    tree=spanning_tree(n,A); free=[e for e in edges if e not in tree]
    if len(free)>maxcyc: continue
    idx=np.arange(1<<n); bits=(idx[:,None]>>np.arange(n))&1
    eq={e:(bits[:,e[0]]==bits[:,e[1]]).astype(np.int64) for e in edges}
    for signs in itertools.product((1,-1),repeat=len(free)):
        S=A.copy()
        for (i,j),s in zip(free,signs): S[i,j]=S[j,i]=s
        if np.linalg.eigvalsh(S.astype(float))[0]<=-bound: continue
        cost=np.zeros(1<<n,dtype=np.int64)
        for e in edges: cost+= eq[e] if S[e]>0 else 1-eq[e]
        m=cost.min(); ob=bits[np.nonzero(cost==m)[0]]
        cols={}
        for v in range(n): cols.setdefault(tuple(ob[:,v]^ob[:,0]),[]).append(v)
        # rigid triples: vertices whose relative colours are fixed: any triple of vertices all of which have
        # constant relation to vertex 0 (col all-0 or all-1)
        fixed=[v for v in range(n) if len(set(ob[:,v]^ob[:,0]))==1]
        for Q in itertools.combinations(fixed,3):
            Q=list(Q); D=np.array([1.0 if (ob[0,v]==ob[0,Q[0]]) else -1.0 for v in Q])
            T=thr(S,Q,D)
            if T<bound:
                print(f"{T:.7f} {line.strip()} signs={signs} free={free} Q={Q}",flush=True)
                if best is None or T<best[0]: best=(T,line.strip(),signs,Q)
print("# best",best,file=sys.stderr)

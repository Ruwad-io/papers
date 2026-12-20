"""Search 3-in/3-out relays X (inputs I, outputs O) used periodically on the K5+satellite core bundle.
Relay must be a rigid transmitter: min cost of X given inputs all equal X0 forces outputs all equal (to some colour)
and inputs-equal is optimal among... we require: for all-equal inputs, every optimum has outputs all equal and
all optima of X with arbitrary inputs ... (weaker check: composition lemma needs: X's global min attained, and
every global optimum of X with inputs all equal has outputs all equal)."""
import sys, itertools
import numpy as np
from gadget_search import parse_g6
core=np.zeros((6,6))
for i,j in itertools.combinations(range(5),2): core[i,j]=core[j,i]=1
for p in (0,3,4): core[5,p]=core[p,5]=1
Q=[0,3,4]
def ladder_C(T,R,I,O,it=300):
    m=R.shape[0]; C=np.zeros((3,3))
    for _ in range(it):
        M=T*np.eye(m)+R; M[np.ix_(O,O)]-=C
        w=np.linalg.eigvalsh(M)
        if w[0]<=1e-10: return None
        Cn=np.linalg.inv(M)[np.ix_(I,I)]
        if np.abs(Cn-C).max()<1e-13: return Cn
        C=Cn
    return C
def g(R,I,O,T):
    C=ladder_C(T,R,I,O)
    if C is None: return -1
    M=core.copy(); M[np.ix_(Q,Q)]-=C
    return np.linalg.eigvalsh(M)[0]+T
def thr(R,I,O,lo=2.0,hi=2.12):
    if g(R,I,O,hi)<=0: return np.inf
    for _ in range(30):
        mid=(lo+hi)/2
        if g(R,I,O,mid)>0: hi=mid
        else: lo=mid
    return hi
bound=float(sys.argv[1])
for line in sys.stdin:
    if line.startswith('>') or not line.strip(): continue
    n,A=parse_g6(line)
    idx=np.arange(1<<n); bits=(idx[:,None]>>np.arange(n))&1
    cost=np.zeros(1<<n,dtype=np.int64)
    for i,j in zip(*np.nonzero(np.triu(A))): cost+=(bits[:,i]==bits[:,j])
    gm=cost.min()
    R=A.astype(float)
    for I in itertools.combinations(range(n),3):
        Ie=(bits[:,I[0]]==bits[:,I[1]])&(bits[:,I[1]]==bits[:,I[2]])
        if cost[Ie].min()!=gm: continue
        optI=np.nonzero(Ie&(cost==gm))[0]
        rest=[v for v in range(n) if v not in I]
        for O in itertools.permutations(rest,3):
            if O[0]>O[1] or O[1]>O[2]: continue
            ob=bits[optI][:,list(O)]
            if not np.all((ob==ob[:,[0]])): continue
            rel=ob[:,0]^bits[optI][:,I[0]]
            if not np.all(rel==rel[0]): continue
            T=thr(R,list(I),list(O))
            if T<bound: print(f"{T:.7f} {line.strip()} I={I} O={O}",flush=True)

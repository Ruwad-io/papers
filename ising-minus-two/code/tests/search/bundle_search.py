"""Cores with a rigid all-equal bundle Q (|Q|=w>=3) + semi-infinite K_{2w} ladder on Q.
T_lim = root of lambda_min(A_core - E_Q C_w(T) E_Q^T) + T = 0."""
import sys, itertools
import numpy as np
from gadget_search import parse_g6
def ladder_C(T,w,it=400):
    m=2*w; R=np.ones((m,m))-np.eye(m); C=np.zeros((w,w))
    for _ in range(it):
        M=T*np.eye(m)+R; M[w:,w:]-=C
        Cn=np.linalg.inv(M)[:w,:w]
        if np.abs(Cn-C).max()<1e-14: break
        C=Cn
    return C
_cache={}
def Cw(T,w):
    k=(round(T,12),w)
    if k not in _cache: _cache[k]=ladder_C(T,w)
    return _cache[k]
def g(A,Q,T):
    M=A.astype(float).copy(); C=Cw(T,len(Q))
    M[np.ix_(Q,Q)]-=C
    return np.linalg.eigvalsh(M)[0]+T
def thr(A,Q,lo=2.0,hi=2.2):
    if g(A,Q,hi)<=0: return np.inf
    for _ in range(40):
        mid=(lo+hi)/2
        if g(A,Q,mid)>0: hi=mid
        else: lo=mid
    return hi
def main():
    bound=float(sys.argv[1]); wmin=int(sys.argv[2]) if len(sys.argv)>2 else 3
    best=None
    for line in sys.stdin:
        if line.startswith('>') or not line.strip(): continue
        n,A=parse_g6(line)
        if np.linalg.eigvalsh(A.astype(float))[0] <= -bound: continue
        idx=np.arange(1<<n); bits=(idx[:,None]>>np.arange(n))&1
        cost=np.zeros(1<<n,dtype=np.int64)
        for i,j in zip(*np.nonzero(np.triu(A))): cost+=(bits[:,i]==bits[:,j])
        m=cost.min(); opt=np.nonzero(cost==m)[0]
        # vertices whose colour relation is fixed across all optima: equal-colour classes
        ob=bits[opt]; rel=(ob==ob[:,[0]])  # equal to vertex0?
        # find candidate Q: maximal sets of vertices with identical columns in all optima (up to flip)
        cols={}
        for v in range(n):
            col=tuple(ob[:,v]^ob[:,0])
            cols.setdefault(col,[]).append(v)
        for cl in cols.values():
            for w in range(wmin,len(cl)+1):
                for Q in itertools.combinations(cl,w):
                    Q=list(Q)
                    # rigidity: mixed patterns on Q cost >= m+1 : since all optima have Q equal, automatically
                    # require some optimum exists (yes). Rigid all-equal automatically.
                    T=thr(A,Q)
                    if T<bound:
                        print(f"{T:.7f} {line.strip()} Q={Q} w={w} cost={m}",flush=True)
                        if best is None or T<best[0]: best=(T,line.strip(),Q)
    print("# best",best,file=sys.stderr)
if __name__ == "__main__":
    main()

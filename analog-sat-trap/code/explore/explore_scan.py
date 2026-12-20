#!/usr/bin/env python3
"""NUMERICS ONLY. Tetrahedron, a(0)=1. Per-sample LSODA in x-time (b = a/x) to X.
never-read := sign pattern never ++++ at any accepted step (dense check every step)."""
import sys, time, itertools, numpy as np
from scipy.integrate import solve_ivp
EQS = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
ROWS = [c for c in itertools.product([1,-1],repeat=3) if c[0]*c[1]*c[2]==1]
CL = [(e,c) for e in EQS for c in ROWS]
M = len(CL); N = 4
IDX = np.array([e for e,c in CL]); SG = np.array([c for e,c in CL],dtype=float)
EM = [np.zeros((M,N)) for r in range(3)]
for m in range(M):
    for r in range(3): EM[r][m,IDX[m,r]] = 1.0
def rhs(x, z):
    s, b = z[:N], z[N:]
    fac = 1 - SG*s[IDX]
    K = fac.prod(axis=1)/8
    ds = np.zeros(N)
    for r in range(3):
        Kmi = np.prod(np.delete(fac,r,axis=1),axis=1)/8
        ds += (16*b*SG[:,r]*Kmi*K) @ EM[r]
    return np.concatenate([ds, b*(8*K-1)/x])
def run(s0, X=100.0):
    ev = lambda x,z: min(z[:N])  # zero when the min spin crosses 0 -> entering ++++ region
    ev.terminal = True; ev.direction = 1
    if np.all(s0>0): return True, None
    sol = solve_ivp(rhs,(1.0,X),np.concatenate([s0,np.ones(M)]),method='LSODA',rtol=1e-9,atol=1e-12,events=ev)
    read = len(sol.t_events[0])>0
    return read, sol.y[:N,-1]
if __name__=="__main__":
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
    mode = sys.argv[1]
    t0=time.time()
    if mode=="cube":
        n=0; nr=0; cb=0
        for k in range(400):
            s0 = rng.uniform(-1,1,4)
            read, sT = run(s0)
            n+=1; nr += (not read); cb += (sT is not None and np.max(np.abs(sT))<1e-2)
        print(f"cube: n={n} never-read={nr/n:.3f} centre-bound={cb/n:.3f} ({time.time()-t0:.0f}s)",flush=True)
    elif mode=="ray":
        sig = np.array([-1,1,-1.5,1.5])
        for eps in [0.05,0.1,0.15,0.2,0.25,0.3,0.4,0.5,0.6]:
            read, sT = run(eps*sig)
            print(f"eps={eps}: read={read} s(X)*X={None if sT is None else np.round(100*sT,3)}",flush=True)

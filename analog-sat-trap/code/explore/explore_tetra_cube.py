#!/usr/bin/env python3
"""NUMERICS ONLY (not a proof). Tetrahedron, a(0)=1, s(0) uniform in [-w,w]^4.
Batch RK4 in x = e^{t/8} with b = a/x. Reports: fraction never-read (sign pattern never ++++
at any recorded step), fraction centre-bound (|s| < 1e-2 at x=X)."""
import sys, itertools, numpy as np
EQS = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
# clauses: for each equation (parity 1, sigma_e=+1) the 4 rows c with c_i c_j c_k = +1
ROWS = [c for c in itertools.product([1,-1],repeat=3) if c[0]*c[1]*c[2]==1]
CL = []
for e in EQS:
    for c in ROWS:
        CL.append((e,c))
M = len(CL); N = 4
IDX = np.array([e for e,c in CL]); SG = np.array([c for e,c in CL],dtype=float)
EM = [np.zeros((M,N)) for r in range(3)]
for m in range(M):
    for r in range(3): EM[r][m,IDX[m,r]] = 1.0

def rhs(x, s, b):
    fac = 1 - SG[None,:,:]*s[:,IDX]          # (S,M,3)
    K = fac.prod(axis=2)/8                   # (S,M)
    ds = np.zeros_like(s)
    for r in range(3):
        Kmi = np.prod(np.delete(fac,r,axis=2),axis=2)/8
        contrib = 16*b*SG[None,:,r]*Kmi*K
        ds += contrib @ EM[r]
    db = b*(8*K-1)/x
    return ds, db

def run(s0, X=200.0, hmax=0.02):
    S = s0.shape[0]
    s_all = s0.copy(); b_all = np.ones((S,M)); x = 1.0
    read = np.all(s_all>0,axis=1)
    act = np.nonzero(~read)[0]
    s = s_all[act]; b = b_all[act]
    while x < X:
        if len(act)==0: break
        h = min(hmax, 0.05/ (16*b.max()), X-x)
        k1s,k1b = rhs(x,s,b)
        k2s,k2b = rhs(x+h/2,s+h/2*k1s,b+h/2*k1b)
        k3s,k3b = rhs(x+h/2,s+h/2*k2s,b+h/2*k2b)
        k4s,k4b = rhs(x+h,s+h*k3s,b+h*k3b)
        s = s + h/6*(k1s+2*k2s+2*k3s+k4s); b = b + h/6*(k1b+2*k2b+2*k3b+k4b); x += h
        r_now = np.all(s>0,axis=1)
        if r_now.any():
            read[act[r_now]] = True
            s_all[act] = s; b_all[act] = b
            keep = ~r_now; act = act[keep]; s = s[keep]; b = b[keep]
        if x > 20: hmax = 0.05
    s_all[act] = s; b_all[act] = b
    return s_all, b_all, read

if __name__ == "__main__":
    rng = np.random.default_rng(1)
    for w in [float(a) for a in sys.argv[1:]] or [1.0]:
        s0 = rng.uniform(-w,w,(2000,4))
        s,b,read = run(s0, X=100.0)
        cb = np.all(np.abs(s)<1e-2,axis=1)
        print(f"w={w}: never-read {np.mean(~read):.3f}, centre-bound {np.mean(cb):.3f}, "
              f"never-read&centre {np.mean(~read & cb):.3f}", flush=True)

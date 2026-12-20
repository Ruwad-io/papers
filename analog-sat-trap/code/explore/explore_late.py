#!/usr/bin/env python3
"""NUMERICS ONLY. Late-phase quantities for the tetrahedron along trajectories s(0)=eps*sigma, a=1.
Prints at several x: Z=PD, theta0=minZ/maxZ, omega=q+L^{-1}D relative to maxZ, PGP entries,
the largest theta allowed by (G_theta)."""
import sys, numpy as np
from explore_scan import rhs, EQS, ROWS, CL, M, N, IDX, SG
from scipy.integrate import solve_ivp
def coords(x, z, p):
    s, b = z[:N], z[N:]
    B = np.zeros(4); h = {}
    for e,vs in enumerate(EQS):
        bb = b[4*e:4*e+4]; sg = SG[4*e:4*e+4]
        B[e] = bb.mean()
        for l in range(3): h[(e,vs[l])] = (bb*sg[:,l]).mean()
    H = np.zeros(N); R = np.zeros(N)
    for (e,i),v in h.items(): H[i]+=v; R[i]+=B[e]
    D = s - x*H; q = x*s
    alpha = {k: v - H[k[1]]/3 for k,v in h.items()}
    Nm = np.zeros((N,N))
    for e,vs in enumerate(EQS):
        for l in range(3):
            i,j,k = vs[l],vs[(l+1)%3],vs[(l+2)%3]
            Nm[i,j] += 2*alpha[(e,k)]; Nm[j,i] += 2*alpha[(e,k)]
    L = np.diag(R-2/x) + Nm
    Li = np.linalg.inv(L)
    om = q + Li@D
    G = 0.5*Nm@Li
    P = np.diag(p)
    Gt = P@G@P
    Z = P@D
    return dict(D=D,Z=Z,q=q,om=om,Gt=Gt,N=Nm,B=B,alpha=alpha)
def theta_max(Gt):
    n = Gt.shape[0]; best = np.inf
    for i in range(n):
        for j in range(n):
            if i==j: continue
            neg = sum(max(-Gt[i,l],0) for l in range(n) if l!=j)
            pos = sum(max(Gt[j,l],0) for l in range(n))
            best = min(best, (Gt[i,j]-neg)/pos)
    return best
if __name__=="__main__":
    sig = np.array([-1,1,-1.5,1.5]); p = np.sign(sig)
    for eps in [float(a) for a in sys.argv[1:]]:
        xs = [5,10,20,50,100,1000]
        sol = solve_ivp(rhs,(1.0,xs[-1]),np.concatenate([eps*sig,np.ones(M)]),method='LSODA',rtol=1e-10,atol=1e-13,t_eval=xs,dense_output=False)
        for x,zz in zip(sol.t, sol.y.T):
            c = coords(x,zz,p)
            Z=c['Z']; mZ = Z.max()
            print(f"eps={eps} x={x:6.0f} Z={np.round(Z,4)} th0={Z.min()/mZ:.3f} |om|/maxZ={np.abs(c['om']).max()/mZ:.2e} "
                  f"thmax={theta_max(c['Gt']):.3f} Gt_off_min={np.min(c['Gt'][~np.eye(4,dtype=bool)]):.2e} Gt_diag={np.round(np.diag(c['Gt']),6)} |B-1|={np.abs(c['B']-1).max():.2e}",flush=True)

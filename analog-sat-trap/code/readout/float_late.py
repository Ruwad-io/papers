#!/usr/bin/env python3
"""Floating point (not a proof): integrate the late-phase field (lfield, point intervals) from a state at X1
and report min_{i!=j} p_i p_j N_ij and the min off-diagonal entry of Gt along the way."""
import numpy as np, sys, json
from ia import I
import lfield as LF
from try_orthant import alpha_centre
p = np.array([-1, 1, -1, 1.0])
def F(x, z): 
    r = LF.rhs(I(x), I(z[:, None])); return 0.5*(r.lo[:,0] + r.hi[:,0])
def coop(z, x):
    al = z[8:20]; N = np.zeros((4,4))
    V = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
    for e,tri in enumerate(V):
        for l in range(3):
            i,j,k = tri[l], tri[(l+1)%3], tri[(l+2)%3]
            N[i,j] += 2*al[3*e+(l+2)%3]; N[j,i] += 2*al[3*e+(l+2)%3]
    R = np.array([sum(z[20+e] for e in range(4) if i in V[e]) for i in range(4)])
    Nt = np.diag(p) @ N @ np.diag(p); Gt = 0.5 * Nt @ np.linalg.inv(np.diag(R - 2/x) + Nt)
    off = ~np.eye(4, dtype=bool)
    return Nt[off].min(), Gt[off].min()
a = json.loads(sys.argv[1])
z = np.concatenate([a['cq'], a['cD'], alpha_centre(a['c']), np.ones(4)])
x = a['X1']; 
for target in [4.5, 6, 10, 20, 50, 100, 300]:
    while x < target - 1e-12:
        h = min(0.002 * x, target - x)
        k1 = F(x, z); k2 = F(x + h/2, z + h/2*k1); k3 = F(x + h/2, z + h/2*k2); k4 = F(x + h, z + h*k3)
        z = z + h/6*(k1 + 2*k2 + 2*k3 + k4); x += h
    print(f'x={x:.1f}: min p_ip_jN_ij = {coop(z,x)[0]:.4f}, min offdiag Gt = {coop(z,x)[1]:.5f}, q = {z[0:4].round(4)}, D = {z[4:8].round(4)}')

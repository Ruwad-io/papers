#!/usr/bin/env python3
"""Floating-point exploration (not a proof).  Tetrahedron.  Initial spins in the NON-model orthant
P = (+,-,+,-), weights a_c = B_e + sum_l c_l h_{e,l} with B_e = 1, alpha = 0, and memory D = s - H with
the opposite signs (-,+,-,+), i.e. H_i = s_i - D_i, h_{e,i} = H_i/3.  Does s stay in P up to x = X?
Also: Metzler condition of the slow matrix at the end (p = (-,+,-,+))."""
import numpy as np, sys
from sim import rhs, to_coords, C, EQ_OF, EQS
CALPHA = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
PP = np.array([-1, 1, -1, 1.0])   # p = memory signs
def weights_from(s, D):
    """B_e = 1, h_{e,l} = alpha_{e,l} + H_l/3, alpha_{e,k} = c (p_i p_j + 1/3) for e = {i,j,k}."""
    H = s - D
    n = s.shape[0]; a = np.ones((n, 16))
    for m in range(16):
        e = EQ_OF[m]; tri = EQS[e]
        tot = 0.0
        for k in tri:
            i, j = [v for v in tri if v != k]
            alpha = CALPHA * (PP[i] * PP[j] + 1.0/3.0)
            tot = tot + C[m, k] * (alpha + H[:, k] / 3.0)
        a[:, m] = 1.0 + tot
    return a
rng = np.random.default_rng(11)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
lo_s, hi_s, lo_D, hi_D = [float(v) for v in sys.argv[2:6]] if len(sys.argv) > 5 else (0.05, 0.6, 0.05, 0.6)
P = np.array([1, -1, 1, -1.0])
s0 = P * (lo_s + (hi_s - lo_s) * rng.random((n, 4)))
D0 = -P * (lo_D + (hi_D - lo_D) * rng.random((n, 4)))
a0 = weights_from(s0, D0)
print('min weight', a0.min(), 'max weight', a0.max())
s, a = s0.copy(), a0.copy(); dt = 0.01; T = 8*np.log(40.0); t = 0
left = np.zeros(n, bool); read = np.zeros(n, bool)
while t < T:
    k1 = rhs(s, a); k2 = rhs(s + 0.5*dt*k1[0], a + 0.5*dt*k1[1]); k3 = rhs(s + 0.5*dt*k2[0], a + 0.5*dt*k2[1]); k4 = rhs(s + dt*k3[0], a + dt*k3[1])
    s = s + dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); a = a + dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); t += dt
    left |= np.any(np.sign(s) != P, axis=1); read |= np.all(s > 0, axis=1)
x = np.exp(t/8)
D, B, al, H = to_coords(x, s, a)
print(f'fraction leaving the orthant P before x=40: {left.mean():.4f}; reading: {read.mean():.4f}')
# Metzler check of Gt = 1/2 Nt Lt^{-1}, p = -P
p = -P; bad = 0
for b in range(n):
    N = np.zeros((4,4))
    for e, tri in enumerate(EQS):
        for (i, j) in [(tri[0],tri[1]),(tri[0],tri[2]),(tri[1],tri[2])]:
            k = [v for v in tri if v not in (i,j)][0]
            N[i,j] += 2*al[b, e, k]; N[j,i] += 2*al[b, e, k]
    R = np.array([B[b, [e for e in range(4) if i in EQS[e]]].sum() for i in range(4)])
    Lam = np.diag(R - 2/x); Nt = np.diag(p) @ N @ np.diag(p); Gt = 0.5 * Nt @ np.linalg.inv(Lam + Nt)
    off = Gt[~np.eye(4, dtype=bool)]
    bad += off.min() <= 0
print(f'fraction with Gt NOT strictly Metzler at x=40: {bad/n:.4f}')
print('D at x=40 range', D.min(0).round(3), D.max(0).round(3), ' |alpha| max', np.abs(al).max().round(4))

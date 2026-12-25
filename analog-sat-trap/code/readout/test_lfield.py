#!/usr/bin/env python3
"""Checks for lfield.py.  [1] sympy: ft = f + 2 sg (s_j h_k + s_k h_j) and rho = f - g + sg (s_j h_k + s_k h_j)
with f, g as in addendum 2, Lemma 2.1, for sg = +1 and -1.  [2] floating point: the field of lfield.py at
points of a float trajectory of the ORIGINAL ODE (s,a) agrees with central differences of the
trajectory mapped to (q, D, alpha, B) (relative error reported)."""
import sympy as sp, numpy as np
from ia import I
import lfield as LF
from sim import rhs as ode_rhs, to_coords, C, EQ_OF
si, sj, sk, hi, hj, hk, Bv = sp.symbols('s_i s_j s_k h_i h_j h_k B')
ok = True
for sg in (1, -1):
    Pi = (1 + sj**2) * (1 + sk**2)
    f = ((Pi - 1) * (hi - si * Bv) - 2 * sg * sj * (1 + sk**2) * hk - 2 * sg * sk * (1 + sj**2) * hj + 4 * sg * sj * sk * Bv
         + 2 * si * sj * (1 + sk**2) * hj + 2 * si * sk * (1 + sj**2) * hk - 4 * sg * si * sj * sk * hi)
    g = -sg * (sj * hk + sk * hj) + sg * Bv * sj * sk + si * (sj * hj + sk * hk) - sg * si * sj * sk * hi
    common = (Pi - 1) * (hi - si * Bv) - 2 * sg * (sj * sk**2 * hk + sk * sj**2 * hj)
    ft = common + 4 * sg * sj * sk * Bv + 2 * si * sj * (1 + sk**2) * hj + 2 * si * sk * (1 + sj**2) * hk - 4 * sg * si * sj * sk * hi
    rho = common + 3 * sg * sj * sk * Bv + si * sj * (1 + 2 * sk**2) * hj + si * sk * (1 + 2 * sj**2) * hk - 3 * sg * si * sj * sk * hi
    r1 = sp.expand(ft - (f + 2 * sg * (sj * hk + sk * hj)))
    r2 = sp.expand(rho - (f - g + sg * (sj * hk + sk * hj)))
    print(f'[1] sigma={sg}: ft residual {r1}, rho residual {r2}')
    ok &= (r1 == 0 and r2 == 0)
# [2]
rng = np.random.default_rng(3)
s = np.array([[-0.3, 0.35, -0.5, 0.45]]); a = np.ones((1, 16)) * (1 + 0.05 * rng.standard_normal((1, 16)))
dt = 1e-3; t = 0.0
def stepRK(s, a, dt):
    k1 = ode_rhs(s, a); k2 = ode_rhs(s + 0.5*dt*k1[0], a + 0.5*dt*k1[1]); k3 = ode_rhs(s + 0.5*dt*k2[0], a + 0.5*dt*k2[1]); k4 = ode_rhs(s + dt*k3[0], a + dt*k3[1])
    return s + dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]), a + dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
def state(t, s, a):
    x = np.exp(t / 8); D, B, al, H = to_coords(x, s, a)
    alv = np.array([al[0, e, LF.V[e, l]] for e in range(4) for l in range(3)])
    return x, np.concatenate([x * s[0], D[0], alv, B[0]])
maxrel = 0
for T in [0.5, 3.0, 6.0, 12.0, 20.0]:
    while t < T - 1e-12:
        s, a = stepRK(s, a, dt); t += dt
    sm, am = s, a
    x0, z0 = state(t, s, a)
    sp1, ap1 = stepRK(s, a, dt); sm1, am1 = stepRK(s, a, -dt)
    xp, zp = state(t + dt, sp1, ap1); xm, zm = state(t - dt, sm1, am1)
    fd = (zp - zm) / (xp - xm)
    F = LF.rhs(I(x0), I(z0[:, None]))
    mid = 0.5 * (F.lo[:, 0] + F.hi[:, 0])
    rel = np.max(np.abs(mid - fd)) / np.max(np.abs(fd))
    print(f'[2] t={t:.1f} x={x0:.3f}: max |field - finite difference| / max|fd| = {rel:.2e}')
    maxrel = max(maxrel, rel)
print('ALL OK' if ok and maxrel < 1e-5 else 'CHECK FAILED')

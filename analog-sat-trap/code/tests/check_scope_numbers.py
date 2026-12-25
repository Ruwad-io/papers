#!/usr/bin/env python3
"""Numbers quoted in the paper about the SCOPE of the tetrahedron theorem (not used in any proof).

[S1] Size of the open set U of the tetrahedron theorem (exact rationals): U lies in the open
     orthant (-,+,-,+) and in |s_i| < M_Sigma * eps0, where the proof gives
     eps0 <= eps_3 / M_Sigma, eps_3 = 1/(2e6 * 3), M_Sigma = 31/20.  Upper bounds for eps0,
     for sup|s_i| on U, for Leb(U) and for Leb(U)/Leb([-1,1]^4).
[S2] Sharpness of the certified constants of (T1)-(T3) on the box |sigma - sigma*| <= 1/20:
     g0 (minimum gap between consecutive T_i) and nu0 (minimum of N'_ij), evaluated exactly at the
     16 vertices and in floating point on a grid of 21^4 points (a NUMERICAL value, not a bound);
     the hypotheses on the larger boxes of radius 1/5 and 1/4, checked in floating point at the
     vertices and at 1e5 random points (NOT a proof); and the interval certificate of
     certify_tetra.py on these boxes (it fails there: interval arithmetic over-estimates).
[S3] The scalar constants for r = 3 by high-precision (mpmath, 30 digits; NOT interval) evaluation
     of the closed form psi(x) = 1/x - r e^{-rx} (Ei(rx) - Ei(r)) and numerical quadrature:
     x_3, phi'(x_3), chi_3(x_3), c_3, I_3 (to compare with the rigorous enclosures of
     interval_scalars.py).
[S4] The size of X0 forced by condition (ii) of the late-phase proposition for the tetrahedron:
     2 r 137000 M_Sigma^2 X0^{-1/2} <= I_3 nu0 / 4, with nu0 = 271/300 and I_3 from [S3].
"""
import itertools
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from mpmath import mp, mpf, exp, ei, quad, findroot, odefun, log

import certify_tetra as ct

# [S1]
eps3 = Fr(1, 2 * 10 ** 6 * 3)
M = Fr(31, 20)
eps0_max = eps3 / M
smax = M * eps0_max
leb = smax ** 4
print("[S1] eps0 <= eps_3/M_Sigma = %s = %.4e" % (eps0_max, float(eps0_max)))
print("[S1] on U: |s_i| < M_Sigma*eps0 <= eps_3 = %.4e" % float(smax))
print("[S1] U in one open orthant, so Leb(U) < eps_3^4 = %.4e" % float(leb))
print("[S1] fraction of [-1,1]^4: < %.4e" % float(leb / 16))

# [S2]
star = [Fr(-1), Fr(1), Fr(-3, 2), Fr(3, 2)]


def exact_point(sig):
    p, W, T, Np = ct.data([(s, s) for s in sig])
    Ts = sorted(t[0] for t in T)
    return min(Ts[a + 1] - Ts[a] for a in range(3)), min(v[0] for v in Np.values())


rad = Fr(1, 20)
verts = [exact_point([s + d for s, d in zip(star, ds)]) for ds in itertools.product([-rad, rad], repeat=4)]
print("[S2] at the 16 vertices (exact): min gap = %s, min N' = %s" % (min(v[0] for v in verts), min(v[1] for v in verts)))


def float_point(sig):
    EQS = ct.EQS
    W = np.zeros(4)
    for e, se in EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            W[i] += se * sig[j] * sig[k]
    T = W / sig
    p = np.sign(sig)
    Np = {}
    for e, se in EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            key = (min(i, j), max(i, j))
            Np[key] = Np.get(key, 0.0) + p[i] * p[j] * (sig[i] * sig[j] - se * W[k] / ct.R)
    Ts = np.sort(T)
    return np.min(np.diff(Ts)), min(Np.values())


grid = np.linspace(-0.05, 0.05, 21)
gmin, nmin = np.inf, np.inf
st = np.array([float(s) for s in star])
for d in itertools.product(grid, repeat=4):
    g, n = float_point(st + np.array(d))
    gmin, nmin = min(gmin, g), min(nmin, n)
print("[S2] on a 21^4 grid of the box (floating point): min gap = %.6f, min N' = %.6f" % (gmin, nmin))
print("[S2] certified lower bounds used in the paper: g0 = 844/1015 = %.6f, nu0 = 271/300 = %.6f"
      % (844 / 1015, 271 / 300))


def chain_and_order(sig):
    W = np.zeros(4)
    for e, se in ct.EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            W[i] += se * sig[j] * sig[k]
    order = tuple(int(i) for i in np.argsort(W / sig))
    cur = [int(v) for v in np.sign(sig)]
    pats = [tuple(cur)]
    for i in order:
        cur[i] = -cur[i]
        pats.append(tuple(cur))
    return order, not any(ct.is_model(q) for q in pats)


rng = np.random.default_rng(0)
for rad in (0.2, 0.25):
    pts = [st + rad * np.array(d) for d in itertools.product([-1, 1], repeat=4)]
    pts += [st + rad * rng.uniform(-1, 1, 4) for _ in range(100000)]
    g = min(float_point(p)[0] for p in pts)
    n = min(float_point(p)[1] for p in pts)
    co = [chain_and_order(p) for p in pts]
    print("[S2] box of radius %s, vertices + 1e5 random points (floating point, NOT a proof): "
          "min gap = %.4f, min N' = %.4f, flip orders met = %s, chain avoids the model: %s"
          % (rad, g, n, sorted(set(c[0] for c in co)), all(c[1] for c in co)))
for rad in (Fr(1, 5), Fr(1, 4)):
    box = [(s - rad, s + rad) for s in star]
    ok = ct.check(box, verbose=False)
    print("[S2] the interval certificate of certify_tetra.py on the box of radius %s: %s" % (rad, "passes" if ok else "does not pass (expected: interval over-estimation; not used anywhere)"))

# [S3]
mp.dps = 30
r = 3


def psi(x):
    return 1 / x - r * exp(-r * x) * (ei(r * x) - ei(r))


x3 = findroot(psi, mpf("1.63"))
phi = lambda x: x * psi(x)
hb = lambda x: (psi(x) - 1 / x) / r
dphi3 = r * hb(x3)
# delta' = u1 - u2 = 3 phi^2 - 2 phi hbar ; chi' = -(r - 1/x) chi - delta/x + 4 phi (phi - hbar)
sol = odefun(lambda x, y: [3 * phi(x) ** 2 - 2 * phi(x) * hb(x),
                           -(r - 1 / x) * y[1] - y[0] / x + 4 * phi(x) * (phi(x) - hb(x))], 1, [0, 0])
chi3 = sol(x3)[1]
I3 = quad(lambda x: phi(x) * (phi(x) - 2 * hb(x)) / x, [1, 2, 5, 20, mp.inf])
c3 = -chi3 / dphi3
print("[S3] x_3 = %s, phi'(x_3) = %s, chi_3(x_3) = %s, c_3 = %s, I_3 = %s"
      % (mp.nstr(x3, 10), mp.nstr(dphi3, 10), mp.nstr(chi3, 10), mp.nstr(c3, 10), mp.nstr(I3, 10)))

# [S4]
nu0 = mpf(271) / 300
for lab, Ival in (("I_3 (value of [S3])", I3), ("I_3 >= 0.1435 (rigorous lower end)", mpf("0.1435"))):
    X0 = (8 * r * 137000 * (mpf(31) / 20) ** 2 / (Ival * nu0)) ** 2
    print("[S4] with %s: condition (ii) needs X0 >= %s, i.e. t = 8 log X0 >= %s"
          % (lab, mp.nstr(X0, 4), mp.nstr(8 * log(X0), 4)))

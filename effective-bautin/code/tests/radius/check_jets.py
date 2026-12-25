"""Numerical (non-rigorous) cross-check of the exact pipeline (exact.py): for random
normalised parameters, the displacement D_0(r) computed by a 60-digit Taylor integrator
(K's hp_flow.py) is compared with the exact jet  sum_i g_i alpha_i r^{2i} f_i^{jet}(r).
The residual must be O(r^{2+k+1}): residual / r^{k+3} should be ~ constant in r.
Also checks rho(pi; r) against its exact jet."""
import sys, pickle, random
sys.path.insert(0, '..')
import mpmath as mp
from hp_flow import Field
k = int(sys.argv[1]) if len(sys.argv) > 1 else 8
ex = pickle.load(open(f"exact_{k}.pkl", "rb"))
mp.mp.dps = 70
ALPHA = {1: -2, 2: mp.mpf(-2) / 3, 3: mp.mpf(-5) / 4}

def evalpoly(dd, vals):
    s = mp.mpf(0)
    for ex_, (p, q) in dd.items():
        t = mp.mpf(p) / q
        for v, e in zip(vals + [mp.pi], ex_):
            t *= v ** e
        s += t
    return s

def lyapunov_H(A, b, C, Nh):
    """numerical H_j coefficients (dict l -> complex) for j <= Nh"""
    Ab, Cb = mp.conj(A), mp.conj(C)
    zdot = {2: A, 1: b, 0: C}; wdot = {0: Ab, 1: b, 2: Cb}
    H = {2: {1: mp.mpc(1)}}
    for j in range(2, Nh):
        Q = {}
        for l in range(j + 2):
            acc = mp.mpc(0)
            for kk in range(3):
                lp = l + 1 - kk
                if lp in H[j] and lp > 0: acc += lp * zdot[kk] * H[j][lp]
                lp = l - kk
                if lp in H[j] and j - lp > 0: acc += (j - lp) * wdot[kk] * H[j][lp]
            Q[l] = acc
        H[j + 1] = {l: -x / (1j * (2 * l - j - 1)) for l, x in Q.items() if 2 * l != j + 1}
    return H

random.seed(1)
for trial in range(3):
    a = mp.mpf(random.uniform(-2, 2)); b = mp.mpf(random.uniform(-1, 1)); c = mp.mpf(random.uniform(-1, 1))
    d = mp.mpf(random.uniform(-.5, .5)); e = mp.mpf(random.uniform(-.5, .5))
    vals = [a, b, c, d, e]
    A = mp.mpc(a, c); C = mp.mpc(d, e)
    g = {1: b * c, 2: b * e * (2 * a + b) * (a - 2 * b), 3: b ** 2 * e * (2 * a + b) * (b * b - d * d - e * e)}
    Nh = 24
    H = lyapunov_H(A, b, C, Nh)
    def h(x):
        s = mp.mpf(0)
        for j in range(2, Nh + 1):
            s += mp.re(sum(H[j].values()) * (-x) ** j)
        return s
    F = Field(0, A, b, C, dps=70, order=50, h=0.1)
    print(f"trial {trial}: params", [mp.nstr(v, 4) for v in vals])
    prev = None
    for r in (mp.mpf('2e-3'), mp.mpf('1e-3')):
        xp, xm = F.half_turn(r, 1), F.half_turn(r, -1)
        D = (h(xp) - h(xm)) / (2 * mp.pi * r ** 2)
        jet = mp.mpf(0)
        for i in (1, 2, 3):
            fj = sum(evalpoly(ex["f"][i][j], vals) * r ** j for j in range(k + 1))
            jet += g[i] * ALPHA[i] * r ** (2 * i) * fj
        res = D - jet
        # rho(pi) check
        rp = sum(evalpoly(ex["rho_pi"][j], vals) * r ** j for j in range(k + 1))
        print(f"   r={mp.nstr(r,3)}  D={mp.nstr(D,12)}  (D-jet)/r^{k+3} = {mp.nstr(res / r ** (k + 3), 6)}"
              f"   (xp/r - rho_pi^jet)/r^{k+1} = {mp.nstr((xp / r - rp) / r ** (k + 1), 6)}")

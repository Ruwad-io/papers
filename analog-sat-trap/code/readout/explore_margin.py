#!/usr/bin/env python3
"""Floating-point exploration (not a proof).  Tetrahedron, a(0)=1.  For initial spins in the orthant
(-,+,-,+) compute the read margin  m = min_{0<=t<=T} max_i(-s_i(t))  (m>0: never read on [0,T]),
and the final sign vector.  Output: explore_margin_output.txt and explore_margin.npz."""
import numpy as np, sys
from sim import rhs
def margins(s0, T, dt=0.01):
    n = s0.shape[0]
    s, a = s0.copy(), np.ones((n,16))
    m = np.max(-s, axis=1)
    tmin = np.zeros(n)
    t = 0.0
    for _ in range(int(round(T/dt))):
        k1 = rhs(s, a); k2 = rhs(s + 0.5*dt*k1[0], a + 0.5*dt*k1[1])
        k3 = rhs(s + 0.5*dt*k2[0], a + 0.5*dt*k2[1]); k4 = rhs(s + dt*k3[0], a + dt*k3[1])
        s = s + dt/6*(k1[0] + 2*k2[0] + 2*k3[0] + k4[0]); a = a + dt/6*(k1[1] + 2*k2[1] + 2*k3[1] + k4[1])
        t += dt
        mm = np.max(-s, axis=1)
        upd = mm < m
        m[upd] = mm[upd]; tmin[upd] = t
    return m, tmin, s, a
if __name__ == '__main__':
    rng = np.random.default_rng(7)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    sg = np.array([-1, 1, -1, 1.0])
    s0 = sg * rng.random((n, 4))
    T = 8*np.log(40.0)
    m, tmin, s, a = margins(s0, T)
    np.savez('explore_margin.npz', s0=s0, m=m, tmin=tmin, sT=s)
    with open('explore_margin_output.txt', 'w') as fo:
        print(f'n={n}, a(0)=1, s(0) uniform in the orthant (-,+,-,+), horizon x=40', file=fo)
        print('fraction never read (m>0):', np.mean(m > 0), file=fo)
        for thr in [0.0, 0.005, 0.01, 0.02, 0.05]:
            print(f'fraction with m > {thr}:', np.mean(m > thr), file=fo)
        from collections import Counter
        fin = Counter(tuple(np.sign(si).astype(int)) for si in s[m > 0])
        print('final sign vectors among never-read:', fin.most_common(8), file=fo)
    print(open('explore_margin_output.txt').read())

#!/usr/bin/env python3
"""Floating-point exploration (not a proof): look for initial spins in the box of Observation 1.3
of addendum 2, (-0.4,0.4,-0.6,0.6)+-0.3, a(0)=1, whose trajectory reads the model (all s_i>0).
Re-check candidates with scipy solve_ivp (rtol 1e-12)."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from sim import run, rhs
rng = np.random.default_rng(1)
n = 300
c = np.array([-0.4, 0.4, -0.6, 0.6]); r = 0.3
s0 = c + r * (2 * rng.random((n, 4)) - 1)
out = run(s0, np.ones((n,16)), T=8*np.log(40.0), dt=0.01)
idx = np.where(out['read'])[0]
print('reading candidates:', idx, s0[idx], out['first_read'][idx])
def f(t, y):
    s = y[None, :4]; a = y[None, 4:]
    ds, da = rhs(s, a)
    return np.concatenate([ds[0], da[0]])
for i in idx:
    y0 = np.concatenate([s0[i], np.ones(16)])
    ev = lambda t, y: min(y[:4])
    sol = solve_ivp(f, (0, 8*np.log(100)), y0, rtol=1e-12, atol=1e-14, dense_output=True, max_step=0.01)
    ts = sol.t; S = sol.y[:4]
    pos = np.all(S > 0, axis=0)
    print('point', i, 's0=', s0[i], ' read (solve_ivp):', pos.any(), ' times', ts[pos][:3], '...', ts[pos][-3:] if pos.any() else '')
    print('   final s', S[:, -1], ' min over time of max-negative margin', (S.min(axis=0)).max())

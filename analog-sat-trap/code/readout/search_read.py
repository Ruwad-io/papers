#!/usr/bin/env python3
"""Floating-point search (not a proof): points of the box (-0.4,0.4,-0.6,0.6)+-0.3 (a(0)=1) with the
largest reading margin  r = max_{t} min_i s_i(t)  (r > 0: the model is read)."""
import numpy as np
from sim import rhs
def read_margin(s0, T=8.0, dt=0.005):
    n = s0.shape[0]; s, a = s0.copy(), np.ones((n,16)); best = np.full(n, -np.inf); tb = np.zeros(n); t = 0
    while t < T:
        k1 = rhs(s, a); k2 = rhs(s + 0.5*dt*k1[0], a + 0.5*dt*k1[1]); k3 = rhs(s + 0.5*dt*k2[0], a + 0.5*dt*k2[1]); k4 = rhs(s + dt*k3[0], a + dt*k3[1])
        s = s + dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); a = a + dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); t += dt
        m = s.min(axis=1); u = m > best; best[u] = m[u]; tb[u] = t
    return best, tb
rng = np.random.default_rng(5)
c = np.array([-0.4, 0.4, -0.6, 0.6]); r = 0.3
lo, hi = c - r, c + r
s0 = lo + (hi - lo) * rng.random((6000, 4))
m, tb = read_margin(s0)
print('fraction reading before t=8 (x=2.72):', np.mean(m > 0))
order = np.argsort(-m)[:5]
for k in order: print('candidate', s0[k].round(4), 'margin', m[k].round(5), 't', tb[k].round(3))
# local refinement around the best: coordinate search
x = s0[order[0]].copy(); best = m[order[0]]
step = 0.02
for it in range(40):
    cand = x + step * rng.standard_normal((64, 4)); cand = np.clip(cand, lo, hi)
    mm, _ = read_margin(cand)
    k = np.argmax(mm)
    if mm[k] > best: best, x = mm[k], cand[k]
    else: step *= 0.7
print('refined point', repr(x), 'margin', best)
np.save('read_point.npy', x)

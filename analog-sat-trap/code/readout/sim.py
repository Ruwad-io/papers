#!/usr/bin/env python3
"""Floating-point exploration (NOT part of any proof).  Tetrahedron: 4 spins, 16 clauses.
ODE in original variables: ds/dt = -grad_s sum_c a_c K_c^2, da_c/dt = a_c K_c."""
import numpy as np
EQS = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
ROWS = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
# clause matrix C (16 x 4), entries in {0,+1,-1}
C = np.zeros((16,4)); EQ_OF = np.zeros(16, int)
m = 0
for e, tri in enumerate(EQS):
    for row in ROWS:
        for l, v in enumerate(tri):
            C[m, v] = row[l]
        EQ_OF[m] = e; m += 1
MASK = (C != 0)

def K_and_partials(s):
    """s: (nb,4). Returns K (nb,16) and factors P[m,i] = prod_{l in clause, l != i}(1 - c_l s_l) (nb,16,4)."""
    f = 1.0 - C[None, :, :] * s[:, None, :]          # (nb,16,4); =1 where C=0
    K = np.prod(f, axis=2) / 8.0
    # product excluding i
    P = np.empty_like(f)
    for i in range(4):
        idx = [j for j in range(4) if j != i]
        P[:, :, i] = np.prod(f[:, :, idx], axis=2)
    return K, P

def rhs(s, a):
    K, P = K_and_partials(s)
    # dV/ds_i = sum_m a_m 2 K_m dK_m/ds_i, dK/ds_i = -(c_i/8) P_i
    ds = (2.0 / 8.0) * np.einsum('bm,bm,mi,bmi->bi', a, K, C, P)
    da = a * K
    return ds, da

def to_coords(x, s, a):
    """paper coordinates at time x: D_i = s_i - x H_i, H_i = sum_{e ni i} <b c_i>_e, b = a/x;
    B_e = <b>_e; h_{e,i} = <b c_i>_e; alpha_{e,i} = h_{e,i} - H_i/3."""
    b = a / x
    B = np.stack([b[:, EQ_OF == e].mean(axis=1) for e in range(4)], axis=1)
    h = np.zeros((s.shape[0], 4, 4))   # h[b, e, i] (0 if i not in e)
    for e in range(4):
        sel = EQ_OF == e
        h[:, e, :] = (b[:, sel][:, :, None] * C[sel][None, :, :]).mean(axis=1)
    H = h.sum(axis=1)
    D = s - x * H
    al = h - (H[:, None, :] / 3.0) * (np.abs(C[::4]).astype(bool)[None, :, :] if False else 1.0)
    inc = np.array([[1.0 if i in EQS[e] else 0.0 for i in range(4)] for e in range(4)])
    al = (h - H[:, None, :] / 3.0) * inc[None]
    return D, B, al, H

def run(s0, a0, T, dt=0.005, record_x=(2,3,5,10,20,40), log=False):
    s, a = s0.copy(), a0.copy()
    nb = s.shape[0]
    read = np.zeros(nb, bool)
    first_read = np.full(nb, np.inf)
    flips = [[] for _ in range(nb)]
    sgn = np.sign(s)
    rec = {}
    t = 0.0
    xs = sorted(record_x)
    k = 0
    nsteps = int(round(T / dt))
    for n in range(nsteps):
        k1 = rhs(s, a); k2 = rhs(s + 0.5*dt*k1[0], a + 0.5*dt*k1[1])
        k3 = rhs(s + 0.5*dt*k2[0], a + 0.5*dt*k2[1]); k4 = rhs(s + dt*k3[0], a + dt*k3[1])
        s = s + dt/6*(k1[0] + 2*k2[0] + 2*k3[0] + k4[0])
        a = a + dt/6*(k1[1] + 2*k2[1] + 2*k3[1] + k4[1])
        t += dt
        r = np.all(s > 0, axis=1)
        newr = r & ~read
        first_read[newr] = t
        read |= r
        sg = np.sign(s)
        ch = np.argwhere(sg != sgn)
        for b_, i in ch:
            flips[b_].append((round(t, 3), int(i)))
        sgn = sg
        x = np.exp(t / 8)
        while k < len(xs) and x >= xs[k]:
            rec[xs[k]] = (x, s.copy(), a.copy())
            k += 1
    return dict(s=s, a=a, read=read, first_read=first_read, flips=flips, rec=rec, t=t)

if __name__ == '__main__':
    import sys
    rng = np.random.default_rng(1)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    c = np.array([-0.4, 0.4, -0.6, 0.6]); r = 0.3
    s0 = c + r * (2 * rng.random((n, 4)) - 1)
    a0 = np.ones((n, 16))
    out = run(s0, a0, T=8*np.log(40.0), dt=0.01)
    print('read fraction', out['read'].mean())
    from collections import Counter
    orders = Counter(tuple(i for _, i in fl) for fl in out['flips'])
    print('flip orders (spin indices 0..3):')
    for o, cnt in orders.most_common(20):
        print(cnt, o)
    for X, (x, s, a) in sorted(out['rec'].items()):
        D, B, al, H = to_coords(x, s, a)
        print(f'x={x:.2f}: s range', np.round(s.min(0),4), np.round(s.max(0),4))
        print('   D range', np.round(D.min(0),4), np.round(D.max(0),4))
        print('   B range', np.round(B.min(0),4), np.round(B.max(0),4))
        alf = al.reshape(n, -1)[:, (np.abs(al).reshape(n,-1).max(0) > 0)]
        print('   |alpha| max', np.round(np.abs(al).max(), 4), ' q=x s range', np.round((x*s).min(0),4), np.round((x*s).max(0),4))

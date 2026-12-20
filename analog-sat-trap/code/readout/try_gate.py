#!/usr/bin/env python3
"""Exploration: run a funnel from X1 and try the strict late gate at several X0 along the way,
also after splitting the D-box into k^4 pieces."""
import numpy as np, sys, json, time, itertools
from ia import I
import funnel as FN, lfield as LF
from try_funnel3 import mkbox, sched
from try_orthant import alpha_centre
from late_strict import check as late_check
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
def gate(Z, X0, b=0, k=1, verbose=False):
    q = I(Z.lo[0:4,b], Z.hi[0:4,b]); s = q / I(X0)
    al = I(Z.lo[8:20,b], Z.hi[8:20,b]); B = I(Z.lo[20:24,b], Z.hi[20:24,b])
    if not np.all(np.sign(s.lo) == np.sign(s.hi)): return False, 'sign', None
    p = -np.sign(s.lo)
    Dlo, Dhi = Z.lo[4:8,b], Z.hi[4:8,b]
    edges = [np.linspace(Dlo[i], Dhi[i], k+1) for i in range(4)]
    worst = None
    for idx in itertools.product(range(k), repeat=4):
        lo = np.array([edges[i][idx[i]] for i in range(4)]); hi = np.array([edges[i][idx[i]+1] for i in range(4)])
        lo = np.where(np.array(idx) == 0, Dlo, np.nextafter(lo, -np.inf)); hi = np.where(np.array(idx) == k-1, Dhi, np.nextafter(hi, np.inf))
        out = late_check(EQS, 4, X0, s, I(lo, hi), al, B, p)
        if not out['ok']:
            return False, out.get('why'), out
        m = min(out['margins'])
        worst = m if worst is None else min(worst, m)
    return True, worst, out
if __name__ == '__main__':
    a = json.loads(sys.argv[1])
    Z = mkbox(np.array(a['cq']), a['rq'], np.array(a['cD']), a['rD'], alpha_centre(a['c']), a['ral'], np.ones(4), a['rB'])
    xs = sched(a['X1'], a['X0'], a.get('hrel', 0.01), a.get('hmax', 0.1))
    checks = set(a.get('checks', []))
    for n in range(len(xs)-1):
        ok, Z, Y = FN.step(xs[n], xs[n+1]-xs[n], Z, field=LF.rhs)
        if not ok[0]: print('funnel died at', xs[n]); break
        x = xs[n+1]
        for c in list(checks):
            if x >= c:
                checks.discard(c)
                w = Z.hi - Z.lo
                for k in a.get('ks', [1]):
                    t0 = time.time(); res = gate(Z, x, k=k)
                    print(f'x={x:.2f} widths q {w[0:4].max():.3f} D {w[4:8].max():.3f} al {w[8:20].max():.4f}: gate k={k}: {res[0]} {res[1]} ({time.time()-t0:.1f}s)', flush=True)

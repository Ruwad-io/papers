#!/usr/bin/env python3
"""Exploration: funnel in late-phase coordinates (q,D,alpha,B) from X1 to X0, then strict late check."""
import numpy as np, sys, time, json
from ia import I
import funnel as FN, lfield as LF
from late_strict import check as late_check
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
def mkbox(cq, rq, cD, rD, cal, ral, cB, rB):
    c = np.concatenate([cq, cD, cal, cB]); r = np.concatenate([np.broadcast_to(rq,4), np.broadcast_to(rD,4), np.broadcast_to(ral,12), np.broadcast_to(rB,4)])
    return I((I(c) - I(r)).lo[:, None], (I(c) + I(r)).hi[:, None])
def sched(X1, X0, hrel=0.02, hmax=0.1):
    xs = [X1]; x = X1
    while x < X0:
        h = min(x * hrel, hmax)
        x = float(np.float32(x + h)) if x + h < X0 else X0
        xs.append(x)
    return xs
def run(Z, X1, X0, hrel=0.02, verbose=True):
    xs = sched(X1, X0, hrel); nb = Z.lo.shape[1]
    alive = np.ones(nb, bool); noread = np.ones(nb, bool)
    for n in range(len(xs)-1):
        h = xs[n+1] - xs[n]; assert xs[n] + h == xs[n+1]
        ok, Z, Y = FN.step(xs[n], h, Z, field=LF.rhs)
        alive &= ok; noread &= np.any(Y.hi[0:4] <= 0, axis=0)
        if verbose and (n % 20 == 0):
            w = Z.hi - Z.lo
            print(f"x={xs[n+1]:.2f} ok {alive.sum()} nr {noread.sum()} w q {w[0:4].max():.2e} D {w[4:8].max():.2e} al {w[8:20].max():.2e} B {w[20:24].max():.2e}", flush=True)
        if not alive.any(): break
    return alive, noread, Z
def late(Z, X0, b=0):
    q = I(Z.lo[0:4,b], Z.hi[0:4,b]); s = q / I(X0)
    D = I(Z.lo[4:8,b], Z.hi[4:8,b]); al = I(Z.lo[8:20,b], Z.hi[8:20,b]); B = I(Z.lo[20:24,b], Z.hi[20:24,b])
    if not np.all(np.sign(s.lo) == np.sign(s.hi)): return {'ok': False, 'why': 'sign of s not fixed'}
    p = -np.sign(s.lo)
    return late_check(EQS, 4, X0, s, D, al, B, p)
if __name__ == '__main__':
    a = json.loads(sys.argv[1])
    Z = mkbox(np.array(a['cq']), a['rq'], np.array(a['cD']), a['rD'], np.array(a.get('cal', [0]*12)), a['ral'], np.array(a.get('cB',[1.0]*4)), a['rB'])
    t0 = time.time(); alive, noread, Z = run(Z, a['X1'], a['X0'], a.get('hrel', 0.02))
    print('alive', alive, 'noread', noread, round(time.time()-t0,2), 's')
    if alive[0]:
        out = late(Z, a['X0'])
        print('late ok', out['ok'], out.get('why'), {k: out.get(k) for k in ['kappa','dhat','numax','Mhat0','lam']}, 'margins', out.get('margins'))

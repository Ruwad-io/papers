#!/usr/bin/env python3
"""Exploration: moving-box funnel from x=X1 for a box of states already in the final orthant."""
import numpy as np, sys, time
from ia import I
import funnel as FN
from late_strict import check as late_check
def box(cs, rs, cD, rD, ral, rB, cB=1.0):
    lo = np.zeros((24,1)); hi = np.zeros((24,1))
    lo[0:4,0] = (I(np.array(cs)) - I(rs)).lo; hi[0:4,0] = (I(np.array(cs)) + I(rs)).hi
    lo[4:8,0] = (I(np.array(cD)) - I(rD)).lo; hi[4:8,0] = (I(np.array(cD)) + I(rD)).hi
    lo[8:20,0] = -ral; hi[8:20,0] = ral
    lo[20:24,0] = cB - rB; hi[20:24,0] = cB + rB
    return I(lo, hi)
def run_from(Z, X1, X0, verbose=True):
    xs = [X1]; x = X1
    while x < X0:
        h = 0.01 if x < 1.5 else (0.02 if x < 3 else (0.05 if x < 10 else 0.25))
        x = min(round(x + h, 6), X0); xs.append(x)
    nb = Z.lo.shape[1]; alive = np.ones(nb, bool); noread = np.ones(nb, bool)
    for n in range(len(xs)-1):
        ok, Z, Y = FN.step(xs[n], xs[n+1]-xs[n], Z)
        alive &= ok; noread &= np.any(Y.hi[0:4] <= 0, axis=0)
        if verbose and n % 25 == 0:
            w = Z.hi - Z.lo
            print(f"x={xs[n+1]:.2f} ok {alive.sum()} nr {noread.sum()} w s {w[0:4].max():.2e} D {w[4:8].max():.2e} al {w[8:20].max():.2e} B {w[20:24].max():.2e} s {Z.lo[0:4,0].round(4)} {Z.hi[0:4,0].round(4)}", flush=True)
        if not alive.any(): break
    return alive, noread, Z
if __name__ == '__main__':
    cs = [0.1, -0.1, 0.15, -0.15]; cD = [-0.2, 0.2, -0.3, 0.3]
    rs, rD, ral, rB = [float(v) for v in sys.argv[1:5]]
    X0 = float(sys.argv[5]) if len(sys.argv) > 5 else 40.0
    Z = box(cs, rs, cD, rD, ral, rB)
    t0 = time.time()
    alive, noread, Z = run_from(Z, 1.0, X0)
    print('alive', alive, 'noread', noread, time.time()-t0)
    if alive[0]:
        EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
        s = I(Z.lo[0:4,0], Z.hi[0:4,0]); D = I(Z.lo[4:8,0], Z.hi[4:8,0]); al = I(Z.lo[8:20,0], Z.hi[8:20,0]); B = I(Z.lo[20:24,0], Z.hi[20:24,0])
        p = -np.sign(Z.lo[0:4,0]) if np.all(np.sign(Z.lo[0:4,0])==np.sign(Z.hi[0:4,0])) else None
        print('D at X0', D, 'al', al.lo.round(4), al.hi.round(4))
        if p is not None:
            out = late_check(EQS, 4, X0, s, D, al, B, p)
            print('late ok', out['ok'], {k: out[k] for k in ['kappa','dhat'] if k in out}, out.get('why'), min(out['margins']) if 'margins' in out else None)

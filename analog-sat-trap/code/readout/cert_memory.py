#!/usr/bin/env python3
"""Computer-assisted certificate for the "memory trap" of the tetrahedron (addendum 3, Theorem 3.x).

A family of boxes Z_b (in the late-phase coordinates q = x s, D, alpha, B at x = X1) is propagated by
moving-box funnels (funnel.step with the late-phase field lfield.rhs; interval arithmetic with
outward rounding) from X1 to X0; at every step the no-read test is applied; at X0 the late-phase
theorem (addendum 2, Theorem 3.2) is checked with the strict-rounding checker late_strict.py, after
splitting the D-range of the final box into k^4 pieces.

Usage: cert_memory.py spec.json out_tag
spec: {"X1":..,"X0":..,"hrel":..,"hmax":..,"k":..,"boxes":[{"cq":[4],"rq":r or [4],"cD":[4],"rD":..,
       "cal":[12] or "c":..,"ral":..,"cB":[4] or 1.0,"rB":..}, ...]}
Output: cert_<tag>.json with per-box status and constants; cert_<tag>.txt log.
"""
import sys, json, time, itertools
import numpy as np
from ia import I, check
import funnel as FN
import lfield as LF
import yfield as YF
from late_gate import check as late_check

EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]
P_MEM = np.array([-1, 1, -1, 1.0])


def alpha_centre(c, p=P_MEM):
    out = []
    for tri in [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]:
        for k in tri:
            i, j = [v for v in tri if v != k]
            out.append(c * (p[i] * p[j] + 1.0 / 3.0))
    return np.array(out)


def box_from(b):
    cq = np.array(b['cq'], float); cD = np.array(b['cD'], float)
    cal = np.array(b['cal'], float) if 'cal' in b else alpha_centre(b['c'])
    cB = np.broadcast_to(np.array(b.get('cB', 1.0), float), (4,))
    r = np.concatenate([np.broadcast_to(np.array(b['rq'], float), (4,)), np.broadcast_to(np.array(b['rD'], float), (4,)),
                        np.broadcast_to(np.array(b['ral'], float), (12,)), np.broadcast_to(np.array(b['rB'], float), (4,))])
    c = np.concatenate([cq, cD, cal, cB])
    return (I(c) - I(r)).lo, (I(c) + I(r)).hi


def schedule(X1, X0, hrel, hmax):
    xs = [X1]; x = X1
    while x < X0:
        h = min(x * hrel, hmax)
        x = float(np.float32(x + h)) if x + h < X0 else float(X0)
        xs.append(x)
    return xs


def gate(Zlo, Zhi, X0, k):
    y = I(Zlo[0:4], Zhi[0:4]); cX = YF.cfun(I(X0))
    q = y - cX * I(Zlo[4:8], Zhi[4:8]); s = q / I(X0)
    al = I(Zlo[8:20], Zhi[8:20]); B = I(Zlo[20:24], Zhi[20:24])
    if not np.all(np.sign(s.lo) == np.sign(s.hi)) or np.any(s.lo == 0):
        return False, 'sign of s not fixed at X0', None
    p = -np.sign(s.lo)
    Dlo, Dhi = Zlo[4:8], Zhi[4:8]
    worst = np.inf; info = None
    for idx in itertools.product(range(k), repeat=4):
        lo = np.empty(4); hi = np.empty(4)
        for i in range(4):
            # pieces [Dlo + j w, Dlo + (j+1) w] widened outward; first/last use the exact ends
            a = Dlo[i] + (Dhi[i] - Dlo[i]) * idx[i] / k
            bnd = Dlo[i] + (Dhi[i] - Dlo[i]) * (idx[i] + 1) / k
            lo[i] = Dlo[i] if idx[i] == 0 else np.nextafter(np.nextafter(a, -np.inf), -np.inf)
            hi[i] = Dhi[i] if idx[i] == k - 1 else np.nextafter(np.nextafter(bnd, np.inf), np.inf)
        out = late_check(EQS, 4, X0, s, I(lo, hi), al, B, p, ycorr=(y, cX))
        if not out['ok']:
            return False, out.get('why'), out
        m = min(out['margins'])
        if m < worst:
            worst, info = m, {kk: float(out[kk]) for kk in ['kappa', 'dhat', 'numax', 'Mhat0', 'lam', 'ell'] if kk in out}
    return True, worst, info


def main():
    spec = json.load(open(sys.argv[1])); tag = sys.argv[2]
    X1, X0 = float(spec['X1']), float(spec['X0'])
    los, his = zip(*[box_from(b) for b in spec['boxes']])
    Zq = I(np.stack(los, axis=1), np.stack(his, axis=1))      # (q, D, alpha, B) boxes at X1
    yb = Zq[0:4] + YF.cfun(I(X1)) * Zq[4:8]                    # y = q + c(X1) D
    Z = I(np.concatenate([yb.lo, Zq.lo[4:]], axis=0), np.concatenate([yb.hi, Zq.hi[4:]], axis=0))
    nb = Z.lo.shape[1]
    log = open(f'cert_{tag}.txt', 'w')
    def say(*a):
        print(*a, flush=True); print(*a, file=log, flush=True)
    say(f'{nb} boxes, X1={X1}, X0={X0}')
    xs = schedule(X1, X0, spec.get('hrel', 0.01), spec.get('hmax', 0.2))
    alive = np.ones(nb, bool); noread = np.ones(nb, bool)
    t0 = time.time()
    for n in range(len(xs) - 1):
        h = xs[n + 1] - xs[n]
        assert xs[n] + h == xs[n + 1]
        idx = np.where(alive)[0]
        ok, Zn, Y = FN.step(xs[n], h, I(Z.lo[:, idx], Z.hi[:, idx]), field=YF.rhs)
        qY = YF.to_q(I(xs[n], xs[n + 1]), Y)                 # enclosure of q = x s on the step
        nr = np.any(qY.hi <= 0, axis=0)
        okall = ok & np.all(np.isfinite(Zn.lo), axis=0) & np.all(np.isfinite(Zn.hi), axis=0)
        Z.lo[:, idx] = Zn.lo; Z.hi[:, idx] = Zn.hi
        alive[idx] = okall
        noread[idx] &= nr
        if n % 100 == 0:
            say(f'x={xs[n+1]:.2f} alive {alive.sum()}/{nb} ({time.time()-t0:.0f}s)')
        if not alive.any():
            break
    say(f'funnels done: {alive.sum()}/{nb} alive, {np.sum(alive & noread)} with no-read test passed, {len(xs)-1} steps, {time.time()-t0:.0f}s')
    res = []
    k = spec.get('k', 1)
    for b in range(nb):
        r = {'box': b, 'funnel': bool(alive[b]), 'noread': bool(noread[b])}
        if alive[b] and noread[b]:
            check(I(Z.lo[:, b], Z.hi[:, b]))
            g, why, info = gate(Z.lo[:, b], Z.hi[:, b], X0, k)
            r.update(gate=bool(g), margin=(float(why) if g else None), why=(None if g else str(why)), info=(info if g else None),
                     widths_X0=float((Z.hi[:, b] - Z.lo[:, b]).max()))
        r['init_lo'] = Zq.lo[:, b].tolist(); r['init_hi'] = Zq.hi[:, b].tolist()
        r['final_lo'] = Z.lo[:, b].tolist(); r['final_hi'] = Z.hi[:, b].tolist()
        res.append(r)
    npass = sum(1 for r in res if r.get('gate'))
    say(f'CERTIFIED boxes: {npass}/{nb}')
    for r in res:
        if not r.get('gate'):
            say(f'  box {r["box"]}: funnel {r["funnel"]} noread {r["noread"]} why {r.get("why")}')
    ms = [r['margin'] for r in res if r.get('gate')]
    if ms:
        say(f'min sign margin over certified boxes: {min(ms):.4f}')
    json.dump({'spec': spec, 'results': res, 'steps': len(xs) - 1}, open(f'cert_{tag}.json', 'w'), default=float)


if __name__ == '__main__':
    main()

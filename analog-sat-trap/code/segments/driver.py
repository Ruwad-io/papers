
"""Driver (version B, co-moving sheet frame): build (float) and verify (Arb) one chain of segments from t = 0
to the gate x = X0.  All float objects are proposals; the proof is in segcert (inward conditions), in the spin-hull
test (no reading) and in late_strict.check (late phase, addendum 2 of article B)."""
import time, json, numpy as np
import tetra, build, segcert, gate
from segcert import Segment, junction, arb, fup, hull, usqrt, NS, NZ

class _Sol20:
    def __init__(self, sol): self._s = sol
    def sol(self, t): return self._s.sol(t)[:20]

def initial_radii(seg, r_s, d_a):
    rad = [arb(r_s)] * 4 + [arb(d_a)] * 16
    N0 = seg.M0.inv()
    rho = []
    for g in seg.groups:
        tot = arb(0)
        for j in g:
            tot += sum((abs(N0[j, p]) * rad[p] for p in range(20)), arb(0)) ** 2
        rho.append(fup(usqrt(tot)) * (1 + 1e-12))
    return rho

def spin_nonpos(seg, rho, ncell):
    """True if, for every sub-cell of the singleton coordinates, some spin is <= 0 on the whole segment."""
    ng = len(seg.groups)
    for cell in gate.cells(seg, rho, ncell):
        ok = False
        for i in range(NS):
            v = hull(*seg.crange[i])
            for gi, g in enumerate(seg.groups):
                if gi in cell:
                    v += seg.M[i, g[0]] * arb(cell[gi][0]).union(arb(cell[gi][1]))
                else:
                    v += usqrt(sum((seg.M[i, j] ** 2 for j in g), arb(0))) * arb(0, rho[gi])
            if v <= 0:
                ok = True; break
        if not ok:
            return False
    return True

def certify(s0, r_s, d_a, X0, tol=1e-10, hmax=0.25, margin=1e-2, tilt_switch=0.9, gap_switch=0.3, ncell_read=(2, 4), ncell_gate=(1, 2, 3),
            keep=False, verbose=0, gate_too=True, save=None):
    s0 = np.asarray(s0, float)
    tstar = 8 * np.log(X0)
    Tend = float(np.ceil((tstar + 0.02) * 64) / 64)
    solv = build.reference_full(s0, Tend)
    ts = build.nodes(_Sol20(solv), Tend, tol, hmax)
    W = [solv.sol(t) for t in ts]
    C = [w[:20].copy() for w in W]; C[0] = np.concatenate([s0, np.ones(16)])
    Ps = [w[20:].reshape(20, 20).copy() for w in W]; Ps[0] = np.eye(20)
    Vs = [P[:, :4] for P in Ps]
    Dv = [build.Ff(0, c) for c in C]
    ks = int(np.searchsorted(ts, tstar)) - 1
    res = dict(s0=s0.tolist(), r_s=r_s, d_a=d_a, X0=X0, nseg=ks + 1, ok=False)
    t0 = time.time(); prev = None; rho_e = None; data = []; late = False; Wprev = None
    for k in range(ks + 1):
        if not late and build.tilt(C[k], Vs[k]) > tilt_switch and build.gap_ratio(C[k]) < gap_switch:
            late = True; res['switch_x'] = float(np.exp(ts[k] / 8))
        h = ts[k + 1] - ts[k]
        A0, A1 = build.Atil(C[k]), build.Atil(C[k + 1])
        if late:      # [F frozen | V transported | Wn transported over the segment (trapezoid proposal)]
            M0, groups = build.frame_sheet2(C[k], Vs[k], Wprev); Wprev = M0[4:, 8:]
            M1 = M0.copy(); M1[:, 4:8] = Vs[k + 1]
            M1[:, 8:] = np.linalg.solve(np.eye(20) - h / 2 * A1, (np.eye(20) + h / 2 * A0) @ M0[:, 8:])
            D0 = np.zeros((20, 20)); D1 = np.zeros((20, 20))
            D0[:, 4:] = A0 @ M0[:, 4:]; D1[:, 4:] = A1 @ M1[:, 4:]
        else:         # early: the whole frame is transported by the linearised flow
            M0 = Ps[k]; M1 = Ps[k + 1]; groups = [[0], [1], [2], [3], list(range(4, 20))]
            D0 = A0 @ M0; D1 = A1 @ M1
        try:
            seg = Segment(ts[k], ts[k + 1], C[k], C[k + 1], Dv[k], Dv[k + 1], M0, M1, D0, D1, groups)
            rho = initial_radii(seg, r_s, d_a) if prev is None else junction(prev, rho_e, seg)
            rho_e, info = seg.design(rho, margin=margin)
        except Exception as ex:
            res.update(why=f'segment {k} (x={np.exp(ts[k]/8):.3f}): {repr(ex)[:160]}', seconds=time.time() - t0)
            if keep: res['segments'] = data
            return res
        rmax = [max(a, b) for a, b in zip(rho, rho_e)]
        nr = 0 if info['nonpos'] else None
        if nr is None:
            for n in ncell_read:
                if spin_nonpos(seg, rmax, n):
                    nr = n; break
        if nr is None:
            res.update(why=f'no non-positive spin on segment {k} (x={np.exp(ts[k]/8):.3f})', seconds=time.time() - t0,
                       rho_fail=list(rho_e))
            if keep: res['segments'] = data
            return res
        if verbose and k % verbose == 0:
            print(f'k={k} x={np.exp(ts[k]/8):.3f} late={late} rho_e {np.array2string(np.array(rho_e), precision=3)}', flush=True)
        if keep or save:
            data.append(dict(t0=ts[k], t1=ts[k + 1], c0=C[k].tolist(), c1=C[k + 1].tolist(), d0=Dv[k].tolist(), d1=Dv[k + 1].tolist(),
                             M0=M0.tolist(), M1=M1.tolist(), D0=D0.tolist(), D1=D1.tolist(), groups=groups, rho_s=list(rho), rho_e=list(rho_e), ncell_read=nr))
        prev = seg
    res['ncell_read_max'] = max([d['ncell_read'] for d in data] + [0])
    res.update(chain_ok=True, rho_end=list(rho_e), seconds_chain=time.time() - t0)
    if keep or save: res['segments'] = data
    if not gate_too:
        res['ok'] = True; return res
    rmax = [max(a, b) for a, b in zip(rho, rho_e)]
    rows = gate.coord_rows(X0); ta = 8 * arb(X0).log()
    pgate = -np.sign(solv.sol(tstar)[:4])     # late_strict: p_i D_i > 0, final spin signs -p
    res['p_gate'] = pgate.tolist()
    for n in ncell_gate:
        allok = True; worst = None; first = None
        for cell in gate.cells(prev, rmax, n):
            box = gate.section_box(prev, rmax, ta, rows, cell)
            try:
                out = gate.gate_check(box, X0, pgate)
            except AssertionError as ex:
                out = dict(ok=False, why='assertion ' + str(ex))
            if first is None:
                first = out; res['gate_widths'] = {kk: float((hi - lo).max()) for kk, (lo, hi) in box.items()}
            if not out.get('ok'):
                allok = False; res['why'] = out.get('why'); break
            if worst is None or out['sign_margin'] < worst['sign_margin']:
                worst = out
        if allok:
            res['ok'] = True; res['ncell_gate'] = n; res.pop('why', None)
            for kk in ('sign_margin', 'kappa', 'dhat', 'lam', 'cmin', 'IE', 'numax'):
                if kk in worst: res[kk] = float(worst[kk])
            break
    res['seconds'] = time.time() - t0
    if save and res['ok']:
        import certio; certio.save(res, save); res.pop('segments', None); res['saved'] = save
    return res

def _job(kw):
    try:
        return certify(**kw)
    except Exception as ex:
        import traceback
        return dict(ok=False, why='exception ' + repr(ex)[:300], tb=traceback.format_exc()[-800:], **{k: (v.tolist() if hasattr(v, 'tolist') else v) for k, v in kw.items()})

def run_many(jobs, procs=4):
    import multiprocessing as mp
    ctx = mp.get_context('fork')
    with ctx.Pool(procs) as pool:
        return pool.map(_job, jobs, chunksize=1)

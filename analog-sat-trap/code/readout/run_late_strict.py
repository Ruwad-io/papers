#!/usr/bin/env python3
"""Referee: re-run the late-phase check with late_strict.py (directed rounding everywhere, finiteness
asserted, all per-coordinate sign margins) on every stored sub-box enclosure; recompute C_*, lambda_*
with interval arithmetic."""
import sys, numpy as np
from ia import I
from late_strict import check
EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]
for tag in sys.argv[1:]:
    d = np.load(f"enclosures_{tag}.npz")
    X0 = float(d['X0']); grid = d['grid']; nb = grid.shape[1]
    for k in ['s', 'D', 'al', 'B']:
        assert np.all(np.isfinite(d[k + '_lo'])) and np.all(np.isfinite(d[k + '_hi'])) and np.all(d[k + '_lo'] <= d[k + '_hi'])
    assert np.all(d['good'])
    p = np.sign(grid[:, 0]); assert np.all(np.sign(grid) == p[:, None])
    nok = 0; mins = []; Cst = I(0.0); lam_st = 0.0; kap = []; dh = []
    for b in range(nb):
        out = check(EQS, 4, X0, I(d['s_lo'][:, b], d['s_hi'][:, b]), I(d['D_lo'][:, b], d['D_hi'][:, b]),
                    I(d['al_lo'][:, b], d['al_hi'][:, b]), I(d['B_lo'][:, b], d['B_hi'][:, b]), p)
        if out['ok']:
            nok += 1
            mins.append(min(out['margins']))
            cq = I(out['ell']) + I(out['numax']) * 2.0
            import mpmath
            mpmath.iv.prec = 80
            pw = mpmath.iv.exp(-mpmath.iv.mpf(out['lam']) * mpmath.iv.log(mpmath.iv.mpf(X0)))
            C = cq * I(out['Mhat0']) * I(float(pw.b) * (1 + 1e-15))
            Cst = I(max(Cst.hi, C.hi)); lam_st = max(lam_st, out['lam'])
            kap.append(out['kappa']); dh.append(out['dhat'])
        else:
            print('FAIL box', b, out.get('why'))
    print(f"{tag}: {nok}/{nb} pass (strict rounding); min sign margin {min(mins):.4f}; max kappa {max(kap):.4f}; "
          f"max dhat {max(dh):.4f}; C_* <= {Cst.hi:.6f}; lambda_* = {lam_st:.6f}")

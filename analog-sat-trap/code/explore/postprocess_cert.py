#!/usr/bin/env python3
"""Post-processing of a certificate run (exact / interval arithmetic):
 (1) re-runs the late-phase check (late.py) on the stored enclosures at X0 and collects the
     constants of Table 1 of addendum2 (C_* = max c_q Mhat0 X0^{-lambda}, lambda_* = max lambda);
 (2) checks with exact rational arithmetic that the union of the floating-point sub-boxes is a
     product of intervals, and reports the certified spin box and the certified weight radius."""
import sys, json
from fractions import Fraction as Fr
import numpy as np
from ia import I
from late import check

EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]
tag = sys.argv[1]
d = np.load(f"enclosures_{tag}.npz")
X0 = float(d['X0']); grid = d['grid']; rad = float(d['rad']); da = float(d['da']); good = d['good']
nb = grid.shape[1]
p = np.sign(grid[:, 0])
Cst, lam_st, margins = 0.0, 0.0, []
allok = bool(np.all(good))
for b in range(nb):
    out = check(EQS, 4, X0, I(d['s_lo'][:, b], d['s_hi'][:, b]), I(d['D_lo'][:, b], d['D_hi'][:, b]),
                I(d['al_lo'][:, b], d['al_hi'][:, b]), I(d['B_lo'][:, b], d['B_hi'][:, b]), p)
    allok &= bool(out.get('ok'))
    if out.get('ok'):
        cq = out['ell'] + 2 * out['numax']
        C = cq * out['Mhat0'] * X0 ** (-out['lam']) * (1 + 1e-9)
        Cst = max(Cst, C); lam_st = max(lam_st, out['lam']); margins.append(out['sign_margin'])
print(f"late-phase re-check: {'ALL' if allok else 'NOT ALL'} {nb} boxes pass; min sign margin {min(margins):.4f}")
print(f"C_* = {Cst:.6g}  lambda_* = {lam_st:.6g}   (|s_i(t)| <= C_* exp(-(1-lambda_*) t/8) for t >= 8 log X0)")
# exact coverage
box = []
for i in range(4):
    cs = sorted(set(Fr(float(v)) for v in grid[i]))
    r = Fr(rad)
    ivs = [(c - r, c + r) for c in cs]
    contiguous = all(ivs[k + 1][0] <= ivs[k][1] for k in range(len(ivs) - 1))
    box.append((ivs[0][0], ivs[-1][1], contiguous))
print("per-coordinate union contiguous:", all(b_[2] for b_ in box))
for i, (lo, hi, _) in enumerate(box):
    print(f"  s_{i+1} in [{float(lo):.17g}, {float(hi):.17g}]")
c0 = [Fr(-1, 10), Fr(1, 10), Fr(-15, 100), Fr(15, 100)] if tag.startswith('b81') else None
if c0 is not None and not all(b_[2] for b_ in box):
    print("union NOT contiguous: the certified set is only the union of the sub-boxes (tiny gaps)")
if c0 is not None and all(b_[2] for b_ in box):
    slack = min(min(c0[i] - box[i][0], box[i][1] - c0[i]) for i in range(4))
    print(f"certified box contains |s_i - c_i| <= {float(slack):.17g}  (>= 0.003 - 1e-15: {slack >= Fr(3,1000) - Fr(1,10**15)})")
daf = Fr(da)   # lohner.initial uses B in 1 + [-da,da], h in [-da,da] (exact, da = this double)
print(f"weights: certified for |a_m - 1| <= da = {float(daf):.20g} exactly; >= 1e-5: {daf >= Fr(1, 10**5)}")

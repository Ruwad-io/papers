
"""Gate: enclosure of the section of the last segment at t* = 8 log X0 in the coordinates
(s, D, alpha, B) of addendum 2, and call of the late-phase checker (late_strict.py, unchanged copy)."""
import numpy as np
from flint import arb, arb_mat
import tetra
from segcert import fup, fdn, usqrt, NS, NA, NZ
from ia import I
import late_strict
EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]

def coord_rows(X0):
    """rows (lists of 20 arbs) of the linear maps (s,a) -> s (4), D (4), alpha (12, slot order), B (4) at x = X0"""
    x = arb(X0)
    cl_of = [[m for m in range(NA) if tetra.EQ_OF[m] == e] for e in range(4)]
    def h_row(e, i):       # x * h_{e,i} as a row on a
        r = [arb(0)] * NZ
        for m in cl_of[e]:
            c = dict(tetra.CL[m]).get(i, 0)
            r[NS + m] = arb(c) / 4
        return r
    rows = {'s': [], 'D': [], 'al': [], 'B': []}
    for i in range(NS):
        r = [arb(0)] * NZ; r[i] = arb(1); rows['s'].append(r)
    xH = []
    for i in range(NS):
        acc = [arb(0)] * NZ
        for e in range(4):
            if i in tetra.EQS[e]:
                hr = h_row(e, i); acc = [u + v for u, v in zip(acc, hr)]
        xH.append(acc)
        r = [-v for v in acc]; r[i] = r[i] + 1; rows['D'].append(r)
    for e in range(4):
        for l in range(3):
            i = tetra.EQS[e][l]
            hr = h_row(e, i)
            rows['al'].append([(u - v / 3) / x for u, v in zip(hr, xH[i])])
    for e in range(4):
        r = [arb(0)] * NZ
        for m in cl_of[e]:
            r[NS + m] = arb(1) / (4 * x)
        rows['B'].append(r)
    return rows

def section_box(seg, rho, tstar, rows, cell=None):
    """Interval box (dict of (lo, hi) float arrays) containing the image by the linear maps `rows` of the section
    at time tstar (an arb in [t0, t1]) : Y = M(tstar) y, ||y_g|| <= rho_g; for singleton groups, `cell` may give
    {group index: (lo, hi)} with [lo, hi] inside [-rho_g, rho_g] (sub-cell of the section)."""
    assert arb(seg.t0) <= tstar and tstar <= arb(seg.t1)
    tau = (tstar - arb(seg.t0)) / seg.h
    c = [p(tau) for p in seg.cp]
    M = seg.M_at(tau)
    out = {}
    for key, rr in rows.items():
        lo = []; hi = []
        for r in rr:
            val = sum((r[p] * c[p] for p in range(NZ)), arb(0))
            rY = [r[p] if p < NS else r[p] * c[p] for p in range(NZ)]
            for gi, g in enumerate(seg.groups):
                v = [sum((rY[p] * M[p, j] for p in range(NZ)), arb(0)) for j in g]
                if cell is not None and gi in cell:
                    assert len(g) == 1 and -rho[gi] <= cell[gi][0] <= cell[gi][1] <= rho[gi]
                    val += v[0] * arb(cell[gi][0]).union(arb(cell[gi][1]))
                else:
                    val += usqrt(sum((x * x for x in v), arb(0))) * arb(0, rho[gi])
            lo.append(fdn(val)); hi.append(fup(val))
        out[key] = (np.array(lo), np.array(hi))
    return out

def gate_check(box, X0, p):
    return late_strict.check(EQS, 4, float(X0), I(*box['s']), I(*box['D']), I(*box['al']), I(*box['B']), p)

def cells(seg, rho, n):
    """all sub-cells of the singleton groups, n pieces per singleton direction"""
    import itertools
    sing = [gi for gi, g in enumerate(seg.groups) if len(g) == 1]
    grids = []
    for gi in sing:
        r = rho[gi]; e = [-r + 2 * r * q / n for q in range(n + 1)]; e[0] = -r; e[-1] = r
        grids.append([(e[q], e[q + 1]) for q in range(n)])
    for combo in itertools.product(*grids):
        yield dict(zip(sing, combo))

#!/usr/bin/env python3
"""Exploration: does the strict late gate (Theorem 3.2 of addendum 2) accept synthetic enclosures with
macroscopic memory D (|D| = dm), cooperative alpha (c), slaved q, at X0, for given widths?"""
import numpy as np, sys
from ia import I
from late_strict import check
from try_orthant import alpha_centre
EQS = [((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,2,3),1)]
p = np.array([-1, 1, -1, 1.0])
def probe(X0, dm, c, wD, wal, wq=None):
    D = p * dm; al = alpha_centre(c)
    # slaved q = -L^{-1} D (float)
    N = np.zeros((4,4)); V = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
    for e,tri in enumerate(V):
        for l in range(3):
            i,j,k = tri[l], tri[(l+1)%3], tri[(l+2)%3]
            N[i,j] += 2*al[3*e+(l+2)%3]; N[j,i] += 2*al[3*e+(l+2)%3]
    L = np.diag(np.full(4, 3 - 2/X0)) + N
    q = -np.linalg.solve(L, D); s = q / X0
    wq = wD if wq is None else wq
    out = check(EQS, 4, X0, I(s - wq/2/X0, s + wq/2/X0), I(D - wD/2, D + wD/2), I(al - wal/2, al + wal/2), I(np.ones(4) - 0.001, np.ones(4) + 0.001), p)
    return out['ok'], out.get('why'), (min(out['margins']) if out.get('margins') is not None else None)
for X0 in [40, 100, 300, 1000]:
    for dm in [0.1, 0.3, 0.5]:
        for c in [0.02, 0.05, 0.1]:
            print(X0, dm, c, probe(X0, dm, c, 0.02*dm, 0.002))

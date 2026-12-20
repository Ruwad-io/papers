#!/usr/bin/env python3
"""Exact (rational) Lebesgue measure of the union of the floating-point sub-boxes of a certificate run
(product grid => union = product of the per-coordinate unions)."""
import sys
from fractions import Fraction as Fr
import numpy as np
tag = sys.argv[1]
d = np.load(f"enclosures_{tag}.npz"); grid = d['grid']; r = Fr(float(d['rad']))
meas = Fr(1); gaps = []
for i in range(4):
    cs = sorted(set(Fr(float(v)) for v in grid[i]))
    ivs = sorted((c - r, c + r) for c in cs)
    L = Fr(0); cur_lo, cur_hi = ivs[0]
    for lo, hi in ivs[1:]:
        if lo > cur_hi:
            gaps.append(float(lo - cur_hi)); L += cur_hi - cur_lo; cur_lo, cur_hi = lo, hi
        else:
            cur_hi = max(cur_hi, hi)
    L += cur_hi - cur_lo
    meas *= L
print(f"{tag}: union of sub-boxes has spin-volume {float(meas):.6e} (exact rational); gaps: {len(gaps)}, max gap width {max(gaps) if gaps else 0:.3e}")

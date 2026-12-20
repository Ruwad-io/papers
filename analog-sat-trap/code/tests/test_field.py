#!/usr/bin/env python3
"""Lemma 2.3: the vector field in (v,q,d,B) agrees with the original equations.
At random rational states the x-derivatives of q, d, B are computed by the chain
rule from the ORIGINAL right-hand side (d/dx = (8/x) d/dt) and compared, exactly,
with formulas (2.4)-(2.9).  Usage (from the paper folder): python3 tests/test_field.py"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # so that 'common' is found from any directory
import random
from fractions import Fraction as Fr
from common import C, mean, rhs_original, to_new, field_new

random.seed(361)
N = 3000
bad = 0
for _ in range(N):
    x = Fr(random.randint(1, 4000), random.randint(1, 40))
    if x <= 0:
        continue
    s = [Fr(random.randint(-1000, 1000), 1000) for _ in range(3)]
    a = [Fr(random.randint(1, 9000), random.randint(1, 900)) for _ in range(4)]
    ds, da = rhs_original(s, a)
    sx = [8 / x * t for t in ds]            # ds/dx
    ax = [8 / x * t for t in da]            # da/dx
    # chain rule for q = -x s, d = s - <a c>, B = <a>/x
    qx = [-s[i] - x * sx[i] for i in range(3)]
    dx = [sx[i] - mean([ax[m] * C[m][i] for m in range(4)]) for i in range(3)]
    Bx = mean(ax) / x - mean(a) / x ** 2
    v, q, d, B = to_new(x, s, a)
    vp, qp, dp, Bp = field_new(v, q, d, B)
    bad += not (qp == qx and dp == dx and Bp == Bx and vp == -1 / x ** 2)
print("%s  formulas (2.4)-(2.9) equal the transformed original field   (%d random rational states, %d mismatches)"
      % ("PASS" if bad == 0 else "FAIL", N, bad))
sys.exit(0 if bad == 0 else 1)

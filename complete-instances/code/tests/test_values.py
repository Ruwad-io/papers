#!/usr/bin/env python3
"""Numerical evaluation of theta_p = min_{rho>0} (1+rho+...+rho^{p-1}) rho^{-(p-1)/3}
(the tri-coloured sum-free capacity of F_p as stated in the abstract of Kleinberg-Sawin-Speyer)
and of sigma_p = log_p theta_p; cap-set bracket for sigma_3."""
import math

def theta(p):
    f = lambda r: sum(r ** i for i in range(p)) * r ** (-(p - 1) / 3)
    lo, hi = 1e-6, 1.0
    for _ in range(200):                      # ternary search (f is unimodal on (0,1])
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(a) < f(b):
            hi = b
        else:
            lo = a
    return f((lo + hi) / 2)

vals = {p: theta(p) for p in (2, 3, 5, 7, 11)}
sig = {p: math.log(vals[p], p) for p in vals}
assert abs(vals[2] - 3 / 2 ** (2 / 3)) < 1e-9 and abs(sig[2] - (math.log2(3) - 2 / 3)) < 1e-9
assert abs(vals[3] - 2.7551) < 1e-4
assert all(vals[p] < p for p in vals)
assert all(sig[p] >= 0.5 for p in vals)
lo3 = math.log(2.218, 3)
assert 0.725 < lo3 < sig[3] < 0.9226
for p in vals:
    print("p=%2d  theta_p=%.5f  sigma_p=log_p theta_p=%.5f" % (p, vals[p], sig[p]))
print("cap-set exponent sigma_3 in [log_3 2.218, log_3 theta_3] = [%.4f, %.4f]" % (lo3, sig[3]))
# Remark 1.7 of the paper: FunSearch 2.2202 (Nature 2024), X-evolve 2.2203 (preprint),
# Lu arXiv:2611.30110 claims > 2.22920646813 (unrefereed).
fs, xe, lu = math.log(2.2202, 3), math.log(2.2203, 3), math.log(2.22920646813, 3)
assert fs >= 0.7260 and xe >= 0.7260 and 0.7296 < lu < 0.7297 and sig[3] < 0.9225
print("log_3 2.2202 = %.5f (>= 0.7260),  log_3 2.2203 = %.5f,  log_3 2.22920646813 = %.5f (> 0.7296, < 0.7297)" % (fs, xe, lu))
print("PASS")

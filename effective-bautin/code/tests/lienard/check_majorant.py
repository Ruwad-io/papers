"""Consistency check (part of the verification, not needed logically): for every merged monomial
b_1^{a1} b_3^{a3} ... rho^n of grade <= G0, the sum of |true coefficients| of the corresponding monomials
of d (even coefficients merged) is <= the majorant coefficient.  Exact rationals, pi in [PI_LO, PI_HI]."""
import sys, pickle
from fractions import Fraction as Fr
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from majorant import build, solution_coeffs
from certify import absbound, PI_HI
N = int(sys.argv[1]); G0 = int(sys.argv[2])
T = pickle.load(open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + f'/out/true_{G0}_{G0}.pkl', 'rb'))
S = solution_coeffs(build(N, G0, one=Fr(1)), 2 * PI_HI, one=Fr(1))
merged = {}
for (al, n), v in T.items():
    if al[0] + n > G0: continue
    if any(al[k - 1] > 0 for k in range(2 * N + 3, len(al) + 1, 2)): continue
    key = tuple(al[2 * j] for j in range(N + 1)) + (n,)
    merged[key] = merged.get(key, 0) + absbound(v)
worst = 0; bad = 0
for key, s in merged.items():
    m = S.get(key, 0)
    if key == (0,) * (N + 1) + (1,):
        continue
    if s > m: bad += 1; print('VIOLATION', key, float(s), float(m))
    elif m > 0: worst = max(worst, s / m)
print(f"N={N} G0={G0}: {len(merged)} merged monomials checked, violations: {bad}, max ratio true/majorant = {float(worst):.4f}")

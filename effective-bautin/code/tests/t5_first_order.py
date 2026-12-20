"""Numerical check (high precision, non-rigorous) of the normalisation of D and of
the exact first-order correction used in the lemma on averaged weights (Lemma 5.2 of the paper):
   D_0(r) = -2 b c r^2 (1 + 4 (e/3 - c) r) + O(r^4)        (lambda = 0),
where D = (H(x+) - H(x-)) / (2 pi r^2) with H truncated after H_3 (H_4 changes D by O(r^4))."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from hp_flow import Field

mp.mp.dps = 50
for (a, b, c, d, e) in [(0.3, 0.5, 0.2, 0.1, -0.2), (-1.2, 0.8, -0.6, 0.35, 0.45), (1.7, -0.4, 0.9, -0.5, 0.1)]:
    a, b, c, d, e = map(mp.mpf, map(str, (a, b, c, d, e)))
    A, C = mp.mpc(a, c), mp.mpc(d, e)
    coef = {3: mp.conj(C), 2: A + b, 1: b + mp.conj(A), 0: C}          # Q H_2
    h3 = {l: -co / (1j * (2 * l - 3)) for l, co in coef.items()}
    H = lambda x: x ** 2 + mp.re(sum(h3[l] for l in h3) * (-x) ** 3)
    F = Field(0, A, b, C, dps=50, order=40, h=0.15)
    print("params", [mp.nstr(t, 3) for t in (a, b, c, d, e)])
    pred1 = 4 * (e / 3 - c)
    for r in (mp.mpf('1e-3'), mp.mpf('5e-4'), mp.mpf('2.5e-4')):
        xp, xm = F.half_turn(r, 1), F.half_turn(r, -1)
        D = (H(xp) - H(xm)) / (2 * mp.pi * r ** 2)
        lead = -2 * b * c * r ** 2
        print("   r=%s  (D/lead - 1)/r = %s   predicted %s" % (mp.nstr(r, 3), mp.nstr((D / lead - 1) / r, 8), mp.nstr(pred1, 8)))

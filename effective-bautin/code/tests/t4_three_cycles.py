"""Numerical illustration (non-rigorous, high precision): a normalized focus with
three limit cycles of radius < 1/750, built by Bautin's procedure near the
Zoladek Q4 centre a = 2b, c = 0, b^2 = d^2 + e^2.  Checks that the cycles are where
Bautin predicts, that the coefficients satisfy the inequalities of Theorem 1.1(3),
that lambda*g3 > 0, and that the displacement on the chosen ray has no other zero
in (0, R] (and beyond, up to 0.02)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from hp_flow import Field

mp.mp.dps = 60
b = mp.mpf(1) / 2
e = mp.mpf(2) / 5
d = mp.mpf(3) / 10 - mp.mpf(1) / 100
rho = [mp.mpf('0.0004') ** 2, mp.mpf('0.0008') ** 2, mp.mpf('0.0012') ** 2]
q = b * b - d * d - e * e
a = 2 * b
for _ in range(50):   # solve -(2/3) g2 = (5/4) g3 (rho1+rho2+rho3) for a
    g3 = b * b * e * (2 * a + b) * q
    g2_target = -mp.mpf(15) / 8 * g3 * sum(rho)
    a = 2 * b + g2_target / (b * e * (2 * a + b))
g3 = b * b * e * (2 * a + b) * q
g2 = b * e * (2 * a + b) * (a - 2 * b)
s2 = rho[0] * rho[1] + rho[0] * rho[2] + rho[1] * rho[2]
g1 = mp.mpf(5) / 8 * g3 * s2
c = g1 / b
lam = mp.mpf(5) / 8 * g3 * rho[0] * rho[1] * rho[2]
print("a =", mp.nstr(a, 20), " c =", mp.nstr(c, 20), " d =", mp.nstr(d, 5), " lambda =", mp.nstr(lam, 10))
print("g1, g2, g3 =", mp.nstr(g1, 8), mp.nstr(g2, 8), mp.nstr(g3, 8))
print("in the box:", abs(a) <= 2 and abs(b) <= 1 and abs(c) <= 1 and abs(d) <= 0.5 and abs(e) <= 0.5)
# inequalities (2) of the notebook version and of the main theorem
print("|a-2b| / (|b||b^2-d^2-e^2|) =", mp.nstr(abs(a - 2 * b) / (b * abs(q)), 6), " (bound 1/28000 =", mp.nstr(mp.mpf(1) / 28000, 6), ")")
print("|c| / |b e (2a+b) q| =", mp.nstr(abs(c) / abs(b * e * (2 * a + b) * q), 6), " (bound 1/6e9 =", mp.nstr(mp.mpf(1) / 6e9, 6), ")")
print("|lambda| / |g3| =", mp.nstr(lam / abs(g3), 6), " (bound 1e-17)")
print("lambda*g3 > 0:", lam * g3 > 0)

F = Field(lam, mp.mpc(a, c), b, mp.mpc(d, e), dps=60, order=40, h=0.15)
grid = [mp.mpf(k) / 20000 for k in range(1, 31)]            # 5e-5 .. 1.5e-3
grid += [mp.mpf('0.0015') + k * mp.mpf('0.00025') for k in range(1, 11)]   # up to 0.004 = R
grid += [mp.mpf(x) for x in ('0.005', '0.0075', '0.01', '0.015', '0.02')]
vals = [(r, F.disp(r)) for r in grid]
roots = []
for (r0, v0), (r1, v1) in zip(vals, vals[1:]):
    if v0 == 0 or (v0 > 0) != (v1 > 0):
        lo, hi, vlo = r0, r1, v0
        for _ in range(40):
            mid = (lo + hi) / 2
            vm = F.disp(mid)
            if (vm > 0) == (vlo > 0):
                lo, vlo = mid, vm
            else:
                hi = mid
        roots.append((lo + hi) / 2)
print("sign pattern:", "".join("+" if v > 0 else "-" for _, v in vals))
print("zeros of the displacement on the positive real axis:", [mp.nstr(r, 8) for r in roots])
print("all three inside 1/750 =", mp.nstr(mp.mpf(1) / 750, 8), ":", len(roots) == 3 and max(roots) < mp.mpf(1) / 750)

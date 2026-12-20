"""Numerical attempt to REFUTE the hierarchy at radius 1/120 (thm:hier-radius).  Not a proof.

For random normalised parameters (a,b,c,d,e) in the box:
 test 1: find lambda such that the field has a periodic orbit crossing the positive real axis at
         x0 <= 1/120 (so the orbit meets |z| <= 1/120), and compare |lambda| with the bound
         R^2 (3/4 |g1| + 1/4 R^2 |g2| + 1/2 R^4 |g3|),  R = 1/52.
 test 2: find (lambda, c) such that the displacement has a double zero at x0 (a double cycle), and compare
         |g1| with R^2 (1/4 |g2| + 9/20 R^2 |g3|) and |lambda| with R^4 (1/20 |g2| + 1/11 R^2 |g3|).
Uses the 30-digit Taylor integrator hp_flow.py of the paper (mpmath).
"""
import sys, random
import mpmath as mp
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '..')   # directory of hp_flow.py (tests/)
from hp_flow import Field

mp.mp.dps = 30
R = mp.mpf(1) / 52
rnd = random.Random(20261218)


def gens(a, b, c, d, e):
    g1 = b * c
    g2 = b * e * (2 * a + b) * (a - 2 * b)
    g3 = b * b * e * (2 * a + b) * (b * b - d * d - e * e)
    return g1, g2, g3


def disp(lam, a, b, c, d, e, x):
    return Field(lam, mp.mpc(a, c), b, mp.mpc(d, e), dps=30, order=30, h=0.25).disp(x)


def box():
    return (rnd.uniform(-2, 2), rnd.uniform(-1, 1), rnd.uniform(-1, 1), rnd.uniform(-.5, .5), rnd.uniform(-.5, .5))


worst1 = 0
print("test 1 (one cycle through x0):  ratio = |lambda| / bound   (must be <= 1)")
for trial in range(14):
    a, b, c, d, e = [mp.mpf(v) for v in box()]
    if trial % 3 == 0:   # also try points near g1 = 0, where the higher generators matter
        c = c * mp.mpf(10) ** (-rnd.randint(3, 7))
    x0 = mp.mpf(1) / rnd.choice([120, 121, 130, 150, 200])
    f = lambda lam: disp(lam, a, b, c, d, e, x0)
    g1, g2, g3 = gens(a, b, c, d, e)
    lam = mp.findroot(f, (g1 * x0 ** 2, g1 * x0 ** 2 * 1.2 + mp.mpf(10) ** -12), solver='secant', tol=1e-22, maxsteps=40)
    bound = R ** 2 * (mp.mpf(3) / 4 * abs(g1) + abs(g2) * R ** 2 / 4 + abs(g3) * R ** 4 / 2)
    ratio = abs(lam) / bound
    worst1 = max(worst1, ratio)
    print(f"  x0=1/{int(1/x0)} a={float(a):+.3f} b={float(b):+.3f} c={float(c):+.3e} d={float(d):+.3f} e={float(e):+.3f}"
          f"  lambda={float(lam):+.4e}  bound={float(bound):.4e}  ratio={float(ratio):.4f}")
print("worst ratio test 1:", float(worst1))

worst2 = worst3 = 0
print("test 2 (double cycle at x0):  ratios |g1|/bound, |lambda|/bound  (must be <= 1)")
for trial in range(8):
    a, b, c0, d, e = [mp.mpf(v) for v in box()]
    x0 = mp.mpf(1) / rnd.choice([120, 125, 140])
    h = x0 * mp.mpf(10) ** -6

    def F(lam, c):
        v0 = disp(lam, a, b, c, d, e, x0)
        v1 = (disp(lam, a, b, c, d, e, x0 + h) - disp(lam, a, b, c, d, e, x0 - h)) / (2 * h)
        return v0, v1 * x0
    g2 = b * e * (2 * a + b) * (a - 2 * b)
    # leading model: 2 lam - 2 b c X - (2/3) g2 X^2, X = x0^2: double root at X  =>  c = -(2/3) g2 X / (2b) ... /(b)
    X = x0 ** 2
    cg = -(mp.mpf(2) / 3) * g2 * X / b / 1
    lg = b * cg * X + g2 * X ** 2 / 3
    try:
        sol = mp.findroot(F, (lg, cg), tol=1e-20, maxsteps=30)
    except Exception as ex:
        print("  (no convergence, skipped)", str(ex)[:60]); continue
    lam, c = sol[0], sol[1]
    if abs(c) > 1:
        print("  (c outside the box, skipped)"); continue
    g1, g2, g3 = gens(a, b, c, d, e)
    b1 = R ** 2 * (abs(g2) / 4 + mp.mpf(9) / 20 * R ** 2 * abs(g3))
    b2 = R ** 4 * (abs(g2) / 20 + R ** 2 * abs(g3) / 11)
    r1, r2 = abs(g1) / b1, abs(lam) / b2
    worst2, worst3 = max(worst2, r1), max(worst3, r2)
    print(f"  x0=1/{int(1/x0)} a={float(a):+.3f} b={float(b):+.3f} c={float(c):+.3e} d={float(d):+.3f} e={float(e):+.3f}"
          f" lambda={float(lam):+.3e}  |g1|/bound={float(r1):.4f}  |lambda|/bound={float(r2):.4f}")
print("worst ratios test 2:", float(worst2), float(worst3))
print("NO VIOLATION" if max(worst1, worst2, worst3) <= 1 else "VIOLATION FOUND")

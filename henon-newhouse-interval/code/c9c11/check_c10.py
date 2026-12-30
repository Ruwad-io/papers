"""Independent test of (C10), 60 digits (mpmath), without intervals. It proves nothing.

For a few folds: points of the leaf in [1.002H,1.197H]; the forbidden zones are read directly from D. Prints j0,
the first time at which a sequence of admissible cells has an image of length >=4e-3.

USAGE.  check_c10.py list.txt number_of_folds [N]       default: N=500
"""

import sys, numpy as np
from mpmath import mp, mpf

mp.dps = 60
A = mpf(7) / 5
B = mpf(3) / 10
N = int(sys.argv[3]) if len(sys.argv) > 3 else 500
H0 = mpf("1.065e-7")
late = 0  # number of cases without j0 <= 118
Hp = 1.065e-7


# the map
def F(x, y):
    return 1 - A * x * x + y, B * x


# inverse slope of the contracted direction, in floating point
def sE(x, y, n=40):
    o = []
    for _ in range(n):
        x, y = F(x, y)
        o.append(float(x) if abs(x) < 3 else 1.0)
    s = 0.5
    for X in reversed(o):
        s = 1 / (0.3 * s + 2.8 * X)
    return s


L = np.loadtxt(sys.argv[1])
nb = int(sys.argv[2])
rg = np.random.default_rng(7)
for i in rg.choice(len(L), nb, replace=False):
    x0, y0 = mpf(L[i, 0]) + mpf(L[i, 1]), mpf(L[i, 2]) + mpf(L[i, 3])
    for sd in (1, -1):
        # the slope is adjusted so that D(c)=0 with 60 digits
        def sEx(x, y, n=110):
            o = []
            for _ in range(n):
                x, y = F(x, y)
                o.append(x)
            s = mpf(".5")
            for X in reversed(o):
                s = 1 / (B * s + 2 * A * X)
            return s

        m = 2 * A * x0 + B * sEx(x0, y0)
        K = mpf((L[i, 6] + L[i, 7]) / 2)
        n = 64
        s = [sd * H0 * (mpf("1.002") + mpf("0.195") * k / n) for k in range(n + 1)]
        P = [(x0 + t, y0 + m * t + K * t * t / 2) for t in s]
        T = [(mpf(1), m + K * t) for t in s]
        alive = [True] * n
        pr = [0] * n
        j0 = None
        for j in range(1, 119):
            T = [(-2 * A * p[0] * t[0] + t[1], B * t[0]) for p, t in zip(P, T)]
            P = [F(*p) for p in P]
            r = []
            for p, t in zip(P, T):
                mu = t[1] / t[0]
                r.append(None)
                if abs(p[0]) <= 0.121 and abs(mu) <= 0.251:
                    sg = sE(*p)
                    if 0.269 <= sg <= 0.461:
                        r[-1] = float((mu - B * mpf(sg)) / (2 * A) - p[0]) * (1 if t[0] * sd > 0 else -1)
            for k in range(n):
                a, b = r[k], r[k + 1]
                if a is None and b is None:
                    continue
                if a is None or b is None:
                    a = b = a if b is None else b
                lo, hi = min(a, b), max(a, b)
                if hi >= -1.2 * Hp and lo <= (2 * N + 1) * 1.2 * Hp:
                    alive[k] = False
                elif min(abs(lo), abs(hi)) < 3e-5:
                    pr[k] = j
            if j >= 41:
                g = 0.0
                for k in range(n):
                    if alive[k] and (pr[k] == 0 or pr[k] + 41 <= j):
                        g += float(abs(P[k + 1][0] - P[k][0]))
                        if g >= 4e-3:
                            j0 = j
                            break
                    else:
                        g = 0.0
                if j0:
                    break
        print("x %.12f side %+d: j0 = %s, cells removed %d/64" % (L[i, 0], sd, j0, alive.count(False)))
        late += j0 is None or j0 > 118
print("contradictions with j0<=118:", late)

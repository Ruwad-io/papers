#!/usr/bin/env python3
"""Test of the section on long arcs and neighbouring tips, on true orbits of S+, 330 digits, without intervals. It
proves nothing.

A chain: a point s of S+ (T+(s,0)), moved a little at each visit of Z, in order to pass at a distance r from a
fold; ln r is uniform in [1.05 H, 3e-4]. Then the whole orbit of the final point is read again: at each passage
(|D|<3e-4, |x|<=.12, |slope|<=1/4) there must be a fold on the leaf, or a tip of the orbit just before a virtual
fold of (C5). The distortion and the numbers Y_k are tested too.

USAGE.  arcs_test.py seed chains passages tip.txt widths.txt chains.txt pairs.txt [p]
        p: probability of choosing an ordinary visit of Z (default .8); the visits close to a fold of (C5) are
        always chosen.
        WITHOUT="22" (environment): negative test, the step 22 is removed from the list of (C5).
"""

import sys, random, math, re
from mpmath import mp, mpf

mp.dps = 330
A = mpf(7) / 5
B = mpf(3) / 10
d0 = 3e-4
t = [l.split() for l in open(sys.argv[4]) if l.startswith("T ")][0]
TX, TY, RS = mpf(t[1]), mpf(t[2]), mpf(t[4])
R = [list(map(float, l.split())) for l in open(sys.argv[5])]
Yk = [float(z) for z in re.findall(r"Y_k >= ([0-9.e+-]+)", open(sys.argv[6]).read())]
import os

PASSAGE_STEPS = {22, 31, 37, 49, 50, 52, 56, 58, 59} - {int(z) for z in os.environ.get("WITHOUT", "").split()}
CO = [list(map(float, l.split())) for l in open(sys.argv[7]) if l[0] != "#"]
PV = float(sys.argv[8]) if len(sys.argv) > 8 else 0.8
near_ = lambda x, y: any(abs(c[1] - x) < 1e-3 and abs(c[3] - y) < 1e-6 for c in CO)
width = lambda x, y: min([1.065e-7] + [r[2] for r in R if abs(r[0] - x) < 1e-6 and abs(r[1] - y) < 1e-6])
import numpy as np

np.seterr(all="ignore")  # orbits that escape to infinity

GR = sorted({(round(c[1], 9), round(c[3], 10), round(c[5], 9)) for c in CO})
GR = [g for i, g in enumerate(GR) if all(abs(g[0] - h[0]) + abs(g[1] - h[1]) > 2e-6 for h in GR[:i])]


def aim(s, t, lim, target):
    # scans [s-lim,s+lim] in floating point, from the time when its image has length ~1e-3; returns the pairs
    # (s',time) whose image is close to the fold cib
    lim = abs(lim)
    J = orbit_(s, t)[t]
    while abs(J[0][1]) * lim < mpf("1e-3"):
        J = step(J)
        t += 1
    h = min(lim, mpf("3e-3") / abs(J[0][1]))
    u = np.linspace(-1, 1, 2000001)
    x = float(J[0][0]) + float(J[0][1] * h) * u
    y = float(J[1][0]) + float(J[1][1] * h) * u
    for j in range(1, 38):
        x, y = 1 - 1.4 * x * x + y, 0.3 * x
        if j > 8:
            k = np.flatnonzero(
                (abs(x - target[0]) < 4e-4)
                & (abs(y - target[1] - target[2] * (x - target[0])) < 1e-7 + 0.2 * (x - target[0]) ** 2)
            )
            for i in random.sample(list(k), min(4, len(k))):
                yield s + h * mpf(float(u[i])), t + j


random.seed(int(sys.argv[1]))
NC, NP = int(sys.argv[2]), int(sys.argv[3])


# one step of the map, for a curve given by its position and derivatives
def step(J):
    (x, x1, x2), (y, y1, y2) = J
    return ((1 - A * x * x + y, -2 * A * x * x1 + y1, -2 * A * (x1 * x1 + x * x2) + y2), (B * x, B * x1, B * x2))


# the starting segment S+
def dep(s):
    return ((TX + s, mpf(1), mpf(0)), (TY, mpf(0), mpf(0)))


def sig(x, y, n=60):  # inverse of the contracted slope, 60 steps of future
    o = []
    for _ in range(n):
        o.append(x)
        x, y = 1 - A * x * x + y, B * x
        if abs(x) > 2:
            break
    u, v = mpf(0), mpf(1)
    for x in reversed(o):
        u, v = v / B, u + 2 * A * x * v / B
        q = abs(u) + abs(v)
        u /= q
        v /= q
    return u / v


# D, slope and sigma at a point; None if no passage is possible
def info(J):
    (x, x1, _), (y, y1, _) = J
    m = y1 / x1
    if abs(x) > 0.13 or abs(m) > 0.27:
        return None
    s = sig(1 - A * x * x + y, B * x)
    return (m - B * s) / (2 * A) - x, m, s


CA = {}


def dvirt(J):  # signed distance, in x, to the zero of D on the leaf prolonged by its osculating parabola
    (x, x1, x2), (y, y1, y2) = J
    m = y1 / x1
    k = (x1 * y2 - x2 * y1) / x1**3
    DD = lambda u: (m + k * u - B * sig(1 - A * (x + u) ** 2 + y + m * u + k * u * u / 2, B * (x + u))) / (
        2 * A
    ) - (x + u)
    a, b = mpf(0), DD(mpf(0))
    fa = b
    for _ in range(9):
        fb = DD(b)
        if fb == fa or abs(fb) < mpf(10) ** -40:
            break
        a, fa, b = b, fb, b - fb * (b - a) / (fb - fa)
    return b


# the orbit up to time n, with its derivatives
def orbit_(s, n):
    o = CA.get(s)
    if o is None:
        if len(CA) > 8:
            CA.clear()
        o = CA[s] = [None, dep(s)]
    while len(o) <= n:
        o.append(step(o[-1]))
    return o  # o[t]: time t (T at time 1)


def zero(s, t, w):  # zero of D at time t, in s'; w=D(s)
    a, fa = s, w
    J = orbit_(s, t)[t]
    b = s + w / J[0][1]
    for _ in range(12):
        z = info(orbit_(b, t)[t])
        if z is None:
            return None
        fb = z[0]
        if abs(fb) < mpf(10) ** -60 or fb == fa:
            return b
        a, fa, b = b, fb, b - fb * (b - a) / (fb - fa)
    return b


st = dict(chains=0, passages=0, true=0, virtual=0, in_a_hole=0, bad_stops=0)
pb = []
rank = [9e99] * 24
min_dist = 9e9
mv = 9e9
steps_v = {}
dis = 0.0
nw = 0
curvature = 0.0
old = 0.0
long_ = 0
for ch in range(NC):
    s = RS * mpf(random.uniform(-0.55, 0.55))
    t = 143
    prev = None
    npa = 0
    skipped = False
    while npa < NP and t < 142 + 75 * NP:
        if random.random() < 0.5 and npa < NP - 1 and not skipped:
            skipped = True
            r = random.choice((1, -1)) * mpf(math.exp(random.uniform(math.log(1.05 * 1.065e-7), math.log(2e-5))))
            found = False
            st["scans"] = st.get("scans", 0) + 1
            for s1, t1 in aim(
                s,
                t,
                mpf("4e-3") / orbit_(s, 142)[142][0][1] if prev is None else abs(prev[0] / prev[1]) / 4,
                random.choice(GR),
            ):
                ok = False
                for _ in range(16):
                    J = orbit_(s1, t1)[t1]
                    q = info(J)
                    if q is None:
                        break
                    if abs(q[0] - r) < abs(r) * mpf("1e-9"):
                        ok = True
                        break
                    s1 += (q[0] - r) / J[0][1]
                if not ok:
                    continue
                xx, yy = J[0][0] + r, J[1][0] + q[1] * r  # the fold, up to r^2
                if any(abs(c[1] - xx) < 2e-7 and abs(c[3] - yy) < 3e-9 for c in CO):
                    found = True
                    break
            if found:
                s = s1
                t = t1 + 1
                prev = (r, orbit_(s, t1)[t1][0][1])
                npa += 1
                skipped = False
                st["aimed"] = st.get("aimed", 0) + 1
                continue
        o = orbit_(s, t)
        z = info(o[t])
        g = o[t][0][1]
        if z and 0.28 <= z[2] <= 0.45 and abs(z[1]) < 0.2 and abs(z[0]) < 0.09:
            H = width(float(o[t][0][0]), float(o[t][1][0]))
            good = near_(float(o[t][0][0] + z[0]), float(o[t][1][0] + z[1] * z[0]))
            r = random.choice((1, -1)) * mpf(
                math.exp(random.uniform(math.log(1.05 * H), math.log(4e-5 if good else d0)))
            )
            lim = mpf("4e-3") / orbit_(s, 142)[142][0][1] if prev is None else abs(prev[0] / prev[1]) / 4
            if abs((z[0] - r) / g) < abs(lim) and (good or random.random() < PV):
                s1 = s
                ok = True
                for _ in range(14):
                    J = orbit_(s1, t)[t]
                    q = info(J)
                    if q is None or abs(s1 - s) > abs(lim) * 2:
                        ok = False
                        break
                    if abs(q[0] - r) < abs(r) * mpf("1e-9"):
                        break
                    s1 += (q[0] - r) / J[0][1]
                if ok:
                    s = s1
                    prev = (r, orbit_(s, t)[t][0][1])
                    npa += 1
                    skipped = False
        t += 1
    last = t
    o = orbit_(s, last)
    st["chains"] += 1
    folds = []
    passed = []
    for t in range(143, last):
        z = info(o[t])
        if z is None or abs(z[0]) >= d0 or abs(z[1]) > 0.25 or abs(o[t][0][0]) > 0.12 or not 0.27 <= z[2] <= 0.46:
            continue
        x, y = float(o[t][0][0]), float(o[t][1][0])
        g = o[t][0][1]
        st["passages"] += 1
        H = width(x, y)
        k = float((o[t][0][1] * o[t][1][2] - o[t][1][1] * o[t][0][2]) / o[t][0][1] ** 3)
        curvature = max(curvature, abs(k))
        nv = [abs(o[t - i][0][1]) + abs(o[t - i][1][1]) for i in range(20)]
        old = max(old, float(max(nv[1:]) / nv[0]))
        aim_x = s + z[0] * mpf("1.08") / g
        tip = [(u, su) for u, su in folds if (su - s) * (su - aim_x) < 0]
        if not tip:
            sc = zero(s, t, z[0])
            if sc is None:
                pb.append((ch, t, "no zero", x))
                continue
            Jc = orbit_(sc, t)[t]
            d = float(abs(Jc[0][0] - o[t][0][0]))
            tip = [(u, su) for u, su in folds if (su - s) * (su - sc) < 0]
        if tip:  # a tip before the zero: virtual fold
            u, su = max(tip) if len(tip) == 1 else min(tip, key=lambda q: abs(q[1] - s))
            Jp = orbit_(su, t)[t]
            dv = dvirt(o[t])
            d = float(abs(dv))
            ec = float(dv * mp.sign(Jp[0][0] - o[t][0][0]) - abs(Jp[0][0] - o[t][0][0]))
            st["virtual"] += 1
            steps_v[t - u] = steps_v.get(t - u, 0) + 1
            mv = min(mv, ec)
            sx = su + (s - su) / abs(s - su) * H / abs(orbit_(su, u)[u][0][1])
            ell = float(abs(orbit_(sx, t)[t][0][0] - Jp[0][0]))
            if ell >= 1.2e-3:
                long_ += 1
            if t - u not in PASSAGE_STEPS or ec < 1.19e-6 or d < 1.19e-6:
                pb.append((ch, t, "virtual not in the list", t - u, ec, d, x))
        else:
            st["true"] += 1
            min_dist = min(min_dist, d / H)
            folds.append((t, sc))
            if d < H:
                st["in_a_hole"] += 1
                break
        for i, (tt, dd, gg) in enumerate(reversed(passed)):
            if i < 24:
                rank[i] = min(rank[i], float(dd * abs(g / gg)) / Yk[i])
        passed.append((t, d, g))
        if not tip and len(folds) > 1:  # W: hole of c' and 450 times its length, on the side of q
            e = 1 if s > sc else -1
            gx = abs(Jc[0][1])
            W = [sc + e * mpf(f) * mpf(H) / gx for f in (-1.1, -0.5, 0.5, 1.1, 30, 100, 250, 500, 800, 1080)]
            lo, hi = min(W), max(W)
            touched = any(
                lo < su + width(0, 0) / abs(orbit_(su, u)[u][0][1])
                and hi > su - width(0, 0) / abs(orbit_(su, u)[u][0][1])
                for u, su in folds[:-1]
            )
            if not touched:
                nw += 1
                v = [float(mp.log(abs(orbit_(q, t)[t][0][1]))) for q in W]
                dis = max(dis, max(v) - min(v))
print(st, "; contradictions", len(pb), pb[:3])
print(
    "distance / H at the true folds >= %.4f; steps of the tips in front of a virtual fold %s, distance tip - fold >= %.4g, long half-holes %d"
    % (min_dist, dict(sorted(steps_v.items())), mv, long_)
)
print(
    "curvature <= %.4f; vectors of the 19 preceding steps / present <= %.4f; distortion on W <= %.4f (%d arcs)"
    % (curvature, old, dis, nw)
)
print("distance x stretch / Y_k:", " ".join("%.3g" % z for z in rank if z < 9e98))

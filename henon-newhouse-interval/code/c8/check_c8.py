#!/usr/bin/env python3
"""Independent test of (C8), 90 digits (mpmath), without intervals: true leaves. It proves nothing.

n random folds; starts at a distance d in [H,3e-4] on both sides, with ln d uniform. For each start, the first
arrival (|x|<=.12, |slope|<=1/4, sigma in [.27,.46], fold at <=3e-4) must be one of the edges, with a lower
bound <= the stretch. The same orbit is then followed until its k-th arrival, and distance x stretch is compared
with the numbers Y_k of the article.

USAGE.  check_c8.py list.txt widths.txt seed n ranks edges...
"""

import sys, random, math
from mpmath import mp, mpf, sqrt

mp.dps = 90
A = mpf(7) / 5
B = mpf(3) / 10
F = lambda x, y: (1 - A * x * x + y, B * x)
inv = lambda x, y: (y / B, x - 1 + A * (y / B) ** 2)


# one step of the map, for a curve given by its position and derivatives
def step(J):
    (x, x1, x2), (y, y1, y2) = J
    return ((1 - A * x * x + y, -2 * A * x * x1 + y1, -2 * A * (x1 * x1 + x * x2) + y2), (B * x, B * x1, B * x2))


# inverse slope of the contracted direction at the point (x,y)
def sigE(x, y):
    o = [(x, y)]
    for _ in range(60):
        x, y = F(x, y)
        if abs(x) > 2 or abs(y) > 1:
            break
        o.append((x, y))
    u, v = mpf(0), mpf(1)
    for x, y in reversed(o[:-1]):
        u, v = v / B, u + 2 * A * x * v / B
        s = abs(u) + abs(v)
        u /= s
        v /= s
    return u / v


# the function D of the article for a curve J; it vanishes at a fold
def D(J):
    x, y = J[0][0], J[1][0]
    return (J[1][1] / J[0][1] - B * sigE(*F(x, y))) / (2 * A) - x


# x, y, y', y'' of the curve as a graph over the x-axis
def graph(J):
    (x, x1, x2), (y, y1, y2) = J
    return x, y, y1 / x1, (x1 * y2 - x2 * y1) / x1**3


L = sorted(list(map(float, l.split())) for l in open(sys.argv[1]))
R = [list(map(float, l.split())) for l in open(sys.argv[2])]
random.seed(int(sys.argv[3]))
n = int(sys.argv[4])
ranks = int(sys.argv[5])
AR = {}
FA = {}
for f in sys.argv[6:]:
    for l in open(f):
        t = l.split()
        if t[0] == "#":
            cr, s0, d0, nc = float(t[2]), float(t[4]), float(t[6]), int(t[8])
        elif t[0] == "F":
            FA[int(t[1])] = tuple(map(float, t[2:]))
        elif t[0] == "A":
            a, b, c, u, v = map(int, t[1:6])
            AR.setdefault((a, b), []).append((c, u, v, float(t[6])))
width = lambda x, y: min([1.065e-7] + [r[2] for r in R if abs(r[0] - x) < 1e-6 and abs(r[1] - y) < 1e-6])
class_of = lambda d: max(0, min(nc - 1, int(math.floor(math.log(d / s0) / math.log(cr)))))
families_ = lambda x, y, e: [f for f, (a, b, c, d) in FA.items() if a - e <= x <= b + e and c - e <= y <= d + e]
Yn = [1.5e-10, 4.5e-7, 4.5e-7, 4.7e-4, 1.3e-3, 2.6e-2, 0.24, 30, 720, 1.4e4, 1.3e5, 1.6e7, 3.9e8, 7.9e9]
st = dict(folds=0, skipped=0, starts=0, hole=0, no_family=0)
pb = []
mi = [9e99] * 14
E = 9e99
tight = 9e99
for q in random.sample(L, min(n, len(L))):
    xh, xl, yh, yl = q[:4]
    p = [(mpf(xh) + mpf(xl), mpf(yh) + mpf(yl))]
    for _ in range(19):
        p.append(inv(*p[-1]))
    if any(abs(a) > 1.5 for a, _ in p):
        st["skipped"] += 1
        continue
    best = None
    for e in ((1, 0), (0, 1), (0.75, 0.65), (0.75, -0.65)):
        J = ((p[19][0], mpf(e[0]), mpf(0)), (p[19][1], mpf(e[1]), mpf(0)))
        for _ in range(19):
            J = step(J)
        w = abs(J[0][1])
        if best is None or w > best[0]:
            best = (w, e)
    e = best[1]

    # the true leaf: 19 images of a straight segment
    def leaf(t):
        J = ((p[19][0] + t * e[0], mpf(e[0]), mpf(0)), (p[19][1] + t * e[1], mpf(e[1]), mpf(0)))
        for _ in range(19):
            J = step(J)
        return J

    t = mpf(0)
    J = leaf(t)
    d = D(J)
    dt = d / J[0][1]  # secant method: zero of D
    for _ in range(16):
        t += dt
        J = leaf(t)
        dn = D(J)
        if abs(dn) < mpf(10) ** -75 or dn == d:
            d = dn
            break
        dt = -dn * dt / (dn - d)
        d = dn
    Jc = leaf(t)
    if abs(d) > mpf(10) ** -60 or abs(Jc[0][0]) > 0.12 or abs(Jc[0][0] - p[0][0]) > 1e-7:
        st["skipped"] += 1
        continue
    st["folds"] += 1
    H = width(float(Jc[0][0]), float(Jc[1][0]))
    ff = families_(float(Jc[0][0]), float(Jc[1][0]), 1e-9)

    # the leaf at the abscissa c+s, with unit derivative
    def start(s):
        t1 = t + s / Jc[0][1]
        for _ in range(8):
            J = leaf(t1)
            t1 -= (J[0][0] - Jc[0][0] - s) / J[0][1]
        J = leaf(t1)
        u0 = J[0][1]
        return tuple((a, b / u0, c / u0**2) for a, b, c in J)

    def fold(
        J, lim=mpf("4e-4")
    ):  # signed distance to the fold of the leaf, prolonged by its osculating parabola; None outside the window
        x, y, m, ka = graph(J)
        if abs(x) > 0.125 or abs(m) > 0.26:
            return None
        sg = sigE(*F(x, y))
        if not 0.26 <= sg <= 0.47:
            return None
        DD = lambda u: (m + ka * u - B * sigE(*F(x + u, y + m * u + ka * u * u / 2))) / (2 * A) - (x + u)
        u = mpf(0)
        w = DD(u)
        u1 = w
        if abs(w) > lim:
            return None
        for _ in range(7):
            w1 = DD(u1)
            if w1 == w or abs(w1) < 1e-40:
                break
            u, w, u1 = u1, w1, u1 - w1 * (u1 - u) / (w1 - w)
        return (
            u1,
            float(x + u1),
            float(y + m * u1 + ka * u1 * u1 / 2),
            abs(x) <= 0.12 and abs(m) <= 0.25 and 0.27 <= sg <= 0.46,
        )

    for _ in range(8):
        d = mpf(math.exp(random.uniform(math.log(H), math.log(3e-4))))
        s = random.choice((1, -1)) * d
        # directed choice: s is moved a little, so that one of the first crossings of Z is at distance r from a fold
        J = start(s)
        vis = []
        for j in range(1, 90):
            J = step(J)
            if abs(J[0][0]) > 0.125 or j < 20:
                continue
            z = abs(J[0][1] * s)
            pl = fold(J, min(mpf(".1"), z / 5))
            if pl:
                vis.append((j, pl[0], J[0][1]))
            if z > 3:
                break
        if vis:
            j0, h, g0 = random.choice(vis[:4])
            r0 = random.choice((1, -1)) * mpf(math.exp(random.uniform(math.log(2e-8), math.log(3e-4))))
            s1 = s
            ok = True
            for _ in range(12):
                ds = (h - r0) / g0
                s1 += ds
                if abs(s1) < H or abs(s1) > 3e-4 or s1 * s < 0:
                    ok = False
                    break
                J = start(s1)
                for _ in range(j0):
                    J = step(J)
                pl = fold(J, mpf(".1"))
                if not pl:
                    ok = False
                    break
                h = pl[0]
                g0 = J[0][1]
                if abs(h - r0) < abs(r0) * 1e-6:
                    break
            if ok:
                s = s1
                d = abs(s)
                st["directed"] = st.get("directed", 0) + 1
        J = start(s)
        k = 0
        st["starts"] += 1
        for j in range(1, 420):
            J = step(J)
            if abs(J[0][0]) > 0.12:
                continue
            pl = fold(J)
            if not pl or not pl[3]:
                continue
            u1, xf, yf, _ = pl
            r = float(abs(u1))
            g = float(abs(J[0][1]))
            if r > 3e-4:
                continue
            k += 1
            if k <= 14:
                mi[k - 1] = min(mi[k - 1], g * float(d) / Yn[k - 1])
            if k == 1:
                E = min(E, g / 2.8 / float(d))
                i = class_of(float(d))
                target = families_(xf, yf, 2e-8)
                ok = False
                res = []
                for f in ff:
                    for c, u_, v, b in AR.get((f, i), []):
                        z = class_of(r) if r >= s0 else 0
                        if b <= g * (1 + 1e-9) and (c == 65535 or c in target and u_ - 1 <= z <= v + 1):
                            ok = True
                            res.append((c == 65535, g / b))
                if not target:
                    st["no_family"] += 1
                if ok:
                    dd = [z for z in res if not z[0]]
                    st["edges" if dd else "exits"] = st.get("edges" if dd else "exits", 0) + 1
                    if dd:
                        tight = min(tight, min(z[1] for z in dd))
                else:
                    pb.append((float(Jc[0][0]), float(s), j, g, r, xf, target))
            if r < width(xf, yf):
                st["hole"] += 1
                break
            if k >= ranks:
                break
print(st, "; contradictions", len(pb), pb[:3])
print("E observed %.4g; stretch / lower bound of the edge >= %.4f" % (E, tight))
print("distance x stretch / Y_k of the article:", " ".join("%.2g" % z for z in mi if z < 9e98))

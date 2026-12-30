#!/usr/bin/env python3
"""Independent test of (C7), 90 digits (mpmath), without intervals: true leaves. It proves nothing.

At each step until an end, the zeros of D on the true leaf (change of sign between 45 points of [1.1e-11,H], then
secant method), the statements (1), (2), (4), (5), (6) of c7.rs, and the distance >2e-9 from the arc A to the folds.

USAGE.  check_c7.py list.txt widths.txt seed n [passages.txt word]
        n random folds, or n folds taken from the lines "word x y side step" that c7 prints with DBG=1; both
        sides
"""

import sys, random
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


L = [list(map(float, l.split())) for l in open(sys.argv[1])]
R = [list(map(float, l.split())) for l in open(sys.argv[2])]
random.seed(int(sys.argv[3]))
n = int(sys.argv[4])
if len(sys.argv) > 6:
    P = [l.split() for l in open(sys.argv[5]) if l.startswith(sys.argv[6] + " ")]
    gr = {}
    for z in P:
        gr.setdefault((round(float(z[1]), 7), round(float(z[2]), 6), z[4]), []).append((float(z[1]), float(z[2])))
    print("groups (x,y,step):", len(gr))
    target = [random.choice(gr[k]) for k in random.sample(sorted(gr), min(n, len(gr)))]
    L = [min(L, key=lambda q: (abs(q[0] - x) + abs(q[2] - y))) for x, y in target]
width = lambda x, y: min([1.065e-7] + [r[2] for r in R if abs(r[0] - x) < 1e-6 and abs(r[1] - y) < 1e-6])
st = dict(folds=0, skipped=0, sides=0, end1=0, end2=0, end3=0, no_end=0, outside=0, long=0, c5=0, case5=0, case6=0)
pb = []
mi = dict(first_fold=999, ratio=9e9, fold_tip=9.0, arcA=9.0, zone=0.0, long_step=999, e3=0.0, D_tip=0.0)


# true if a passage is possible at this point (with a margin g)
def window(J, g=0):
    x = J[0][0]
    if abs(x) > 0.12 + g:
        return False
    m = J[1][1] / J[0][1]
    return abs(m) <= 0.25 + g and 0.27 - g <= sigE(*F(x, J[1][0])) <= 0.46 + g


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

    # the point of the leaf at the abscissa c+s
    def pt(s):  # point of the leaf at the abscissa c+s, jets
        X = Jc[0][0] + s
        tt = t + s / Jc[0][1]
        for _ in range(9):
            K = leaf(tt)
            tt -= (K[0][0] - X) / K[0][1]
        return leaf(tt)

    # image of the point s after j steps
    def at_step(s, j):
        K = pt(s)
        for _ in range(j):
            K = step(K)
        return K

    for side in (1, -1):
        st["sides"] += 1
        ss = [mpf("1.1e-11"), mpf("1e-10"), mpf("1e-9")] + [
            mpf("3e-9") * (mpf(H) / mpf("3e-9")) ** (mpf(i) / 41) for i in range(42)
        ]
        K = [step(pt(side * s)) for s in ss]
        T = step(Jc)
        # points of the half-hole for (6): 1e-11 to 2e-8
        S6 = [mpf(10) ** -11 * mpf(2000) ** (mpf(i) / 6) for i in range(7)]
        Z = [step(pt(side * s)) for s in S6]
        V = ((T[0][0], mpf(1), mpf(0)), (T[1][0], mpf(0), mpf(0)))
        close = {0: 0, 1: 0, 2: 0}
        end = None
        nm = lambda s: min(range(3, 45), key=lambda i: abs(ss[i] - s))
        im = nm(H / 2)
        arcs = [(3, 44), (im, 44), (3, im)]
        for j in range(2, 115):
            T = step(T)
            V = step(V)
            K = [step(k) for k in K]
            Z = [step(k) for k in Z]
            x = T[0][0]
            ab = [abs(k[0][0] - x) for k in K]
            length_ = ab[-1]
            ok = [window(k) for k in K]
            d = [D(k) if o else None for k, o in zip(K, ok)]
            # (5)
            G = V  # direction at the tip: image of the horizontal
            if j >= 22 and abs(x) <= 0.13 and abs(G[1][1] / G[0][1]) <= 0.3 and length_ - ab[0] <= 4.6e-4:
                st["case5"] += 1
                z = float(ab[0] / length_)
                mi["zone"] = max(mi["zone"], z)
                z > 0.01 and pb.append(("end zone", j, z))
            # (6)
            if j >= 22:
                for z in Z[6:] if j <= 31 else Z if j <= 37 else Z[:1]:
                    m = z[1][1] / z[0][1]
                    if abs(z[0][0]) <= 0.0934 and abs(m) <= 0.171 and window(z) and abs(D(z)) <= 3e-4:
                        st["case6"] += 1
                        z0 = float(abs(D(G)))
                        mi["D_tip"] = max(mi["D_tip"], z0)
                        (z0 > 3.2e-4 or not window(G)) and pb.append(("(6)", j, float(Jc[0][0]), z0))
            zeros_ = [i for i in range(44) if d[i] is not None and d[i + 1] is not None and d[i] * d[i + 1] < 0]
            for a, (u, v) in enumerate(arcs):
                w = [abs(d[i]) for i in range(u, v + 1) if d[i] is not None]
                w = min(w) if w else 9
                if any(u <= i < v for i in zeros_):
                    w = 0
                if a == 0 and not zeros_:
                    mi["arcA"] = min(mi["arcA"], float(w))
                if a == 0 and not zeros_ and w < 2e-9:
                    pb.append(("arc A too close", j, side, float(Jc[0][0]), float(w)))
                if w < 3e-5:
                    close[a] = j
            if zeros_:
                mi["first_fold"] = min(mi["first_fold"], j)
                mi["fold_tip"] = min(mi["fold_tip"], float(ab[zeros_[0]]))
                j < 49 and pb.append(("fold before step 49", j, float(Jc[0][0])))
                end = "end1"
                break
            if ok[0] or window(G, 5e-4):
                sgn_ = 1 if K[-1][0][0] > x else -1
                d0 = D(G)
                r = d0 * sgn_
                if r > 0 and r < 4.7e-4:  # c' farther on the leaf than X*: secant method
                    s1 = ss[-1]
                    d1 = D(K[-1])
                    s2 = s1 * sqrt(abs(d0) / length_)
                    zz = None
                    for _ in range(25):
                        k2 = at_step(side * s2, j)
                        d2 = D(k2)
                        if abs(d2) < 1e-25:
                            zz = k2
                            break
                        if d2 == d1:
                            break
                        s1, d1, s2 = s2, d2, s2 - d2 * (s2 - s1) / (d2 - d1)
                        if not 0 < s2 < 1e-2:
                            break
                    if zz is None:
                        pb.append(("secant", j, float(Jc[0][0]), float(r)))
                    elif window(zz):
                        h = width(float(zz[0][0]), float(zz[1][0]))
                        rr = float(abs(zz[0][0] - x)) / h
                        st["outside"] += 1
                        mi["ratio"] = min(mi["ratio"], rr)
                        rr < 4001.2 and pb.append(("(2)", j, float(Jc[0][0]), rr, h))
                if -3.6e-4 < r < 0:
                    if length_ < 1.2e-3:
                        st["c5"] += 1
                    else:
                        st["long"] += 1
                        mi["long_step"] = min(mi["long_step"], j)
                        j < 41 and pb.append(("(4) step", j))
                        if length_ - ab[3] <= 4.4e-3:
                            mi["e3"] = max(mi["e3"], float(ab[3]))
                            ab[3] > 1e-4 and pb.append(("(4) point 3e-9", j, float(ab[3])))
                        end = "end3"
                        break
            if j >= 41 and any(
                abs(K[v][0][0] - K[u][0][0]) >= 4e-3 and j - close[a] >= 41 for a, (u, v) in enumerate(arcs)
            ):
                end = "end2"
                break
        st[end or "no_end"] += 1
print(st, "; contradictions", len(pb))
print({a: float("%.4g" % b) for a, b in mi.items()})
for z in pb[:12]:
    print("  ", z)

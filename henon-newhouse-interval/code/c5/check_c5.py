#!/usr/bin/env python3
"""Independent test of (C5), 90 digits (mpmath), without intervals: true curves. It proves nothing.

1. List: at each step, a virtual fold is searched beyond the tip and compared with the certified pairs.
2. Distance between leaf and prolongation at the same abscissa: position, slope, second derivative, compared
   with the bounds of gap.rs.

USAGE.  check_c5.py list.txt pairs.txt seed n1 n2 [H]     n1 folds from the pairs, n2 random folds from the list
"""

import sys, random
from mpmath import mp, mpf, sqrt

mp.dps = 90
A = mpf(7) / 5
B = mpf(3) / 10
E0, E1, E2 = mpf("1.1e-21"), mpf("5.7e-16"), mpf("1.4e-7")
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
C = [list(map(float, l.split())) for l in open(sys.argv[2])]
random.seed(int(sys.argv[3]))
n1, n2 = int(sys.argv[4]), int(sys.argv[5])
H0 = float(sys.argv[6]) if len(sys.argv) > 6 else None
par = sorted(set(int(c[13]) for c in C))
samples = []
for i in range(n1):  # the same number of samples for each step
    j = par[i % len(par)]
    c = random.choice([c for c in C if int(c[13]) == j])
    samples.append((c[1], c[2], c[3], c[4], c[22], c))
for q in random.sample(L, n2):
    samples.append((q[0], q[1], q[2], q[3], H0 or 1.065e-7, None))
st = dict(folds=0, skipped=0, passages=0, common=0, outside=0, missing=0, gaps=0)
rat = [mpf(0)] * 3
pb = []
pmin = mpf(9)
for xh, xl, yh, yl, H, cc in samples:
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
    Fc = F(Jc[0][0], Jc[1][0])
    seen = []

    # image after j steps of the horizontal line through F(c)
    def prolongation(u, j):
        J = ((Fc[0] + u, mpf(1), mpf(0)), (Fc[1], mpf(0), mpf(0)))
        for _ in range(j - 1):
            J = step(J)
        return J

    # the point of the leaf at the abscissa c+s
    def pt(s):  # point of the leaf at the abscissa c+s, jets
        X = Jc[0][0] + s
        tt = t + s / Jc[0][1]
        for _ in range(9):
            K = leaf(tt)
            tt -= (K[0][0] - X) / K[0][1]
        return leaf(tt)

    G = ((Fc[0], mpf(1), mpf(0)), (Fc[1], mpf(0), mpf(0)))
    ends = [pt(mpf(H)), pt(-mpf(H))]
    pts = [step(K) for K in ends]
    for j in range(2, 105):
        G = step(G)
        pts = [step(K) for K in pts]
        x = G[0][0]
        m = G[1][1] / G[0][1]
        length_ = min(abs(K[0][0] - x) for K in pts)
        if length_ > 4e-3 and j >= 41:
            break
        if abs(x) > 0.12 or abs(m) > 0.25:
            continue
        sg = sigE(*F(x, G[1][0]))
        if not 0.27 <= sg <= 0.46:
            continue
        d = (m - B * sg) / (2 * A) - x
        sgn_ = 1 if G[0][1] < 0 else -1
        r = d * sgn_
        if r > 0 and r < length_:
            break  # fold in the half-hole: end 1
        if r >= 0 or -r > 3.86e-4 or length_ >= 1.2e-3:
            continue
        st["passages"] += 1
        W = G[0][1]
        u = d / W
        dp = d
        for _ in range(10):
            K = prolongation(u, j)
            dn = D(K)
            if abs(dn) < mpf(10) ** -40:
                break
            u2 = u - dn * (d / W if dp == d and u == d / W else du) / (dn - dp)
            du = u2 - u
            u = u2
            dp = dn
        dist = abs(prolongation(u, j)[0][0] - x)
        pmin = min(pmin, dist)
        seen.append(j)
        # corresponding certified pair
        z = [
            c
            for c in C
            if int(c[13]) == j
            and abs(c[1] - float(Jc[0][0])) < 2e-9
            and abs((c[3] - float(Jc[1][0])) - c[5] * (c[1] - float(Jc[0][0])))
            < 3e-16 + 1e-7 * abs(c[1] - float(Jc[0][0]))
        ]
        if not z:
            st["missing"] += 1
            pb.append(("missing", j, float(Jc[0][0]), float(d)))
            continue
        st["common"] += 1
        lo, hi = min(c[14] for c in z), max(c[15] for c in z)
        if not lo * (1 + 1e-9) - 1e-9 <= r <= hi * (1 - 1e-9) + 1e-9:
            st["outside"] += 1
            pb.append(("outside", j, float(r), lo, hi))
        # distance leaf - prolongation at the same abscissa, from X* to 3.6e-4 from the tip
        s1 = sqrt(mpf("3.6e-4") / (mpf("1.34") * abs(W)))
        for sgn in (1, -1):
            for i in range(5):
                s = sgn * mpf(H) * (s1 / mpf(H)) ** (mpf(i) / 4)
                K = pt(s)
                for _ in range(j):
                    K = step(K)
                g = graph(K)
                u = (g[0] - x) / W
                for _ in range(10):
                    M = prolongation(u, j)
                    u -= (M[0][0] - g[0]) / M[0][1]
                q = graph(prolongation(u, j))
                e_ = [abs(g[a] - q[a]) for a in (1, 2, 3)]
                for a, (v, b) in enumerate(zip(e_, (E0, E1, E2))):
                    rat[a] = max(rat[a], v / b)
                if any(v > b for v, b in zip(e_, (E0, E1, E2))):
                    st["gaps"] += 1
                    pb.append(("gap", j, float(s), [float(v) for v in e_]))
    if cc is not None and int(cc[13]) not in seen:
        pb.append(("pair not seen", int(cc[13]), cc[1], seen))
print(st, "; contradictions", st["missing"] + st["outside"] + st["gaps"])
print(
    "distance tip - virtual fold >= %.4e; measured distances / bounds: position %.4f, slope %.4f, second derivative %.4f"
    % (float(pmin), *[float(z) for z in rat])
)
for z in pb[:12]:
    print("  ", z)

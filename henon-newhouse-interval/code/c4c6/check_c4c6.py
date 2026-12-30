#!/usr/bin/env python3
"""Independent test of (C4)(2) and (C6), 50 digits (mpmath), without intervals: true curves. It proves nothing.

USAGE.  check_c4c6.py table.bin list.txt seed number_of_folds
        list.txt: LIST=list.txt c4 table.bin 3e-17 threads.  Columns 11 and 12 are optional: required side and
        distance to the fold.
OUTPUT. "contradictions 0", then the largest values that were seen.
"""

import sys, struct, random, math
from mpmath import mp, mpf, sqrt, log

mp.dps = 50
A = mpf(7) / 5
B = mpf(3) / 10
b = open(sys.argv[1], "rb").read()
k, _, nx, ny, x0, y0, n = struct.unpack_from("<7i", b, 0)
h = 2.0**-k
T = {}
for q in range(n):
    o = 36 + q * 44
    i, j, z = struct.unpack_from("<3i", b, o)
    T[i, j] = (z,) + struct.unpack_from("<4d", b, o + 12)


# cell of the table that contains the point
def cell(x, y):
    return T.get((math.floor(float(x) / h) - x0, math.floor(float(y) / h) - y0))


F = lambda x, y: (1 - A * x * x + y, B * x)
inv = lambda x, y: (y / B, x - 1 + A * (y / B) ** 2)


def step(J):  # jet of order 3 of a curve: (x,y) and derivatives 1, 2, 3
    (x, x1, x2, x3), (y, y1, y2, y3) = J
    return (
        (
            1 - A * x * x + y,
            -2 * A * x * x1 + y1,
            -2 * A * (x1 * x1 + x * x2) + y2,
            -2 * A * (3 * x1 * x2 + x * x3) + y3,
        ),
        (B * x, B * x1, B * x2, B * x3),
    )


def sigE(x, y):  # inverse slope of the contracted direction at the point (x,y)
    o = [(x, y)]
    for _ in range(45):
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


# the function D of the article for a leaf of slope m; it vanishes at a fold
def D(x, y, m):
    return (m - B * sigE(*F(x, y))) / (2 * A) - x


# length of the tangent vector
def length(J):
    x1, y1 = J[0][1], J[1][1]
    return sqrt(x1 * x1 + y1 * y1)


# determinants of the derivatives
def dets(J):
    (x, x1, x2, x3), (y, y1, y2, y3) = J
    return x1 * y2 - x2 * y1, x1 * y3 - x3 * y1, x1 * x2 + y1 * y2


def stable_state(
    H,
):  # condition at the stops: derivative <= 60, or part older than 19 steps <= 5e-5 and derivative of the rest <= 60
    J = H[-1]
    l = length(J)
    d, e, g = dets(J)
    der = lambda d, e: abs((e / l**3 - 3 * d * g / l**5) / l)
    if der(d, e) <= 60:
        return True, float(der(d, e)), 0.0
    if len(H) < 21:
        return False, float(der(d, e)), 0.0
    do, eo, _ = dets(H[-20])
    q = (-B) ** 19
    v = der(d - q * do, e - q * eo)
    o = abs(q * do) / l**3
    return v <= 60 and o <= mpf("5e-5"), float(v), float(o)


# curvature with sign
def curvature(J):
    (x, x1, x2, x3), (y, y1, y2, y3) = J
    return (x1 * y2 - x2 * y1) / length(J) ** 3


L = [list(map(float, l.split())) for l in open(sys.argv[2])]
random.seed(int(sys.argv[3]))
worst = 0
nk = 0
skipped = 0
st = dict(exit=0, stop=0, left=0)
mx = {}


# keeps a maximum
def m_(c, v):
    mx[c] = max(mx.get(c, -9e9), float(v))


pb = []
for q in random.sample(L, int(sys.argv[4])):
    x, y = mpf(q[0]) + mpf(q[1]), mpf(q[2]) + mpf(q[3])
    p = [(x, y)]
    for _ in range(19):
        p.append(inv(*p[-1]))
    if any(abs(a) > 1.5 for a, _ in p):
        skipped += 1
        continue
    # curve: straight segment through c_{-19}, in the direction that is stretched most; curvature 0 at the start
    best = None
    for e in ((1, 0), (0, 1), (0.75, 0.65), (0.75, -0.65)):
        J = ((p[19][0], mpf(e[0]), mpf(0), mpf(0)), (p[19][1], mpf(e[1]), mpf(0), mpf(0)))
        w = [length(J)]
        for _ in range(19):
            J = step(J)
            w.append(length(J))
        if best is None or w[-1] / w[0] > best[0]:
            best = (w[-1] / w[0], e, J, max(w) / w[-1])
    _, e, J0, dom = best
    if dom > 1:
        skipped += 1
        continue

    # the curve at the parameter t
    def point(t):
        J = ((p[19][0] + t * e[0], mpf(e[0]), mpf(0), mpf(0)), (p[19][1] + t * e[1], mpf(e[1]), mpf(0), mpf(0)))
        for _ in range(19):
            J = step(J)
        return J

    def at_abscissa(X):  # Newton
        t = (X - J0[0][0]) / J0[0][1]
        for _ in range(6):
            J = point(t)
            t -= (J[0][0] - X) / J[0][1]
        return point(t)

    # true fold of this curve: zero of D
    X = x
    ok = True
    for _ in range(12):
        J = at_abscissa(X)
        dd = D(J[0][0], J[1][0], J[1][1] / J[0][1])
        X += dd / (1 - 0.0)
    if abs(dd) > 1e-25:
        X0 = X
        pb.append(("fold", q[0], float(dd)))
        continue
    c = X
    # (C4)(2): second derivative as a function of the abscissa
    R = []
    for i in range(-16, 17):
        s = mpf(i) / 16 * mpf("3.2e-4")
        J = at_abscissa(c + s)
        (_, x1, x2, _), (_, y1, y2, _) = J
        R.append((y2 * x1 - x2 * y1) / x1**3 - mpf(q[8]) * s)
    half = (max(R) - min(R)) / 2
    middle = (max(R) + min(R)) / 2
    m_("measured difference/certified difference", half / q[9])
    m_("measured difference", half)
    nk += 1
    if half > q[9] or not q[6] - q[9] <= middle <= q[7] + q[9]:
        pb.append(("C4", q[0], float(half), float(middle), q[6:10]))
    # (C6): from a point at distance d from the fold to the end of the block
    for side, d in (
        [(q[10], mpf(q[11]))]
        if len(q) > 10
        else [(t, mpf(10) ** random.uniform(-11, math.log10(3.01e-4))) for t in (1, -1) for _ in range(4)]
    ):
        if 1:
            J = at_abscissa(c + side * d)
            x1 = J[0][1] * length(J) / abs(J[0][1])
            # derivatives by the length: t=t(l); we keep t and normalize at the end
            l0 = length(J)
            w = [mpf(1)]
            g0 = (J[0][1] * J[0][2] + J[1][1] * J[1][2]) / l0**2
            sg = 1 if J[0][1] * side > 0 else -1
            res = None
            H = [J]
            for j in range(1, 95):
                J = step(J)
                H.append(J)
                l = length(J) / l0
                w.append(l)
                z = cell(J[0][0], J[1][0])
                if z is None:
                    res = "left"
                    break
                m = J[1][1] / J[0][1]
                K = abs(curvature(J))
                za = abs(d * sg * ((J[0][1] * J[0][2] + J[1][1] * J[1][2]) / length(J) ** 2 - g0) / l0 - 1)
                dm = max(w) / l
                if abs(J[0][0]) <= 0.12 and abs(m) <= 0.25:
                    se = sigE(*F(J[0][0], J[1][0]))
                    if 0.27 <= se <= 0.46:
                        dd = abs((m - B * se) / (2 * A) - J[0][0])
                        if dd < 1e-3 and d >= 2e-8:
                            m_("arrival |D|<1e-3, d>=2e-8: -step", -j)
                            if j >= 41:
                                m_("  max/present step>=41", dm)
                        if dd < 2.79e-4:
                            ok3 = stable_state(H)
                            m_("least D in transit: -|D|", -dd) if not ok3[0] else 0
                            if (
                                K <= 0.25
                                and ok3[0]
                                and dm <= 8200
                                and 1 / l <= 5900
                                and all(w[j - i] / l <= 1 for i in range(1, 20) if i <= j)
                            ):
                                res = "stop"
                                m_("stop: max/stop", dm)
                                m_("stop: curvature", K)
                                m_("stop: -step", -j)
                                if j < 22:
                                    pb.append(("stop", q[0], float(d), j, float(dm), float(K)))
                                break
                            elif j > 31 or d > 2e-8:
                                pb.append(("transit", q[0], float(d), j, float(dm), float(K), ok3))
                                break
                            else:
                                st["transit"] = st.get("transit", 0) + 1
                                m_("transit: step", j)
                                m_("transit: d", d)
                if not z[0] and z[1] < m < z[2] and l >= 1.3 and K <= z[3] and dm <= 10:
                    res = "exit"
                    m_("exit: step (d>=2e-8)" if d >= 2e-8 else "exit: step (d<2e-8)", j)
                    m_("exit: max/last", dm)
                    m_("exit: |zA-1|", za)
                    m_("exit: curvature", K)
                    if dm > 3.81 or za > 0.1279 or j > (57 if d >= 2e-8 else 88):
                        pb.append(("exit", q[0], float(d), j, float(dm), float(za)))
                    break
            if res is None:
                pb.append(("no end", q[0], float(d)))
            else:
                st[res] += 1
print(
    f"{nk} folds, {skipped} skipped (past outside the hypotheses); blocks {st}; contradictions {len(pb)} {pb[:4]}"
)
for c in sorted(mx):
    print(f"  {c}: {mx[c]:.4g}")

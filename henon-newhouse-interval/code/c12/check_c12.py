#!/usr/bin/env python3
"""Independent test of (C12): mpmath, 150 digits, no balls. True leaves with a random past and true points of S+.
It proves nothing.      USAGE.  check_c12.py seed
"""

import sys, random
from mpmath import mp, mpf, sqrt

mp.dps = 150
a = mpf(7) / 5
b = mpf(3) / 10
random.seed(int(sys.argv[1]))
s0 = [1 if z == "+" else -1 for z in "+-+-+-+--------++--++"]


def past(x0, q):  # x_{-1},x_{-2},... by sweeps forwards and backwards (leaf = bounded past orbit with given signs)
    s = s0 + q
    N = 2 * len(s)
    X = [x0] + [mpf(".75") if t % 2 else mpf(".5") * s[t // 2 - 1] for t in range(1, N + 1)] + [mpf(".75")]
    for _ in range(400):
        m = 0
        for t in range(1, N + 1):
            z = sqrt((1 + b * X[t + 1] - X[t - 1]) / a)
            z = z if t % 2 else z * s[t // 2 - 1]
            m = max(m, abs(z - X[t]))
            X[t] = z
        if m < mpf(10) ** -140:
            break
    return X


# slope of the leaf
def slope(X):
    m = mpf(0)
    for k in range(len(X) - 2, 0, -1):
        m = b / (-2 * a * X[k] + m)
    return m


# n points of the orbit
def future(P, n=142):
    x, y = P
    o = [(x, y)]
    for _ in range(n - 1):
        x, y = 1 - a * x * x + y, b * x
        o.append((x, y))
    return o


# inverse slope of the contracted direction
def sigma(o):
    s = mpf(0)
    for x, _ in reversed(o[:-1]):
        s = 1 / (b * s + 2 * a * x)
    return s


def fold(q):  # secant method for D
    def D(x):
        X = past(x, q)
        return (slope(X) - b * sigma(future((1 - a * x * x + b * X[1], b * x)))) / (2 * a) - x

    x = mpf("-0.06908336865905748688616942149979284760959")
    d = D(x)
    y = x + d
    for _ in range(3):
        e = D(y)
        if e == d or abs(e) < mpf(10) ** -100:
            break
        x, d, y = y, e, y - e * (y - x) / (e - d)
    return y


q0 = [1] * 70
c = fold(q0)
X = past(c, q0)
T = (1 - a * c * c + b * X[1], b * c)
o = future(T)
s1 = sigma(o)
print("c_T", mp.nstr(c, 30), "sigma_1", mp.nstr(s1, 14))
ts = []
cs = []
for i in range(6):
    q = [random.choice((1, -1)) for _ in range(70)]
    if i < 2:
        q[0] = (1, -1)[i]
    x = fold(q)
    Y = past(x, q)
    cs.append(x - c)
    al = b * (x - c)
    ts.append(1 - a * x * x + b * Y[1] - T[0] - al * s1)
print("folds - c_T:", [mp.nstr(z, 4) for z in cs])
print("t :", [mp.nstr(z, 5) for z in ts])


# all quantities of (C12) for one point of the rectangle
def rounds(be, al):
    p = future((T[0] + be + al * s1, T[1] + al))
    h = (mpf(1), mpf(0))
    w = mpf(0)
    L = [mpf(1)]
    Wd = [w]
    q = (mpf(0), mpf(0))
    Q = [q]
    for x, _ in p[:-1]:
        w = -b * w + 2 * a * b * h[0] ** 3
        q = (-2 * a * x * q[0] + q[1] - 2 * a * h[0] ** 2, b * q[0])
        h = (-2 * a * x * h[0] + h[1], b * h[0])
        L.append(sqrt(h[0] ** 2 + h[1] ** 2))
        Wd.append(w)
        Q.append(q)
        if len(L) == 139:
            h9 = h
    k = abs(Wd[138]) / L[138] ** 3
    A = abs(h9[0] * Q[138][0] + h9[1] * Q[138][1]) / L[138] ** 3
    return (
        min(abs(x) for x, _ in p),
        max(sqrt((x - u) ** 2 + (y - v) ** 2) for (x, y), (u, v) in zip(p, o)),
        L[141],
        max(L[:141]) / L[141],
        k,
        A,
        abs(sigma(p) - s1),
        p[138][0],
    )


R = [
    rounds(random.uniform(-1, 1) * mpf("5.07e-33"), random.uniform(-1, 1) * mpf("1.01e-33")) for _ in range(40)
] + [rounds(i * mpf("5.07e-33"), j * mpf("1.01e-33")) for i in (-1, 1) for j in (-1, 1)]
f = lambda z: mp.nstr(z, 5)
print(
    "min|x|",
    f(min(r[0] for r in R)),
    "distance",
    f(max(r[1] for r in R)),
    "|h142|",
    f(min(r[2] for r in R)),
    f(max(r[2] for r in R)),
    "earlier/h142",
    f(max(r[3] for r in R)),
    "curvature 139",
    f(max(r[4] for r in R)),
    "A 139",
    f(max(r[5] for r in R)),
    "difference of sigma",
    f(max(r[6] for r in R)),
    "x139",
    f(min(r[7] for r in R)),
    f(max(r[7] for r in R)),
)
OK = [
    all(0 <= z + mpf(10) ** -40 and z < mpf("5.7531e-34") for z in ts),
    all(-mpf(10) ** -38 < z < mpf("5.25e-35") for z in cs),
    min(r[0] for r in R) >= mpf(".1257"),
    max(r[1] for r in R) <= mpf("9.09e-3"),
    min(r[2] for r in R) >= mpf("1.772e30"),
    max(r[4] for r in R) <= mpf(".0489"),
    max(r[5] for r in R) <= mpf(".1626"),
]
print("inside the certified bounds:", OK)
print("contradictions", OK.count(False))

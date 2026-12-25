"""Theorem 1.7: a tangency of W^u(p) and W^s(p) for some a with |a - 1.4| < 1e-100, b = 0.3 (ball arithmetic, python-flint).

The unstable manifold is t -> P(t) = p + t (1, b/l) + r(t), P(l t) = f(P(t)), with |r(t)| <= t^2 for |t| <= 1e-3 (see the proof).
Let c_a(u) = f^M(P((T + W u) 1e-200)), -1 <= u <= 1, M = 1231. The program proves, with V = {x = S(y)}:
(1) for a = AC - ETA the arc c_a is to the right of V;
(2) for a = AC + ETA the point c_a(0) is to the left of V;
(3) for all a in [AC - ETA, AC + ETA] both endpoints c_a(-1), c_a(1) are to the right of V;
(4) all these points are in int Q, and those of (1)-(3) have y < 0, while p has y > 0.
Points are Taylor models: polynomials of degree 8 in one variable in [-1, 1] plus an error bound.
"""
import sys
from math import factorial, perm
from flint import acb, arb, arb_series, ctx
import stable_arc as sa

ctx.dps = 650
DEG = 8
DEG2 = 12
AC = arb('1.400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084385228902101516723632')
T = arb('1.113857636503197498286027989697028061055534468519228015700941285428141587904455856329091020580574598169720692028315072884236504970905875719134834338575345351497497160106771617881071504556477142284261005472138141904')
SCALE = arb(10) ** -200
M = 703 + 528
ETA = arb('1.5e-101')
W = arb('6.3e-51')
b = arb(3) / 10
UNIT = arb(0, 1)                                                      # the ball [-1, 1]


class TM:
    def __init__(self, c, r=0):
        self.c = (list(c) + [arb(0)] * (DEG + 1))[:DEG + 1]
        self.r = arb(r)

    def __add__(self, o):
        return TM([p + q for p, q in zip(self.c, o.c)], (self.r + o.r).upper())

    def size(self):
        return sum((abs(p) for p in self.c), arb(0)).upper()

    def scale(self, k):
        return TM([k * p for p in self.c], (abs(k) * self.r).upper())

    def __mul__(self, o):
        c, r = [arb(0)] * (DEG + 1), self.r * o.r + self.size() * o.r + self.r * o.size()
        for i, p in enumerate(self.c):
            for j, q in enumerate(o.c):
                if i + j <= DEG:
                    c[i + j] += p * q
                else:
                    r += abs(p * q)
        return TM(c, r.upper())

    def __call__(self, u):
        v = arb(0)
        for p in reversed(self.c):
            v = v * u + p
        return v + UNIT * self.r


def analytic(fun, a, h):
    """Taylor model of v -> fun(a + h v): Taylor polynomial at a, and Lagrange remainder on the whole interval."""
    ctx.cap = DEG + 2
    c = list(fun(arb_series([a, 1])))
    d = list(fun(arb_series([a + h * UNIT, 1])))
    return TM([c[i] * h ** i for i in range(DEG + 1)], abs(d[DEG + 1] * h ** (DEG + 1)).upper())


def x_p(a):
    return ((arb(49) / 100 + 4 * a).sqrt() - arb(7) / 10) / (2 * a)


def l_inv(a):
    """1/l for the unstable eigenvalue l = -a x_p - (a^2 x_p^2 + b)^(1/2)"""
    q = a * x_p(a)
    return 1 / (-q - (q * q + b).sqrt())


def orbit(a, xp, li, t):
    """f^M(P(t)); a, xp, li, t are Taylor models"""
    e = TM([], (2 * t.size() ** 2).upper())
    x, y = xp + t + e, xp.scale(b) + (li * t).scale(b) + e
    one = TM([1])
    for _ in range(M):
        x, y = one + (a * (x * x)).scale(arb(-1)) + y, x.scale(b)
    return x, y


def ends(v):
    return float(v.lower()) - 1e-12, float(v.upper()) + 1e-12


def side(x, y, u):
    """+1 if the point is certainly to the right of V, -1 to the left, 0 undecided or outside Q or y >= 0"""
    (x0, x1), (y0, y1) = ends(x(u)), ends(y(u))
    if not (y1 < 0 and y0 > -0.15 and -1 < x0 and x1 < 1):              # this box is in int Q for x in [0, 1]
        return 0
    if x0 < 0:
        return 0
    lo, hi = sa.S_range(y0, y1)
    return 1 if x0 > hi else -1 if x1 < lo else 0


class TM2:
    """Taylor models in (u, v): polynomials of total degree at most DEG2 and an error bound, valid for complex |u|, |v| <= 1."""

    def __init__(self, c, r=0):
        self.c, self.r = c, arb(r)                                     # c: dictionary (i, j) -> coefficient of u^i v^j

    def __add__(self, o):
        c = dict(self.c)
        for k, q in o.c.items():
            c[k] = c[k] + q if k in c else q
        return TM2(c, (self.r + o.r).upper())

    def size(self):
        return sum((abs(p) for p in self.c.values()), arb(0)).upper()

    def scale(self, k):
        return TM2({i: k * p for i, p in self.c.items()}, (abs(k) * self.r).upper())

    def __mul__(self, o):
        c, r = {}, self.r * o.r + self.size() * o.r + self.r * o.size()
        for (i, j), p in self.c.items():
            for (k, l), q in o.c.items():
                if i + j + k + l <= DEG2:
                    m = (i + k, j + l)
                    c[m] = c[m] + p * q if m in c else p * q
                else:
                    r += abs(p * q)
        return TM2(c, r.upper())

    def derivative(self, m, n, u, v):
        """d_u^m d_v^n for real |u|, |v| <= 1/2; the remainder is estimated by Cauchy's inequalities on discs of radius 1/2"""
        t = arb(0)
        for (i, j), p in self.c.items():
            if i >= m and j >= n:
                t += p * perm(i, m) * perm(j, n) * u ** (i - m) * v ** (j - n)
        return t + UNIT * self.r * factorial(m) * factorial(n) * 2 ** (m + n)


def analytic2(fun, a, h):
    """Taylor model of v -> fun(a + h v) for complex |v| <= 1; Cauchy: |fun| <= K on |z - a| <= 1/10 bounds the remainder"""
    ctx.cap = DEG2 + 1
    c = list(fun(arb_series([a, 1])))
    K, q = abs(fun(acb(a) + acb(UNIT, UNIT) / 10)), h * 10
    return TM2({(0, i): c[i] * h ** i for i in range(DEG2 + 1)}, (K * q ** (DEG2 + 1) / (1 - q)).upper())


def generic():
    """G(u, v) = x - S_a(y) at c_a(u), a = AC + ETA v: G_uu > 0 and G_v < 0 wherever G = 0 is possible, |u|, |v| <= 1"""
    h, w = 2 * ETA, 2 * W                                              # u, v are divided by 2
    a = TM2({(0, 0): AC, (0, 1): h})
    xp, li = analytic2(x_p, AC, h), analytic2(l_inv, AC, h)
    t = TM2({(0, 0): T * SCALE, (1, 0): w * SCALE})
    e = TM2({}, (2 * t.size() ** 2).upper())
    x, y = xp + t + e, xp.scale(b) + (li * t).scale(b) + e
    one = TM2({(0, 0): arb(1)})
    for _ in range(M):
        x, y = one + (a * (x * x)).scale(arb(-1)) + y, x.scale(b)
    S1 = arb('0.71') + UNIT * arb('0.06')                               # bounds for S', S'' and dS/da, see the proof
    S2, Sa, n = arb('1.4') * UNIT, arb('1.3') * UNIT, 24
    ok, count = True, 0
    guu, gv = [], []
    for i in range(-n, n):
        for j in range(-n, n):
            u, v = (arb(2 * i + 1) + UNIT) / (4 * n), (arb(2 * j + 1) + UNIT) / (4 * n)
            D = lambda z, m, k: z.derivative(m, k, u, v) / 2 ** (m + k)
            X, Y = D(x, 0, 0), D(y, 0, 0)
            (x0, x1), (y0, y1) = ends(X), ends(Y)
            lo, hi = sa.S_range(y0, y1)
            if x0 > hi or x1 < lo:
                continue                                               # no contact with V in this box
            count += 1
            ok &= lo > 0.42 and hi < 0.47 and y0 > -0.14 and y1 < -0.10
            guu.append(D(x, 2, 0) - S1 * D(y, 2, 0) - S2 * D(y, 1, 0) ** 2)
            gv.append(D(x, 0, 1) - S1 * D(y, 0, 1) - Sa * ETA)
    ok &= count > 0 and all(g > 0 for g in guu) and all(g < 0 for g in gv)
    print('remainder', float(x.r), ' boxes near V:', count, ' G_uu >=', min(float(g.lower()) for g in guu), ' G_v <=',
          max(float(g.upper()) for g in gv), ' generic:', ok)
    return ok


def main():
    ok = bool(abs(AC - arb(7) / 5) + ETA < arb(10) ** -100)
    one, pieces = [arb(0), arb(1)], 400
    cover = [arb(2 * i + 1 - pieces) / pieces + UNIT / pieces for i in range(pieces)]
    arc = TM([T * SCALE, W * SCALE])
    for s in (-1, 1):
        a = AC + s * ETA
        x, y = orbit(TM([a]), TM([x_p(a)]), TM([l_inv(a)]), arc)
        if s < 0:
            r = all(side(x, y, u) == 1 for u in cover)
        else:
            r = side(x, y, arb(0)) == -1
        print('a = AC %+d ETA:' % s, r, ' center', ends(x(arb(0))), ends(y(arb(0))), ' endpoint', ends(x(arb(1))))
        ok &= r
    a = TM([AC, ETA])
    xp, li = analytic(x_p, AC, ETA), analytic(l_inv, AC, ETA)
    for s in (-1, 1):
        x, y = orbit(a, xp, li, TM([(T + s * W) * SCALE]))
        r = all(side(x, y, v) == 1 for v in cover)
        print('endpoint u = %+d for all a:' % s, r)
        ok &= r
    ok &= generic()
    print('Theorem 1.7 checked:', ok)
    return ok


if __name__ == '__main__':
    sys.exit(0 if main() else 1)

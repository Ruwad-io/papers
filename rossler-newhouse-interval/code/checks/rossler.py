"""The Rossler return map for the independent checks: Taylor series of fixed order and step with gmpy2 (MPFR) numbers.

This code is not rigorous and has nothing in common with the programs of the proof, except the coefficients of zeta0.
"""

import gmpy2
from gmpy2 import mpfr

GAMMA = [
    3.0465879470217755e-2,
    1.9488130321445487e-3,
    1.3789397461584952e-4,
    1.2936851193427223e-5,
    1.4140149023753197e-6,
    1.7186378774825996e-7,
    2.3780131218323226e-8,
    4.471751629724745e-9,
    1.5089839376153912e-9,
    7.938629412251892e-10,
    4.955031588055143e-10,
    3.050439174446622e-10,
    1.937316501056424e-10,
    1.0645374672511076e-10,
    5.977004329583705e-11,
]
LOW, HIGH = -10.62, -3.05
FOLD = -6.738713871714  # the number C of the article


def zeta(y):
    """zeta0(y), for mpfr, float or numpy numbers."""
    low, high = (mpfr(LOW), mpfr(HIGH)) if isinstance(y, gmpy2.mpfr) else (LOW, HIGH)
    t = (2 * y - low - high) / (high - low)
    a, b = 1, t
    s = GAMMA[0] + GAMMA[1] * t
    for g in GAMMA[2:]:
        a, b = b, 2 * t * b - a
        s = s + g * b
    return s


def value(p, t):
    s = mpfr(0)
    for c in reversed(p):
        s = s * t + c
    return s


class Flow:
    """Return map to {x = 0, x' > 0} with polynomials of degree `order` and the step `h`."""

    def __init__(self, order, h, c=None):
        self.order = order
        self.h = mpfr(h)
        self.a = mpfr(1) / 5
        self.c = mpfr(57) / 10 if c is None else c
        self.inverse = [None] + [mpfr(1) / k for k in range(1, order + 2)]

    def series(self, x, y, z):
        X, Y, Z = [x], [y], [z]
        for k in range(self.order):
            r = self.inverse[k + 1]
            product = gmpy2.fsum([Z[i] * X[k - i] for i in range(k + 1)])
            constant = self.a if k == 0 else 0
            new = (-(Y[k] + Z[k]) * r, (X[k] + self.a * Y[k]) * r, (product - self.c * Z[k] + constant) * r)
            X.append(new[0])
            Y.append(new[1])
            Z.append(new[2])
        return X, Y, Z

    def first_return(self, y, z):
        """The point (y,z) of the next crossing of x = 0 with x' > 0."""
        x = mpfr(0)
        first = True
        while True:
            X, Y, Z = self.series(x, y, z)
            new = value(X, self.h)
            if not first and x < 0 <= new:
                slope = [k * X[k] for k in range(1, len(X))]
                t = -x / X[1]
                while True:  # Newton's method for the crossing time
                    step = value(X, t) / value(slope, t)
                    t -= step
                    if abs(step) < mpfr(2) ** (8 - gmpy2.get_context().precision):
                        break
                return value(Y, t), value(Z, t)
            x, y, z = new, value(Y, self.h), value(Z, self.h)
            first = False

    def map(self, y, u):
        """P(y,u) = (Y,U) in the coordinates of the article."""
        y1, z1 = self.first_return(y, zeta(y) + u)
        return y1, z1 - zeta(y1)

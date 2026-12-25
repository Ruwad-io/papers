#!/usr/bin/env python3
"""First-order Taylor models in m parameters rho in [-1,1]^m ("affine forms"), batched.

An AF represents the set  { c0 + sum_j c_j rho_j + r :  rho in [-1,1]^m }  where c0, c_j, r are
intervals (ia.I) and "c0 + ... + r" means any value obtained by picking a point in each interval.
All operations return an AF that contains the exact result for every rho and every choice of points:
  sum:     coefficientwise interval sums;
  product: (a0 + a.rho + ra)(b0 + b.rho + rb) = a0 b0 + (a0 b + b0 a).rho
           + [ (a.rho)(b.rho) + a0 rb + b0 ra + (a.rho) rb + (b.rho) ra + ra rb ],
           where |a.rho| <= Sa := sum_j mag(a_j); the bracket is enclosed in the remainder.
Shapes: c0, r: (...); c: (m, ...).
"""
import numpy as np
from ia import I


def _sym(mag):
    m = np.asarray(mag, dtype=np.float64)
    return I(-m, m)


class AF:
    __slots__ = ("c0", "c", "r")
    _tm = True

    def __init__(self, c0, c, r):
        self.c0, self.c, self.r = c0, c, r

    @staticmethod
    def const(val, m, shape):
        v = val if isinstance(val, I) else I(np.broadcast_to(np.asarray(val, float), shape).copy())
        z = np.zeros((m,) + tuple(shape))
        return AF(v, I(z), I(np.zeros(shape)))

    @property
    def m(self):
        return self.c.lo.shape[0]

    def S(self):
        """upper bound of |sum_j c_j rho_j| (rounded up)."""
        mg = self.c.mag()
        acc = mg[0]
        for j in range(1, mg.shape[0]):
            acc = np.nextafter(acc + mg[j], np.inf)
        return acc

    def hull(self):
        return self.c0 + _sym(self.S()) + self.r

    def __add__(self, o):
        if isinstance(o, AF):
            return AF(self.c0 + o.c0, self.c + o.c, self.r + o.r)
        return AF(self.c0 + o, self.c, self.r)

    __radd__ = __add__

    def __neg__(self):
        return AF(-self.c0, -self.c, -self.r)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if isinstance(o, AF):
            Sa, Sb = self.S(), o.S()
            c0 = self.c0 * o.c0
            c = self.c0 * o.c + o.c0 * self.c     # broadcasting (m,...) with (...)
            rem = (_sym(np.nextafter(Sa * Sb, np.inf)) + self.c0 * o.r + o.c0 * self.r
                   + _sym(Sa) * o.r + _sym(Sb) * self.r + self.r * o.r)
            return AF(c0, c, rem)
        # o: scalar / interval constant (broadcastable to c0)
        return AF(self.c0 * o, self.c * o, self.r * o)

    __rmul__ = __mul__

    def sweep(self):
        """Move the widths of c0 and c_j into r (keeps the represented set enclosed)."""
        m0 = self.c0.mid()
        r = self.r + (self.c0 - m0)
        cm = self.c.mid()
        dev = (self.c - cm).mag()            # |c_j - mid| bound
        acc = dev[0]
        for j in range(1, dev.shape[0]):
            acc = np.nextafter(acc + dev[j], np.inf)
        r = r + _sym(acc)
        return AF(I(m0), I(cm), r)


class Series:
    """Truncated Taylor series in time: coefficient list of AF or I objects (same type)."""
    __slots__ = ("a",)
    _tm = True

    def __init__(self, a):
        self.a = a

    def __len__(self):
        return len(self.a)

    def __add__(self, o):
        if isinstance(o, Series):
            return Series([x + y for x, y in zip(self.a, o.a)])
        return Series([self.a[0] + o] + self.a[1:])

    __radd__ = __add__

    def __neg__(self):
        return Series([-x for x in self.a])

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if isinstance(o, Series):
            n = min(len(self.a), len(o.a))
            out = []
            for k in range(n):
                acc = self.a[0] * o.a[k]
                for j in range(1, k + 1):
                    acc = acc + self.a[j] * o.a[k - j]
                out.append(acc)
            return Series(out)
        return Series([x * o for x in self.a])

    __rmul__ = __mul__

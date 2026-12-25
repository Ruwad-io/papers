#!/usr/bin/env python3
"""Vectorised interval arithmetic with outward rounding (numpy float64).

Every elementary operation (+, -, *, /) is computed in IEEE double precision with
round-to-nearest; the exact result lies within half an ulp of the computed one, so moving the
lower end one ulp down (np.nextafter(., -inf)) and the upper end one ulp up gives a valid
enclosure.  Constants that are not exactly representable are entered as intervals.
No library transcendental function is used on the certified path: exp is enclosed by
alternating Taylor partial sums (valid for arguments in [0,1]).
Overflow or NaN would invalidate an enclosure: every public result is checked to be finite
(see check()).
"""
import numpy as np

_DN = -np.inf
_UP = np.inf


def dn(a):
    return np.nextafter(a, _DN)


def up(a):
    return np.nextafter(a, _UP)


class I:
    __slots__ = ("lo", "hi")
    __array_priority__ = 1000

    def __init__(self, lo, hi=None):
        lo = np.asarray(lo, dtype=np.float64)
        hi = lo if hi is None else np.asarray(hi, dtype=np.float64)
        self.lo, self.hi = np.broadcast_arrays(lo, hi)
        self.lo = np.array(self.lo, dtype=np.float64)
        self.hi = np.array(self.hi, dtype=np.float64)

    # ---- helpers
    @staticmethod
    def c(v):
        """Interval enclosing a real constant given as a python Fraction/int/float-string."""
        from fractions import Fraction
        f = Fraction(v)
        x = float(f)
        if Fraction(x) == f:
            return I(x, x)
        return I(dn(x), up(x))

    def __getitem__(self, k):
        return I(self.lo[k], self.hi[k])

    def __setitem__(self, k, v):
        v = _as(v)
        self.lo[k] = v.lo
        self.hi[k] = v.hi

    @property
    def shape(self):
        return self.lo.shape

    def copy(self):
        return I(self.lo.copy(), self.hi.copy())

    def mid(self):
        return 0.5 * (self.lo + self.hi)

    def rad(self):
        return up(up(self.hi - self.lo) * 0.5)

    def width(self):
        return self.hi - self.lo

    def mag(self):
        return np.maximum(np.abs(self.lo), np.abs(self.hi))

    def mig(self):
        return np.where((self.lo <= 0) & (self.hi >= 0), 0.0, np.minimum(np.abs(self.lo), np.abs(self.hi)))

    def __repr__(self):
        return f"I({self.lo}, {self.hi})"

    # ---- arithmetic
    def __add__(self, o):
        if getattr(o, '_tm', False):
            return NotImplemented
        o = _as(o)
        return I(dn(self.lo + o.lo), up(self.hi + o.hi))

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        if getattr(o, '_tm', False):
            return NotImplemented
        o = _as(o)
        return I(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __rsub__(self, o):
        if getattr(o, '_tm', False):
            return NotImplemented
        return _as(o) - self

    def __mul__(self, o):
        if getattr(o, '_tm', False):
            return NotImplemented
        o = _as(o)
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return I(dn(lo), up(hi))

    __rmul__ = __mul__

    def sqr(self):
        a, b = self.lo, self.hi
        lo = np.where((a <= 0) & (b >= 0), 0.0, np.minimum(a * a, b * b))
        hi = np.maximum(a * a, b * b)
        return I(np.where(lo > 0, dn(lo), 0.0), up(hi))

    def recip(self):
        assert np.all((self.lo > 0) | (self.hi < 0)), "division by interval containing 0"
        return I(dn(1.0 / self.hi), up(1.0 / self.lo))

    def __truediv__(self, o):
        if getattr(o, '_tm', False):
            return NotImplemented
        return self * _as(o).recip()

    def __rtruediv__(self, o):
        return _as(o) * self.recip()

    def hull(self, o):
        o = _as(o)
        return I(np.minimum(self.lo, o.lo), np.maximum(self.hi, o.hi))

    def subset_interior(self, o):
        """self strictly inside o (componentwise)."""
        return (self.lo > o.lo) & (self.hi < o.hi)

    def contains(self, o):
        return (self.lo <= o.lo) & (self.hi >= o.hi)


def _as(v):
    if isinstance(v, I):
        return v
    v = np.asarray(v, dtype=np.float64)
    return I(v, v)


def check(*xs):
    for x in xs:
        assert np.all(np.isfinite(x.lo)) and np.all(np.isfinite(x.hi)), "non-finite enclosure"
        assert np.all(x.lo <= x.hi), "inverted interval"


def zeros(shape):
    return I(np.zeros(shape), np.zeros(shape))


def stack(lst, axis=0):
    return I(np.stack([_as(v).lo for v in lst], axis=axis), np.stack([_as(v).hi for v in lst], axis=axis))


def isum(lst):
    out = _as(lst[0])
    for v in lst[1:]:
        out = out + v
    return out


def imax_abs(x, axis=None):
    return np.max(x.mag(), axis=axis)


def _alt_series(y, coeffs, n_terms):
    """sum_{k<n_terms} coeffs[k] (-y)^k evaluated in interval arithmetic (Horner)."""
    acc = I.c(coeffs[n_terms - 1])
    for k in range(n_terms - 2, -1, -1):
        acc = acc * (-y) + I.c(coeffs[k])
    return acc


def exp_neg(y):
    """Enclosure of exp(-y) for an interval y with 0 <= y.lo <= y.hi <= 1.
    For 0 <= t <= 1 the series sum_k (-t)^k/k! is alternating with decreasing terms, so
    S_odd(t) <= exp(-t) <= S_even(t) (S_n = partial sum with n terms).  exp(-t) is decreasing."""
    from fractions import Fraction
    from math import factorial
    assert np.all(y.lo >= 0) and np.all(y.hi <= 1)
    co = [Fraction(1, factorial(k)) for k in range(12)]
    lo = _alt_series(I(y.hi), co, 10).lo   # 10 terms: last term is -t^9/9!  -> lower bound
    hi = _alt_series(I(y.lo), co, 11).hi   # 11 terms: last term +t^10/10!   -> upper bound
    return I(lo, hi)


def kappa1(y):
    """Enclosure of (1-exp(-y))/y = sum_k (-y)^k/(k+1)!  for 0 <= y <= 1 (decreasing in y)."""
    from fractions import Fraction
    from math import factorial
    assert np.all(y.lo >= 0) and np.all(y.hi <= 1)
    co = [Fraction(1, factorial(k + 1)) for k in range(12)]
    lo = _alt_series(I(y.hi), co, 10).lo
    hi = _alt_series(I(y.lo), co, 11).hi
    return I(lo, hi)


if __name__ == "__main__":
    # self-test against exact rationals / mpmath at high precision
    import mpmath
    mpmath.mp.dps = 50
    rng = np.random.default_rng(0)
    ok = True
    for _ in range(2000):
        a, b = sorted(rng.uniform(-3, 3, 2))
        c_, d = sorted(rng.uniform(-3, 3, 2))
        X, Y = I(a, b), I(c_, d)
        for op, f in ((lambda u, v: u + v, lambda u, v: u + v), (lambda u, v: u - v, lambda u, v: u - v),
                      (lambda u, v: u * v, lambda u, v: u * v)):
            Z = op(X, Y)
            for u in (a, b, (a + b) / 2):
                for v in (c_, d):
                    ex = f(mpmath.mpf(u), mpmath.mpf(v))
                    ok &= (mpmath.mpf(float(Z.lo)) <= ex <= mpmath.mpf(float(Z.hi)))
    for t in np.linspace(0, 1, 101):
        e = exp_neg(I(t, t))
        ex = mpmath.exp(-mpmath.mpf(t))
        ok &= (mpmath.mpf(float(e.lo)) <= ex <= mpmath.mpf(float(e.hi)))
        k = kappa1(I(t, t))
        ex = (1 - mpmath.exp(-mpmath.mpf(t))) / mpmath.mpf(t) if t > 0 else mpmath.mpf(1)
        ok &= (mpmath.mpf(float(k.lo)) <= ex <= mpmath.mpf(float(k.hi)))
    print("ia self-test:", "PASS" if ok else "FAIL")

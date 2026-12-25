"""Exact decision of  {z in Z^r : A z > b}  with entries in Q(t), t = exp(1/D).

This is the core of the decision procedure for emptiness of a one-layer,
one-head softmax transformer without positional encoding.
Field elements are fractions of integer polynomials in t.  Since t is
transcendental (Hermite), an element is zero iff its numerator is the zero
polynomial, and every other sign is found by ball arithmetic.
"""
from fractions import Fraction
from math import ceil, floor, gcd
from flint import arb, ctx, fmpz_poly, fmpq_mat, fmpq, fmpz_mat, fmpz


class Field:
    def __init__(self, D):
        self.D = D

    def at(self, p):
        """Ball for p(e^{1/D}) whose sign is certain (p nonzero)."""
        prec = 64
        while True:
            ctx.prec = prec
            t = (arb(1) / self.D).exp()
            v = arb(0)
            for c in reversed(p.coeffs()):
                v = v * t + arb(c)
            if v > 0 or v < 0:
                return v
            prec *= 2

    def sgnpoly(self, p):
        if p.degree() < 0:
            return 0
        return 1 if self.at(p) > 0 else -1

    def __call__(self, x):
        x = Fraction(x)
        return El(self, fmpz_poly([x.numerator]), fmpz_poly([x.denominator]))

    def exp(self, s, coef=1):
        """coef * e^s, with s in (1/D)Z and s >= 0."""
        k = Fraction(s) * self.D
        assert k.denominator == 1 and k >= 0
        c = Fraction(coef)
        return El(self, fmpz_poly([0] * int(k) + [c.numerator]),
                  fmpz_poly([c.denominator]))


class El:
    __slots__ = ("F", "n", "d")

    def __init__(self, F, n, d, reduce=True):
        if reduce:
            g = n.gcd(d)
            if g.degree() > 0 or g != 1:
                n, d = n // g, d // g
            if F.sgnpoly(d) < 0:
                n, d = -n, -d
        self.F, self.n, self.d = F, n, d

    def __add__(s, o):
        return El(s.F, s.n * o.d + o.n * s.d, s.d * o.d)

    def __sub__(s, o):
        return El(s.F, s.n * o.d - o.n * s.d, s.d * o.d)

    def __mul__(s, o):
        return El(s.F, s.n * o.n, s.d * o.d)

    def __truediv__(s, o):
        return El(s.F, s.n * o.d, s.d * o.n)

    def __neg__(s):
        return El(s.F, -s.n, s.d, False)

    def sgn(s):
        return s.F.sgnpoly(s.n)

    def floor(s):
        """Exact floor."""
        if s.n.degree() < 0:
            return 0
        guess = floor(float((s.F.at(s.n) / s.F.at(s.d)).mid()))
        while (s - s.F(guess)).sgn() < 0:
            guess -= 1
        while (s - s.F(guess + 1)).sgn() >= 0:
            guess += 1
        return guess


def lp_max(F, c, A, b):
    """max c.x, A x <= b, x free, with b >= 0 (x = 0 feasible).  Bland's rule.
    Returns (value, x), or (None, ray) if unbounded."""
    m, n = len(A), len(c)
    zero = F(0)
    # x = u - v, slack s ; dictionary form
    T = [[A[i][j] for j in range(n)] + [-A[i][j] for j in range(n)] + [b[i]] for i in range(m)]
    obj = [c[j] for j in range(n)] + [-c[j] for j in range(n)] + [zero]
    N = list(range(2 * n))
    B = list(range(2 * n, 2 * n + m))
    while True:
        cand = [(N[j], j) for j in range(2 * n) if obj[j].sgn() > 0]
        if not cand:
            break
        _, j = min(cand)
        best = None
        for i in range(m):
            if T[i][j].sgn() > 0:
                r = T[i][-1] / T[i][j]
                if best is None:
                    best = (r, i)
                else:
                    q = (r - best[0]).sgn()
                    if q < 0 or (q == 0 and B[i] < B[best[1]]):
                        best = (r, i)
        if best is None:
            ray = [zero] * (2 * n + m)
            ray[N[j]] = F(1)
            for i in range(m):
                ray[B[i]] = -T[i][j]
            return None, [ray[k] - ray[n + k] for k in range(n)]
        i = best[1]
        p = T[i][j]
        row = [x / p for x in T[i]]
        row[j] = F(1) / p
        for k in range(m):
            if k != i and T[k][j].sgn() != 0:
                f = T[k][j]
                new = [T[k][l] - f * row[l] for l in range(2 * n + 1)]
                new[j] = -(f / p)
                T[k] = new
        f = obj[j]
        new = [obj[l] - f * row[l] for l in range(2 * n + 1)]
        new[j] = -(f / p)
        obj = new
        T[i] = row
        N[j], B[i] = B[i], N[j]
    x = [zero] * (2 * n + m)
    for i in range(m):
        x[B[i]] = T[i][-1]
    return -obj[-1], [x[k] - x[n + k] for k in range(n)]


def strict_point(F, A, b):
    """A point of {A z > b}, or None if the open polyhedron is empty."""
    m, r = len(A), len(A[0]) if A else 0
    if m == 0:
        return [F(0)] * r
    # maximise e <= 1 with A z - e >= b ; start at z = 0, e = min(0, -max b)
    e0 = F(0)
    for v in b:
        if (e0 + v).sgn() > 0:
            e0 = -v
    # shift e = e0 + e'
    M = [[-x for x in A[i]] + [F(1)] for i in range(m)] + [[F(0)] * r + [F(1)]]
    rhs = [-(b[i]) - e0 for i in range(m)] + [F(1) - e0]
    val, x = lp_max(F, [F(0)] * r + [F(1)], M, rhs)
    return x[:r] if (val + e0).sgn() > 0 else None


def rational_kernel(rows, r):
    """Basis (rows, integers) of the saturated lattice {l in Z^r : l.v = 0 for v in rows}."""
    if not rows:
        return [[int(i == j) for j in range(r)] for i in range(r)]
    M = fmpz_mat([[int(x) for x in v] for v in rows]).transpose()   # r x k
    k = M.ncols()
    aug = fmpz_mat([[int(M[i, j]) for j in range(k)] + [int(i == j) for j in range(r)]
                    for i in range(r)]).hnf()
    return [[int(aug[i, k + j]) for j in range(r)] for i in range(r)
            if all(aug[i, j] == 0 for j in range(k))]


def rational_hull(F, A, r):
    """Integer vectors spanning the least rational subspace containing {d : A d >= 0}."""
    V = []
    while True:
        U = rational_kernel(V, r)
        grew = False
        for l in U:
            for s in (1, -1):
                c = [F(s * x) for x in l]
                M = [[-x for x in row] for row in A] + [c]
                val, d = lp_max(F, c, M, [F(0)] * len(A) + [F(1)])
                if val is None or val.sgn() > 0:
                    den = fmpz_poly([1])
                    for x in d:
                        den = den * x.d // den.gcd(x.d)
                    P = [x.n * (den // x.d) for x in d]
                    for k in range(max(p.degree() for p in P) + 1):
                        v = [int(p[k]) for p in P]
                        if any(v):
                            V.append(v)
                    grew = True
                    break
            if grew:
                break
        if not grew:
            return V, U


def decide(F, A, b):
    """('empty', info) or ('nonempty', info) for {z in Z^r : A z > b}."""
    r = len(A[0])
    if strict_point(F, A, b) is None:
        return "empty", {"reason": "no real solution"}
    V, U = rational_hull(F, A, r)
    tried = 0

    def rec(k, A2, b2, fixed):
        """fixed: integer values of the first k forms U; A2,b2 in a parametrised slice."""
        nonlocal tried
        z0, Bz = fixed
        if k == len(U):
            tried += 1
            return z0 if strict_point(F, A2, b2) is not None else None
        # form U[k] on z0 + Bz*y
        l = U[k]
        cst = sum(a * c for a, c in zip(l, z0))
        lin = [sum(a * c for a, c in zip(l, col)) for col in Bz]
        p = strict_point(F, A2, b2)
        if p is None:
            return None
        base = F(cst)
        for a, x in zip(lin, p):
            base = base + F(a) * x
        rows = [[-x for x in row] for row in A2]
        rhs = []
        for row, v in zip(A2, b2):
            s = -v
            for a, x in zip(row, p):
                s = s + a * x
            rhs.append(s)
        c = [F(a) for a in lin]
        if any(lin):
            hi, _ = lp_max(F, c, rows, rhs)
            lo, _ = lp_max(F, [-x for x in c], rows, rhs)
            assert hi is not None and lo is not None
            lo_i, hi_i = -((-(base - lo)).floor()), (base + hi).floor()
        else:
            lo_i, hi_i = cst, cst
        for y in range(lo_i, hi_i + 1):
            sol = solve_int(lin, y - cst)
            if sol is None:
                continue
            y0, K = sol
            z1 = [z0[i] + sum(Bz[j][i] * y0[j] for j in range(len(Bz))) for i in range(r)]
            B1 = [[sum(Bz[j][i] * kv[j] for j in range(len(Bz))) for i in range(r)] for kv in K]
            A3 = [[dot(F, row, col) for col in B1] for row in A]
            b3 = [b[i] - dot(F, A[i], z1) for i in range(len(A))]
            res = rec(k + 1, A3, b3, (z1, B1)) if B1 else (
                z1 if all(v.sgn() < 0 for v in b3) else None)
            if not B1:
                tried += 1
            if res is not None:
                return res
        return None

    I = [[int(i == j) for i in range(r)] for j in range(r)]
    res = rec(0, A, b, ([0] * r, I))
    return ("empty" if res is None else "nonempty"), {"V": V, "U": U, "fibres": tried}


def dot(F, row, col):
    s = F(0)
    for a, c in zip(row, col):
        if c:
            s = s + a * F(c)
    return s


def solve_int(lin, rhs):
    """Integer solutions of lin.y = rhs : (particular, kernel basis) or None."""
    n = len(lin)
    if not any(lin):
        return ([0] * n, [[int(i == j) for j in range(n)] for i in range(n)]) if rhs == 0 else None
    H = fmpz_mat([[lin[i]] + [int(i == j) for j in range(n)] for i in range(n)]).hnf()
    g = int(H[0, 0])
    if rhs % g:
        return None
    y0 = [int(H[0, 1 + j]) * (rhs // g) for j in range(n)]
    return y0, [[int(H[i, 1 + j]) for j in range(n)] for i in range(1, n)]

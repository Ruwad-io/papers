"""Exact symbolic expansion of the half-turn solution u(theta; r) of
     du/dtheta = P u^2/(1+S u)       (lambda = 0)
as rho = u/r = 1 + sum_k rho_k(theta) r^k, where rho_k is a polynomial in the parameters,
in t = theta and in E = exp(i theta), E^{-1}.  Everything is exact (python-flint fmpq_mpoly).
A 'TF' (trig function) is (s, re, im): polynomials in (params..., t, E); the true E-exponent
is (stored exponent - s).  Averages <t^p E^q> over [-pi, pi] are returned as polynomials in
(params..., pi) with rational coefficients (exact).
"""
import flint
from math import factorial
fq = flint.fmpq


class Engine:
    def __init__(self, fam="full"):
        self.fam = fam
        pn = {"full": ("a", "b", "c", "d", "e"), "c0": ("a", "b", "d", "e"), "res": ("b", "d", "e")}[fam]
        self.pn = pn
        self.ctx = flint.fmpq_mpoly_ctx.get(pn + ("t", "E"), 'lex')
        self.actx = flint.fmpq_mpoly_ctx.get(pn + ("pi",), 'lex')
        gens = dict(zip(pn + ("t", "E"), self.ctx.gens()))
        self.g = gens
        self.np = len(pn)
        Z = self.ctx.from_dict({})
        self.Z = Z
        one = self.ctx.from_dict({(0,) * (self.np + 2): 1})
        self.one = one
        b, d, e = gens["b"], gens["d"], gens["e"]
        a = gens.get("a", 2 * b)
        c = gens.get("c", Z)
        E = gens["E"]
        h = fq(1, 2)
        # P = 1/2[(A+b)E + (Abar+b)E^-1 + C E^-3 + Cbar E^3], A = a+ic, C = d+ie ; shift 3
        # stored: multiply by E^3
        Pre = h * ((a + b) * E ** 4 + (a + b) * E ** 2 + d * one + d * E ** 6)
        Pim = h * (c * E ** 4 - c * E ** 2 + e * one - e * E ** 6)
        self.P = (3, Pre, Pim)
        # S = 1/(2i)[(A-b)E + (b-Abar)E^-1 + C E^-3 - Cbar E^3]
        #   = -i/2 [ ... ];  X := (A-b)E + (b-Abar)E^-1 + C E^-3 - Cbar E^3
        Xre = (a - b) * E ** 4 + (b - a) * E ** 2 + d * one - d * E ** 6
        Xim = c * E ** 4 + c * E ** 2 + e * one + e * E ** 6
        # -i/2 (Xre + i Xim) = 1/2 (Xim - i Xre)
        self.S = (3, h * Xim, -h * Xre)

    # ---- algebra of TF
    def zero(self):
        return (0, self.Z, self.Z)

    def const(self, x=1):
        return (0, self.one * x, self.Z)

    def mul(self, x, y):
        s = x[0] + y[0]
        if x[2].is_zero() and y[2].is_zero():
            return (s, x[1] * y[1], self.Z)
        return (s, x[1] * y[1] - x[2] * y[2], x[1] * y[2] + x[2] * y[1])

    def _shift(self, x, s):
        if x[0] == s:
            return x
        k = s - x[0]
        assert k > 0
        m = self.g["E"] ** k
        return (s, x[1] * m, x[2] * m)

    def add(self, x, y):
        s = max(x[0], y[0])
        x = self._shift(x, s); y = self._shift(y, s)
        return (s, x[1] + y[1], x[2] + y[2])

    def scale(self, x, c):
        return (x[0], x[1] * c, x[2] * c)

    def neg(self, x):
        return (x[0], -x[1], -x[2])

    def integrate(self, x):
        """int_0^theta, exact. Returns TF."""
        s = x[0]
        np_ = self.np
        acc = {}

        def put(key, cre, cim):
            r0, i0 = acc.get(key, (fq(0), fq(0)))
            acc[key] = (r0 + cre, i0 + cim)

        for part, isim in ((x[1], False), (x[2], True)):
            for mon, co in part.terms():
                mon = tuple(int(u) for u in mon)
                cre, cim = (fq(0), co) if isim else (co, fq(0))
                pm = mon[:np_]
                p = mon[np_]
                q = mon[np_ + 1] - s
                if q == 0:
                    put(pm + (p + 1, s), cre / (p + 1), cim / (p + 1))
                    continue
                # F(t) = sum_k (-1)^k p!/(p-k)! t^(p-k) E^q / (iq)^(k+1);  int = F(t) - F(0)
                # 1/(iq)^(k+1) = (-i/q)^(k+1)
                for k in range(p + 1):
                    fac = fq((-1) ** k * factorial(p) // factorial(p - k), 1) / fq(q) ** (k + 1)
                    # times (-i)^(k+1)
                    m = (k + 1) % 4   # (-i)^m : 0->1, 1->-i, 2->-1, 3->i
                    zr, zi = {0: (1, 0), 1: (0, -1), 2: (-1, 0), 3: (0, 1)}[m]
                    wr, wi = fac * zr, fac * zi
                    # (cre + i cim)(wr + i wi)
                    put(pm + (p - k, q + s), cre * wr - cim * wi, cre * wi + cim * wr)
                # minus F(0): only k = p term, t^0 E^q -> evaluated at t=0, E=1 : constant
                fac = fq((-1) ** p * factorial(p), 1) / fq(q) ** (p + 1)
                m = (p + 1) % 4
                zr, zi = {0: (1, 0), 1: (0, -1), 2: (-1, 0), 3: (0, 1)}[m]
                wr, wi = fac * zr, fac * zi
                put(pm + (0, s), -(cre * wr - cim * wi), -(cre * wi + cim * wr))
        re = self.ctx.from_dict({k: v[0] for k, v in acc.items() if v[0] != 0})
        im = self.ctx.from_dict({k: v[1] for k, v in acc.items() if v[1] != 0})
        return (s, re, im)

    def average(self, x):
        """<x> = 1/(2 pi) int_{-pi}^{pi} x dtheta, as (re, im) polys in (params, pi)."""
        s = x[0]; np_ = self.np
        cache = {}

        def avg(p, q):
            # returns dict {pi-power: complex fq pair}
            if (p, q) in cache:
                return cache[(p, q)]
            if q == 0:
                res = {p: (fq(1, p + 1), fq(0))} if p % 2 == 0 else {}
            else:
                # I_p/(2pi), I_p = (pi^p - (-pi)^p)(-1)^q/(iq) - p/(iq) I_{p-1}, I_0 = 0
                res = {}
                if p >= 1:
                    sg = 1 if q % 2 == 0 else -1
                    # first term: if p odd: 2 pi^p sg/(iq) -> /(2pi): pi^(p-1) sg/(iq) = -i sg/q pi^(p-1)
                    if p % 2 == 1:
                        res[p - 1] = (fq(0), fq(-sg, q))
                    prev = avg(p - 1, q)
                    # - p/(iq) * prev = i p/q * prev
                    for k, (vr, vi) in prev.items():
                        r0, i0 = res.get(k, (fq(0), fq(0)))
                        # i p/q (vr + i vi) = -p/q vi + i p/q vr
                        res[k] = (r0 - fq(p, q) * vi, i0 + fq(p, q) * vr)
            cache[(p, q)] = res
            return res

        acc = {}
        for part, isim in ((x[1], False), (x[2], True)):
            for mon, co in part.terms():
                mon = tuple(int(u) for u in mon)
                cre, cim = (fq(0), co) if isim else (co, fq(0))
                pm = mon[:np_]; p = mon[np_]; q = mon[np_ + 1] - s
                for k, (vr, vi) in avg(p, q).items():
                    key = pm + (k,)
                    r0, i0 = acc.get(key, (fq(0), fq(0)))
                    acc[key] = (r0 + cre * vr - cim * vi, i0 + cre * vi + cim * vr)
        re = self.actx.from_dict({k: v[0] for k, v in acc.items() if v[0] != 0})
        im = self.actx.from_dict({k: v[1] for k, v in acc.items() if v[1] != 0})
        return re, im

    # ---- truncated r-series of TF
    def smul(self, X, Y, K):
        out = [self.zero() for _ in range(K + 1)]
        for i, x in enumerate(X):
            if i > K: break
            for j, y in enumerate(Y):
                if i + j > K: break
                out[i + j] = self.add(out[i + j], self.mul(x, y))
        return out

    def rho_series(self, K):
        """rho_0..rho_K"""
        rho = [self.const()]
        for k in range(1, K + 1):
            # need [r^(k-1)] of P rho^2 / (1 + r S rho), using rho_0..rho_{k-1}
            Kk = k - 1
            r2 = self.smul(rho, rho, Kk)
            y = [self.zero()] + [self.mul(self.S, z) for z in rho[:Kk]]  # r S rho
            # 1/(1+y) = sum (-y)^l
            inv = [self.const()] + [self.zero() for _ in range(Kk)]
            powy = [self.const()] + [self.zero() for _ in range(Kk)]
            for l in range(1, Kk + 1):
                powy = self.smul(powy, y, Kk)
                sg = (-1) ** l
                inv = [self.add(inv[i], self.scale(powy[i], sg)) for i in range(Kk + 1)]
            G = self.smul(r2, inv, Kk)
            rho.append(self.integrate(self.mul(self.P, G[Kk])))
        return rho

    def weights(self, rho, ms, K):
        """For each m in ms: [<rho^m/(1+rS rho)>]_k, k=0..K, as (re,im) polys in (params,pi)."""
        y = [self.zero()] + [self.mul(self.S, z) for z in rho[:K]]
        inv = [self.const()] + [self.zero() for _ in range(K)]
        powy = [self.const()] + [self.zero() for _ in range(K)]
        for l in range(1, K + 1):
            powy = self.smul(powy, y, K)
            inv = [self.add(inv[i], self.scale(powy[i], (-1) ** l)) for i in range(K + 1)]
        out = {}
        pw = [self.const()] + [self.zero() for _ in range(K)]
        mmax = max(ms)
        for m in range(1, mmax + 1):
            pw = self.smul(pw, rho, K)
            if m in ms:
                ser = self.smul(pw, inv, K)
                out[m] = [self.average(z) for z in ser]
        return out

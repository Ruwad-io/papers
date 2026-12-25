#!/usr/bin/env python3
"""Validated integration with first-order Taylor models in the initial parameters (tm.AF) and Taylor
series in time of order p with Lagrange remainder.

Autonomous polynomial system in z = (s, D, alpha, B, v), v = 1/x (v' = -v^2):
    s'     = -(R - v) s - D v + F
    D'     = sum_{e ni i} (f_{e,i} - g_{e,i})
    alpha' = v [ -(B_e - R_i/r_i) s_i + g_{e,i} - gbar_i ]
    B'     = v beta_e
(exact equations; formulas re-derived from the original system in test_field_formulas.py).

Step [x_n, x_n + h]:
 (1) a priori box Y (plain intervals): hull(Z_n) + [0,h] F(Y) inside int(Y).  Every solution from
     Z_n then exists on the step and stays in Y (Lemma 4.1 of addendum2).
 (2) Taylor coefficients z_0..z_p at x_n by the recursion z_{k+1} = [F(z_0+...+z_k t^k)]_k/(k+1),
     evaluated in AF arithmetic (so the dependence on the initial parameters is kept to first order).
 (3) z(x_n + h) = sum_{k<=p} z_k h^k + T_{p+1}(z(xi)) h^{p+1} with T_{p+1}(z(xi)) in T_{p+1}(Y)
     (componentwise Lagrange remainder; T_{p+1} computed by the same recursion in plain intervals).
"""
from fractions import Fraction
import numpy as np
from ia import I, check
from tm import AF, Series, _sym


def G(obj, idx):
    """Gather along the leading variable axis."""
    if isinstance(obj, I):
        return I(obj.lo[idx], obj.hi[idx])
    if isinstance(obj, AF):
        return AF(G(obj.c0, idx), I(obj.c.lo[:, idx], obj.c.hi[:, idx]), G(obj.r, idx))
    if isinstance(obj, Series):
        return Series([G(a, idx) for a in obj.a])
    raise TypeError


class System:
    def __init__(self, eqs, N):
        self.eqs, self.N = eqs, N
        self.E = len(eqs)
        V = np.array([e for e, _ in eqs])
        self.Vf = V.reshape(-1)                       # variable at slot q = 3e+l
        self.Jf = np.array([3 * e + (l + 1) % 3 for e in range(self.E) for l in range(3)])
        self.Kf = np.array([3 * e + (l + 2) % 3 for e in range(self.E) for l in range(3)])
        self.Ef = np.repeat(np.arange(self.E), 3)
        r = np.zeros(N, dtype=int)
        for e, _ in eqs:
            for v_ in e:
                r[v_] += 1
        assert np.all(r == r[0]), "regular instances only"
        self.r = int(r[0])
        self.OCC = np.array([[q for q in range(3 * self.E) if self.Vf[q] == i] for i in range(N)])
        self.EOCC = self.Ef[self.OCC]
        sg = np.repeat(np.array([s_ for _, s_ in eqs], dtype=float), 3)
        self.sg = I(sg[:, None])
        self.sgE = I(np.array([s_ for _, s_ in eqs], dtype=float)[:, None])
        self.rinv = I.c(Fraction(1, self.r))
        self.slot0 = 3 * np.arange(self.E)

    def field(self, s, D, al, B, v, lam=None):
        H = (s - D) * v
        Hr = H * self.rinv
        h = al + G(Hr, self.Vf)
        S = G(s, self.Vf)
        Sj, Sk = G(S, self.Jf), G(S, self.Kf)
        hj, hk = G(h, self.Jf), G(h, self.Kf)
        Be = G(B, self.Ef)
        sg = self.sg
        sj2, sk2 = Sj * Sj, Sk * Sk
        Pi1 = sj2 + sk2 + sj2 * sk2
        sjsk = Sj * Sk
        A1 = Sj * (sk2 + 1.0)
        A2 = Sk * (sj2 + 1.0)
        f = (Pi1 * (h - S * Be) - (A1 * hk + A2 * hj) * (sg * 2.0) + (sjsk * Be) * (sg * 4.0)
             + S * (A1 * hj + A2 * hk) * 2.0 - (S * sjsk * h) * (sg * 4.0))
        g = (-((Sj * hk + Sk * hj) * sg) + (Be * sjsk) * sg + S * (Sj * hj + Sk * hk) - (S * sjsk * h) * sg)
        q0, q1, q2 = self.slot0, self.slot0 + 1, self.slot0 + 2
        s0, s1, s2 = G(S, q0), G(S, q1), G(S, q2)
        h0, h1, h2 = G(h, q0), G(h, q1), G(h, q2)
        beta = (-(s0 * h0 + s1 * h1 + s2 * h2) + (s1 * s2 * h0 + s0 * s1 * h2 + s0 * s2 * h1) * self.sgE
                - (s0 * s1 * s2 * B) * self.sgE)
        fg = f - g
        F = G(f, self.OCC[:, 0]); dD = G(fg, self.OCC[:, 0]); R = G(B, self.EOCC[:, 0])
        gs = G(g, self.OCC[:, 0])
        for t in range(1, self.r):
            F = F + G(f, self.OCC[:, t]); dD = dD + G(fg, self.OCC[:, t])
            R = R + G(B, self.EOCC[:, t]); gs = gs + G(g, self.OCC[:, t])
        gbar = gs * self.rinv
        Rr = R * self.rinv
        dal = v * ((-(Be - G(Rr, self.Vf))) * S + g - G(gbar, self.Vf))
        dB = v * beta
        if lam is None:
            ds = -((R - v) * s) - D * v + F
        else:
            ds = -(((R - v) - lam) * s) - D * v + F
        dv = -(v * v)
        return [ds, dD, dal, dB, dv]

    # --- Taylor coefficients -------------------------------------------------------------
    def taylor(self, z0, p, lam=None):
        """z0: list of 5 blocks (AF or I).  Returns list of p+1 coefficient lists.
        If lam (float array (N,nb), >= 0) is given, block 0 holds the Taylor coefficients of
        w(tau) = exp(lam tau) s(x_n + tau) instead of s (integrating factor): s = E^- w and
        w' = E^+ (s' + lam s), with s' + lam s = -((R - v) - lam) s - D v + F evaluated in one piece."""
        from math import factorial
        coeffs = [z0]
        if lam is not None:
            lamI = I(lam)
            Em, Ep = [], []
            pw = I(np.ones_like(lam))
            for k in range(p + 1):
                fk = I.c(Fraction(1, factorial(k)))
                Ep.append(pw * fk)
                Em.append(pw * fk * (1.0 if k % 2 == 0 else -1.0))
                pw = pw * lamI
        for k in range(p):
            ser = [Series([coeffs[j][b] for j in range(k + 1)]) for b in range(5)]
            if lam is not None:
                ser[0] = Series(Em[:k + 1]) * ser[0]
                Fs = self.field(*ser, lam=lamI)
                Fs[0] = Series(Ep[:k + 1]) * Fs[0]
            else:
                Fs = self.field(*ser)
            inv = I.c(Fraction(1, k + 1))
            coeffs.append([Fs[b].a[k] * inv for b in range(5)])
        return coeffs


def hull_state(z):
    return [b.hull() if isinstance(b, AF) else b for b in z]


def add_states(A, B_, T):
    return [a + T * b for a, b in zip(A, B_)]


def inside(A, B_):
    return all(np.all(a.subset_interior(b)) for a, b in zip(A, B_))


def inflate(Y, rel, absv=1e-12):
    out = []
    for y in Y:
        e = rel * y.width() + absv * (1.0 + y.mag())
        out.append(I(np.nextafter(y.lo - e, -np.inf), np.nextafter(y.hi + e, np.inf)))
    return out


def step(sysm, x0, x1, z, p):
    """z: list of AF blocks (s, D, alpha, B, v).  Returns (new AF state, a priori box Y) or (None,None)."""
    h = x1 - x0
    if not (h > 0 and x0 + h == x1):
        raise ValueError("step not exact")
    T = I(0.0, h)
    Z = hull_state(z)
    F0 = sysm.field(*Z)
    Y = inflate(add_states(Z, F0, T), 0.1)
    ok = False
    for it in range(15):
        FY = sysm.field(*Y)
        Yn = add_states(Z, FY, T)
        if inside(Yn, Y):
            ok = True
            break
        Y = inflate(Yn, 0.1 * (it + 2))
    if not ok:
        return None, None
    Y = Yn
    # integrating-factor shift for the spins: lam = mid(R - v) at x_n
    from ia import exp_neg
    Rm = None
    hs = Z[3]
    Rlo = sum(hs.lo[sysm.EOCC[:, t]] for t in range(sysm.r)); Rhi = sum(hs.hi[sysm.EOCC[:, t]] for t in range(sysm.r))
    lam = 0.5 * (Rlo + Rhi) - 0.5 * (Z[4].lo + Z[4].hi)
    lam = np.maximum(lam, 0.0)
    if not np.all(lam * h <= 0.9):
        return None, None
    H = I(h)
    eh = exp_neg(I(lam) * H)                 # exp(-lam h)
    ehinv = I(np.ones_like(lam)).hull(eh.recip())   # [1, exp(lam h)]
    # remainder: (p+1)-th Taylor coefficient over Y
    cY = sysm.taylor(Y, p + 1, lam)
    rem = list(cY[p + 1])
    rem[0] = rem[0] * ehinv
    # AF Taylor polynomial
    cz = sysm.taylor(z, p, lam)
    hp = I(h)
    for _ in range(p):
        hp = hp * H
    new = []
    for b in range(5):
        acc = cz[p][b]
        for k in range(p - 1, -1, -1):
            acc = acc * H + cz[k][b]
        acc = acc + rem[b] * hp
        if b == 0:
            acc = acc * eh
        new.append(acc.sweep())
    # enclosure of w(tau) = exp(lam tau) s(x_n + tau) for tau in [0,h] (same sign as s):
    # w(tau) = sum_{k<=p} w_k tau^k + T_{p+1}[w](xi) tau^{p+1}  (Lagrange, xi in (0,tau))
    Tau = I(0.0, h)
    accw = cz[p][0]
    for k in range(p - 1, -1, -1):
        accw = accw * Tau + cz[k][0]
    tp = I(0.0, h)
    for _ in range(p):
        tp = tp * Tau
    accw = accw + rem[0] * tp
    Wenc = accw.hull()
    Wenc = I(np.maximum(Wenc.lo, -np.inf), Wenc.hi)
    return new, (Wenc,) + tuple(Y[1:])


def af_box(center, radius, m):
    """AF for a box center +- radius in the first m coordinates (parameter j <-> coordinate j)."""
    n, nb = center.shape
    c = np.zeros((m, n, nb))
    for j in range(n):
        c[j, j, :] = radius[j]
    return AF(I(center.copy()), I(c), I(np.zeros((n, nb))))


def initial(sysm, s_center, s_rad, da=0.0):
    """Initial AF state: s = center + rad*rho (exact), a_c(0) in [1-da,1+da]."""
    N, E = sysm.N, sysm.E
    nb = s_center.shape[1]
    m = N
    s = af_box(s_center, s_rad, m)
    if da == 0:
        D = AF(s.c0, s.c, s.r)
        al = AF.const(0.0, m, (3 * E, nb))
        B = AF.const(1.0, m, (E, nb))
    else:
        dA = I(-da, da)
        Hb = dA * float(sysm.r)
        D = AF(s.c0, s.c, s.r + I(np.broadcast_to(Hb.lo, (N, nb)).copy(), np.broadcast_to(Hb.hi, (N, nb)).copy()))
        ab = dA * I.c(Fraction(2 * (sysm.r - 1), sysm.r))
        al = AF(I(np.zeros((3 * E, nb))), I(np.zeros((m, 3 * E, nb))),
                I(np.broadcast_to(ab.lo, (3 * E, nb)).copy(), np.broadcast_to(ab.hi, (3 * E, nb)).copy()))
        B = AF(I(np.ones((E, nb))), I(np.zeros((m, E, nb))), I(np.full((E, nb), -da), np.full((E, nb), da)))
    v = AF.const(1.0, m, (1, nb))
    return [s, D, al, B, v]


def run(sysm, z, X0, hfun, p, sign_ok=None, verbose=False, x_start=1.0):
    x = x_start
    nb = z[0].c0.lo.shape[1]
    good = np.ones(nb, dtype=bool)
    if sign_ok is not None:
        good &= sign_ok(z[0].hull())
    n = 0
    while x < X0:
        h = min(hfun(x), X0 - x)
        x1 = x + h
        if x1 > X0:
            x1 = X0
        h = x1 - x
        new, Y = step(sysm, x, x1, z, p)
        tries = 0
        while new is None:
            h *= 0.5
            x1 = x + h
            new, Y = step(sysm, x, x1, z, p)
            tries += 1
            if tries > 12:
                raise RuntimeError(f"step failed at x={x}")
        # v must enclose 1/x1
        assert np.all(new[4].hull().lo <= 1.0 / x1) and np.all(new[4].hull().hi >= 1.0 / x1)
        if sign_ok is not None:
            good &= sign_ok(Y[0])
        z = new
        x = x1
        n += 1
        if verbose and n % verbose == 0:
            hs = z[0].hull(); hD = z[1].hull(); ha = z[2].hull()
            print(f"  x={x:.4f} n={n} h={h:.4f} width s={hs.width().max():.2e} D={hD.width().max():.2e} "
                  f"alpha={ha.width().max():.2e} rem s={z[0].r.width().max():.2e} good={good.sum()}/{nb}", flush=True)
    return z, good, n, x

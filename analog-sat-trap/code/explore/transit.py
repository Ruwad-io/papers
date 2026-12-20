#!/usr/bin/env python3
"""Validated integration (interval arithmetic, ia.py) of the exact equations (vfield.py) from x = 1
to x = X0, for a batch of boxes of initial conditions.

One step [x_n, x_{n+1}], h = x_{n+1} - x_n (computed exactly, Sterbenz):
 (1) a priori enclosure: a box Y with Z_n + [0,h] F([x_n,x_{n+1}], Y) contained in the interior of Y
     (componentwise strict).  Then every solution starting in Z_n exists on the step and stays in
     Y' := Z_n + [0,h] F([x_n,x_{n+1}], Y) (Picard-Lindeloef + first exit; see addendum2, Lemma 4.1).
 (2) s_i(x_{n+1}) = s_i(x_n) exp(-int lam_i) + int K(xi) rest_i(xi) dxi with lam_i = R_i - 1/x in
     [lam_lo, lam_hi] on Y', so exp(-int lam) in exp_neg([lam_lo h, lam_hi h]) and
     int K in h * kappa1([lam_lo h, lam_hi h]) (K >= 0), rest_i in rest_i(Y');
     D, alpha, B: z(x_{n+1}) in z(x_n) + h * F_z(Y').
 (3) the result is intersected with Y'.
"""
import numpy as np
from ia import I, exp_neg, kappa1, check
from vfield import Parity


def initial_state(P, s0, da):
    """s0: I (N,nb) box of initial spins; da >= 0: a_c(0) in [1-da,1+da] for every clause."""
    N, E = P.N, P.E
    nb = s0.lo.shape[1]
    dA = I(-da, da)
    h = I(np.full((E, 3, nb), -da), np.full((E, 3, nb), da))
    B = I(np.full((E, nb), 1.0 - da), np.full((E, nb), 1.0 + da)) if da > 0 else I(np.ones((E, nb)))
    if da > 0:
        assert 1.0 - da < 1.0 < 1.0 + da
    H = I(np.zeros((N, nb)))
    for i in range(N):
        acc = I(np.zeros(nb))
        for e, l in P.occ[i]:
            acc = acc + h[e, l]
        H[i] = acc
    D = s0 - H
    al = I(np.zeros((E, 3, nb)))
    for i in range(N):
        r = int(P.r[i])
        for e, l in P.occ[i]:
            # alpha_{e,i} = (1-1/r) h_{e,i} - (1/r) sum_{e' != e} h_{e',i}
            al[e, l] = dA * I.c(__import__('fractions').Fraction(2 * (r - 1), r))
    return [s0.copy(), D, al, B]


def _F(P, X, st):
    s, D, al, B = st
    lam, rest, dD, dal, dB, f, g, beta = P.rhs(X, s, D, al, B)
    ds = -(lam * s) + rest
    return [ds, dD, dal, dB], lam, rest


def _add(st, T, F):
    return [z + T * fz for z, fz in zip(st, F)]


def _inside(A, Bx):
    return all(np.all(a.subset_interior(b)) for a, b in zip(A, Bx))


def _inflate(Y, Z, rel=0.2, absv=1e-13):
    out = []
    for y, z in zip(Y, Z):
        w = y.width()
        e = rel * w + absv * (1.0 + y.mag())
        out.append(I(np.nextafter(y.lo - e, -np.inf), np.nextafter(y.hi + e, np.inf)))
    return out


def step(P, x0, x1, st):
    h = x1 - x0
    assert h > 0 and (x0 + h) == x1   # exact
    X = I(x0, x1)
    T = I(0.0, h)
    H = I(h)
    F0, _, _ = _F(P, X, st)
    Y = _inflate(_add(st, T, F0), st, rel=0.1)
    ok = False
    for it in range(12):
        FY, _, _ = _F(P, X, Y)
        Yn = _add(st, T, FY)
        if _inside(Yn, Y):
            ok = True
            break
        Y = _inflate(Yn, st, rel=0.1 * (it + 1))
    if not ok:
        return None, None
    # Yn is an enclosure of all solutions on the step
    FY, lam, rest = _F(P, X, Yn)
    if not np.all(lam.lo > 0):
        return None, None
    y = lam * H
    if not np.all(y.hi <= 1.0):
        return None, None
    Eg = exp_neg(y)
    Kint = H * kappa1(y)
    s, D, al, B = st
    s1 = s * Eg + Kint * rest
    D1 = D + H * FY[1]
    al1 = al + H * FY[2]
    B1 = B + H * FY[3]
    new = []
    for z, yb in zip([s1, D1, al1, B1], Yn):
        lo = np.maximum(z.lo, yb.lo)
        hi = np.minimum(z.hi, yb.hi)
        assert np.all(lo <= hi)
        new.append(I(lo, hi))
    check(*new)
    return new, Yn


def integrate(P, st, X0, hfun, sign_ok=None, verbose=False):
    """Integrate from x = 1 to X0 with step h = hfun(x) (rounded to a float grid).
    sign_ok(Ys) -> bool array (nb,): True if no model is compatible with the spin enclosure Ys on
    the step.  Returns final state and the boolean array of boxes certified on every step."""
    x = 1.0
    nb = st[0].lo.shape[1]
    good = np.ones(nb, dtype=bool)
    if sign_ok is not None:
        good &= sign_ok(st[0])
    nsteps = 0
    while x < X0:
        h = min(hfun(x), X0 - x)
        x1 = x + h
        new, Y = step(P, x, x1, st)
        tries = 0
        while new is None:
            h *= 0.5
            x1 = x + h
            new, Y = step(P, x, x1, st)
            tries += 1
            if tries > 20:
                raise RuntimeError(f"step failed at x={x}")
        if sign_ok is not None:
            good &= sign_ok(Y[0])
        st = new
        x = x1
        nsteps += 1
        if verbose and nsteps % 200 == 0:
            ws = st[0].width().max(); wD = st[1].width().max(); wa = st[2].width().max()
            print(f"  x={x:.4f} steps={nsteps} max width s={ws:.2e} D={wD:.2e} alpha={wa:.2e} good={good.sum()}/{nb}", flush=True)
    return st, good, nsteps

#!/usr/bin/env python3
"""Moving-box funnels ("isolating segments", Wazewski / first-exit argument) for the tetrahedron.

State z = (s[4], D[4], alpha[4x3 slots], B[4]) in the time x = e^{t/8}; the field is the exact
autonomous field of addendum 2, eq. (4.1) (vfield.py, interval arithmetic with outward rounding).

On a step [x_n, x_n + h] the box is moved linearly:
    lo_k(x) = lo_k^n + (x - x_n) Slo_k,   hi_k(x) = hi_k^n + (x - x_n) Shi_k.
The step is ACCEPTED only if, in interval arithmetic,
    sup { F_k(x, z) : x in [x_n, x_n+h], z in Y, z_k in hull(hi_k^n, hi_k^n + h Shi_k) } < Shi_k,
    inf { F_k(x, z) : x in [x_n, x_n+h], z in Y, z_k in hull(lo_k^n, lo_k^n + h Slo_k) } > Slo_k,
where Y is a box containing the moving box on the whole step.  For the spin coordinates the face
set is used (the strong diagonal contraction of s is then not counted as an expansion); for the
slow coordinates (D, alpha, B) the whole of Y is used (a larger set, hence also valid).
First-exit lemma: then every solution with z(x_n) in [lo^n, hi^n] stays in the moving box on
[x_n, x_n + h].  (If x* < x_n + h were the first exit time, some k would have z_k(x*) = hi_k(x*)
and right derivative (z_k - hi_k)'(x*) = F_k(x*, z(x*)) - Shi_k < 0, contradicting the exit.)
The box at x_{n+1} is stored with outward rounding.

No-read check on every step: some spin coordinate has sup over Y <= 0, so no solution has all four
spins positive on the step (the only model of the tetrahedron is (+,+,+,+)).

Every accepted enclosure is checked to be finite (NaN/inf fail loudly).
"""
import numpy as np
from ia import I, check, dn, up
from vfield import Parity

EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]
P = Parity(EQS, 4)
NZ = 24  # 4 s, 4 D, 12 alpha, 4 B


def split(Z):
    nb = Z.lo.shape[1]
    s = Z[0:4]
    D = Z[4:8]
    al = I(Z.lo[8:20].reshape(4, 3, nb), Z.hi[8:20].reshape(4, 3, nb))
    B = Z[20:24]
    return s, D, al, B


def rhs(xI, Z):
    s, D, al, B = split(Z)
    lam, rest, dD, dal, dB, f, g, beta = P.rhs(xI, s, D, al, B)
    ds = -(lam * s) + rest
    nb = Z.lo.shape[1]
    lo = np.concatenate([ds.lo, dD.lo, dal.lo.reshape(12, nb), dB.lo], axis=0)
    hi = np.concatenate([ds.hi, dD.hi, dal.hi.reshape(12, nb), dB.hi], axis=0)
    return I(lo, hi)


def face_variants(Y, Zlo, Zhi, h, Slo, Shi):
    """Batch of 9 boxes per input box: Y itself and the 8 spin face strips."""
    nb = Y.lo.shape[1]
    los = [Y.lo]
    his = [Y.hi]
    for k in range(4):
        # hi face strip of s_k
        a = Zhi[k]
        b = (I(Zhi[k]) + I(h) * I(Shi[k]))
        lo = Y.lo.copy(); hi = Y.hi.copy()
        lo[k] = np.minimum(a, b.lo); hi[k] = np.maximum(a, b.hi)
        los.append(lo); his.append(hi)
        # lo face strip
        a = Zlo[k]
        b = (I(Zlo[k]) + I(h) * I(Slo[k]))
        lo = Y.lo.copy(); hi = Y.hi.copy()
        lo[k] = np.minimum(a, b.lo); hi[k] = np.maximum(a, b.hi)
        los.append(lo); his.append(hi)
    return I(np.concatenate(los, axis=1), np.concatenate(his, axis=1))


def bounds_on(xI, Y, Zlo, Zhi, h, Slo, Shi, field=None):
    nb = Y.lo.shape[1]
    W = face_variants(Y, Zlo, Zhi, h, Slo, Shi)
    F = (field or rhs)(xI, W)
    sup = F.hi[:, :nb].copy()
    inf = F.lo[:, :nb].copy()
    for k in range(4):
        sup[k] = F.hi[k, (1 + 2 * k) * nb:(2 + 2 * k) * nb]
        inf[k] = F.lo[k, (2 + 2 * k) * nb:(3 + 2 * k) * nb]
    return sup, inf


def step(x0, h, Z, maxit=12, field=None, pad=1e-4):
    """Returns (ok mask, Znew, Y).  x0, h floats with x0 + h exact.  The slopes are obtained by a
    fixed-point iteration (they may decrease as well as increase); only the final strict check
    matters for rigour."""
    nb = Z.lo.shape[1]
    x1 = x0 + h
    xI = I(x0, x1)
    Zlo, Zhi = Z.lo, Z.hi
    zero = np.zeros_like(Zlo)
    sup, inf = bounds_on(I(x0), Z, Zlo, Zhi, 0.0, zero, zero, field)
    sp = np.abs(sup) + np.abs(inf)
    Shi = sup + pad * sp + 1e-12
    Slo = inf - pad * sp - 1e-12
    ok = np.zeros(nb, bool)
    for it in range(maxit + 1):
        hS_hi = I(h) * I(Shi)
        hS_lo = I(h) * I(Slo)
        Ylo = np.minimum(Zlo, (I(Zlo) + hS_lo).lo)
        Yhi = np.maximum(Zhi, (I(Zhi) + hS_hi).hi)
        Y = I(Ylo, Yhi)
        sup, inf = bounds_on(xI, Y, Zlo, Zhi, h, Slo, Shi, field)
        fin = np.all(np.isfinite(sup), axis=0) & np.all(np.isfinite(inf), axis=0) & \
            np.all(np.isfinite(Ylo), axis=0) & np.all(np.isfinite(Yhi), axis=0)
        ok = fin & np.all(sup < Shi, axis=0) & np.all(inf > Slo, axis=0)
        if np.all(ok) or it == maxit:
            break
        sp = np.abs(sup) + np.abs(inf)
        nShi = sup + pad * sp + 1e-12
        nSlo = inf - pad * sp - 1e-12
        Shi = np.where(ok[None, :], Shi, np.where(np.isfinite(nShi), nShi, Shi))
        Slo = np.where(ok[None, :], Slo, np.where(np.isfinite(nSlo), nSlo, Slo))
    Znew = I((I(Zlo) + hS_lo).lo, (I(Zhi) + hS_hi).hi)
    return ok, Znew, Y


def initial_box(slo, shi, delta):
    """Enclosure at x = 1 of all states with s(0) in [slo, shi] (arrays (4,nb)) and every clause
    weight a_m(0) in [1-delta, 1+delta]:  B_e in 1 +- delta, |h_{e,l}| <= delta, H_i in [-3d,3d],
    D_i = s_i - H_i in s_i +- 3 delta, alpha_{e,i} = h_{e,i} - H_i/3 in +- 4 delta/3."""
    nb = slo.shape[1]
    d = I(delta)
    lo = np.zeros((NZ, nb)); hi = np.zeros((NZ, nb))
    lo[0:4], hi[0:4] = slo, shi
    D = I(slo, shi) + I(-3.0, 3.0) * d
    lo[4:8], hi[4:8] = D.lo, D.hi
    a = I(-4.0, 4.0) * d / I(3.0)
    lo[8:20], hi[8:20] = a.lo, a.hi
    Bb = I(1.0) + I(-1.0, 1.0) * d
    lo[20:24], hi[20:24] = Bb.lo, Bb.hi
    return I(lo, hi)


def schedule(X0, fine=(1.45, 1.85)):
    """Grid of step points; all points are dyadic-friendly floats and the last is X0 exactly."""
    xs = [1.0]
    x = 1.0
    while x < X0:
        if x < 3:
            h = 0.005 if fine[0] <= x < fine[1] else 0.01
        elif x < 10:
            h = 0.05
        else:
            h = 0.25
        x = min(round(x + h, 6), X0)
        xs.append(x)
    return xs


def run(Z, X0, verbose=False, hfac=1.0):
    """Propagate all boxes from x=1 to X0.  Returns per-box status and the final boxes."""
    nb = Z.lo.shape[1]
    alive = np.ones(nb, bool)
    noread = np.ones(nb, bool)
    xs = schedule(X0)
    for n in range(len(xs) - 1):
        x0, x1 = xs[n], xs[n + 1]
        h = x1 - x0
        assert x0 + h == x1
        ok, Zn, Y = step(x0, h, Z)
        nr = np.any(Y.hi[0:4] <= 0, axis=0)
        noread &= nr
        alive &= ok
        Z = Zn
        if verbose and (n % 20 == 0 or n == len(xs) - 2):
            w = (Z.hi - Z.lo)
            print(f"x={x1:.3f} alive {alive.sum()}/{nb} noread {noread.sum()} max widths s {w[0:4].max():.2e} "
                  f"D {w[4:8].max():.2e} al {w[8:20].max():.2e} B {w[20:24].max():.2e}", flush=True)
        if not np.any(alive):
            break
    check(I(Z.lo[:, alive], Z.hi[:, alive])) if np.any(alive) else None
    return alive, noread, Z


if __name__ == '__main__':
    import sys, time
    c = np.array([float(v) for v in sys.argv[1].split(',')])
    r = float(sys.argv[2]); delta = float(sys.argv[3]); X0 = float(sys.argv[4])
    slo = (I(c) - I(r)).lo[:, None]; shi = (I(c) + I(r)).hi[:, None]
    Z = initial_box(slo, shi, delta)
    t0 = time.time()
    alive, noread, Zf = run(Z, X0, verbose=True)
    print('alive', alive, 'noread', noread, 'time', time.time() - t0)
    print('s at X0', Zf.lo[0:4, 0], Zf.hi[0:4, 0])

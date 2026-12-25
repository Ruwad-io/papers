#!/usr/bin/env python3
"""Lohner-type validated integrator: first-order Taylor models with m0 initial parameters and
n_err = 24 error symbols; after each step the new error (remainder box + previous error
parallelepiped) is re-packed into an orthogonal frame (QR), so that errors are transported by the
linearised flow instead of being wrapped into boxes.

Set represented after each step (per box b):
   z = c0 + C rho + Q diag(e) eps,   rho in [-1,1]^m0,  eps in [-1,1]^24   (v: c0 + C rho + r)
Re-packing: given  y = M eps + r  (M: 24 x 24 error coefficients, r: remainder box with centre moved
into c0, radius rr), we have Q^{-1} y in |Q^{-1} M| 1 + |Q^{-1}| rr =: e (componentwise, rounded up),
with Q from a floating-point QR of M and Q^{-1} enclosed as Q^T + [-d, d], d = ||E||/(1-||E||),
E = I - Q^T Q computed in interval arithmetic (||.|| = max row sum).  Then
   { M eps + r } subset { Q diag(e) eps' : eps' in [-1,1]^24 }.
"""
import numpy as np
from ia import I, exp_neg, check
from tm import AF, _sym
import lohner as L

BLOCK_SIZES = None


NFRAME = 2   # number of leading blocks carried in the orthogonal error frame (s and D)


def layout(sysm):
    N, E = sysm.N, sysm.E
    sizes = [N, N, 3 * E, E][:NFRAME]
    offs = np.cumsum([0] + sizes)
    return sizes, offs


def to_err_form(sysm, z, m0):
    """Extend AF state with only m0 parameters to m0 + n_err parameters (zero error columns)."""
    sizes, offs = layout(sysm)
    nerr = int(offs[-1])
    out = []
    for b, blk in enumerate(z):
        shp = blk.c.lo.shape[1:]
        c = np.zeros((m0 + nerr,) + shp)
        clo, chi = c.copy(), c.copy()
        clo[:m0] = blk.c.lo[:m0]
        chi[:m0] = blk.c.hi[:m0]
        out.append(AF(blk.c0, I(clo, chi), blk.r))
    return out


def repack(sysm, z, m0):
    """z: AF blocks after sweep (point coefficients, interval r).  Returns re-packed AF blocks."""
    sizes, offs = layout(sysm)
    nerr = int(offs[-1])
    nb = z[0].c0.lo.shape[-1]
    M = np.zeros((nb, nerr, nerr))
    rr = np.zeros((nb, nerr))
    newc0 = []
    for b in range(NFRAME):
        blk = z[b]
        cm = blk.c.lo            # point after sweep (lo == hi)
        assert np.array_equal(blk.c.lo, blk.c.hi)
        # move the centre of r into c0
        rmid = blk.r.mid()
        c0 = blk.c0 + (blk.r - blk.r + rmid) if False else blk.c0 + I(rmid)
        rad = np.maximum(np.nextafter(blk.r.hi - rmid, np.inf), np.nextafter(rmid - blk.r.lo, np.inf))
        newc0.append(c0)
        for k in range(sizes[b]):
            M[:, offs[b] + k, :] = cm[m0:, k, :].T
            rr[:, offs[b] + k] = rad[k]
    # row scaling by powers of two (exact), so that components of very different sizes do not
    # contaminate each other through the orthogonal frame: frame B = S Q, B^{-1} = Q^{-1} S^{-1}.
    Sv = np.ones((nb, nerr))                      # (row scaling disabled: unstable in tests)
    Mt = M / Sv[:, :, None]                       # exact (division by power of two, no underflow here)
    Q, _ = np.linalg.qr(Mt + 0.0)
    # rank deficiency guard: if a column of M is zero, QR still returns an orthogonal Q
    QT = np.transpose(Q, (0, 2, 1))
    QI = I(Q)
    QTI = I(QT)
    # E = I - Q^T Q in interval arithmetic
    Eacc = None
    eye = np.eye(nerr)[None]
    prod_lo = np.zeros((nb, nerr, nerr)); prod_hi = np.zeros((nb, nerr, nerr))
    # interval matrix product Q^T Q via sum over k
    acc = I(np.zeros((nb, nerr, nerr)))
    for k in range(nerr):
        acc = acc + I(QT[:, :, k:k + 1]) * I(Q[:, k:k + 1, :])
    Em = I(eye) - acc
    nE = np.max(np.sum(Em.mag(), axis=2), axis=1)          # max row sum, per box (rounded sums ok: add margin)
    nE = nE * (1 + 1e-12) + 1e-300
    assert np.all(nE < 0.5)
    d = nE / (1 - nE) * (1 + 1e-12)
    Qinv = I(QT - d[:, None, None], QT + d[:, None, None])
    # e = |Q^{-1} S^{-1} M| 1 + |Q^{-1}| S^{-1} rr     (S^{-1} M = Mt exactly)
    acc = I(np.zeros((nb, nerr, nerr)))
    for k in range(nerr):
        acc = acc + Qinv[:, :, k:k + 1] * I(Mt[:, k:k + 1, :])
    e1 = np.sum(acc.mag(), axis=2)
    rrt = np.nextafter(rr / Sv, np.inf)
    e2 = np.sum(Qinv.mag() * rrt[:, None, :], axis=2)
    e = (e1 + e2) * (1 + 1e-12) + 1e-300                    # generous upward rounding of the sums
    # new error coefficients S Q diag(e) as intervals
    newcoef = (QI * I(e[:, None, :])) * I(Sv[:, :, None])   # (nb, nerr(row), nerr(col))
    out = []
    for b in range(NFRAME):
        blk = z[b]
        clo = blk.c.lo.copy(); chi = blk.c.hi.copy()
        for k in range(sizes[b]):
            clo[m0:, k, :] = newcoef.lo[:, offs[b] + k, :].T
            chi[m0:, k, :] = newcoef.hi[:, offs[b] + k, :].T
        shp = blk.r.lo.shape
        out.append(AF(newc0[b], I(clo, chi), I(np.zeros(shp))))
    # blocks outside the frame (alpha, B, v): their coefficients on the (old) error symbols are
    # dumped into their interval remainder: |sum_j c_j eps_j| <= sum_j |c_j|.
    for b in range(NFRAME, 5):
        blk = z[b]
        dev = blk.c.mag()[m0:]
        acc = dev[0]
        for j in range(1, dev.shape[0]):
            acc = np.nextafter(acc + dev[j], np.inf)
        clo = blk.c.lo.copy(); chi = blk.c.hi.copy()
        clo[m0:] = 0.0; chi[m0:] = 0.0
        out.append(AF(blk.c0, I(clo, chi), blk.r + _sym(acc)))
    return out


def run(sysm, z, X0, hfun, p, m0, sign_ok=None, verbose=False, x_start=1.0, hmin=1e-5):
    x = x_start
    nb = z[0].c0.lo.shape[-1]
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
        new, Y = L.step(sysm, x, x1, z, p)
        while new is None:
            h *= 0.5
            if h < hmin:
                raise RuntimeError(f"step failed at x={x}")
            x1 = x + h
            new, Y = L.step(sysm, x, x1, z, p)
        assert np.all(new[4].hull().lo <= 1.0 / x1) and np.all(new[4].hull().hi >= 1.0 / x1)
        if sign_ok is not None:
            good &= sign_ok(Y[0])
        z = repack(sysm, new, m0)
        x = x1
        n += 1
        if verbose and n % verbose == 0:
            hs = z[0].hull(); hD = z[1].hull(); ha = z[2].hull()
            print(f"  x={x:.4f} n={n} h={h:.4f} width s={hs.width().max():.2e} D={hD.width().max():.2e} "
                  f"alpha={ha.width().max():.2e} good={good.sum()}/{nb}", flush=True)
    return z, good, n, x

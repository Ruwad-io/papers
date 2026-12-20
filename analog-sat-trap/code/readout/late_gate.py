#!/usr/bin/env python3
"""Checker for the explicit late-phase theorem (addendum 2, Theorem 3.2), interval arithmetic.
[push3] Copy of the referee's strict-rounding checker late_strict.py with ONE change: optional argument
ycorr = (y, c): if given, the enclosure of omega(X0) = q + L^{-1} D is computed as y + (L^{-1} - c I) D,
where y = q + c D (valid because then q = y - c D exactly).  Nothing else is changed.

Input: an r-regular parity system, a time X0 >= 2, interval enclosures at x = X0 of
   s (N), D (N), alpha (3E, slot order), B (E),
a sign vector p (expected: p_i D_i > 0, final spin signs -p) and a weight vector w > 0.
Output: dict with all constants and the boolean 'ok'.  If ok, then for every solution whose state at
X0 lies in the enclosures, sign(s_i(x)) = -p_i for all x >= X0 and all i.

Notation follows the addendum: Z = P D, omega = q + L^{-1} D, q = x s, N_ij = 2 sum_{e > {i,j}}
sigma_e alpha_{e,k(e)}, Lambda_i = R_i - 2/x, L = Lambda + N, Lt = P L P, Gt = (1/2) Nt Lt^{-1}.
"""
from fractions import Fraction
import math
import numpy as np
from ia import I, isum


def up(a):
    return np.nextafter(a, np.inf)


def _mpf_up(x):
    import mpmath
    f = float(x)
    if mpmath.mpf(f) < x:
        f = float(np.nextafter(f, np.inf))
    return f


def _mpf_dn(x):
    import mpmath
    f = float(x)
    if mpmath.mpf(f) > x:
        f = float(np.nextafter(f, -np.inf))
    return f


def _fin(*xs):
    for x in xs:
        if isinstance(x, I):
            assert np.all(np.isfinite(x.lo)) and np.all(np.isfinite(x.hi)), 'non-finite interval'
        else:
            assert np.all(np.isfinite(np.asarray(x, float))), 'non-finite number'


def dn(a):
    return np.nextafter(a, -np.inf)


def imat_inv(A):
    """Enclosure of A^{-1} for an interval matrix A (n x n, numpy object of I) with
    ||I - C A|| <= delta < 1 (max-row-sum norm), C = float inverse of mid(A):
    A^{-1} = sum_k (I - C A)^k C  =>  A^{-1} in C + [-t, t] entrywise, t = delta/(1-delta) ||C||."""
    n = A.lo.shape[0]
    C = np.linalg.inv(A.mid())
    CI = I(C)
    # R = I - C A
    acc = I(np.zeros((n, n)))
    for k in range(n):
        acc = acc + I(C[:, k:k + 1]) * A[k:k + 1, :]
    Rm = I(np.eye(n)) - acc
    delta = up(np.max(np.sum(Rm.mag(), axis=1)) * (1 + 1e-12))
    assert delta < 0.5, f"approximate inverse too poor: {delta}"
    nC = up(np.max(np.sum(np.abs(C), axis=1)) * (1 + 1e-12))
    t = up(up(delta / dn(1 - delta)) * nC)
    return I(dn(C - t), up(C + t)), nC + t


def mat_vec_mag_rowsum(A):
    return up(np.sum(A.mag(), axis=1) * (1 + 1e-12))


def K_funcs(u, eta, Bm):
    """Majorant brackets (test_field_formulas.py): |ftilde| <= u^2 Kf, |rho| <= u^2 Kr,
    |g| <= u Kg, |beta| <= u Kb, for |s|<=u, |h|<=eta, 0<B<=Bm.  Inputs are upper bounds (I)."""
    Kf = Bm * u * u * u + 2.0 * Bm * u + 4.0 * Bm + 5.0 * eta * u * u + 8.0 * eta * u + 6.0 * eta
    Kr = Bm * u * u * u + 2.0 * Bm * u + 3.0 * Bm + 5.0 * eta * u * u + 7.0 * eta * u + 4.0 * eta
    Kg = Bm * u + eta * u * u + 2.0 * eta * u + 2.0 * eta
    Kb = Bm * u * u + 3.0 * eta * u + 3.0 * eta
    return Kf.hi, Kr.hi, Kg.hi, Kb.hi


def check(eqs, N, X0, s, D, al, B, p, w=None, verbose=False, deltas=None, ycorr=None):
    """s, D: I (N,); al: I (3E,); B: I (E,) -- enclosures at X0 (floats, X0 exactly representable)."""
    E = len(eqs)
    r = None
    rr = np.zeros(N, dtype=int)
    for e, _ in eqs:
        for v_ in e:
            rr[v_] += 1
    assert np.all(rr == rr[0])
    r = int(rr[0])
    sig = np.array([sg for _, sg in eqs], dtype=float)
    V = np.array([e for e, _ in eqs])
    P = np.array(p, dtype=float)
    X0I = I(X0)
    out = {}
    # ---------------- state at X0
    Z0 = D * I(P)                                   # Z_i = p_i D_i
    if not np.all(Z0.lo > 0):
        out['ok'] = False; out['why'] = 'Z(X0) not positive'; return out
    M0 = np.max(Z0.hi)                              # M(X0) <= M0
    M0lo = np.max(Z0.lo)                            # M(X0) >= M0lo
    q0 = s * X0I

    def matrices(alI, BI, vI):
        """Interval enclosures of N, Lambda, L (as I arrays)."""
        Nm = I(np.zeros((N, N)))
        for e in range(E):
            for l in range(3):
                i, j, k = V[e, l], V[e, (l + 1) % 3], V[e, (l + 2) % 3]
                a = alI[3 * e + (l + 2) % 3] * (2.0 * sig[e])     # alpha_{e,k}
                Nm[i, j] = Nm[i, j] + a
                Nm[j, i] = Nm[j, i] + a
        R = I(np.zeros(N))
        for e in range(E):
            for v_ in V[e]:
                R[v_] = R[v_] + BI[e]
        Lam = R - vI * 2.0
        L = I(Nm.lo.copy(), Nm.hi.copy())
        for i in range(N):
            L[i, i] = L[i, i] + Lam[i]
        return Nm, Lam, L

    # L at X0 and omega(X0)
    N0, Lam0, L0 = matrices(al, B, X0I.recip())
    L0inv, _ = imat_inv(L0)
    LiD = I(np.zeros(N))
    for i in range(N):
        LiD[i] = isum([L0inv[i, j] * D[j] for j in range(N)])
    if ycorr is None:
        om0 = q0 + LiD
    else:
        yI, cI = ycorr
        om0 = I(np.zeros(N))
        for i in range(N):
            om0[i] = yI[i] + isum([(L0inv[i, j] - (cI if i == j else I(0.0))) * D[j] for j in range(N)])
        assert np.all(np.isfinite(om0.lo)) and np.all(np.isfinite(om0.hi))
    nu0 = up(np.max(om0.mag()) / M0lo * (1 + 1e-12))
    out.update(M0=M0, nu0=nu0)

    # ---------------- iterate on the bootstrap parameters
    # All scalar constants are computed as intervals (class I, outward rounding); upper bounds are
    # read with .hi, lower bounds with .lo.  Transcendental functions via mpmath.iv (outward rounded).
    import mpmath
    iv = mpmath.iv
    iv.prec = 80

    def ivup(x):
        return float(mpmath.mpf(x.b)) if hasattr(x, 'b') else float(x)

    def S(xf):
        return I(float(xf))

    if deltas is None:
        dal, dB = float(1e-4 * np.max(al.mag()) + 1e-12), 1e-4
    else:
        dal, dB = deltas
    Mhat0 = float(1.05 * M0)
    lam = None
    dhat = None
    X0inv = X0I.recip()
    for it in range(30):
        alI = al + I(-dal, dal)
        BI = B + I(-dB, dB)
        vI = I(0.0, float(X0inv.hi))
        Nm, Lam, L = matrices(alI, BI, vI)
        nhat = I(np.max(mat_vec_mag_rowsum(Nm)))                       # >= ||N||
        Lmin = I(np.min(Lam.lo))
        gapL = Lmin - nhat
        if not gapL.lo > 0.5:
            out['ok'] = False; out['why'] = 'Lambda - ||N|| too small'; return out
        ell = I(float(gapL.recip().hi))                                   # >= ||L^{-1}||
        muL = I(float(np.min((Lam - I(mat_vec_mag_rowsum(Nm))).lo)))       # <= min_i (Lam_i - sum_j |N_ij|)
        PP = np.outer(P, P)
        Nt = I(np.minimum(Nm.lo * PP, Nm.hi * PP), np.maximum(Nm.lo * PP, Nm.hi * PP))
        Lt = I(Nt.lo.copy(), Nt.hi.copy())
        for i in range(N):
            Lt[i, i] = Lt[i, i] + Lam[i]
        Ltinv, _ = imat_inv(Lt)
        Gt = I(np.zeros((N, N)))
        for i in range(N):
            for j in range(N):
                Gt[i, j] = isum([Nt[i, k] * Ltinv[k, j] for k in range(N)]) * 0.5
        off = ~np.eye(N, dtype=bool)
        if w is None:
            Gm = Gt.mid()
            ev, evec = np.linalg.eig(Gm + 10 * np.eye(N))
            kk = np.argmax(ev.real)
            ww = np.abs(evec[:, kk].real)
            ww = ww / ww.max()
        else:
            ww = np.asarray(w, float)
        wI = I(ww)
        cvals = []
        for i in range(N):
            for l in range(N):
                if l != i:
                    cvals.append((Gt[i, l] * wI[l] / wI[i]).lo)
        cmin = float(np.min(cvals))
        if cmin <= 0:
            out['ok'] = False; out['why'] = f'Gt not strictly Metzler (cmin={cmin:.3e})'; out['Gt'] = Gt; return out
        Gw = I(np.zeros(N))
        for i in range(N):
            Gw[i] = isum([Gt[i, l] * wI[l] for l in range(N)]) / wI[i]
        spread = I(np.max(Gw.hi)) - I(np.min(Gw.lo))
        kappa = float((spread / (I(cmin) * 2.0)).hi)         # >= asinh(spread/(2c))  (asinh y <= y)
        _lb = []
        for _i in range(N):
            _acc = I(Gt.hi[_i, _i])
            for _l in range(N):
                if _l != _i:
                    _acc = _acc + I(max(Gt.hi[_i, _l], 0.0))
            _lb.append(_acc.hi)
        lambar = float(np.max(_lb))
        _fin(Gt, Ltinv, Nm, Lam, lambar)
        ghat = I(max(lambar, float(np.max(Gt.mag().diagonal()))))
        lam = float(max(lam if lam is not None else 0.0, max(lambar, 0.0) * 1.05 + 1e-3))
        if lambar > lam or lam >= 0.5:
            out['ok'] = False; out['why'] = 'growth exponent'; return out
        lamI = I(lam)
        one_m_lam = I(1.0) - lamI
        alhat = I(np.max(alI.mag()))
        Bm = I(np.max(BI.hi)); bethat = I(np.max((BI - 1.0).mag()))
        rI = I(float(r))
        MI = I(Mhat0)
        numax = float(2 * nu0 + 0.01)
        conv = False
        for _ in range(40):
            nmx = I(numax)
            cq = ell + nmx * 2.0
            uhat = cq * MI * X0inv
            cH = I(1.0) + cq * X0inv
            Hhat = cH * MI * X0inv
            etahat = alhat + Hhat / rI
            Kf, Kr, Kg, Kb = [I(v) for v in K_funcs(uhat, etahat, Bm)]
            phi1 = rI * cq * cq * Kf + cq * cH * 4.0
            psi1 = rI * cq * cq * Kr + cq * cH * 2.0
            kL = rI * cq * (Kb + (bethat + Kg) * 8.0)
            gam1 = phi1 + (ell * ell * kL + ell * psi1) * X0inv
            gam0 = ell * ell * 2.0 * X0inv + ell * nhat * cq * 0.5
            ehat = psi1 * MI * X0inv + nhat * nmx * 2.0
            mup = muL - (ghat + ehat) * X0inv
            den = mup - X0inv
            if not den.lo > 0:
                out['ok'] = False; out['why'] = 'mu prime'; return out
            sig_om = den.recip()
            nubar0 = I(nu0) + sig_om * (gam1 * MI + gam0) * X0inv
            if nubar0.hi <= numax:
                conv = True
                break
            numax = float(nubar0.hi) * 1.001
        if not conv:
            out['ok'] = False; out['why'] = 'nu fixed point'; return out
        nmx = I(numax)
        IE = (psi1 * MI / (X0I * one_m_lam)
              + nhat * (I(nu0) / (mup * X0I) + sig_om * (gam1 * MI / (X0I * one_m_lam) + gam0 * X0inv)))
        # drift bounds keeping the x-dependence (Lemma 3.4 of addendum2):
        #  |alpha'| <= 2 cq (M/x^2) [bethat + 2 alhat eu] + 2 cq (M^2/x^3) [(2/r) eu cH + Bm cq]
        #  |B'|     <= 3 cq (M/x^2) alhat eu' + 3 cq (M^2/x^3) cH eu'/r + Bm cq^3 M^3/x^4,
        #  eu = 1 + uhat + uhat^2/2,  eu' = 1 + uhat;  int m/x^2 = Mhat0/(X0(1-lam)),
        #  int m^2/x^3 <= Mhat0^2/(2 X0^2 (1-lam)),  int m^3/x^4 <= Mhat0^3/(3 X0^3 (1-lam)).
        eu = I(1.0) + uhat + uhat * uhat * 0.5
        eu1 = I(1.0) + uhat
        J1 = MI / (X0I * one_m_lam)
        J2 = MI * MI / (X0I * X0I * one_m_lam * 2.0)
        J3 = MI * MI * MI / (X0I * X0I * X0I * one_m_lam * 3.0)
        drift_al = cq * (bethat + alhat * eu * 2.0) * J1 * 2.0 + cq * (eu * cH * 2.0 / rI + Bm * cq) * J2 * 2.0
        drift_B = cq * alhat * eu1 * J1 * 3.0 + cq * cH * eu1 * J2 * 3.0 / rI + Bm * cq * cq * cq * J3
        # Hilbert distance at X0 (outward-rounded logs)
        ratio = I(np.max((Z0 / wI).hi)) / I(np.min((Z0 / wI).lo))
        dX0 = _mpf_up(iv.log(iv.mpf([mpmath.mpf(float(ratio.lo)), mpmath.mpf(float(ratio.hi))])).b)
        if dhat is None:
            dhat = max(dX0, kappa) + 0.05
        e_md = iv.exp(-iv.mpf(dhat))
        zeta = float((I(_mpf_dn(e_md.a)) * I(float(np.min(ww))) / I(float(np.max(ww)))).lo)
        dneed = float((I(max(dX0, kappa)) + IE * 2.0 / I(zeta)).hi)
        eIE = _mpf_up(iv.exp(iv.mpf(float(IE.hi))).b)
        _fin(IE, drift_al, drift_B, nubar0, sig_om, mup, gam1, gam0, psi1, phi1, kL, dX0, zeta, eIE, kappa)
        growth_ok = float((I(M0) * I(eIE)).hi) < Mhat0
        drift_ok = (drift_al.hi < dal) and (drift_B.hi < dB)
        dh_ok = dneed < dhat
        if growth_ok and drift_ok and dh_ok:
            break
        if not drift_ok:
            dal = max(dal, 1.5 * float(drift_al.hi)); dB = max(dB, 1.5 * float(drift_B.hi))
        if not growth_ok:
            Mhat0 = 1.02 * M0 * eIE
        if not dh_ok:
            dhat = dneed * 1.1 + 0.01
            if dhat > 6.0:
                out['ok'] = False; out['why'] = 'Hilbert radius diverges'; return out
    out.update(dal=dal, dB=dB, Mhat0=Mhat0, lam=lam, lambar=lambar, cmin=cmin, spread=float(spread.hi), kappa=kappa,
               dX0=dX0, dhat=dhat, IE=float(IE.hi), numax=numax, nubar0=float(nubar0.hi), mup=float(mup.lo),
               ell=float(ell.hi), nhat=float(nhat.hi), drift_al=float(drift_al.hi), drift_B=float(drift_B.hi),
               zeta=zeta, w=ww)
    if not (growth_ok and drift_ok and dh_ok):
        out['ok'] = False; out['why'] = f'bootstrap did not close (growth {growth_ok}, drift {drift_ok}, d {dh_ok})'
        return out
    # ---------------- sign condition:  zeta_i [ (Lt^{-1})_ii - sum_{l != i} |(Lt^{-1})_il| (w_l/w_i) e^{dhat} ] > numax
    e_pd = I(_mpf_up(iv.exp(iv.mpf(dhat)).b))
    e_md = I(_mpf_dn(iv.exp(-iv.mpf(dhat)).a))
    marg = []
    for i in range(N):
        zi = wI[i] / I(float(np.max(ww))) * e_md
        offs = I(0.0)
        for l in range(N):
            if l != i:
                offs = offs + I(float(Ltinv[i, l].mag())) * wI[l] / wI[i] * e_pd
        val = I(float(zi.lo)) * (I(float(Ltinv[i, i].lo)) - offs)
        marg.append(float((val - nmx).lo))
    _fin(np.array(marg))
    out['margins'] = marg
    out['sign_margin'] = min(marg)
    out['ok'] = bool(all(m_ > 0 for m_ in marg))
    if not out['ok']:
        out['why'] = 'sign condition'
    return out

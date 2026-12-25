#!/usr/bin/env python3
"""RIGOROUS enclosures (mpmath interval arithmetic, outward rounding) of the two signs used by the
never-read theorem of the addendum, for r = 3:

  (S1) chi_r(x_r) > 0,      (S2) I_r = int_1^infty phi_r (phi_r - 2 hbar_r) dx/x > 0.

Definitions (addendum, Section 4):  psi' = -r psi - 1/x^2, psi(1) = 1;  phi = x psi;
hbar = (psi - 1/x)/r;  x_r = the unique zero of psi;  delta' = 3 phi^2 - 2 phi hbar, delta(1) = 0;
chi' = -(r - 1/x) chi - delta/x + 4 phi (phi - hbar), chi(1) = 0.

Method.  On a grid 1 = x_0 < x_1 < ... (step h), with exact rational nodes:
 * psi(b) = e^{-rh} psi(a) - J,  J = int_a^b e^{-r(b-y)} y^{-2} dy.  The integrand is e^{-rb} g(y) with
   g(y) = e^{ry}/y^2 convex (g'' = e^{ry}(r^2y^2 - 4ry + 6)/y^4 > 0), so the midpoint value h g(m)
   and the trapezoid value h (g(a)+g(b))/2 are a lower and an upper bound of int_a^b g.
 * On [a,b], psi(y) = e^{-r(y-a)} psi(a) - J(y) with 0 <= J(y) <= (y-a)/a^2, so
   psi([a,b]) is contained in hull(e^{-r[0,h]} psi(a)) - [0, h/a^2].
 * Integrals of continuous expressions F(y, psi(y)) over [a,b] are enclosed by h * F([a,b], psi([a,b]))
   evaluated in interval arithmetic; delta is propagated by delta(b) = delta(a) + h*(enclosure of delta'),
   and chi by chi(b) = K(b,a) chi(a) + int_a^b K(b,y) (u1 - delta/y) dy with the kernel
   K(b,y) = exp(-int_y^b (r - 1/z) dz) in [e^{-r h}, 1] (since 0 <= r - 1/z <= r for z >= 1).
 * Tail of I_r beyond X: for y >= X >= 2/r one has |psi(y)| <= K/y^2 with
   K = |psi(X)| X^2 + 1/X + 4/r  (proof in the addendum), hence
   |int_X^infty psi (y psi - 2 hbar) dy| <= K (K + 2K/(rX) + 2/r) / (2 X^2).
Prints the enclosures and PASS/FAIL.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import sys
from fractions import Fraction as Fr

from mpmath import iv, mp

mp.dps = 30
iv.dps = 30
r = 3
R = iv.mpf(r)


def F2I(a):
    """rigorous enclosure of a rational number"""
    a = Fr(a)
    return iv.mpf(a.numerator) / iv.mpf(a.denominator)


def I(a, b=None):
    if b is None:
        return F2I(a)
    A, B = F2I(a), F2I(b)
    return iv.mpf([A.a, B.b])


def hull(u, v):
    return iv.mpf([min(u.a, v.a), max(u.b, v.b)])


def g(y):
    return iv.exp(R * y) / (y * y)


def run(h=Fr(1, 2000), X=30, hfar=Fr(1, 200), xswitch=6, xchi=3):
    x = Fr(1)
    psi = I(1)
    delta = I(0)
    chi = I(0)
    Iacc = I(0)       # int_1^x psi (y psi - 2 hbar) dy
    xr_cells = []     # cells [a,b] on which psi may vanish
    chi_on_xr = None
    while x < X:
        step = h if x < xswitch else hfar
        a, b = x, x + step
        A, Bv, H = I(a), I(b), I(step)
        M = I((a + b) / 2)
        # psi at b:  psi(b) = e^{-rh} psi(a) - J,  J in e^{-rb} [h g(m), h (g(a)+g(b))/2]
        lowJ = iv.exp(-R * Bv) * H * g(M)
        upJ = iv.exp(-R * Bv) * H * (g(A) + g(Bv)) / 2
        J = iv.mpf([lowJ.a, upJ.b])
        psib = iv.exp(-R * H) * psi - J
        # enclosure of psi on [a,b]
        Kdec = iv.mpf([iv.exp(-R * H).a, 1])
        psirange = hull(Kdec * psi - I(0, 1) * H / (A * A), psib)
        y = I(a, b)
        phi = y * psirange
        hb = (psirange - 1 / y) / R
        Iacc = Iacc + H * psirange * (y * psirange - 2 * hb)
        if x < xchi:
            ddelta = 3 * phi * phi - 2 * phi * hb               # delta' on the cell
            deltarange = delta + I(0, step) * ddelta
            deltab = delta + H * ddelta
            F = 4 * phi * (phi - hb) - deltarange / y           # chi' = -(r - 1/y) chi + F
            KF = Kdec * F                                       # kernel in [e^{-rh}, 1]
            chib = Kdec * chi + H * KF
            chirange = hull(Kdec * chi + I(0, step) * KF, chib)
            if psirange.a <= 0 <= psirange.b:
                xr_cells.append((a, b))
                chi_on_xr = chirange if chi_on_xr is None else hull(chi_on_xr, chirange)
            delta, chi = deltab, chib
        psi = psib
        x = b
    XX = I(X)
    K = abs(psi) * XX * XX + 1 / XX + 4 / R
    K = iv.mpf([K.b, K.b])
    tail = K * (K + 2 * K / (R * XX) + 2 / R) / (2 * XX * XX)
    Ir = Iacc + iv.mpf([-tail.b, tail.b])
    return xr_cells, chi_on_xr, Ir, psi, tail


if __name__ == "__main__":
    xr_cells, chi_xr, Ir, psiX, tail = run()
    print(f"r = {r}")
    print("cells on which psi may vanish:", [(float(a), float(b)) for a, b in xr_cells])
    print("enclosure of chi_r on those cells:", chi_xr)
    print("psi(30) enclosure:", psiX, "  (30^2 psi(30) =", psiX * 900, ")")
    print("tail bound beyond X = 30:", tail.b)
    print("enclosure of I_r:", Ir)
    ok1 = chi_xr is not None and chi_xr.a > 0
    ok2 = Ir.a > 0
    print("(S1) chi_r(x_r) > 0:", "PASS" if ok1 else "FAIL")
    print("(S2) I_r > 0:", "PASS" if ok2 else "FAIL")
    sys.exit(0 if ok1 and ok2 else 1)

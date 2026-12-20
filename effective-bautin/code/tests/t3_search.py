"""Floating search of the free constants (R, R', N, s0), then the chosen preset is
re-verified exactly by t2_bounds.run.  Not part of the proof."""
import sys
from fractions import Fraction as Fr
import t2_bounds as T

PI = 22 / 7


def phimax(sigma, R):
    # smallest Phi with 1/(1 - k pi) <= Phi, k = sigma R/(1 - sigma R Phi)
    Phi = 1.0
    for _ in range(200):
        k = sigma * R / (1 - sigma * R * Phi)
        if k * PI >= 1:
            return None
        Phi = 1 / (1 - k * PI)
    return Phi * 1.0005


def alam(sigma, R, L):
    A = 1.0
    for _ in range(400):
        y = A * R
        if sigma * y >= 1:
            return None
        A2 = 1 + PI * A * (L + sigma * y) / (1 - sigma * y)
        if abs(A2 - A) < 1e-12:
            break
        A = A2
    return A * 1.001 if A2 <= A * 1.0001 else None


def make(R, ratio, N, s0, sigma=31 / 8, Fmod=79 / 20, M=60):
    Rp = R * ratio
    L = Fmod * s0
    y0 = s0
    for _ in range(100):
        J0 = y0 * (L + Fmod * y0) / (1 - Fmod * y0)
        y0 = s0 + PI * J0
    y0 *= 1.001
    p1, p2, al = phimax(sigma, R), phimax(sigma, Rp), alam(sigma, Rp, L)
    if None in (p1, p2, al):
        return None
    lim = lambda x: Fr(x).limit_denominator(10 ** 6)
    P = dict(R=lim(R), Rp=lim(Rp), N=N, s0=lim(s0), y0=lim(y0), sigma=lim(sigma), L=lim(L), M=M,
             Fmod=lim(Fmod), Phimax=lim(p1), Phimax2=lim(p2), Alam=lim(al), first_order=True, half=True)
    # rounding must keep the asserted inequalities: round upward where needed
    P["Phimax"] += Fr(1, 10 ** 5); P["Phimax2"] += Fr(1, 10 ** 5); P["Alam"] += Fr(1, 10 ** 5)
    P["y0"] += Fr(1, 10 ** 9); P["L"] = P["Fmod"] * P["s0"]
    return P


def ok(P):
    try:
        out, e = T.run(P, verbose=False)
        return out["ok"], out
    except AssertionError:
        return False, None


if __name__ == "__main__":
    best = None
    for Rinv in range(80, 260, 10):
        for ratio in (1.05, 1.1, 1.2, 1.35, 1.5):
            for N in (24, 30, 36, 44):
                # bisection on 1/s0
                lo, hi = 1.5 * Rinv, 6 * Rinv   # candidate 1/s0
                P = make(1 / Rinv, ratio, N, 1 / hi)
                if P is None or not ok(P)[0]:
                    continue
                for _ in range(14):
                    mid = (lo + hi) / 2
                    P = make(1 / Rinv, ratio, N, 1 / mid)
                    if P is not None and ok(P)[0]:
                        hi = mid
                    else:
                        lo = mid
                if best is None or hi < best[0]:
                    best = (hi, Rinv, ratio, N)
                    print("best so far 1/s0 =", round(hi, 1), "R = 1/", Rinv, "ratio", ratio, "N", N, flush=True)
    print("BEST", best)

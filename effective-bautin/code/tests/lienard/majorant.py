"""Majorant series for the Lienard displacement map (exact rationals or floats).

Variables: b1, b3, ..., b_{2N+1}, rho  (even coefficients merged: b_even = 1, all even degrees,
E(rho) = rho + rho^3 + rho^5 + ... = rho/(1-rho^2)), or finite even part up to degree m.
Monomial key: (alpha_1, alpha_3, ..., alpha_{2N+1}, n).  grade = alpha_1 + n.
Majorant ODE: rho' = H(rho) = rho*Gp/(1-Gp/2),  Gp = b1 + sum_j b_{2j+1} rho^{2j} + E(rho).
Solution at phi: S = sum_k phi^k/k! L^k rho,  L = H d/drho  (Lie series).
"""
from fractions import Fraction
import math

def mul(A, B, G, nv):
    C = {}
    for ka, va in A.items():
        ga = ka[0] + ka[-1]
        for kb, vb in B.items():
            if ga + kb[0] + kb[-1] > G: continue
            k = tuple(x + y for x, y in zip(ka, kb))
            C[k] = C.get(k, 0) + va * vb
    return C

def add(A, B, s=1):
    C = dict(A)
    for k, v in B.items():
        C[k] = C.get(k, 0) + s * v
    return C

def build(N, G, one=Fraction(1), even_max=None):
    """even_max: None -> all even degrees (E = rho/(1-rho^2)); else max even degree m_even of F
    (E = sum_{even k<=m_even} rho^{k-1})."""
    nv = N + 2
    def mono(**kw):
        k = [0] * nv
        for i, e in kw.items():
            k[int(i)] = e
        return tuple(k)
    Gp = {}
    z = [0] * nv; z[0] = 1; Gp[tuple(z)] = one                  # b1
    for j in range(1, N + 1):
        z = [0] * nv; z[j] = 1; z[-1] = 2 * j; Gp[tuple(z)] = one  # b_{2j+1} rho^{2j}
    i = 1
    while 2 * i - 1 <= G:
        if even_max is not None and 2 * i > even_max: break
        z = [0] * nv; z[-1] = 2 * i - 1; Gp[tuple(z)] = one        # rho^{2i-1} (a_{2i} x^{2i-1})
        i += 1
    # Q = sum_{k>=1} Gp^k / 2^{k-1}
    Q = {}; P = {tuple([0] * nv): one}
    for k in range(1, G + 1):
        P = mul(P, Gp, G, nv)
        if not P: break
        Q = add(Q, {kk: v * one / 2 ** (k - 1) for kk, v in P.items()})
    # H = rho * Q  (grade +1)
    H = {kk[:-1] + (kk[-1] + 1,): v for kk, v in Q.items() if kk[0] + kk[-1] + 1 <= G}
    # Lie series terms f_k
    z = [0] * nv; z[-1] = 1
    f = {tuple(z): one}
    terms = [f]
    for k in range(1, G):
        df = {kk[:-1] + (kk[-1] - 1,): v * kk[-1] for kk, v in f.items() if kk[-1] > 0}
        f = mul(H, df, G, nv)
        if not f: break
        terms.append(f)
    return terms

def solution_coeffs(terms, phi, one=Fraction(1)):
    S = {}
    fac = one; pw = one
    for k, f in enumerate(terms):
        if k > 0:
            pw = pw * phi; fac = fac * k
        S = add(S, {kk: v * pw / fac for kk, v in f.items()})
    return S

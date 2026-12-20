#!/usr/bin/env python3
"""Interval evaluation of the late-phase form of the field (addendum 2, Lemma 2.2 = addendum 1,
Lemma 6.1) for the tetrahedron (r = 3, all sigma_e = +1), in the variables
    q = x s (4),  D (4),  alpha (4 equations x 3 slots),  B (4),     time x,
    q'      = -L q - D + Phi,              L = Lambda + N,  Lambda = diag(R_i - 2/x),
    D'      = (-N q / 2 + Psi) / x,
    alpha'  = (-(B_e - Bbar_i) s_i + g_{e,i} - gbar_i) / x,
    B_e'    = beta_e / x,
with s = q/x, H = (s - D)/x, h_{e,l} = alpha_{e,l} + H_l/3, N_ij = 2 sum_{e > {i,j}} sigma_e alpha_{e,k(e)},
    Phi_i = x sum_{e ni i} ft_{e,i} - (2/3) sum_{e ni i} sigma_e (q_j H_k + q_k H_j),
    Psi_i = -(1/3) sum_{e ni i} sigma_e (q_j H_k + q_k H_j) + x sum_{e ni i} rho_{e,i},
and the polynomials (written WITHOUT the terms that cancel, so that interval evaluation does not
lose the cancellation):
    ft  = (Pi-1)(h_i - s_i B) - 2 sg (s_j s_k^2 h_k + s_k s_j^2 h_j) + 4 sg s_j s_k B
          + 2 s_i s_j (1+s_k^2) h_j + 2 s_i s_k (1+s_j^2) h_k - 4 sg s_i s_j s_k h_i,
    rho = (Pi-1)(h_i - s_i B) - 2 sg (s_j s_k^2 h_k + s_k s_j^2 h_j) + 3 sg s_j s_k B
          + s_i s_j (1+2 s_k^2) h_j + s_i s_k (1+2 s_j^2) h_k - 3 sg s_i s_j s_k h_i,
    g   = -sg (s_j h_k + s_k h_j) + sg B s_j s_k + s_i (s_j h_j + s_k h_k) - sg s_i s_j s_k h_i,
    beta= -(s_i h_i + s_j h_j + s_k h_k) + sg (s_j s_k h_i + s_i s_j h_k + s_i s_k h_j) - sg s_i s_j s_k B,
Pi = (1+s_j^2)(1+s_k^2).  ft = f + 2 sg (s_j h_k + s_k h_j) and rho = f - g + sg (s_j h_k + s_k h_j)
with f, g of addendum 2, Lemma 2.1 (checked symbolically in test_lfield.py).
Batch dimension last.  State vector layout (24, nb): q 0-3, D 4-7, alpha 8-19 (e*3+slot), B 20-23."""
import numpy as np
from ia import I, isum, stack

EQS = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
SIG = 1.0
V = np.array(EQS)
OCC = [[(e, l) for e in range(4) for l in range(3) if V[e, l] == i] for i in range(4)]
EQ_OF = [[e for e in range(4) if i in V[e]] for i in range(4)]
# pair -> list of (e, slot of third variable)
PAIRS = {}
for e in range(4):
    for l in range(3):
        i, j, k = V[e, l], V[e, (l + 1) % 3], V[e, (l + 2) % 3]
        PAIRS.setdefault((min(j, k), max(j, k)), set()).add((e, l))   # third variable i, slot l


def _slots(a):
    return I(a.lo[V], a.hi[V])


def _roll(a, sh):
    return I(np.roll(a.lo, -sh, axis=1), np.roll(a.hi, -sh, axis=1))


def split(Z):
    nb = Z.lo.shape[1]
    return Z[0:4], Z[4:8], I(Z.lo[8:20].reshape(4, 3, nb), Z.hi[8:20].reshape(4, 3, nb)), Z[20:24]


def Nmat(al):
    """N_ij (4,4,nb) as interval; N_ii = 0."""
    nb = al.lo.shape[-1]
    lo = np.zeros((4, 4, nb)); hi = np.zeros((4, 4, nb))
    for (i, j), lst in PAIRS.items():
        v = isum([al[e, l] for (e, l) in sorted(lst)]) * 2.0
        lo[i, j] = lo[j, i] = v.lo
        hi[i, j] = hi[j, i] = v.hi
    return I(lo, hi)


_PARTS = False


def parts(xI, Z):
    global _PARTS
    _PARTS = True
    try:
        return rhs(xI, Z)
    finally:
        _PARTS = False


def rhs(xI, Z):
    q, D, al, B = split(Z)
    nb = q.lo.shape[-1]
    s = q / xI
    H = (s - D) / xI
    h = al + _slots(H / I(3.0))
    S = _slots(s)
    Sj, Sk = _roll(S, 1), _roll(S, 2)
    Hs = _slots(H); Hj, Hk = _roll(Hs, 1), _roll(Hs, 2)
    Q = _slots(q); Qj, Qk = _roll(Q, 1), _roll(Q, 2)
    hi_, hj, hk = h, _roll(h, 1), _roll(h, 2)
    Be = I(np.repeat(B.lo[:, None, :], 3, axis=1), np.repeat(B.hi[:, None, :], 3, axis=1))
    sj2, sk2 = Sj.sqr(), Sk.sqr()
    Pi1 = (sj2 + 1.0) * (sk2 + 1.0) - 1.0
    sjsk = Sj * Sk
    common = Pi1 * (hi_ - S * Be) - 2.0 * (Sj * sk2 * hk + Sk * sj2 * hj)
    ft = (common + 4.0 * sjsk * Be + 2.0 * S * Sj * (sk2 + 1.0) * hj + 2.0 * S * Sk * (sj2 + 1.0) * hk
          - 4.0 * S * sjsk * hi_)
    rho = (common + 3.0 * sjsk * Be + S * Sj * (sk2 * 2.0 + 1.0) * hj + S * Sk * (sj2 * 2.0 + 1.0) * hk
           - 3.0 * S * sjsk * hi_)
    g = (-(Sj * hk + Sk * hj)) + Be * sjsk + S * (Sj * hj + Sk * hk) - S * sjsk * hi_
    qH = Qj * Hk + Qk * Hj
    s0, s1, s2 = S[:, 0], S[:, 1], S[:, 2]
    h0, h1, h2 = h[:, 0], h[:, 1], h[:, 2]
    beta = (-(s0 * h0) - s1 * h1 - s2 * h2 + (s1 * s2 * h0 + s0 * s1 * h2 + s0 * s2 * h1) - s0 * s1 * s2 * B)
    Phi = stack([xI * isum([ft[e, l] for e, l in OCC[i]]) - isum([qH[e, l] for e, l in OCC[i]]) * I.c('2/3')
                 for i in range(4)])
    Psi = stack([-(isum([qH[e, l] for e, l in OCC[i]]) / I(3.0)) + xI * isum([rho[e, l] for e, l in OCC[i]])
                 for i in range(4)])
    R = stack([isum([B[e] for e in EQ_OF[i]]) for i in range(4)])
    Lam = R - I(2.0) / xI
    N = Nmat(al)
    Nq = stack([isum([N[i, j] * q[j] for j in range(4) if j != i]) for i in range(4)])
    if _PARTS:
        dD = (-(Nq * 0.5) + Psi) / xI
        gbar = stack([isum([g[e, l] for e, l in OCC[i]]) / I(3.0) for i in range(4)])
        dal = ((-(Be - _slots(R / I(3.0)))) * S + g - _slots(gbar)) / xI
        return Lam, N, Phi, dD, dal, beta / xI
    dq = -(Lam * q) - Nq - D + Phi
    dD = (-(Nq * 0.5) + Psi) / xI
    gbar = stack([isum([g[e, l] for e, l in OCC[i]]) / I(3.0) for i in range(4)])
    Bbar = R / I(3.0)
    dal = ((-(Be - _slots(Bbar))) * S + g - _slots(gbar)) / xI
    dB = beta / xI
    lo = np.concatenate([dq.lo, dD.lo, dal.lo.reshape(12, nb), dB.lo], axis=0)
    hi = np.concatenate([dq.hi, dD.hi, dal.hi.reshape(12, nb), dB.hi], axis=0)
    return I(lo, hi)

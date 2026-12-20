#!/usr/bin/env python3
"""Field in the variables (y, D, alpha, B), y = q + c(x) D, c(x) = x/(3x-2): the deviation of
q = x s from its slaved value -D/(3 - 2/x).  From q' = -(Lambda + N) q - D + Phi (lfield.py):
    y' = -Lambda y - N y + (c Lambda - 1) D + c N D + Phi + c D' + c'(x) D,   c'(x) = -2/(3x-2)^2,
the linear terms being written with y and D separately (so that the cancellation c Lambda ~ 1 is
kept in interval arithmetic); Phi, D', alpha', B' are evaluated at q = y - c D.
Interval arithmetic (ia.py).  Layout as in lfield: y 0-3, D 4-7, alpha 8-19, B 20-23."""
import numpy as np
from ia import I, isum, stack
import lfield as LF

def cfun(xI):
    return xI / (xI * 3.0 - 2.0)

def cprime(xI):
    return I(-2.0) / (xI * 3.0 - 2.0).sqr()

def to_q(xI, Z):
    return Z[0:4] - cfun(xI) * Z[4:8]

def rhs(xI, Z):
    c = cfun(xI); cp = cprime(xI)
    y = Z[0:4]; D = Z[4:8]
    q = y - c * D
    nb = Z.lo.shape[1]
    W = I(np.concatenate([q.lo, Z.lo[4:]], axis=0), np.concatenate([q.hi, Z.hi[4:]], axis=0))
    Lam, N, Phi, dD, dal, dB = LF.parts(xI, W)
    Ny = stack([isum([N[i, j] * y[j] for j in range(4) if j != i]) for i in range(4)])
    ND = stack([isum([N[i, j] * D[j] for j in range(4) if j != i]) for i in range(4)])
    dy = -(Lam * y) - Ny + (c * Lam - 1.0) * D + c * ND + Phi + c * dD + cp * D
    lo = np.concatenate([dy.lo, dD.lo, dal.lo.reshape(12, nb), dB.lo], axis=0)
    hi = np.concatenate([dy.hi, dD.hi, dal.hi.reshape(12, nb), dB.hi], axis=0)
    return I(lo, hi)

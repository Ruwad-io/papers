#!/usr/bin/env python3
"""Numerical observations reported in Section 5.4 of the paper (NOT proofs).

The ORIGINAL system  ds/dt = -grad_s sum_m a_m K_m^2,  da_m/dt = a_m K_m  is integrated
for 3-XORSAT instances written in CNF (four clauses per parity equation), and two
success criteria are recorded for every trajectory:
  * convergence:  at the final time T, all |s_i| < 1e-2 ("centre"), or the sign pattern
    is a model and all |s_i| > 0.9 ("model"), or neither ("other");
  * read-out:     whether the sign pattern of s is a model at SOME recorded time
    (t = 0 and the end of every integration step).  A coordinate equal to 0 counts as
    not satisfying any literal.

Protocol: classical Runge-Kutta scheme of order 4, double precision, one common step
for the whole batch,  h = min(0.02, 0.2 / max_m a_m);  horizon T as printed; fixed seeds.
Caveats: finite horizon; a visit to a model orthant shorter than one step could be
missed; the four clause forces cancel to relative size e^{-t/4}, which is harmless for
t <= 60 in double precision but forbids much longer runs.

Usage:  python3 tests/numerics_readout.py          (about ten minutes)
        python3 tests/numerics_readout.py --quick  (smaller samples, about two minutes)
"""
import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
QUICK = "--quick" in sys.argv


def cnf_of_xor(vars3, parity):
    """The four clauses of  x_i xor x_j xor x_k = parity  (parity 1: odd number true).
    One clause for each assignment of the wrong parity; a clause is a list of
    (variable, sign) with sign +1 for x and -1 for not x."""
    clauses = []
    for bits in itertools.product([0, 1], repeat=3):          # bit 1 = true
        if sum(bits) % 2 != parity:                           # forbidden assignment
            clauses.append([(v, +1 if b == 0 else -1) for v, b in zip(vars3, bits)])
    return clauses


def build(equations, N):
    """Sign matrix C (M x N) of the CNF of a list of parity equations."""
    clauses = [c for vs, p in equations for c in cnf_of_xor(vs, p)]
    Cm = np.zeros((len(clauses), N))
    for m, c in enumerate(clauses):
        for v, sg in c:
            Cm[m, v] = sg
    return Cm


def count_models(Cm):
    M, N = Cm.shape
    return sum(all(any(Cm[m, i] * v[i] > 0 for i in range(N)) for m in range(M))
               for v in itertools.product([-1, 1], repeat=N))


def rhs(z, Cm, idx, sg):
    """Right-hand side for a batch z of shape (n, N + M); idx[m] = the three variables
    of clause m, sg[m] = their signs."""
    N = Cm.shape[1]
    s, a = z[:, :N], z[:, N:]
    fac = 1 - sg[None] * s[:, idx]                 # (n, M, 3): the factors 1 - c_mi s_i
    K = fac.prod(axis=2) / 8
    ds = np.zeros_like(s)
    for r in range(3):
        o = [l for l in range(3) if l != r]
        Kmi = fac[:, :, o[0]] * fac[:, :, o[1]] / 8
        force = 2 * a * sg[None, :, r] * Kmi * K   # (n, M): force of clause m on its r-th variable
        np.add.at(ds, (slice(None), idx[:, r]), force)
    return np.concatenate([ds, a * K], axis=1)


def run(Cm, s0, a0, T):
    """Integrate a batch; returns (centre, model, ever_model, never_left_start_orthant)."""
    M, N = Cm.shape
    idx = np.array([np.nonzero(Cm[m])[0] for m in range(M)])
    sg = Cm[np.arange(M)[:, None], idx]

    def is_model(s):
        return ((Cm[None] * np.sign(s)[:, None, :]) > 0).any(axis=2).all(axis=1)

    z = np.concatenate([s0, a0], axis=1)
    sign0 = np.sign(s0)
    ever = is_model(z[:, :N])
    same = np.ones(len(s0), bool)
    t = 0.0
    while t < T - 1e-12:
        h = min(0.02, 0.2 / z[:, N:].max(), T - t)
        k1 = rhs(z, Cm, idx, sg)
        k2 = rhs(z + h / 2 * k1, Cm, idx, sg)
        k3 = rhs(z + h / 2 * k2, Cm, idx, sg)
        k4 = rhs(z + h * k3, Cm, idx, sg)
        z = z + h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        t += h
        ever |= is_model(z[:, :N])
        same &= (np.sign(z[:, :N]) == sign0).all(axis=1)
    s = z[:, :N]
    centre = np.abs(s).max(axis=1) < 1e-2
    model = is_model(s) & (np.abs(s).min(axis=1) > 0.9)
    return centre, model, ever, same


F_EQ = [((0, 1, 2), 1)]
INSTANCES = [
    ("F: one equation, N=3, M=4", F_EQ, 3),
    ("two equations sharing one variable, N=5, M=8", [((0, 1, 2), 1), ((2, 3, 4), 1)], 5),
    ("3-regular, six equations, N=6, M=24",
     [((0, 1, 2), 1), ((3, 4, 5), 1), ((0, 1, 3), 1), ((2, 4, 5), 1), ((0, 2, 4), 1), ((1, 3, 5), 1)], 6),
]

# ---------------------------------------------------------------------------------
print("E1. F, unit weights exactly, s(0) uniform in [-1,1]^3")
rng = np.random.default_rng(20261217)
Cm = build(F_EQ, 3)
n, T = (300, 48.0) if QUICK else (1000, 60.0)
s0 = rng.uniform(-1, 1, (n, 3))
centre, model, ever, same = run(Cm, s0, np.ones((n, 4)), T)
start_model = ((Cm[None] * np.sign(s0)[:, None, :]) > 0).any(axis=2).all(axis=1)
print("   n = %d, T = %g:  -> centre %d,  -> model %d,  other %d"
      % (n, T, centre.sum(), model.sum(), (~centre & ~model).sum()))
print("   initial sign pattern is a model: %d of %d" % (start_model.sum(), n))
print("   among the %d centre-bound: sign pattern a model at some time: %d ; never: %d"
      % (centre.sum(), (centre & ever).sum(), (centre & ~ever).sum()))
print("   all trajectories: sign pattern a model at some time: %d of %d" % (ever.sum(), n))

# ---------------------------------------------------------------------------------
print("E2. F, weights (1-3h, 1+h, 1+h, 1+h) + 0.1 h * uniform(-1,1), spins s_i = -sigma (1 + 0.2 uniform(-1,1))")
n, T = (100, 48.0) if QUICK else (200, 60.0)
for sigma, h in [(0.001, 0.002), (0.01, 0.02), (0.05, 0.1), (0.1, 0.2), (0.01, 0.005)]:
    s0 = -sigma * (1 + 0.2 * rng.uniform(-1, 1, (n, 3)))
    a0 = np.array([1 - 3 * h, 1 + h, 1 + h, 1 + h])[None, :] + 0.1 * h * rng.uniform(-1, 1, (n, 4))
    centre, model, ever, same = run(Cm, s0, a0, T)
    print("   sigma = %.3f, h = %.3f, n = %d, T = %g:  -> centre %d ; all spins negative at every step %d ;"
          " sign pattern ever a model %d" % (sigma, h, n, T, centre.sum(), same.sum(), ever.sum()))

# ---------------------------------------------------------------------------------
print("E3. unit weights exactly, connected instances with several equations")
n, T = (100, 48.0) if QUICK else (200, 48.0)
for name, eqs, N in INSTANCES:
    Cm = build(eqs, N)
    M = Cm.shape[0]
    for rad in (1e-3, 1.0):
        s0 = rng.uniform(-rad, rad, (n, N))
        centre, model, ever, same = run(Cm, s0, np.ones((n, M)), T)
        sat0 = lambda sgn: ((Cm[None] * sgn[:, None, :]) > 0).any(axis=2).all(axis=1)
        neither = ~sat0(np.sign(s0)) & ~sat0(-np.sign(s0))      # neither the initial orthant nor its antipode is a model
        print("   %-46s [%d models of %d]  |s_i(0)| < %g, n = %d, T = %g:" % (name, count_models(Cm), 2 ** N, rad, n, T))
        print("        -> centre %d ; -> model %d ; other %d ; sign pattern NEVER a model %d"
              " (of which centre-bound %d)" % (centre.sum(), model.sum(), (~centre & ~model).sum(),
                                               (~ever).sum(), (centre & ~ever).sum()))
        print("        samples for which neither the initial orthant nor its antipode is a model: %d" % neither.sum())

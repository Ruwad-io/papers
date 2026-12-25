#!/usr/bin/env python3
"""Shared helpers for the numerical experiments of the addendum (NOT proofs).

General k-CNF solver in the rescaled time x = e^{kappa t}, kappa = 2^{-k}:
    b_m = a_m / x,
    ds_i/dx = (2/kappa) * sum_m b_m c_mi K_mi K_m,     db_m/dx = b_m (K_m/kappa - 1)/x,
which is the original system  ds/dt = -grad_s sum a_m K_m^2, da_m/dt = a_m K_m  with
d/dx = (1/(kappa x)) d/dt.  For k = 3 this is the time x = e^{t/8} of the paper.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import itertools

import numpy as np
from scipy.integrate import solve_ivp


def cnf_of_xor(vars_, parity):
    """Clauses of  x_{i1} xor ... xor x_{ik} = parity; a clause is a list of (var, sign)."""
    k = len(vars_)
    out = []
    for bits in itertools.product([0, 1], repeat=k):          # bit 1 = true
        if sum(bits) % 2 != parity:                           # forbidden assignment
            out.append([(v, +1 if b == 0 else -1) for v, b in zip(vars_, bits)])
    return out


def sign_matrix(clauses, N):
    C = np.zeros((len(clauses), N))
    for m, c in enumerate(clauses):
        for v, sg in c:
            C[m, v] = sg
    return C


def xor_instance(equations, N):
    """equations: list of (tuple of variables, parity).  Returns the M x N sign matrix."""
    clauses = [c for vs, p in equations for c in cnf_of_xor(vs, p)]
    return sign_matrix(clauses, N)


def is_model(C, pattern):
    """pattern: +-1 vector.  True iff every clause has a true literal."""
    return bool(np.all((C * pattern[None, :] > 0).any(axis=1)))


def models(C):
    N = C.shape[1]
    return [p for p in itertools.product([-1, 1], repeat=N) if is_model(C, np.array(p))]


def make_rhs(C):
    M, N = C.shape
    k = int(np.abs(C[0]).sum())
    assert np.all(np.abs(C).sum(axis=1) == k), "uniform clause length required"
    kappa = 2.0 ** (-k)
    idx = np.array([np.nonzero(C[m])[0] for m in range(M)])
    sg = C[np.arange(M)[:, None], idx]

    def rhs(x, z):
        s, b = z[:N], z[N:]
        fac = 1 - sg * s[idx]                       # (M, k)
        K = fac.prod(axis=1) * kappa
        ds = np.zeros(N)
        for r in range(k):
            Kmi = np.delete(fac, r, axis=1).prod(axis=1) * kappa
            np.add.at(ds, idx[:, r], (2 / kappa) * b * sg[:, r] * Kmi * K)
        db = b * (K / kappa - 1) / x
        return np.concatenate([ds, db])

    return rhs, kappa


def integrate(C, s0, a0=None, X=200.0, rtol=1e-12, atol=1e-16, method="DOP853"):
    """Integrate from x = 1 to x = X with zero-crossing events for every spin.
    Returns (sol, list of (x_event, i))."""
    M, N = C.shape
    rhs, kappa = make_rhs(C)
    if a0 is None:
        a0 = np.ones(M)
    events = []
    for i in range(N):
        ev = (lambda x, z, i=i: z[i])
        ev.terminal = False
        ev.direction = 0
        events.append(ev)
    sol = solve_ivp(rhs, (1.0, X), np.concatenate([s0, a0]), method=method,
                    rtol=rtol, atol=atol, events=events, dense_output=True)
    ev_list = sorted((float(xe), i) for i in range(N) for xe in sol.t_events[i])
    return sol, ev_list


def pattern_sequence(C, sol, ev_list, X):
    """Sign patterns on the intervals between consecutive spin zero-crossings."""
    N = C.shape[1]
    cuts = [1.0] + [xe for xe, _ in ev_list] + [X]
    seq = []
    for lo, hi in zip(cuts[:-1], cuts[1:]):
        if hi - lo <= 0:
            continue
        mid = 0.5 * (lo + hi)
        p = np.sign(sol.sol(mid)[:N])
        if np.any(p == 0):
            continue
        tp = tuple(int(v) for v in p)
        if not seq or seq[-1][0] != tp:
            seq.append((tp, lo, hi))
        else:
            seq[-1] = (tp, seq[-1][1], hi)
    return seq


INST_F = ([((0, 1, 2), 1)], 3)
INST_I = ([((0, 1, 2), 1), ((2, 3, 4), 1)], 5)
INST_II = ([((0, 1, 2), 1), ((3, 4, 5), 1), ((0, 1, 3), 1), ((2, 4, 5), 1),
            ((0, 2, 4), 1), ((1, 3, 5), 1)], 6)

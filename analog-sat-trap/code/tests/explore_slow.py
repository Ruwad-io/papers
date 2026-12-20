#!/usr/bin/env python3
"""EXPLORATION (numerics, not a proof): the slow late-time drift for 3-XORSAT instances.

After integrating to x = X, compute per equation  B_e = <b_c>,  h_{e,i} = <b_c c_i>,
N_ij = 2 sigma_e h_{e,k}  (e = {i,j,k}),  R_i = sum_{e ni i} B_e,  D_i = s_i - x sum_e h_{e,i},
and follow the limiting slow flow  dD/dtau = (1/2) N (R+N)^{-1} D,  q = (R+N)^{-1} D,
tau = log x, recording the sign patterns of s = -q/x.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
Exploratory script; not cited in main.tex.
"""
import sys

import numpy as np
from scipy.linalg import expm

import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from xorlib import INST_I, INST_II, cnf_of_xor, integrate, is_model, pattern_sequence, xor_instance


def eq_data(eqs, N, sol_y, X):
    """Per-equation B_e, h_{e,l}; returns (R, Nmat, D, q)."""
    s = sol_y[:N]
    b = sol_y[N:]
    R = np.zeros(N)
    Nm = np.zeros((N, N))
    G = np.zeros(N)
    hs = []
    for e, (vs, par) in enumerate(eqs):
        cl = cnf_of_xor(vs, par)
        be = b[4 * e:4 * e + 4]
        signs = np.array([[sg for _, sg in c] for c in cl], dtype=float)   # 4 x 3
        sigma = signs[0].prod()
        B = be.mean()
        h = (be[:, None] * signs).mean(axis=0)
        hs.append(h)
        for l in range(3):
            R[vs[l]] += B
            G[vs[l]] += h[l]
        for l in range(3):
            i, j = vs[(l + 1) % 3], vs[(l + 2) % 3]
            Nm[i, j] += 2 * sigma * h[l]
            Nm[j, i] += 2 * sigma * h[l]
    D = s - X * G
    q = -X * s
    return R, Nm, D, q, np.array(hs)


def slow_patterns(C, R, Nm, D, taus):
    Mslow = 0.5 * Nm @ np.linalg.inv(np.diag(R) + Nm)
    Ainv = np.linalg.inv(np.diag(R) + Nm)
    pats = []
    for tau in taus:
        q = Ainv @ expm(tau * Mslow) @ D
        p = tuple(int(v) for v in -np.sign(q))
        if not pats or pats[-1] != p:
            pats.append(p)
    return pats, Mslow


def study(name, inst, eps, n, X, seed, verbose=False):
    eqs, N = inst
    C = xor_instance(eqs, N)
    rng = np.random.default_rng(seed)
    cnt = dict(never_transit=0, never_forever=0, slow_change=0, pf=0, n=0, late_model=0)
    for _ in range(n):
        s0 = eps * rng.uniform(-1, 1, N)
        sol, ev = integrate(C, s0, X=X)
        seq = pattern_sequence(C, sol, ev, X)
        read_transit = any(is_model(C, np.array(p)) for p, _, _ in seq)
        R, Nm, D, q, hs = eq_data(eqs, N, sol.y[:, -1], X)
        lam = np.linalg.eigvals(0.5 * Nm @ np.linalg.inv(np.diag(R) + Nm)).real.max()
        horizon = 60.0 / max(lam, 1e-12)
        pats, Mslow = slow_patterns(C, R, Nm, D, np.linspace(0, horizon, 4001))
        read_slow = any(is_model(C, np.array(p)) for p in pats)
        P = -np.sign(q)                                    # current pattern
        metz = np.all((Nm * np.outer(P, P))[~np.eye(N, dtype=bool)] >= -1e-15)
        cnt["n"] += 1
        cnt["never_transit"] += (not read_transit)
        cnt["never_forever"] += (not read_transit and not read_slow)
        cnt["slow_change"] += (len(pats) > 1)
        cnt["pf"] += bool(metz)
        cnt["late_model"] += is_model(C, np.array(pats[-1]))
        if verbose:
            print(f"   s0/eps = {np.round(s0/eps, 3)}  transit-read {read_transit}  slow patterns "
                  f"{len(pats)}  slow-read {read_slow}  lam_max {lam:.3e}  Metzler {metz} "
                  f"|q-(R+N)^-1 D| {np.abs(q - np.linalg.solve(np.diag(R)+Nm, D)).max():.1e}")
    print(f"{name}: eps = {eps}, n = {cnt['n']}, X = {X}: never read up to X: {cnt['never_transit']}; "
          f"never read incl. slow phase (limit model): {cnt['never_forever']}; samples whose pattern "
          f"changes in the slow phase: {cnt['slow_change']}; final slow pattern is a model: "
          f"{cnt['late_model']}; Metzler sign condition at X: {cnt['pf']}", flush=True)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    study("(i) ", INST_I, 0.1, n, 2000.0, 12, verbose=("-v" in sys.argv))
    study("(ii)", INST_II, 0.1, n, 2000.0, 13, verbose=("-v" in sys.argv))
    study("(ii)", INST_II, 0.3, n, 2000.0, 14, verbose=("-v" in sys.argv))

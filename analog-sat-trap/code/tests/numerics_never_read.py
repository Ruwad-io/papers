#!/usr/bin/env python3
"""Numerical illustration (NOT a proof) of the never-read theorem of the addendum.

Instance (ii), unit weights, s(0) = eps*sigma with sigma in the certified box around
sigma* = (-0.9,-0.7,-1.2,1.2,0.7,0.9) (see certify_direction.py).  The original system
is integrated with exact event detection up to x = X (t = 8 log X); then the limiting
slow flow dD/dtau = (1/2) N (R+N)^{-1} D is followed (as in explore_slow.py).
Reported: the sequence of sign patterns, whether it equals the predicted one, whether a
model is ever met, the exponent of the slow growth, and min_i p_i D_i / max_i p_i D_i.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import numpy as np

import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from explore_slow import eq_data, slow_patterns
from xorlib import INST_II, integrate, is_model, pattern_sequence, xor_instance

SIGMA_STAR = np.array([-0.9, -0.7, -1.2, 1.2, 0.7, 0.9])
ORDER = [1, 5, 2, 3, 0, 4]          # predicted flip order (0-based), from certify_direction.py

if __name__ == "__main__":
    eqs, N = INST_II
    C = xor_instance(eqs, N)
    p = np.sign(SIGMA_STAR)
    predicted = [tuple(int(v) for v in p)]
    cur = p.copy()
    for i in ORDER:
        cur[i] = -cur[i]
        predicted.append(tuple(int(v) for v in cur))
    rng = np.random.default_rng(5)
    ok = True
    X = 1000.0
    for eps in (0.1, 0.03, 0.01, 0.003):
        for trial in range(4):
            sigma = SIGMA_STAR + (0.02 * rng.uniform(-1, 1, N) if trial else 0.0)
            sol, ev = integrate(C, eps * sigma, X=X, rtol=1e-11, atol=1e-15)
            seq = [q for q, _, _ in pattern_sequence(C, sol, ev, X)]
            R, Nm, D, q, hs = eq_data(eqs, N, sol.y[:, -1], X)
            Mslow = 0.5 * Nm @ np.linalg.inv(np.diag(R) + Nm)
            lam = np.linalg.eigvals(Mslow).real.max()
            pats, _ = slow_patterns(C, R, Nm, D, np.linspace(0, 80.0 / lam, 2001))
            same = (seq == predicted)
            never = not any(is_model(C, np.array(z)) for z in seq + pats)
            Dt = p * D
            metz = bool(np.all((Nm * np.outer(p, p))[np.abs(Nm) > 0] > 0))
            ok &= same and never and len(pats) == 1
            print(f"eps = {eps:<6g} trial {trial}: pattern sequence as predicted: {same}; "
                  f"never a model (transit and slow flow): {never}; slow patterns: {len(pats)}; "
                  f"slow exponent lam_max = {lam:.2e} (lam/eps^2 = {lam/eps**2:.3f}); "
                  f"p_i p_j N_ij > 0 on adjacent pairs: {metz}; min/max of p*D/eps: "
                  f"{Dt.min()/eps:.3f}/{Dt.max()/eps:.3f}", flush=True)
    print("ALL AS PREDICTED" if ok else "DEVIATION FOUND")

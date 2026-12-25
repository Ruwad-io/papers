#!/usr/bin/env python3
"""EXPLORATION (numerics, not a proof): star instances in the regime |s_0(0)| ~ |s(0)|^2.

Core spin s_0(0) = eps^2 * U(-3,3), pendant spins eps * U(-1,1), unit weights.
Exact event detection; after the transit the slow phase is followed with the limiting
linear flow (see explore_slow.py).
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
Exploratory script; not cited in main.tex.
"""
import sys

import numpy as np

import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from explore_slow import eq_data, slow_patterns
from xorlib import integrate, is_model, pattern_sequence, xor_instance


def star(r):
    return [((0, 2 * e - 1, 2 * e), 1) for e in range(1, r + 1)], 2 * r + 1


def study(r, eps, n, X, seed):
    eqs, N = star(r)
    C = xor_instance(eqs, N)
    rng = np.random.default_rng(seed)
    never = never_all = 0
    ex = []
    for _ in range(n):
        s0 = eps * rng.uniform(-1, 1, N)
        s0[0] = eps ** 2 * rng.uniform(-3, 3)
        sol, ev = integrate(C, s0, X=X)
        seq = pattern_sequence(C, sol, ev, X)
        if any(is_model(C, np.array(p)) for p, _, _ in seq):
            continue
        never += 1
        R, Nm, D, q, hs = eq_data(eqs, N, sol.y[:, -1], X)
        lam = np.linalg.eigvals(0.5 * Nm @ np.linalg.inv(np.diag(R) + Nm)).real.max()
        pats, _ = slow_patterns(C, R, Nm, D, np.linspace(0, 60.0 / max(lam, 1e-12), 4001))
        if not any(is_model(C, np.array(p)) for p in pats):
            never_all += 1
            ex.append((s0, len(pats)))
    print(f"star r = {r}, eps = {eps}, n = {n}: never a model up to X = {X}: {never}; "
          f"also never in the limiting slow flow: {never_all}", flush=True)
    for s0, k in ex[:2]:
        print("     example s0/eps =", np.round(s0 / eps, 4).tolist(), " slow patterns:", k)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for r in (2, 3, 4):
        study(r, 0.05, n, 1000.0, 200 + r)

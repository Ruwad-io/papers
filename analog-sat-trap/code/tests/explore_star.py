#!/usr/bin/env python3
"""EXPLORATION (numerics, not a proof): star instances, unit weights, finite amplitude.

Star with r equations  x_0 xor x_{2e-1} xor x_{2e} = 1  (e = 1..r).  Exact event detection.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
Exploratory script; not cited in main.tex.
"""
import sys

import numpy as np

import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from xorlib import integrate, is_model, pattern_sequence, xor_instance


def star(r):
    return [((0, 2 * e - 1, 2 * e), 1) for e in range(1, r + 1)], 2 * r + 1


def study(r, eps, n, X, seed):
    eqs, N = star(r)
    C = xor_instance(eqs, N)
    rng = np.random.default_rng(seed)
    centre = never = 0
    ex = []
    for _ in range(n):
        s0 = eps * rng.uniform(-1, 1, N)
        sol, ev = integrate(C, s0, X=X, rtol=1e-10, atol=1e-14)
        sT = sol.y[:N, -1]
        is_c = np.max(np.abs(sT)) < 1e-2
        centre += is_c
        seq = pattern_sequence(C, sol, ev, X)
        if is_c and not any(is_model(C, np.array(p)) for p, _, _ in seq):
            never += 1
            ex.append(s0)
    print(f"star r = {r}: |s_i(0)| < {eps}, n = {n}, X = {X}: centre-bound {centre}; "
          f"centre-bound and never a model up to X: {never}", flush=True)
    for s0 in ex[:3]:
        print("     example s0 =", np.round(s0, 4).tolist())


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for r in (2, 3, 4):
        for eps in (0.05, 0.5, 1.0):
            study(r, eps, n, 300.0, 100 + r)

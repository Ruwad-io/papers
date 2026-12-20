#!/usr/bin/env python3
"""Numerical observations (NOT proofs): unit weights, exact event detection.

Re-run of experiment (N3) of the paper with event location instead of a fixed sampling
step.

For each sample the ORIGINAL system is integrated (in the time x = e^{t/8}) with
DOP853, rtol 1e-12, and every zero crossing of every spin is located by the solver's
event root-finder.  The sign pattern is therefore known on every interval between
crossings, however short, unlike with a fixed sampling step.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import sys

import numpy as np

import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from xorlib import INST_F, INST_I, INST_II, integrate, is_model, pattern_sequence, xor_instance


def study(name, inst, eps, n, X, seed):
    eqs, N = inst
    C = xor_instance(eqs, N)
    rng = np.random.default_rng(seed)
    never = centre = 0
    neither = 0
    read_only_in_transit = 0
    for _ in range(n):
        s0 = eps * rng.uniform(-1, 1, N)
        sol, ev = integrate(C, s0, X=X)
        sT = sol.y[:N, -1]
        if np.max(np.abs(sT)) * X < 50 * eps and np.max(np.abs(sT)) < 1e-2:
            centre += 1
        seq = pattern_sequence(C, sol, ev, X)
        flags = [is_model(C, np.array(p)) for p, _, _ in seq]
        p0 = np.sign(s0)
        if not is_model(C, p0) and not is_model(C, -p0):
            neither += 1
            if any(flags):
                read_only_in_transit += 1
        if not any(flags):
            never += 1
    print(f"{name}: |s_i(0)| < {eps}, n = {n}, X = {X} (t = {8*np.log(X):.1f}): "
          f"centre-bound {centre}; neither p nor -p a model: {neither}; of these a model is "
          f"read in transit: {read_only_in_transit}; NEVER a model: {never}", flush=True)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for eps in (1e-3, 1e-2, 1e-1):
        study("F  ", INST_F, eps, n, 400.0, 1)
        study("(i) ", INST_I, eps, n, 400.0, 2)
        study("(ii)", INST_II, eps, n, 400.0, 3)

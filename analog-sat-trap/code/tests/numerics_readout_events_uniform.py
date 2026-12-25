#!/usr/bin/env python3
"""Numerical observations (NOT proofs): unit weights, s(0) uniform in the cube, exact event detection.

Companion of numerics_readout_events.py (which takes |s_i(0)| < eps).  For the formula F and the
instances (i), (ii) of the paper, n samples s(0) uniform in [-1,1]^N, a(0) = 1, the ORIGINAL system
is integrated in the time x = e^{t/8} up to X = 400 (t = 47.9) with DOP853 (rtol 1e-12), and every
zero crossing of every spin is located by the solver's event root-finder, so that the sign pattern
is known on every interval between crossings.  Counts: centre-bound (all |s_i(T)| < 1e-2),
model-bound (sign pattern of s(T) a model and all |s_i(T)| > 0.9), and trajectories whose sign
pattern is a model on no interval (NEVER a model).
Usage (from the paper folder): python3 tests/numerics_readout_events_uniform.py [n]   (default 200)
"""
import sys

import numpy as np

import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from xorlib import INST_F, INST_I, INST_II, integrate, is_model, pattern_sequence, xor_instance


def study(name, inst, n, X, seed):
    eqs, N = inst
    C = xor_instance(eqs, N)
    rng = np.random.default_rng(seed)
    centre = model = never = never_centre = other = 0
    for _ in range(n):
        s0 = rng.uniform(-1, 1, N)
        sol, ev = integrate(C, s0, X=X)
        sT = sol.y[:N, -1]
        seq = pattern_sequence(C, sol, ev, X)
        flags = [is_model(C, np.array(p)) for p, _, _ in seq]
        if np.all(np.abs(sT) < 1e-2):
            centre += 1
        elif is_model(C, np.sign(sT)) and np.all(np.abs(sT) > 0.9):
            model += 1
        else:
            other += 1
        if not any(flags):
            never += 1
            never_centre += bool(np.all(np.abs(sT) < 1e-2))
    print(f"{name}: s(0) uniform in the cube, n = {n}, X = {X} (t = {8*np.log(X):.1f}): "
          f"centre-bound {centre}; model-bound {model}; other {other}; "
          f"NEVER a model: {never} (of which centre-bound: {never_centre})", flush=True)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    study("F  ", INST_F, n, 400.0, 11)
    study("(i) ", INST_I, n, 400.0, 12)
    study("(ii)", INST_II, n, 400.0, 13)

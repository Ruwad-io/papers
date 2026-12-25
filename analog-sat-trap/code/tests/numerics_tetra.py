#!/usr/bin/env python3
"""Numerical illustration (NOT a proof): tetrahedron instance, unit weights, s(0) = eps*sigma,
sigma near sigma* = (-1, 1, -3/2, 3/2).  Exact event location of every sign change up to x = X;
reports the sign-pattern sequence, whether a model is ever met, final |s|, and the
Metzler margin  min_{i != j} p_i p_j N_ij / eps^2  of the persistent asymmetries at x = X.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import sys
import numpy as np
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from xorlib import integrate, is_model, pattern_sequence, xor_instance, cnf_of_xor

EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]
N = 4
SIG = np.array([-1.0, 1.0, -1.5, 1.5])

def asym(sol_y, eqs):
    b = sol_y[N:]
    h = {}
    for e, (vs, par) in enumerate(eqs):
        signs = np.array([[sg for _, sg in c] for c in cnf_of_xor(vs, par)], dtype=float)
        he = (b[4 * e:4 * e + 4, None] * signs).mean(axis=0)
        for l in range(3):
            h[(e, vs[l])] = he[l]
    H = np.zeros(N)
    for (e, i), v in h.items():
        H[i] += v
    Nm = np.zeros((N, N))
    for e, (vs, par) in enumerate(eqs):
        for l in range(3):
            i, j, k = vs[l], vs[(l + 1) % 3], vs[(l + 2) % 3]
            a = h[(e, k)] - H[k] / 3
            Nm[i, j] += 2 * a; Nm[j, i] += 2 * a
    return Nm

if __name__ == "__main__":
    C = xor_instance(EQS, N)
    rng = np.random.default_rng(3)
    p = np.sign(SIG)
    X = float(sys.argv[1]) if len(sys.argv) > 1 else 2000.0
    allok = True
    for eps in (0.1, 0.03, 0.01):
        for trial in range(3):
            sig = SIG + (0.05 * rng.uniform(-1, 1, N) if trial else 0)
            sol, ev = integrate(C, eps * sig, X=X, rtol=1e-11, atol=1e-15)
            seq = [q for q, _, _ in pattern_sequence(C, sol, ev, X)]
            never = not any(is_model(C, np.array(q)) for q in seq)
            Nm = asym(sol.y[:, -1], EQS)
            off = (Nm * np.outer(p, p))[~np.eye(N, dtype=bool)]
            sT = sol.y[:N, -1]
            allok &= never
            print(f"eps={eps:<5} trial {trial}: patterns {seq}; never a model: {never}; "
                  f"x*s(X)/eps = {np.round(X*sT/eps,3)}; min p_i p_j N_ij/eps^2 = {off.min()/eps**2:.4f}", flush=True)
    print("ALL NEVER-READ" if allok else "SOME READ")

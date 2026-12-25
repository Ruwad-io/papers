#!/usr/bin/env python3
"""EXPLORATION (exact search + numerics, not a proof): the tetrahedron instance
x1+x2+x3 = x1+x2+x4 = x1+x3+x4 = x2+x3+x4 = 1 (mod 2), 3-regular, every pair of variables
in two equations (so every pair is adjacent: the slow flow has no non-adjacent couplings).
Search directions sigma with (T1)-(T3) on a rational grid, then simulate.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
Exploratory script; not cited in main.tex.
"""
import itertools, sys
from fractions import Fraction as Fr
import numpy as np
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # find xorlib from any directory
from xorlib import integrate, is_model, pattern_sequence, xor_instance

EQS = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
N, R = 4, 3

def ismodel(p):
    return all(p[i] * p[j] * p[k] > 0 for i, j, k in EQS)

def data(sig):
    p = [1 if s > 0 else -1 for s in sig]
    W = [0] * N
    for e in EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            W[i] += sig[j] * sig[k]
    T = [W[i] / sig[i] for i in range(N)]
    Np = {}
    for e in EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            term = p[i] * p[j] * (sig[i] * sig[j] - W[k] / R)
            Np[(i, j)] = Np.get((i, j), 0) + term
            Np[(j, i)] = Np.get((j, i), 0) + term
    return p, W, T, Np

def check(sig):
    p, W, T, Np = data(sig)
    order = sorted(range(N), key=lambda i: T[i])
    gaps = [T[order[a + 1]] - T[order[a]] for a in range(N - 1)]
    cur = list(p); pats = [tuple(cur)]
    for i in order:
        cur[i] = -cur[i]; pats.append(tuple(cur))
    t2 = not any(ismodel(q) for q in pats)
    # reversed order (in case c_r < 0)
    cur = list(p); pats_r = [tuple(cur)]
    for i in reversed(order):
        cur[i] = -cur[i]; pats_r.append(tuple(cur))
    t2r = not any(ismodel(q) for q in pats_r)
    return min(gaps), t2, t2r, min(Np.values()), order, pats

if __name__ == "__main__":
    print("models:", [p for p in itertools.product([-1, 1], repeat=N) if ismodel(p)])
    grid = [Fr(n, 10) for n in range(5, 16)]
    best = None; cnt = 0
    for mags in itertools.product(grid, repeat=N):
        for sg in itertools.product([-1, 1], repeat=N):
            sig = [m * s for m, s in zip(mags, sg)]
            g, t2, t2r, nmin, order, pats = check(sig)
            if g > 0 and t2 and nmin > 0:
                cnt += 1
                sc = min(g / 3, nmin)
                if best is None or sc > best[0]:
                    best = (sc, sig, g, nmin, t2r, order, pats)
    print("directions with (T1)-(T3):", cnt)
    if best:
        sc, sig, g, nmin, t2r, order, pats = best
        print("best:", [str(s) for s in sig], "gap", float(g), "Nmin", float(nmin), "reverse order also model-free:", t2r)
        print("order", order, "patterns", pats)

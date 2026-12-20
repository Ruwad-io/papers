#!/usr/bin/env python3
"""Exact-arithmetic certificate for the hypotheses (T1)-(T3) of the never-read theorem.

Instance (ii) of the paper: six parity equations with right-hand side 1 on the triples
{1,2,3},{4,5,6},{1,2,4},{3,5,6},{1,3,5},{2,4,6} (0-based below); every variable lies in
r = 3 equations.  For a direction sigma (all sigma_i != 0) put p = sign(sigma),
    W_i(sigma)  = sum_{e ni i} prod_{l in e, l != i} sigma_l            (all sigma_e = +1),
    T_i(sigma)  = W_i / sigma_i                                         (flip-time order),
    N'_ij(sigma) = p_i p_j sum_{e contains i,j} (sigma_i sigma_j - W_k / r),   e = {i,j,k}.
Hypotheses:
  (T1) the T_i are pairwise distinct;
  (T2) flipping the spins of p one at a time in increasing order of T_i, none of the
       N+1 sign patterns met is a model;
  (T3) N'_ij > 0 for every pair i != j contained in a common equation (the graph of such
       pairs is connected).
The script (a) searches a direction sigma* on a rational grid, (b) certifies with
INTERVAL arithmetic over the rationals (fractions.Fraction, no rounding) that (T1)-(T3)
hold for EVERY sigma in the closed box |sigma_i - sigma*_i| <= delta.
Only (b) is used in the addendum; it is a finite exact computation.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import itertools
import sys
from fractions import Fraction as Fr

EQS = [(0, 1, 2), (3, 4, 5), (0, 1, 3), (2, 4, 5), (0, 2, 4), (1, 3, 5)]
N, R = 6, 3


def is_model(p):
    return all(p[i] * p[j] * p[k] > 0 for i, j, k in EQS)


# ---------- interval arithmetic over Q (intervals are pairs (lo, hi)) ----------
def imul(a, b):
    c = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (min(c), max(c))


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def isub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def idiv(a, b):
    assert b[0] > 0 or b[1] < 0, "division by an interval containing 0"
    return imul(a, (1 / b[1], 1 / b[0]))


def iscale(a, c):
    return (a[0] * c, a[1] * c) if c >= 0 else (a[1] * c, a[0] * c)


def data(sig):
    """sig: list of intervals.  Returns intervals W_i, T_i and N'_ij (dict)."""
    p = [1 if s[0] > 0 else -1 for s in sig]
    assert all(s[0] > 0 or s[1] < 0 for s in sig)
    W = [(Fr(0), Fr(0)) for _ in range(N)]
    for e in EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            W[i] = iadd(W[i], imul(sig[j], sig[k]))
    T = [idiv(W[i], sig[i]) for i in range(N)]
    Np = {}
    for e in EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            term = isub(imul(sig[i], sig[j]), iscale(W[k], Fr(1, R)))
            term = iscale(term, p[i] * p[j])
            for a, b in ((i, j), (j, i)):
                Np[(a, b)] = iadd(Np.get((a, b), (Fr(0), Fr(0))), term)
    # each unordered pair {i,j} of an equation is visited once (the three cyclic positions
    # l give its three pairs), and stored under both (i,j) and (j,i)
    return p, W, T, Np


def check(sig, verbose=False):
    """Certify (T1)-(T3) on the box sig; returns (ok, order, margins)."""
    p, W, T, Np = data(sig)
    order = sorted(range(N), key=lambda i: T[i][0])
    gaps = [T[order[a + 1]][0] - T[order[a]][1] for a in range(N - 1)]
    t1 = all(g > 0 for g in gaps)
    pats = [tuple(p)]
    cur = list(p)
    for i in order:
        cur[i] = -cur[i]
        pats.append(tuple(cur))
    t2 = not any(is_model(q) for q in pats)
    nmin = min(v[0] for v in Np.values())
    t3 = nmin > 0
    # connectivity of the pair graph
    comp = {0}
    grew = True
    while grew:
        grew = False
        for (a, b) in Np:
            if a in comp and b not in comp:
                comp.add(b)
                grew = True
    t3 = t3 and len(comp) == N
    if verbose:
        print("   p =", p)
        print("   flip order (increasing W_i/sigma_i):", [i + 1 for i in order])
        print("   intervals T_i:", [(float(T[i][0]), float(T[i][1])) for i in order])
        print("   min gap between consecutive T intervals:", float(min(gaps)))
        print("   patterns met:", pats)
        print("   models among them:", [q for q in pats if is_model(q)])
        print("   min lower bound of N'_ij over the", len(Np) // 2, "adjacent pairs:", float(nmin))
    return (t1 and t2 and t3), order, (min(gaps), nmin)


def point(sigma):
    return [(Fr(s), Fr(s)) for s in sigma]


def box(sigma, delta):
    return [(Fr(s) - delta, Fr(s) + delta) for s in sigma]


if __name__ == "__main__":
    if "--search" in sys.argv:
        grid = [Fr(n, 10) for n in (6, 7, 8, 9, 10, 11, 12)]
        best = None
        import random
        random.seed(1)
        for _ in range(200000):
            sigma = [random.choice(grid) * random.choice([-1, 1]) for _ in range(N)]
            try:
                ok, order, (g, nm) = check(point(sigma))
            except AssertionError:
                continue
            if ok:
                score = min(g, nm)
                if best is None or score > best[0]:
                    best = (score, sigma)
        print("best:", best)
        sys.exit(0)

    SIGMA_STAR = [Fr(n, 10) for n in (-9, -7, -12, 12, 7, 9)]
    DELTA = Fr(1, 50)
    print("models of the instance:", [p for p in itertools.product([-1, 1], repeat=N) if is_model(p)])
    print("direction sigma* =", [str(s) for s in SIGMA_STAR])
    ok0, *_ = check(point(SIGMA_STAR), verbose=True)
    print("(T1)-(T3) at sigma*:", "PASS" if ok0 else "FAIL")
    print(f"closed box |sigma_i - sigma*_i| <= {DELTA}:")
    ok1, *_ = check(box(SIGMA_STAR, DELTA), verbose=True)
    print("(T1)-(T3) on the whole box (exact interval arithmetic):", "PASS" if ok1 else "FAIL")
    sys.exit(0 if (ok0 and ok1) else 1)

#!/usr/bin/env python3
"""EXACT certificate (rational interval arithmetic, fractions.Fraction, no rounding) of the
hypotheses (T1)-(T3) of the never-read theorem of the addendum, for the tetrahedron instance

    x1+x2+x3 = 1, x1+x2+x4 = 1, x1+x3+x4 = 1, x2+x3+x4 = 1   (mod 2),

encoded by 16 clauses; every equation has sigma_e = +1 (parity 1), r = 3, and every pair of
variables lies in exactly two equations.  For a direction sigma (all sigma_i != 0), p = sign(sigma),
    W_i(sigma)   = sum_{e ni i} sigma_e prod_{l in e, l != i} sigma_l,
    T_i(sigma)   = W_i / sigma_i,
    N'_ij(sigma) = p_i p_j sum_{e ni i,j} (sigma_i sigma_j - sigma_e W_{k(e)} / r),  k(e) = e minus {i,j}.
(T1) the closed intervals enclosing T_1..T_4 over the box are pairwise disjoint;
(T2) flipping the spins of p one at a time in increasing order of T, none of the N+1 patterns met
     is a model (model <=> s_i s_j s_k = sigma_e for every equation);
(T3) N'_ij > 0 for every pair i != j (all pairs are adjacent here).
Box: |sigma_i - sigma*_i| <= DELTA, sigma* = (-1, 1, -3/2, 3/2), DELTA = 1/20.
Also prints the exact values at sigma* and the minimum of |sigma_i| on the box.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import itertools
import sys
from fractions import Fraction as Fr

EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]
N, R = 4, 3


def is_model(p):
    return all(p[i] * p[j] * p[k] == se for (i, j, k), se in EQS)


def imul(a, b):
    c = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (min(c), max(c))


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iscale(a, c):
    return (a[0] * c, a[1] * c) if c >= 0 else (a[1] * c, a[0] * c)


def idiv(a, b):
    assert b[0] > 0 or b[1] < 0
    return imul(a, (1 / b[1], 1 / b[0]))


def data(sig):
    assert all(s[0] > 0 or s[1] < 0 for s in sig)
    p = [1 if s[0] > 0 else -1 for s in sig]
    W = [(Fr(0), Fr(0)) for _ in range(N)]
    for e, se in EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            W[i] = iadd(W[i], iscale(imul(sig[j], sig[k]), se))
    T = [idiv(W[i], sig[i]) for i in range(N)]
    Np = {}
    for e, se in EQS:
        for l in range(3):
            i, j, k = e[l], e[(l + 1) % 3], e[(l + 2) % 3]
            term = iadd(imul(sig[i], sig[j]), iscale(W[k], Fr(-se, R)))
            term = iscale(term, p[i] * p[j])
            key = (min(i, j), max(i, j))
            Np[key] = iadd(Np.get(key, (Fr(0), Fr(0))), term)
    return p, W, T, Np


def check(sig, verbose=True):
    p, W, T, Np = data(sig)
    order = sorted(range(N), key=lambda i: T[i][0])
    gaps = [T[order[a + 1]][0] - T[order[a]][1] for a in range(N - 1)]
    t1 = all(g > 0 for g in gaps)
    cur = list(p)
    pats = [tuple(cur)]
    for i in order:
        cur[i] = -cur[i]
        pats.append(tuple(cur))
    t2 = not any(is_model(q) for q in pats)
    allpairs = all((i, j) in Np for i in range(N) for j in range(i + 1, N))
    nmin = min(v[0] for v in Np.values())
    t3 = allpairs and nmin > 0
    if verbose:
        print("   p =", p)
        print("   W_i intervals:", [(str(w[0]), str(w[1])) for w in W])
        print("   T_i intervals:", [(str(t[0]), str(t[1])) for t in T])
        print("   flip order (1-based):", [i + 1 for i in order], "  min gap:", gaps and str(min(gaps)))
        print("   patterns met:", pats, "  models among them:", [q for q in pats if is_model(q)])
        print("   N'_ij lower bounds:", {f"{i+1}{j+1}": str(v[0]) for (i, j), v in sorted(Np.items())})
        print("   every pair adjacent:", allpairs, "  min N' lower bound:", str(nmin))
    return t1 and t2 and t3


if __name__ == "__main__":
    SIGMA_STAR = [Fr(-1), Fr(1), Fr(-3, 2), Fr(3, 2)]
    DELTA = Fr(1, 20)
    print("models:", [q for q in itertools.product([-1, 1], repeat=N) if is_model(q)])
    print("sigma* =", [str(s) for s in SIGMA_STAR])
    ok0 = check([(s, s) for s in SIGMA_STAR])
    print("(T1)-(T3) at sigma*:", "PASS" if ok0 else "FAIL")
    print(f"closed box |sigma_i - sigma*_i| <= {DELTA}:")
    box = [(s - DELTA, s + DELTA) for s in SIGMA_STAR]
    ok1 = check(box)
    print("   min |sigma_i| on the box:", str(min(min(abs(a), abs(b)) for a, b in box)),
          "  max |sigma_i|:", str(max(max(abs(a), abs(b)) for a, b in box)))
    print("(T1)-(T3) on the whole box (exact interval arithmetic):", "PASS" if ok1 else "FAIL")
    sys.exit(0 if ok0 and ok1 else 1)

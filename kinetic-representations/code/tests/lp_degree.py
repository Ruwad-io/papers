"""Minimal degree of a globally conservative kinetic lift, by linear programming.

A lift of degree <= D of the polynomial field F on P = {x : g(x) = b + G x >= 0}
is a family of vectors v_alpha in R^n, |alpha| <= D (alpha a multi-index over the
m facets), with
    sum_alpha g(x)^alpha v_alpha = F(x)   (identity of polynomials in x),
    G_i v_alpha >= 0 whenever alpha_i = 0.
This is representation (3.1) of the paper.  The LP below decides feasibility in
floating point (HiGHS); it is a numerical check of the proofs, not a proof.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog


def polymul(p, q):
    r = {}
    for a, ca in p.items():
        for b, cb in q.items():
            k = tuple(i + j for i, j in zip(a, b))
            r[k] = r.get(k, 0) + ca * cb
    return {k: c for k, c in r.items() if c != 0}


def multi_indices(m, D):
    out = []
    for deg in range(D + 1):
        for comb in combinations_with_replacement(range(m), deg):
            a = [0] * m
            for i in comb:
                a[i] += 1
            out.append(tuple(a))
    return out


def lift_feasible(b, G, F, D):
    """b: list (m), G: list of rows (m x n), F: list of n polys (dict exp->coef)."""
    m, n = len(G), len(G[0])
    zero = (0,) * n
    slack = []
    for i in range(m):
        p = {zero: Fraction(b[i])} if b[i] != 0 else {}
        for j in range(n):
            if G[i][j] != 0:
                e = [0] * n; e[j] = 1
                p[tuple(e)] = Fraction(G[i][j])
        slack.append(p)
    alphas = multi_indices(m, D)
    # powers cache
    cache = {}
    def gpow(a):
        if a in cache:
            return cache[a]
        if sum(a) == 0:
            r = {zero: Fraction(1)}
        else:
            i = next(k for k in range(m) if a[k] > 0)
            a2 = list(a); a2[i] -= 1
            r = polymul(gpow(tuple(a2)), slack[i])
        cache[a] = r
        return r
    mons = set()
    for a in alphas:
        mons |= set(gpow(a).keys())
    for f in F:
        mons |= set(f.keys())
    mons = sorted(mons)
    midx = {mm: k for k, mm in enumerate(mons)}
    nv = len(alphas) * n
    # equality: for each component j and monomial: sum_a coef(g^a, mon) v_{a,j} = coef(F_j, mon)
    Aeq = np.zeros((n * len(mons), nv)); beq = np.zeros(n * len(mons))
    for ai, a in enumerate(alphas):
        for mon, c in gpow(a).items():
            for j in range(n):
                Aeq[j * len(mons) + midx[mon], ai * n + j] += float(c)
    for j in range(n):
        for mon, c in F[j].items():
            beq[j * len(mons) + midx[mon]] = float(c)
    rows = []
    for ai, a in enumerate(alphas):
        for i in range(m):
            if a[i] == 0:
                r = np.zeros(nv)
                for j in range(n):
                    r[ai * n + j] = -float(G[i][j])
                rows.append(r)
    Aub = np.array(rows); bub = np.zeros(len(rows))
    res = linprog(np.zeros(nv), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq,
                  bounds=[(None, None)] * nv, method="highs")
    return res.status == 0


def min_degree(b, G, F, Dmax):
    for D in range(Dmax + 1):
        if lift_feasible(b, G, F, D):
            return D
    return None

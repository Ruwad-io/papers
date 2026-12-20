"""Explicit lift without auxiliary species of degree <= deg W~ + sum_L (ceil(B_L) + 1)
(Theorem 5.3 of the paper, added by the referee).  Exact arithmetic (sympy rationals).

For every circuit L with relation sum_{i in L} nu_i g_i = 1 split the relation as
a - b = 1 with a = sum_{nu_i>0} nu_i g_i, b = sum_{nu_i<0} |nu_i| g_i, put
B_L = max_P b, K = ceil(B_L), s = b/B_L, r = (B_L - b)/B_L (r in H by affine Farkas),
and use the one-variable identity
    1 = a r^K + (K - B_L) s r^K + sum_{j=2}^{K+1} binom(K+1, j) s^j r^{K+1-j}   (on Y).
Every monomial on the right contains a slack of L.  The product over all circuits is a
partition of unity (3.3) whose monomials meet every circuit.
"""
from itertools import combinations
from math import comb
import sympy as sp
from geometry import vertices


def circuits(G):
    m, n = G.shape
    out = []
    for s in range(2, n + 2):
        for S in combinations(range(m), s):
            GS = G.extract(list(S), list(range(n)))
            if GS.rank() == s:
                continue
            if any(G.extract(list(T), list(range(n))).rank() < len(T) for T in combinations(S, s - 1)):
                continue
            out.append(S)
    return out


def circuit_relation(b, G, S):
    """nu with sum_{i in S} nu_i g_i = 1 identically (requires inconsistency of g_S = 0)."""
    n = G.shape[1]
    GS = G.extract(list(S), list(range(n)))
    mu = GS.T.nullspace()[0]
    c = sum(mu[k] * b[S[k]] for k in range(len(S)))
    assert c != 0, "circuit with common zero: arrangement not simple"
    return {S[k]: sp.nsimplify(mu[k] / c) for k in range(len(S))}


def farkas(b, G, lin, const):
    """Write the affine function const + lin.x, nonnegative on the simple polytope P, as
    c0 + sum pi_i g_i with c0, pi >= 0 (minimising vertex + active basis)."""
    m, n = G.shape
    V = vertices(b, G)
    val = lambda v: const + (lin * v)[0]
    v = min(V, key=val)
    A = [i for i in range(m) if b[i] + (G.row(i) * v)[0] == 0]
    assert len(A) == n
    GA = G.extract(A, list(range(n)))
    pi = lin * GA.inv()
    assert all(p >= 0 for p in pi) and val(v) >= 0
    return val(v), {A[k]: pi[k] for k in range(n)}


def partition_of_unity(b, G, y):
    m, n = G.shape
    total = sp.Integer(1)
    deg = 0
    info = []
    for S in circuits(G):
        nu = circuit_relation(b, G, S)
        a = sum(nu[i] * y[i] for i in S if nu[i] > 0)
        bb = sum(-nu[i] * y[i] for i in S if nu[i] < 0)
        if bb == 0:
            total = sp.expand(total * a)
            deg += 1
            info.append((S, 0, 0))
            continue
        lin = sp.Matrix([[sum(-nu[i] * G[i, j] for i in S if nu[i] < 0) for j in range(n)]])
        const = sum(-nu[i] * b[i] for i in S if nu[i] < 0)
        B = max(const + (lin * v)[0] for v in vertices(b, G))
        K = int(sp.ceiling(B))
        c0, pi = farkas(b, G, -lin, B - const)          # B - b >= 0 on P
        r = (c0 + sum(p * y[i] for i, p in pi.items())) / B
        s = bb / B
        ident = a * r**K + (K - B) * s * r**K + sum(comb(K + 1, j) * s**j * r**(K + 1 - j)
                                                   for j in range(2, K + 2))
        total = sp.expand(total * ident)
        deg += K + 1
        info.append((S, B, K))
    return total, deg, info


def check_pou(b, G):
    m, n = G.shape
    y = sp.symbols(f"y0:{m}")
    xs = sp.symbols(f"x0:{n}")
    pou, deg, info = partition_of_unity(b, G, y)
    poly = sp.Poly(pou, *y)
    circ = circuits(G)
    for mon, c in poly.terms():
        assert c > 0
        supp = {i for i in range(m) if mon[i] > 0}
        assert all(supp & set(L) for L in circ), (mon, circ)
    g = [b[i] + sum(G[i, j] * xs[j] for j in range(n)) for i in range(m)]
    assert sp.expand(pou.subs(dict(zip(y, g)), simultaneous=True)) == 1
    return poly, deg, info, y, xs, g


def degree_bound(b, G):
    """D_P = sum over circuits of (ceil(B_L) + 1), without expanding the product."""
    m, n = G.shape
    V = vertices(b, G)
    D = 0
    for S in circuits(G):
        nu = circuit_relation(b, G, S)
        neg = [i for i in S if nu[i] < 0]
        if not neg:
            D += 1
            continue
        B = max(sum(-nu[i] * (b[i] + (G.row(i) * v)[0]) for i in neg) for v in V)
        D += int(sp.ceiling(B)) + 1
    return D

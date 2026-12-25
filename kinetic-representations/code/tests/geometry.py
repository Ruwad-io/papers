"""Exact (sympy rational) tests of the three geometric classes of Theorem 1.1."""
from itertools import combinations
import sympy as sp


def vertices(b, G):
    m, n = G.shape
    out = set()
    for J in combinations(range(m), n):
        GJ = G.extract(list(J), list(range(n)))
        if GJ.det() == 0:
            continue
        x = GJ.solve(-b.extract(list(J), [0]))
        if all((b[i] + (G.row(i) * x)[0]) >= 0 for i in range(m)):
            out.add(tuple(x))
    return [sp.Matrix(v) for v in out]


def is_simple_polytope(b, G):
    m, n = G.shape
    for v in vertices(b, G):
        act = [i for i in range(m) if b[i] + (G.row(i) * v)[0] == 0]
        if len(act) != n:
            return False
    return True


def bad_circuit(b, G):
    """Return a dependent family of facet hyperplanes with a common zero, or None.
    (Arrangement simple <=> None.)  It suffices to test circuits, of size <= n+1."""
    m, n = G.shape
    for s in range(2, n + 2):
        for S in combinations(range(m), s):
            GS = G.extract(list(S), list(range(n)))
            if GS.rank() == s:
                continue
            # minimal dependent? check all proper subsets independent
            if any(G.extract(list(T), list(range(n))).rank() < len(T)
                   for T in combinations(S, s - 1)):
                continue
            aug = GS.row_join(-b.extract(list(S), [0]))
            if aug.rank() == GS.rank():
                return S
    return None


def is_simplex_product(b, G):
    """Criterion (6.2): for a basis J, G_{J^c} G_J^{-1} has exactly one nonzero entry per
    column, and it is negative."""
    m, n = G.shape
    for J in combinations(range(m), n):
        GJ = G.extract(list(J), list(range(n)))
        if GJ.det() != 0:
            break
    Jc = [i for i in range(m) if i not in J]
    M = G.extract(Jc, list(range(n))) * GJ.inv()
    for c in range(n):
        nz = [M[r, c] for r in range(len(Jc)) if M[r, c] != 0]
        if len(nz) != 1 or nz[0] >= 0:
            return False
    return True

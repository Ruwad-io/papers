"""Referee check of Theorem 5.3 (upper bound): build the lift of Theorem 3.1 from the
explicit partition of unity of upper_bound.py, check (K), (C), (E) exactly, and compare
its degree with the LP minimum and with the lower bound of Theorem 5.1."""
from fractions import Fraction as Fr
from itertools import combinations
import sympy as sp
from upper_bound import check_pou
from lp_degree import min_degree


def lift_from_pou(b, G, F, Wt):
    """F: list of sympy exprs in xs; Wt: kinetic list of exprs in y with Wt(g(x)) = G F(x)."""
    poly, deg, info, y, xs, g = check_pou(b, G)
    m, n = G.shape
    W = sp.zeros(m, 1)
    Wt = sp.Matrix(Wt)
    for mon, c in poly.terms():
        S = {i for i in range(m) if mon[i] > 0}
        free = [i for i in range(m) if i not in S]
        J = None
        for extra in combinations(sorted(S), n - len(free)):
            JJ = sorted(free + list(extra))
            if G.extract(JJ, list(range(n))).det() != 0:
                J = JJ
                break
        assert J is not None
        GJinv = G.extract(J, list(range(n))).inv()
        EJW = sp.Matrix([Wt[i] for i in J])
        ym = sp.Mul(*[y[i] ** mon[i] for i in range(m)])
        W += c * ym * (G * GJinv * EJW)
    W = W.applyfunc(sp.expand)
    # (K) kinetic
    for i in range(m):
        for mon, c in sp.Poly(W[i], *y).terms():
            assert c >= 0 or mon[i] > 0
    # (C) values in V = im G  <=>  ell W = 0 for ell in left kernel
    for ell in G.T.nullspace():
        assert sp.expand((ell.T * W)[0]) == 0
    # (E)
    sub = dict(zip(y, g))
    GF = G * sp.Matrix(F)
    for i in range(m):
        assert sp.expand(W[i].subs(sub, simultaneous=True) - GF[i]) == 0
    D = max(sp.Poly(W[i], *y).total_degree() for i in range(m) if W[i] != 0)
    return D, deg, info


# Trapezoid T_N, field (0, 1 - N z); slacks x, 1-x, z, 1/N + x - z.
for N in range(2, 6):
    d = sp.Rational(1, N)
    b = sp.Matrix([0, 1, 0, d]); G = sp.Matrix([[1, 0], [-1, 0], [0, 1], [1, -1]])
    x, z = sp.symbols("x0:2")
    y = sp.symbols("y0:4")
    F = [0, 1 - N * z]
    Wt = [0, 0, 1 - N * y[2], N * y[0] - N * y[3]]
    D, dpou, info = lift_from_pou(b, G, F, Wt)
    print(f"trapezoid N={N}: circuits/B_L/K = {[(L, str(B), K) for L, B, K in info]}; "
          f"pou degree {dpou}; lift degree {D}; bound deg W~ + pou = {1 + dpou}; minimum N+1 = {N+1}")
    assert D <= 1 + dpou and D >= N + 1

# Two further quadrilaterals with a nearly concurrent triple, edge field, against LP.
cases = [
    [(0, 0), (1, 0), (1, Fr(5, 4)), (0, Fr(1, 4))],
    [(0, 0), (3, 0), (3, Fr(1, 3)), (0, Fr(1, 6))],
    [(0, 0), (2, 0), (Fr(3, 2), 1), (0, Fr(1, 3))],
]
from polygons import facets_from_vertices
for V in cases:
    bl, Gl = facets_from_vertices([(Fr(p), Fr(q)) for p, q in V])
    b = sp.Matrix([sp.Rational(c.numerator, c.denominator) for c in bl])
    G = sp.Matrix([[sp.Rational(c.numerator, c.denominator) for c in r] for r in Gl])
    m = 4
    x0, x1 = sp.symbols("x0:2")
    y = sp.symbols("y0:4")
    # edge field towards vertex V[1] (from V[0] along facet 0): F = V[1] - x
    a1 = [sp.Rational(Fr(c).numerator, Fr(c).denominator) for c in V[1]]
    F = [a1[0] - x0, a1[1] - x1]
    # W~_i = g_i(a') - y_i  (local test: trace on facet i is the constant g_i(a'))
    Wt = [b[i] + G[i, 0] * a1[0] + G[i, 1] * a1[1] - y[i] for i in range(m)]
    D, dpou, info = lift_from_pou(b, G, F, Wt)
    Flp = [{(0, 0): Fr(str(a1[0])), (1, 0): Fr(-1)}, {(0, 0): Fr(str(a1[1])), (0, 1): Fr(-1)}]
    Dmin = min_degree(bl, Gl, Flp, D)
    print(f"quadrilateral {V}: B_L/K = {[(L, str(B), K) for L, B, K in info]}; "
          f"construction degree {D} (bound {1 + dpou}); LP minimum {Dmin}")
    assert Dmin is not None and Dmin <= D <= 1 + dpou
print("upper bound construction checked")

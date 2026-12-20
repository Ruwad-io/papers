"""Theorem 6.1 (conversion networks).
(a) Sufficiency construction on Delta_2 x Delta_1 with a random kinetic lift: the
    conversions y_j -> y_i at rate p_i reproduce the field and conserve block sums.
(b) LP: on the trapezoid (not a product of simplices) the edge field b-x of the proof of
    necessity has no conversion representation up to degree 6; on the square it has one
    of degree 1."""
import random
from fractions import Fraction as Fr
from itertools import combinations_with_replacement
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from lp_degree import multi_indices, polymul

random.seed(3)
# (a) slacks y0,y1,y2 (block C1, sum 1) and y3,y4 (block C2, sum 1)
y = sp.symbols("y0:5")
blocks = [[0, 1, 2], [3, 4]]
def randpos(deg):
    mons = [sp.Mul(*c) for d in range(deg + 1) for c in combinations_with_replacement(y, d)]
    return sum(random.randint(0, 2) * mm for mm in random.sample(mons, 4))
# a random field on the product, given through a kinetic lift Wt_i = P_i - y_i Q_i whose
# block sums vanish on Y: build it as differences of conversions of a random network,
# then forget the network.
Wt = [0] * 5
for C in blocks:
    for i in C:
        for j in C:
            if i != j:
                r = randpos(2)
                Wt[i] += r * y[j]; Wt[j] -= r * y[j]
# perturb by a multiple of (sum_C y - 1) which vanishes on Y but breaks conservation
Wt[0] += (y[0] + y[1] + y[2] - 1) * y[0] * 3
Wt = [sp.expand(w) for w in Wt]
P, Q = [], []
for i, w in enumerate(Wt):
    p = q = 0
    for mon, c in sp.Poly(w, *y).terms():
        t = c * sp.Mul(*[v**e for v, e in zip(y, mon)])
        if c >= 0: p += t
        else:
            assert mon[i] > 0; q += -t / y[i]
    P.append(sp.expand(p)); Q.append(sp.expand(q))
W = [0] * 5
for C in blocks:
    H = sum(Q[i] for i in C)
    pp = {i: sp.expand(P[i] + y[i] * (H - Q[i])) for i in C}
    for i in C:
        assert all(c >= 0 for c in sp.Poly(pp[i], *y).coeffs())
        for j in C:
            if i != j:
                W[i] += pp[i] * y[j]; W[j] -= pp[i] * y[j]
onY = {y[2]: 1 - y[0] - y[1], y[4]: 1 - y[3]}
for i in range(5):
    assert sp.expand((W[i] - Wt[i]).subs(onY)) == 0
for C in blocks:
    assert sp.expand(sum(W[i] for i in C)) == 0
print("(a) conversion network reproduces the field on Y and conserves block sums identically")

# (b) LP for conversion representations
def conv_feasible(b, G, F, D):
    m, n = len(G), len(G[0]); zero = (0,) * n
    slack = []
    for i in range(m):
        p = {zero: Fr(b[i])} if b[i] else {}
        for j in range(n):
            if G[i][j]:
                e = [0] * n; e[j] = 1; p[tuple(e)] = Fr(G[i][j])
        slack.append(p)
    pw = {}
    def gp(a):
        if a in pw: return pw[a]
        if sum(a) == 0: r = {zero: Fr(1)}
        else:
            i = next(k for k in range(m) if a[k]); a2 = list(a); a2[i] -= 1
            r = polymul(gp(tuple(a2)), slack[i])
        pw[a] = r; return r
    terms = [(a, j) for a in multi_indices(m, D) for j in range(m) if a[j] >= 1]
    mons = sorted(set().union(*[gp(a).keys() for a, _ in terms], *[f.keys() for f in F]))
    mi = {mm: k for k, mm in enumerate(mons)}
    nv = len(terms) * n
    Aeq = np.zeros((n * len(mons), nv)); beq = np.zeros(n * len(mons))
    rows = []
    for t, (a, j) in enumerate(terms):
        for mon, c in gp(a).items():
            for k in range(n): Aeq[k * len(mons) + mi[mon], t * n + k] += float(c)
        for i in range(m):
            if i != j:
                r = np.zeros(nv)
                for k in range(n): r[t * n + k] = -float(G[i][k])
                rows.append(r)
    for k in range(n):
        for mon, c in F[k].items(): beq[k * len(mons) + mi[mon]] = float(c)
    res = linprog(np.zeros(nv), A_ub=np.array(rows), b_ub=np.zeros(len(rows)), A_eq=Aeq,
                  b_eq=beq, bounds=[(None, None)] * nv, method="highs")
    return res.status == 0

trap = ([0, 1, 0, Fr(1, 2)], [[1, 0], [-1, 0], [0, 1], [1, -1]])
# vertices (0,0) and (1,0) are adjacent.  Towards (1,0): G(b-a)=(1,-1,0,1) has one negative
# entry and a representation exists; towards (0,0) from (1,0): G(a-b)=(-1,1,0,-1) has two
# negative entries, and the proof of necessity says no representation exists.
Fto10 = [{(0, 0): Fr(1), (1, 0): Fr(-1)}, {(0, 1): Fr(-1)}]
Fedge = [{(1, 0): Fr(-1)}, {(0, 1): Fr(-1)}]
print("    edge field towards (1,0): conversion degree-<=3 representation exists:",
      any(conv_feasible(*([0, 1, 0, Fr(1, 2)], [[1, 0], [-1, 0], [0, 1], [1, -1]]), Fto10, D) for D in range(1, 4)))
for D in range(1, 7):
    assert not conv_feasible(*trap, Fedge, D)
square = ([0, 1, 0, 1], [[1, 0], [-1, 0], [0, 1], [0, -1]])
assert conv_feasible(*square, Fedge, 1)
print("(b) trapezoid: no conversion representation up to degree 6; square: degree 1")

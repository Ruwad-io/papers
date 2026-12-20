"""Sanity checks for the new Proposition prop:trap(4):
on the trapezoid T_N, a conservative kinetic lift of F=(0,1-Nz) with auxiliary species whose
initialization is positive at the vertex (0,1/N) has deg W >= 3.

(a) exact: the one-species degree-3 lift and the two-species degree-2 lift of prop:trap(3) (identities).
(b) LP search for counterexamples: general V-valued polynomial W of degree <= 2 in (x,X,z,w,p_1..p_k),
    k = 1,2,3, kinetic sign constraints, required to match GF at a grid of points of T_N where the
    auxiliary values are *given* numbers.  With random positive values at the points: always infeasible
    (as the proof predicts, whatever the positive values).  Control: with the values (p,q) of
    prop:trap(3), where q = 0 on x = 0, the LP is feasible; with degree 3 and p = 1/(1+Nx) it is feasible.
The LP part (HiGHS, floating point) is a numerical sanity check; the proof is in the text.
"""
import itertools, random
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# ---------- (a) exact identities
x, z, p, q, N = sp.symbols("x z p q N", positive=True)
w = 1 / N + x - z
one = N * p * w - N**2 * x * p * z
assert sp.simplify(one.subs(p, 1 / (1 + N * x)) - (1 - N * z)) == 0
two = N * (p * w - q * z)
assert sp.simplify(two.subs({p: 1 / (1 + N * x), q: N * x / (1 + N * x)}) - (1 - N * z)) == 0
print("(a) identities of prop:trap(3): OK")

# ---------- (b) LP
G = np.array([[1, 0], [-1, 0], [0, 1], [1, -1]], float)  # slacks x, X, z, w

def lp_feasible(Nval, k, deg, points, aux_values):
    """unknowns: v_mono in R^2 for each monomial of degree <= deg in 4+k variables.
    kinetic: (G v)_i >= 0 whenever the monomial does not contain slack i.
    match: sum mono(point) v = F(point) at each point."""
    nv = 4 + k
    monos = [e for e in itertools.product(range(deg + 1), repeat=nv) if sum(e) <= deg]
    nun = 2 * len(monos)
    A_ub = []; b_ub = []
    for t, e in enumerate(monos):
        for i in range(4):
            if e[i] == 0:
                row = np.zeros(nun); row[2 * t] = -G[i, 0]; row[2 * t + 1] = -G[i, 1]
                A_ub.append(row); b_ub.append(0.0)
    A_eq = []; b_eq = []
    for (xv, zv), av in zip(points, aux_values):
        vals = [xv, 1 - xv, zv, 1 / Nval + xv - zv] + list(av)
        mv = [np.prod([vals[j] ** e[j] for j in range(nv)]) for e in monos]
        for comp, rhs in ((0, 0.0), (1, 1 - Nval * zv)):
            row = np.zeros(nun)
            for t in range(len(monos)): row[2 * t + comp] = mv[t]
            A_eq.append(row); b_eq.append(rhs)
    res = linprog(np.zeros(nun), A_ub=np.array(A_ub), b_ub=b_ub, A_eq=np.array(A_eq), b_eq=b_eq,
                  bounds=[(None, None)] * nun, method="highs")
    return res.status == 0

def grid(Nval):
    d = 1.0 / Nval
    pts = []
    for xv in (0.0, 0.25, 0.5, 0.75, 1.0):
        for f in (0.0, 0.5, 1.0):
            pts.append((xv, f * (xv + d)))   # f = 1: facet w = 0, includes the vertex (0, 1/N)
    return pts

rng = random.Random(1812)
for Nval in (2, 3, 5):
    pts = grid(Nval)
    for k in (1, 2, 3):
        bad = 0
        for trial in range(40):
            aux = [[rng.uniform(0.05, 3.0) for _ in range(k)] for _ in pts]
            if lp_feasible(Nval, k, 2, pts, aux): bad += 1
        print(f"(b) N={Nval} k={k} degree 2, random positive aux values: feasible in {bad}/40 trials")
        assert bad == 0
    # the specific positive one-species initialization p = 1/(1+Nx), degree 2: infeasible
    aux = [[1 / (1 + Nval * xv)] for xv, zv in pts]
    f2 = lp_feasible(Nval, 1, 2, pts, aux)
    f3 = lp_feasible(Nval, 1, 3, pts, aux)
    print(f"    N={Nval} p=1/(1+Nx): degree 2 feasible={f2}, degree 3 feasible={f3}")
    assert (not f2) and f3
    # control: two species with q = Nx/(1+Nx), zero on x = 0: degree 2 feasible
    aux = [[1 / (1 + Nval * xv), Nval * xv / (1 + Nval * xv)] for xv, zv in pts]
    c = lp_feasible(Nval, 2, 2, pts, aux)
    print(f"    N={Nval} control (p,q) with q=0 on x=0: degree 2 feasible={c}")
    assert c
print("ALL CHECKS PASSED")

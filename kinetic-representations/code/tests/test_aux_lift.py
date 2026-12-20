"""Theorems 3.1 and 4.1 on the truncated pyramid |x|<=z, |y|<=z, 1<=z<=2.
(a) LP: the obstruction field F=(x,y,z)(z-1)(2-z) has no globally conservative kinetic
    lift on the 6 facet slacks up to degree 6 (Theorem 3.1 proves: of any degree).
(b) One auxiliary species: the determinantal lift (4.3) is kinetic, conserves the two
    linear relations of the slacks identically, and reproduces the flow of F exactly
    (symbolic identity + numerical integration)."""
from fractions import Fraction as Fr
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from lp_degree import lift_feasible

b = [0, 0, 0, 0, -1, 2]
Gl = [[1, 0, 1], [-1, 0, 1], [0, 1, 1], [0, -1, 1], [0, 0, 1], [0, 0, -1]]
# F = (x,y,z)(z-1)(2-z) = (x,y,z)(-z^2+3z-2)
def times(var):
    e = [0, 0, 0]
    out = {}
    for pw, c in [(2, -1), (1, 3), (0, -2)]:
        k = [0, 0, pw]; k[var] += 1
        out[tuple(k)] = out.get(tuple(k), 0) + Fr(c)
    return out
F = [times(0), times(1), times(2)]
for D in range(0, 7):
    assert not lift_feasible(b, Gl, F, D)
print("(a) no conservative kinetic lift of degree <= 6 (LP infeasible)")

# (b) determinantal lift
m, n = 6, 3
G = sp.Matrix(Gl); bb = sp.Matrix(b)
y = sp.symbols("y0:6"); z = sp.Symbol("z"); th = sp.Rational(1, 100)
x1, x2, x3 = sp.symbols("x1 x2 x3")
y5, y6 = y[4], y[5]
Wt = sp.Matrix([y[0]*y5*y6, y[1]*y5*y6, y[2]*y5*y6, y[3]*y5*y6, (y5+1)*y5*y6, -(y5+1)*y5*y6])
chi = 0; K = sp.zeros(m, m)
for J in combinations(range(m), n):
    GJ = G.extract(list(J), [0, 1, 2]); d = GJ.det()
    if d == 0: continue
    w = d**2 * sp.Mul(*[y[i] for i in range(m) if i not in J])
    EJ = sp.zeros(n, m)
    for r, i in enumerate(J): EJ[r, i] = 1
    chi += w; K += w * G * GJ.inv() * EJ
V = (K * Wt).applyfunc(sp.expand)
ydot = (z / th * V).applyfunc(sp.expand)
zdot = sp.expand(-z**3 * sum(sp.diff(chi, y[i]) * V[i] for i in range(m)) / th**2)
allv = list(y) + [z]
def kinetic(expr, idx):
    for mon, c in sp.Poly(expr, *allv).terms():
        if c < 0: assert mon[idx] > 0
for i in range(m): kinetic(ydot[i], i)
kinetic(zdot, m)
# conservation: ell^T ydot == 0 identically for ell in left kernel of G
for ell in G.T.nullspace():
    assert sp.expand((ell.T * ydot)[0]) == 0
xs = sp.Matrix([x1, x2, x3]); gx = bb + G * xs
Fx = xs * (x3 - 1) * (2 - x3)
sub = {y[i]: gx[i] for i in range(m)}
chix = sp.expand(chi.subs(sub))
assert ((V.subs(sub) - chix * G * Fx).applyfunc(sp.expand)) == sp.zeros(m, 1)
print("(b) kinetic, globally conservative, exact on compatible data: symbolic identities hold")
fy = sp.lambdify([allv], list(ydot) + [zdot], "numpy")
x0 = np.array([0.3, -0.2, 1.5])
y0 = np.array([float(v) for v in (bb + G * sp.Matrix(x0))])
z0 = float(th) / float(chi.subs({y[i]: y0[i] for i in range(m)}))
sol = solve_ivp(lambda t, s: fy(s), (0, 2.0), np.r_[y0, z0], rtol=1e-11, atol=1e-13)
solx = solve_ivp(lambda t, s: s * (s[2] - 1) * (2 - s[2]), (0, 2.0), x0, rtol=1e-11, atol=1e-13,
                 t_eval=sol.t)
gtraj = np.array(bb, dtype=float) + np.array(G, dtype=float) @ solx.y
err = np.max(np.abs(sol.y[:m] - gtraj))
print(f"(b) numerical: max |y(t) - g(x(t))| on [0,2] = {err:.2e}; min y = {sol.y[:m].min():.3f}")
assert err < 1e-7
deg_y = max(sp.Poly(e, *allv).total_degree() for e in ydot); deg_z = sp.Poly(zdot, *allv).total_degree()
print(f"(b) degrees: slack equations {deg_y}, auxiliary equation {deg_z}")

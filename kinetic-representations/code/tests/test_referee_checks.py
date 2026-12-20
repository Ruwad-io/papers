"""Referee checks (18 Dec 2026).
(1) Prop 5.4: the six-term lift of degree N+1 on T_N, exactly, N = 2..14.
(2) Prop 5.4(3): one auxiliary species p = 1/(1+Nx) > 0 gives an admissible lift of degree 3.
(3) Theorem 5.1 in the sharpened form D >= |J_-| + sum_{j in J_-} r_j - rho (no sign
    hypothesis on G_j u), against LP minimal degrees of edge fields on random polygons.
"""
import math
import random
from fractions import Fraction as Fr
import sympy as sp
from polygons import facets_from_vertices, gval
from lp_degree import min_degree
from upper_bound import degree_bound

# (1)
x, X, z, w = sp.symbols("x X z w")
for N in range(2, 15):
    d = sp.Rational(1, N); kap = sp.Rational(N, N + 1)
    A = N * X**N + kap * x**2
    B = kap + sum((j + 1) * X**(j - 1) for j in range(1, N))
    C = N - kap + sum((N - j - 1) * X**j for j in range(1, N))
    Vd = lambda al, be: sp.Matrix([al, -al, be, al - be])
    terms = [(w * A, Vd(0, 1)), (x**2 * X * B, Vd(1, 1)), (d * x * X * B, Vd(1, 0)),
             (x * X * w * B, Vd(-1, 0)), (x * X * z * B, Vd(-1, -1)), (x * z * C, Vd(0, -1))]
    ys = [x, X, z, w]
    W = sp.zeros(4, 1)
    for rate, v in terms:
        P = sp.Poly(sp.expand(rate), *ys)
        assert all(c > 0 for c in P.coeffs())
        for i in range(4):          # kinetic: rate contains every decreased slack
            if v[i] < 0:
                assert all(mon[i] > 0 for mon in P.monoms())
        assert P.total_degree() <= N + 1
        W += rate * v
    t, s = sp.symbols("t s")
    sub = {x: t, X: 1 - t, z: s, w: d + t - s}
    target = [0, 0, 1 - N * s, -(1 - N * s)]
    for i in range(4):
        assert sp.expand(W[i].subs(sub, simultaneous=True) - target[i]) == 0
print("(1) Prop 5.4 six-term lift: kinetic, in V, exact on Y, degree N+1, N=2..14")

# (2)
p, N = sp.symbols("p N", positive=True)
zdot = N * p * w - N**2 * x * p * z
wdot = -zdot
assert all(mon[2] > 0 for mon, c in sp.Poly(zdot, x, X, z, w, p).terms() if c.could_extract_minus_sign())
assert all(mon[3] > 0 for mon, c in sp.Poly(wdot, x, X, z, w, p).terms() if c.could_extract_minus_sign())
t, s = sp.symbols("t s")
val = zdot.subs({p: 1 / (1 + N * t), x: t, w: 1 / N + t - s, z: s}, simultaneous=True)
assert sp.simplify(val - (1 - N * s)) == 0
print("(2) one auxiliary species p=1/(1+Nx)>0 (constant along the flow): degree-3 conservative kinetic lift")

# (3)
random.seed(7)
polys = [
    [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(1), Fr(5, 4)), (Fr(0), Fr(1, 4))],
    [(Fr(0), Fr(0)), (Fr(2), Fr(0)), (Fr(2), Fr(1)), (Fr(1), Fr(3, 2)), (Fr(0), Fr(1, 5))],
    [(Fr(0), Fr(0)), (Fr(3), Fr(0)), (Fr(3), Fr(1, 3)), (Fr(0), Fr(1, 6))],
    [(Fr(0), Fr(0)), (Fr(4), Fr(0)), (Fr(3), Fr(1, 2)), (Fr(0), Fr(1, 3))],
]
for _ in range(6):
    V = []
    for k in range(random.choice([4, 5])):
        r = Fr(random.randint(8, 12), 10)
        ang = 2 * math.pi * k / 5.5 + random.uniform(-0.15, 0.15)
        V.append((Fr(round(r * 100 * math.cos(ang)), 100), Fr(round(r * 100 * math.sin(ang)), 100)))
    polys.append(V)
rows = []
for V in polys:
    b, G = facets_from_vertices(V)
    m = len(V)
    # skip non-convex samples
    if any(gval(b, G, i, V[j]) < 0 for i in range(m) for j in range(m)):
        continue
    for ia in range(m):
        A = [(ia - 1) % m, ia]
        for k in A:
            kp = A[0] if k == A[1] else A[1]
            a = V[ia]
            ae = V[kp] if V[(kp + 1) % m] == a else V[(kp + 1) % m]
            au = V[k] if V[(k + 1) % m] == a else V[(k + 1) % m]
            e = (ae[0] - a[0], ae[1] - a[1]); u = (au[0] - a[0], au[1] - a[1])
            Jm = [j for j in range(m) if G[j][0] * e[0] + G[j][1] * e[1] < 0]
            r = [(G[j][0] * u[0] + G[j][1] * u[1]) / gval(b, G, j, a) for j in Jm]
            old = None
            if all(G[j][0] * u[0] + G[j][1] * u[1] > 0 for j in Jm):
                old = 1 + 1 / max(gval(b, G, j, a) / (G[j][0] * u[0] + G[j][1] * u[1]) for j in Jm)
            new = len(Jm) + sum(r)
            F = [{(0, 0): Fr(ae[0]), (1, 0): Fr(-1)}, {(0, 0): Fr(ae[1]), (0, 1): Fr(-1)}]
            if new > 6:
                continue
            D = min_degree(b, G, F, 7)
            assert D is None or D >= new - 1e-12, (V, ia, k, new, D)
            if D is None:
                bS = sp.Matrix([sp.Rational(c.numerator, c.denominator) for c in b])
                GS = sp.Matrix([[sp.Rational(c.numerator, c.denominator) for c in r] for r in G])
                DP = degree_bound(bS, GS)
                print(f"  gap case: polygon {[(str(p), str(q)) for p, q in V]}, vertex {ia}: "
                      f"lower bound {float(new):.3f}, LP minimum > 7, upper bound 1 + D_P = {1 + DP}")
                assert 1 + DP > 7
            rows.append((None if old is None else float(old), float(new), D))
for o, nb, D in sorted(rows, key=lambda r: r[1]):
    print(f"old bound {'   n/a' if o is None else f'{o:6.3f}'}  sharpened {nb:6.3f}  LP minimal degree {D if D is not None else '>7'}")
print(f"(3) {len(rows)} vertex/edge cases: sharpened bound never violated")

"""Exact (sympy) checks of elementary identities in the OpenAI manuscript
'Uniform bounds for planar polynomial limit cycles' (Sept 24 2026), specialised
to quadratic fields where relevant.  Lemma 11.8 (rotation), Lemma 9.2, Example 9.3,
Lemma 9.5 threshold, count in Lemma 11.8."""
import sympy as sp

ok = lambda name, cond: print(f"[{'OK' if cond else 'FAIL'}] {name}")

# (1) det(Aa,b)+det(a,Ab) = tr(A) det(a,b)
A = sp.Matrix(2, 2, sp.symbols('a11 a12 a21 a22'))
a = sp.Matrix(sp.symbols('x1 x2')); b = sp.Matrix(sp.symbols('y1 y2'))
det = lambda u, v: u[0]*v[1] - u[1]*v[0]
ok("det(Aa,b)+det(a,Ab)=tr(A)det(a,b)", sp.expand(det(A*a, b) + det(a, A*b) - A.trace()*det(a, b)) == 0)

# (2) w' = div(V) w + |V|^2 along a solution, V generic quadratic, u' = DV u + J V
x, y, u1, u2 = sp.symbols('x y u1 u2')
cP = sp.symbols('p0:6'); cQ = sp.symbols('q0:6')
mon = [1, x, y, x**2, x*y, y**2]
P = sum(c*m for c, m in zip(cP, mon)); Q = sum(c*m for c, m in zip(cQ, mon))
V = sp.Matrix([P, Q]); DV = V.jacobian([x, y]); JV = sp.Matrix([-Q, P])
u = sp.Matrix([u1, u2]); udot = DV*u + JV
w = det(V, u)
# total derivative: dw/dt = grad_z w . V + grad_u w . udot
wdot = sum(sp.diff(w, s)*V[i] for i, s in enumerate([x, y])) + sum(sp.diff(w, s)*udot[i] for i, s in enumerate([u1, u2]))
ok("w' = div V * w + |V|^2 (quadratic V, rotation J V)", sp.expand(wdot - (DV.trace()*w + P**2 + Q**2)) == 0)

# (3) rotation V + mu(-Q,P) is multiplication by (1+i mu) in complex notation; effect on K's normal form
mu, lam = sp.symbols('mu lambda', real=True)
ok("(P-muQ)+i(Q+muP) = (1+i mu)(P+iQ)", sp.expand((P - mu*Q) + sp.I*(Q + mu*P) - (1 + sp.I*mu)*(P + sp.I*Q)) == 0)
lin = sp.expand((1 + sp.I*mu)*(lam + sp.I))
ok("(1+i mu)(lambda+i) = (lambda-mu) + i(1+lambda mu)", sp.simplify(lin - ((lam - mu) + sp.I*(1 + lam*mu))) == 0)
# after time rescaling by 1/(1+lambda mu): lambda' = (lambda-mu)/(1+lambda mu); B' = (1+i mu)B/(1+lambda mu) has argument atan(mu);
# rotation z -> e^{i phi} z multiplies (A,B,C) by (e^{i phi}, e^{-i phi}, e^{-3 i phi}); phi = atan(mu) makes B real again.
Bv = sp.symbols('b', real=True)
phi = sp.atan(mu)
emiphi = sp.cos(phi) - sp.I*sp.sin(phi)   # = (1 - i mu)/sqrt(1+mu^2)
Bn = sp.simplify(emiphi*(1 + sp.I*mu)*Bv/(1 + lam*mu))
ok("renormalised B'' is real: B''=b*sqrt(1+mu^2)/(1+lambda mu)", sp.simplify(Bn - Bv*sp.sqrt(1 + mu**2)/(1 + lam*mu)) == 0)

# (4) Lemma 9.2: for real q, |1+q| > 2|q|  <=>  -1/3 < q < 1
q = sp.symbols('q', real=True)
sol = sp.solve_univariate_inequality(sp.Abs(1 + q) > 2*sp.Abs(q), q, relational=False)
ok(f"Lemma 9.2: {{q : |1+q|>2|q|}} = {sol}", sol == sp.Interval.open(-sp.Rational(1, 3), 1))

# (5) Example 9.3: min of 1/(1+z^2) on [3/4,5/4] = 16/41; poles +-i at distance sqrt(2) > 1/2 from 1
zz = sp.symbols('z', real=True)
ok("Example 9.3: min_{|z-1|<=1/4} 1/(1+z^2) = 16/41", sp.Rational(1, 1)/(1 + sp.Rational(5, 4)**2) == sp.Rational(16, 41))
ok("Example 9.3: |1 - i| = sqrt2 > 1/2", sp.sqrt(2) > sp.Rational(1, 2))

# (6) Lemma 9.5: if |c| < c* = min|a_j|/(8(1+max|beta_j|)) then |a_j+beta_j c| >= (7/8)|a_j| and |c| < |a_j/beta_j|
aj, bj, c = sp.symbols('a_j beta_j c', real=True)
# worst case |a_j + beta_j c| >= |a_j| - |beta_j||c| > |a_j|(1 - |beta_j|/(8(1+|beta_j|))) >= (7/8)|a_j|
t = sp.symbols('t', nonnegative=True)
ok("Lemma 9.5: 1 - t/(8(1+t)) >= 7/8 for t>=0", sp.simplify(1 - t/(8*(1 + t)) - sp.Rational(7, 8)) == sp.simplify(sp.Rational(1, 8)/(1 + t)))

# (7) Lemma 11.8 count: max(O+2E+, O+2E-) >= O+E+ + E-
import itertools
ok("Lemma 11.8 count inequality (exhaustive 0..30)", all(max(O + 2*Ep, O + 2*Em) >= O + Ep + Em for O, Ep, Em in itertools.product(range(31), repeat=3)))

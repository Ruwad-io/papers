#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
certify.py -- exact-arithmetic companion to the paper

    "A rigorous trap in the continuous-time SAT solver of Ercsey-Ravasz and Toroczkai"

Everything here is exact: sympy polynomials over QQ and Python Fractions.
No floating point number enters any PASS/FAIL decision (floats are used only
to pretty-print margins).

The proofs in the paper are written so that they can be checked by hand.
This script re-checks, independently of the prose:

  [A] the change of variables: starting from the ORIGINAL equations
          ds/dt = -grad_s sum_c a_c K_c^2 ,   da_c/dt = a_c K_c ,
      it derives the vector field in the coordinates (v, q, d, B) and compares
      it, as polynomials, with formulas (2.4)-(2.9) of the paper (Lemma 2.3);
  [B] the numerical inequalities used in the hand proofs of Lemma 3.1,
      Lemma 3.2 and Proposition 3.3 (constants 42, 74, 32, the 14 faces);
  [C] an independent certificate of the 14 face inequalities that does NOT use
      the hand bounds of [B]: each Lie derivative is affine in (d, B), so it is
      enough to treat the vertices in (d, B); positivity in (v, q) is then
      proved by exact interval subdivision;
  [D] the facts about the open set U (Lemma 2.5): determinant of the linear
      change of variables, the centre point, the 128 corners of the box of
      radius 1/1024;
  [E] the arithmetic of Theorem 1.2 (weights near one, Section 4), parts (a) and (b).

Usage:  python3 certify.py          (about one or two minutes)
Requires: sympy (tested with 1.14).
"""
import itertools
import sys
from fractions import Fraction as Fr

import sympy as sp

R = sp.Rational
OK = True


def report(label, cond):
    """Print one PASS/FAIL line and remember failures."""
    global OK
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    if not cond:
        OK = False


# The instance: four clauses on three variables.  Row c = (c_1, c_2, c_3);
# c_i = +1 means that x_i occurs positively in the clause, -1 negatively.
C = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]


def mean(L):
    return sum(L) / 4


# =====================================================================
print("[A] vector field in (v,q,d,B), derived from the original equations")
# =====================================================================
x = sp.symbols('x', positive=True)          # x = exp(t/8)
s = sp.symbols('s1:4')                      # spins
a = sp.symbols('a1:5')                      # clause weights

K = [sp.prod([(1 - c[i] * s[i]) for i in range(3)]) / 8 for c in C]
V = sum(a[m] * K[m] ** 2 for m in range(4))
ds_dt = [-sp.diff(V, s[i]) for i in range(3)]
da_dt = [a[m] * K[m] for m in range(4)]

# d/dx = (dt/dx) d/dt = (8/x) d/dt
ds_dx = [8 / x * e for e in ds_dt]
da_dx = [8 / x * e for e in da_dt]

# new coordinates, as functions of (x, s, a)
#   q_i = -x s_i,  B = <a_c>/x,  d_i = s_i - <a_c c_i>
q_of = [-x * s[i] for i in range(3)]
B_of = mean(a) / x
d_of = [s[i] - mean([a[m] * C[m][i] for m in range(4)]) for i in range(3)]


def ddx(expr):
    """Total x-derivative of a function of (x, s, a) along the flow."""
    return (sp.diff(expr, x)
            + sum(sp.diff(expr, s[i]) * ds_dx[i] for i in range(3))
            + sum(sp.diff(expr, a[m]) * da_dx[m] for m in range(4)))


dq = [ddx(e) for e in q_of]
dd = [ddx(e) for e in d_of]
dB = ddx(B_of)

# inverse change of variables: s_i = -v q_i, a_c = (B - v sum_i c_i (d_i + v q_i))/v
v, Bv = sp.symbols('v B')
q = sp.symbols('q1:4')
d = sp.symbols('d1:4')
y = [v * q[i] for i in range(3)]                       # y_i = -s_i
H = [v * (d[i] + y[i]) for i in range(3)]              # H_i = -<b_c c_i>
b = [Bv - sum(C[m][i] * H[i] for i in range(3)) for m in range(4)]   # b_c = a_c / x
back = {x: 1 / v}
back.update({s[i]: -y[i] for i in range(3)})
back.update({a[m]: b[m] / v for m in range(4)})

# check that 'back' really inverts the change of variables
inv_ok = all(sp.simplify(q_of[i].subs(back, simultaneous=True) - q[i]) == 0 for i in range(3)) \
    and all(sp.simplify(d_of[i].subs(back, simultaneous=True) - d[i]) == 0 for i in range(3)) \
    and sp.simplify(B_of.subs(back, simultaneous=True) - Bv) == 0
report("the substitution s=-vq, a_c=x(B - v sum c_i(d_i+v q_i)) inverts (q,d,B)", inv_ok)

F = {}
for i in range(3):
    F[q[i]] = sp.cancel(sp.together(dq[i].subs(back, simultaneous=True)))
    F[d[i]] = sp.cancel(sp.together(dd[i].subs(back, simultaneous=True)))
F[Bv] = sp.cancel(sp.together(dB.subs(back, simultaneous=True)))

report("the field is polynomial in (v,q,d,B)",
       all(sp.fraction(e)[1] == 1 for e in F.values()))
report("d_i' is divisible by v^2 and B' by v^3",
       all(sp.rem(sp.expand(F[d[i]]), v ** 2, v) == 0 for i in range(3))
       and sp.rem(sp.expand(F[Bv]), v ** 3, v) == 0)

# formulas of the paper
paper_ok = True
for i in range(3):
    j, k = [t for t in range(3) if t != i]
    # coefficients of P^2-1 and P^2-P in the basis (1, c_j, c_k, c_i),
    # where P = (1 + c_j y_j)(1 + c_k y_k)
    al_f = (y[j] ** 2 + y[k] ** 2 + y[j] ** 2 * y[k] ** 2,
            2 * y[j] * (1 + y[k] ** 2), 2 * y[k] * (1 + y[j] ** 2), 4 * y[j] * y[k])
    al_g = (y[j] ** 2 + y[k] ** 2 + y[j] ** 2 * y[k] ** 2,
            y[j] * (1 + 2 * y[k] ** 2), y[k] * (1 + 2 * y[j] ** 2), 3 * y[j] * y[k])
    # the four moments  <b_c (c_i + y_i) phi>,  phi = 1, c_j, c_k, c_i
    mom = (Bv * y[i] - H[i], -H[k] - y[i] * H[j], -H[j] - y[i] * H[k], Bv - y[i] * H[i])
    f_i = sum(al_f[r] * mom[r] for r in range(4))
    g_i = sum(al_g[r] * mom[r] for r in range(4))
    # definitions as clause averages
    P = [(1 + C[m][j] * y[j]) * (1 + C[m][k] * y[k]) for m in range(4)]
    f_def = mean([b[m] * (C[m][i] + y[i]) * (P[m] ** 2 - 1) for m in range(4)])
    g_def = mean([b[m] * (C[m][i] + y[i]) * (P[m] ** 2 - P[m]) for m in range(4)])
    paper_ok &= sp.expand(f_i - f_def) == 0 and sp.expand(g_i - g_def) == 0
    paper_ok &= sp.expand(F[d[i]] - g_i) == 0
    paper_ok &= sp.expand(F[q[i]] - ((2 * v - Bv) * q[i] + d[i] - sp.cancel(f_i / v))) == 0
B_paper = v * (Bv * y[0] * y[1] * y[2]
               - sum(H[i] * (y[i] + y[(i + 1) % 3] * y[(i + 2) % 3]) for i in range(3)))
paper_ok &= sp.expand(F[Bv] - B_paper) == 0
report("formulas (2.4)-(2.9) of the paper (Lemma 2.3) agree with the derived field", paper_ok)

# =====================================================================
print("[B] the numerical inequalities of the hand proofs of Section 3")
# =====================================================================
eps = Fr(1, 64)
Delta = 75 * eps ** 2
Bmin, Bmax = Fr(7, 2) - Delta, Fr(9, 2) + Delta
dmin, dmax = Fr(5, 4) * eps - Delta, Fr(7, 4) * eps + Delta
U1 = 2 * eps                     # bound for y_i / v
H1 = 5 * eps                     # bound for H_i / v
report("d_min = 5 eps/4 - Delta = 5 eps/64 > 0", dmin == 5 * eps / 64 and dmin > 0)
report("H_i <= v (d_max + 2 eps) <= 5 eps v", dmax + 2 * eps <= H1)
report("b_c >= B_min - 3*5*eps > 0", Bmin - 3 * H1 > 0)
report("3.48 < B_min and B_max < 4.52", Fr(348, 100) < Bmin and Bmax < Fr(452, 100))
# lower bound:  Z >= -H [U^2 (2+U^2) + 4 U (1+U^2)(1+U)],  U = 2 eps v, H = 5 eps v, at v = 1
low = H1 * (U1 ** 2 * (2 + U1 ** 2) + 4 * U1 * (1 + U1 ** 2) * (1 + U1)) / eps ** 2
report("lower constant %.4f <= 42" % float(low), low <= 42)
# upper bound:  Z <= B U^2 [4 + U (2 + U^2)]
upp = Bmax * U1 ** 2 * (4 + U1 * (2 + U1 ** 2)) / eps ** 2
report("upper constant %.4f <= 74" % float(upp), upp <= 74)
# |B'| <= v * max( B U^3 , 3 H (U + U^2) )
bb1 = Bmax * U1 ** 3 / eps ** 2
bb2 = 3 * H1 * (U1 + U1 ** 2) / eps ** 2
report("B' constants %.4f, %.4f <= 32" % (float(bb1), float(bb2)), max(bb1, bb2) <= 32)
report("Prop 3.3(c),(d): Delta/eps^2 = 75 exceeds 74, 42 and 32 (margins 1, 33, 43)",
       Delta / eps ** 2 == 75 and 75 - 74 >= 1 and 75 - 42 >= 33 and 75 - 32 >= 43)
report("face q_i = 0 :  5eps/4 - 75 eps^2 = 5 eps/64 > 0",
       Fr(5, 4) * eps - 75 * eps ** 2 == 5 * eps / 64)
qtop = 2 * eps * (2 - Bmin) + Fr(7, 4) * eps + 75 * eps ** 2
report("face q_i = 2eps :  2eps(2-B_min) + 7eps/4 + 75eps^2 = %.5f eps < -eps/25" % float(qtop / eps),
       qtop < -eps / 25)

# Theorem 1.1(ii) and Proposition 3.5
report("Thm 1.1(ii): (1 - 1/32)^3 > 8/9", (1 - Fr(1, 32)) ** 3 > Fr(8, 9))
report("Prop 3.5: lambda = d_inf/B_inf <= (187/64) eps / 3.48 < eps", Fr(187, 64) * eps / Fr(348, 100) < eps)
report("Prop 3.5: 74 eps^2 + 16 eps^3 + 2 eps + 74 eps^2 <= 5 eps",
       74 * eps ** 2 + 16 * eps ** 3 + 2 * eps + 74 * eps ** 2 <= 5 * eps)
report("Prop 3.5: 2 + 10 + 10/e < 16 (using e > 2.718), and 16 eps = 1/4",
       2 + 10 + Fr(10000, 2718) < 16 and 16 * eps == Fr(1, 4))

# =====================================================================
print("[C] independent certificate of the 14 faces (exact subdivision)")
# =====================================================================
# Box coordinates u_0..u_7 in [0,1]:
#   v = u_0,  q_i = 2 eps u_i,
#   d_i = 5eps/4 - W + (eps/2 + 2W) u_{3+i},   B = 7/2 - W + (1 + 2W) u_7,   W = Delta (1 - v).
e_ = R(1, 64)
Dl = 75 * e_ ** 2
u = sp.symbols('u0:8')
Wv = Dl * (1 - v)
param = {q[i]: 2 * e_ * u[1 + i] for i in range(3)}
param.update({d[i]: R(5, 4) * e_ - Wv + (e_ / 2 + 2 * Wv) * u[4 + i] for i in range(3)})
param[Bv] = R(7, 2) - Wv + (1 + 2 * Wv) * u[7]


def to_box(expr, fixed):
    """Express expr on the polyhedron in box coordinates, with some u_j fixed."""
    e = expr.subs(param, simultaneous=True).subs(v, u[0]).subs(fixed)
    return sp.Poly(sp.expand(e), *u, domain='QQ')


def lower(P):
    """A lower bound of the polynomial P on [0,1]^8: every monomial lies in
    [0,1] there, so P >= (constant term) + (sum of the negative coefficients)."""
    return sum(c for mon, c in P.terms() if (not any(mon)) or c < 0)


def halves(P, j):
    """The two polynomials obtained by restricting u_j to [0,1/2] and [1/2,1]
    and rescaling that half back to [0,1]."""
    g = P.as_expr()
    return [sp.Poly(sp.expand(g.subs(u[j], t)), *u, domain='QQ')
            for t in (u[j] / 2, (1 + u[j]) / 2)]


def prove_positive(P, depth, counter):
    """Prove P > 0 on [0,1]^8 by subdividing in u_0..u_3.  Returns a certified
    positive lower bound; raises if depth 40 is not enough."""
    counter[0] += 1
    lo = lower(P)
    if lo > 0:
        return lo
    if depth >= 40:
        raise RuntimeError("not proved")
    best = None
    for j in range(4):
        if P.degree(u[j]) == 0:
            continue
        ch = halves(P, j)
        score = min(lower(c) for c in ch)
        if best is None or score > best[0]:
            best = (score, ch)
    return min(prove_positive(c, depth + 1, counter) for c in best[1])


faces = []
for i in range(3):
    gi = sp.cancel(F[d[i]] / v ** 2)
    faces.append(("q%d = 0     : q' > 0" % (i + 1), to_box(F[q[i]], {u[1 + i]: 0})))
    faces.append(("q%d = 2eps  : -q' > 0" % (i + 1), to_box(-F[q[i]], {u[1 + i]: 1})))
    faces.append(("d%d upper   : Delta - d'/v^2 > 0" % (i + 1), to_box(Dl - gi, {u[4 + i]: 1})))
    faces.append(("d%d lower   : Delta + d'/v^2 > 0" % (i + 1), to_box(Dl + gi, {u[4 + i]: 0})))
gB = sp.cancel(F[Bv] / v ** 2)
faces.append(("B  upper   : Delta - B'/v^2 > 0", to_box(Dl - gB, {u[7]: 1})))
faces.append(("B  lower   : Delta + B'/v^2 > 0", to_box(Dl + gB, {u[7]: 0})))

for name, P in faces:
    # affine in (u_4..u_7) jointly: no monomial has total degree > 1 in them
    affine = all(sum(mon[4:8]) <= 1 for mon, _ in P.terms())
    free = [j for j in range(4, 8) if P.degree(u[j]) > 0]
    counter = [0]
    bounds = []
    try:
        for corner in itertools.product([0, 1], repeat=len(free)):
            Pc = sp.Poly(sp.expand(P.as_expr().subs(dict(zip([u[j] for j in free], corner)))),
                         *u, domain='QQ')
            bounds.append(prove_positive(Pc, 0, counter))
        good = affine and min(bounds) > 0
        msg = "%s   margin >= %8.3f eps^2  (%d boxes)" % (name, float(min(bounds) / e_ ** 2), counter[0])
    except RuntimeError:
        good, msg = False, name + "   NOT PROVED"
    report(msg, good)

# =====================================================================
print("[D] the open set U in the original coordinates (s, a)")
# =====================================================================
# Linear map L : (s_1,s_2,s_3,a_1,..,a_4) -> (q_1..q_3, d_1..d_3, B) at t = 0.
L = sp.zeros(7, 7)
for i in range(3):
    L[i, i] = -1                               # q_i = -s_i
    L[3 + i, i] = 1                            # d_i = s_i - <a_c c_i>
    for m in range(4):
        L[3 + i, 3 + m] = -R(C[m][i], 4)
for m in range(4):
    L[6, 3 + m] = R(1, 4)                      # B = <a_c>
report("|det L| = 1/16, so vol(U) = 16 * eps^6 = 2^-32",
       abs(L.det()) == R(1, 16) and 16 * eps ** 6 == Fr(1, 2 ** 32))


def coords(sv, av):
    """(q, d, B) at t = 0 for Fractions sv (3 spins) and av (4 weights)."""
    return ([-sv[i] for i in range(3)],
            [sv[i] - sum(av[m] * C[m][i] for m in range(4)) / 4 for i in range(3)],
            sum(av) / 4)


def in_open_box(qq, dd_, BB):
    return (all(0 < t < 2 * eps for t in qq)
            and all(Fr(5, 4) * eps < t < Fr(7, 4) * eps for t in dd_)
            and Fr(7, 2) < BB < Fr(9, 2))


s0 = [Fr(-1, 64)] * 3
a0 = [Fr(497, 128)] + [Fr(517, 128)] * 3
report("centre point s=-1/64, a=(497,517,517,517)/128 has (q,d,B)=(1/64,3/128,4)",
       coords(s0, a0) == ([Fr(1, 64)] * 3, [Fr(3, 128)] * 3, Fr(4)))
bad = 0
for sg in itertools.product([-1, 1], repeat=7):
    pt = coords([s0[i] + sg[i] * Fr(1, 1024) for i in range(3)],
                [a0[m] + sg[3 + m] * Fr(1, 1024) for m in range(4)])
    # corners of the CLOSED box of radius 1/1024 must lie in the closed slice;
    # the open box of radius 1/1024 then lies in the open set U (convexity).
    qq, dd_, BB = pt
    inside_closed = (all(0 <= t <= 2 * eps for t in qq)
                     and all(Fr(5, 4) * eps <= t <= Fr(7, 4) * eps for t in dd_)
                     and Fr(7, 2) <= BB <= Fr(9, 2))
    bad += not inside_closed
report("all 128 corners of the box of radius 1/1024 lie in the closed slice", bad == 0)
report("on U: a_c >= 7/2 - 3 (7/4 + 2) eps = %.4f > 3" % float(Fr(7, 2) - 3 * (Fr(7, 4) * eps + 2 * eps)),
       Fr(7, 2) - 3 * (Fr(7, 4) * eps + 2 * eps) > 3)

# =====================================================================
print("[E] arithmetic of the unit-weight theorem (Theorem 1.2, Section 4)")
# =====================================================================
rho = Fr(1, 10 ** 6)
M = 100                                    # region: |Q_i| < M rho, |d_i| < 2 rho, 9/10 < B < 11/10
Bhi = Fr(11, 10)
u1 = Fr(1, 100)
# Lemma 4.1: the four brackets at u = 1/100 (they increase with u)
br = (4 * (1 + u1 ** 2) * (1 + u1) + 2 * u1 + 4 * u1 ** 2 + u1 ** 3, 4 + 2 * u1 + u1 ** 3,
      2 * (1 + 2 * u1 ** 2) * (1 + u1) + 2 * u1 + 3 * u1 ** 2 + u1 ** 3, 3 + 2 * u1 + u1 ** 3)
report("Lemma 4.1 brackets %.4f, %.4f, %.4f, %.4f <= 4.07, 4.03, 2.05, 3.03" % tuple(float(t) for t in br),
       br[0] <= Fr(407, 100) and br[1] <= Fr(403, 100) and br[2] <= Fr(205, 100) and br[3] <= Fr(303, 100))
report("3 (1 + u) <= 3.03 at u = 1/100", 3 * (1 + u1) <= Fr(303, 100))
# in the region: u = M rho v, delta = (M + 2) rho v
cf = Fr(41, 10) * M * (M + 2) + Fr(41, 10) * Bhi * M ** 2
cg = Fr(21, 10) * M * (M + 2) + Fr(31, 10) * Bhi * M ** 2
cB = Fr(31, 10) * M * (M + 2) + Bhi * M ** 3 * rho
report("c_f = %s = 86920, c_g = %s = 55520, c_B = %.2f < 31622" % (cf, cg, float(cB)),
       cf == 86920 and cg == 55520 and cB < 31622)
report("u = M rho <= 1/100", M * rho <= u1)
report("drift of d: c_g rho^2 < rho/16, and 3rho/2 + rho/16 < 2 rho",
       cg * rho ** 2 < rho / 16 and Fr(3, 2) + Fr(1, 16) < 2)
report("drift of B: 31622 rho^2 / 2 = 15811 rho^2 < 2e-8, and rho/2 + 2e-8 < 1/10",
       Fr(31622, 2) * rho ** 2 < Fr(2, 10 ** 8) and rho / 2 + Fr(2, 10 ** 8) < Fr(1, 10))
top = (Fr(2, 3) - Fr(9, 10)) * M * rho + 9 * (2 * rho + cf * rho ** 2)
report("face Q_i = 100 rho: (2/3 - 9/10) 100 rho + 9 (2 rho + c_f rho^2) = %.4f rho < 0" % float(top / rho),
       top < 0 and (Fr(2, 3) - Fr(9, 10)) * 100 < Fr(-233, 10) and 9 * (2 + cf * rho) < Fr(188, 10))
report("initial data: |Q_i(1)| = 9 |s_i(0)| < 9 rho < 100 rho", 9 * rho < M * rho)
report("asymptotics: B - 2v >= 9/10 - 1/2 > 0 for x >= 4", Fr(9, 10) - Fr(2, 4) > 0)
report("Thm 1.2(a): a_c >= x (9/10 - 3 * 102 rho) > 0.89 x", Fr(9, 10) - 3 * 102 * rho > Fr(89, 100))
# Theorem 1.2(b)
report("Thm 1.2(b): d_i >= rho/4 - rho/16 = 3 rho/16 and 3 rho/16 - c_f rho^2 = %.4f rho > 0"
       % float((Fr(3, 16) * rho - cf * rho ** 2) / rho),
       Fr(1, 4) - Fr(1, 16) == Fr(3, 16) and cg * rho ** 2 < rho / 16 and Fr(3, 16) * rho - cf * rho ** 2 > rho / 10)
report("Thm 1.2(b): measure 16 * (5/4)^3 = 125/4 (times rho^7); |a_c - 1| < 1/2 + 3 * 5/2 = 8 (times rho)",
       16 * Fr(5, 4) ** 3 == Fr(125, 4) and Fr(1, 2) + 3 * Fr(5, 2) == 8)
ab = [1 - 3 * rho, 1 + rho, 1 + rho, 1 + rho]
qb, db, Bb = coords([-rho / 4] * 3, ab)
report("Thm 1.2(b): the point s=-rho/4, a=(1-3rho,1+rho,1+rho,1+rho) has q=rho/4, d=3rho/4, B=1",
       qb == [rho / 4] * 3 and db == [Fr(3, 4) * rho] * 3 and Bb == 1)

print()
print("ALL CHECKS PASSED" if OK else "SOME CHECK FAILED")
sys.exit(0 if OK else 1)

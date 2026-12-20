#!/usr/bin/env python3
"""Exact checks (sympy / Fractions) of the algebra of the addendum that is not already covered by
test_identities.py.

[E1] For one equation (both sigma = +-1): the polynomials f, g, beta of Lemma 2.1 reproduce the
     averaged right-hand sides, re-derived here directly from the ORIGINAL system
     ds/dt = -grad V, da/dt = a K, in the time x = e^{t/8} with b = a/x.
[E2] Quadratic parts: f = sigma(4 s_j s_k B - 2 s_j h_k - 2 s_k h_j) + O(3),
     g = sigma(B s_j s_k - s_j h_k - s_k h_j) + O(3)  (order counted with s, h of order 1, B of order 0).
[E3] Majorant: |f + 2 sigma (s_j h_k + s_k h_j)| <= 4.5 u^2 for |s| <= u <= 1e-3, |h| <= eta <= 1e-3, 0 < B <= 1.1
     (term-by-term majorant evaluated exactly, plus random sampling).
[E4] Derived equations: with D = s - x H, q = x s, Q = (1+2/x)^2 q, and the exact equations,
     D' = sum (f - g), q' = -(R - 2/x) q - D + x F, Q' = -(R - 2/(x+2)) Q - (1+2/x)^2 D + (1+2/x)^2 x F.
[E5] Scalar functions: phi = x psi, hbar = (psi - 1/x)/r with psi' = -r psi - 1/x^2 satisfy
     phi' = r (hbar - phi), hbar' = -phi/x, (phi - r x hbar)' = 0; and with delta = chi - x gamma,
     the system chi' = gamma - r chi + u1, x gamma' = -r chi + u2 is equivalent to
     delta' = u1 - u2, chi' = -(r - 1/x) chi - delta/x + u1.
[E6] Constants of Theorem A (my bootstrap), at eps = eps_A = 1/(2e6 Delta), Delta = 1..60; every
     condition is monotone in eps, so it then holds for all 0 < eps <= eps_A.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import itertools
import random
from fractions import Fraction as Fr

import sympy as sp

random.seed(1)
ok = True


def report(name, cond):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name)


si, sj, sk, B, hi, hj, hk, x = sp.symbols("s_i s_j s_k B h_i h_j h_k x", real=True)
for sigma in (1, -1):
    rows = [c for c in itertools.product([1, -1], repeat=3) if c[0] * c[1] * c[2] == sigma]
    s = (si, sj, sk)
    # original system for the four clauses of one equation, weights b_c = a_c / x
    bvals = {c: B + c[0] * hi + c[1] * hj + c[2] * hk for c in rows}
    Kc = {c: sp.Rational(1, 8) * sp.Mul(*[(1 - c[l] * s[l]) for l in range(3)]) for c in rows}
    # ds_i/dt = - d/ds_i sum_c a_c K_c^2 ; ds/dx = (8/x) ds/dt ; a_c = x b_c
    dsdx = sp.expand(sum(-(8 / x) * x * bvals[c] * sp.diff(Kc[c] ** 2, si) for c in rows))
    # db_c/dx = b_c (8 K_c - 1)/x  ->  x dh_i/dx = <b c_i (8K-1)>,  x dB/dx = <b (8K-1)>
    xdh = sp.expand(sum(bvals[c] * c[0] * (8 * Kc[c] - 1) for c in rows) / 4)
    xdB = sp.expand(sum(bvals[c] * (8 * Kc[c] - 1) for c in rows) / 4)
    Pi = (1 + sj ** 2) * (1 + sk ** 2)
    f = ((Pi - 1) * (hi - si * B) - 2 * sigma * sj * (1 + sk ** 2) * hk - 2 * sigma * sk * (1 + sj ** 2) * hj
         + 4 * sigma * sj * sk * B + 2 * si * sj * (1 + sk ** 2) * hj + 2 * si * sk * (1 + sj ** 2) * hk
         - 4 * sigma * si * sj * sk * hi)
    g = (-sigma * (sj * hk + sk * hj) + sigma * B * sj * sk + si * (sj * hj + sk * hk)
         - sigma * si * sj * sk * hi)
    beta = (-si * hi - sj * hj - sk * hk + sigma * (sj * sk * hi + si * sj * hk + si * sk * hj)
            - sigma * si * sj * sk * B)
    report(f"[E1] sigma={sigma:+d}: ds_i/dx from the original system = h_i - B s_i + f",
           sp.expand(dsdx - (hi - B * si + f)) == 0)
    report(f"[E1] sigma={sigma:+d}: x dh_i/dx = -B s_i + g", sp.expand(xdh - (-B * si + g)) == 0)
    report(f"[E1] sigma={sigma:+d}: x dB/dx = beta", sp.expand(xdB - beta) == 0)
    # [E2] quadratic parts: substitute s -> t s, h -> t h, B fixed; coefficient of t^2
    t = sp.symbols("t")
    sub = {si: t * si, sj: t * sj, sk: t * sk, hi: t * hi, hj: t * hj, hk: t * hk}
    f2 = sp.expand(f.subs(sub, simultaneous=True)).coeff(t, 2)
    g2 = sp.expand(g.subs(sub, simultaneous=True)).coeff(t, 2)
    f1 = sp.expand(f.subs(sub, simultaneous=True)).coeff(t, 1)
    g1 = sp.expand(g.subs(sub, simultaneous=True)).coeff(t, 1)
    report(f"[E2] sigma={sigma:+d}: f, g have no linear part; quadratic parts as stated",
           f1 == 0 and g1 == 0
           and sp.expand(f2 - sigma * (4 * sj * sk * B - 2 * sj * hk - 2 * sk * hj)) == 0
           and sp.expand(g2 - sigma * (B * sj * sk - sj * hk - sk * hj)) == 0)
    # [E3]
    e3 = sp.expand(f + 2 * sigma * (sj * hk + sk * hj))
    fe3 = sp.lambdify((si, sj, sk, B, hi, hj, hk), e3, "math")
    worst = 0.0
    for _ in range(40000):
        u = 10 ** random.uniform(-7, -3)
        eta = 10 ** random.uniform(-7, -3)
        a = [random.choice([-1, 1]) * u * random.choice([1, random.random()]) for _ in range(3)]
        hh = [random.choice([-1, 1]) * eta * random.choice([1, random.random()]) for _ in range(3)]
        Bv = random.uniform(0.0, 1.1)
        worst = max(worst, abs(fe3(*a, Bv, *hh)) / (4.5 * u * u))
    report(f"[E3] sigma={sigma:+d}: sampled |f + 2 sigma(s_j h_k + s_k h_j)| / (4.5 u^2) <= {worst:.3f} <= 1", worst <= 1)

u = eta = Fr(1, 1000)
Bm = Fr(11, 10)
# term-by-term majorant of f + 2 sigma (s_j h_k + s_k h_j):
# (Pi-1)(h_i - s_i B): (2u^2+u^4)(eta + u Bm); -2 sigma s_j s_k^2 h_k, -2 sigma s_k s_j^2 h_j: 4 u^3 eta;
# 4 sigma s_j s_k B: 4 u^2 Bm; 2 s_i s_j (1+s_k^2) h_j + 2 s_i s_k (1+s_j^2) h_k: 4 u^2 (1+u^2) eta;
# -4 sigma s_i s_j s_k h_i: 4 u^3 eta.
maj = (2 * u ** 2 + u ** 4) * (eta + u * Bm) + 4 * u ** 3 * eta + 4 * u ** 2 * Bm + 4 * u ** 2 * (1 + u ** 2) * eta + 4 * u ** 3 * eta
report("[E3] exact majorant at u = eta = 1/1000 (the ratio majorant/u^2 is increasing in u, eta): <= 4.5 u^2",
       maj <= Fr(45, 10) * u ** 2)

# [E4] derived equations, one variable i in r equations with generic data
r = 3
xs = sp.symbols("x", positive=True)
S = sp.Function("s")(xs)
Hs = [sp.Function(f"h{e}")(xs) for e in range(r)]
Bs = [sp.Function(f"B{e}")(xs) for e in range(r)]
fs = [sp.Function(f"f{e}")(xs) for e in range(r)]
gs = [sp.Function(f"g{e}")(xs) for e in range(r)]
eqs = {sp.Derivative(S, xs): sum(Hs[e] - Bs[e] * S + fs[e] for e in range(r))}
for e in range(r):
    eqs[sp.Derivative(Hs[e], xs)] = (-Bs[e] * S + gs[e]) / xs
H = sum(Hs)
Rr = sum(Bs)
F = sum(fs)
G = sum(gs)
D = S - xs * H
q = xs * S
Q = (1 + 2 / xs) ** 2 * q
dD = sp.diff(D, xs).subs(eqs)
dq = sp.diff(q, xs).subs(eqs)
dQ = sp.diff(Q, xs).subs(eqs)
report("[E4] D' = sum_e (f - g)", sp.simplify(dD - (F - G)) == 0)
report("[E4] q' = -(R - 2/x) q - D + x F", sp.simplify(dq - (-(Rr - 2 / xs) * q - D + xs * F)) == 0)
report("[E4] Q' = -(R - 2/(x+2)) Q - (1+2/x)^2 D + (1+2/x)^2 x F",
       sp.simplify(dQ - (-(Rr - 2 / (xs + 2)) * Q - (1 + 2 / xs) ** 2 * D + (1 + 2 / xs) ** 2 * xs * F)) == 0)

# [E5]
rr = sp.symbols("r", positive=True)
psi = sp.Function("psi")(xs)
rule = {sp.Derivative(psi, xs): -rr * psi - 1 / xs ** 2}
phi = xs * psi
hb = (psi - 1 / xs) / rr
report("[E5] phi' = r(hbar - phi)", sp.simplify(sp.diff(phi, xs).subs(rule) - rr * (hb - phi)) == 0)
report("[E5] hbar' = -phi/x", sp.simplify(sp.diff(hb, xs).subs(rule) + phi / xs) == 0)
report("[E5] (phi - r x hbar)' = 0", sp.simplify(sp.diff(phi - rr * xs * hb, xs).subs(rule)) == 0)
chi, gam, u1, u2 = [sp.Function(n)(xs) for n in ("chi", "gamma", "u1", "u2")]
delta = chi - xs * gam
sysrule = {sp.Derivative(chi, xs): gam - rr * chi + u1, sp.Derivative(gam, xs): (-rr * chi + u2) / xs}
report("[E5] delta = chi - x gamma: delta' = u1 - u2",
       sp.simplify(sp.diff(delta, xs).subs(sysrule) - (u1 - u2)) == 0)
report("[E5] chi' = -(r - 1/x) chi - delta/x + u1",
       sp.simplify((gam - rr * chi + u1) - (-(rr - 1 / xs) * chi - delta / xs + u1)) == 0)

# [E6] constants of Theorem A
for Delta in list(range(1, 61)):
    eps = Fr(1, 2 * 10 ** 6 * Delta)
    Qh, eta0, beta0 = 140 * eps, 160 * eps, 70000 * eps ** 2
    gamma = Fr(21, 10) * Qh * eta0 * Delta / eps            # = 47040 Delta eps
    c = []
    c.append(gamma == 47040 * Delta * eps and gamma < Fr(1, 40))
    c.append(Qh <= Fr(1, 1000) and eta0 <= Fr(1, 1000) and 1 + beta0 <= Fr(11, 10) and beta0 <= Fr(1, 100))
    # (C4) |B - 1| <= (3.01 Qh eta0 + 1.1 Qh^3)/(1 - gamma) < beta0
    c.append((Fr(301, 100) * Qh * eta0 + Fr(11, 10) * Qh ** 3) / (1 - gamma) < beta0)
    # (C3) |h| <= (1.1 + 2.01 eta0 + 1.1 Qh) Qh/(1 - gamma) < eta0
    c.append(Fr(11, 10) + Fr(201, 100) * eta0 + Fr(11, 10) * Qh <= Fr(111, 100)
             and Fr(111, 100) * Qh / (1 - gamma) < eta0)
    # (C2) |D| <= eps x^gamma + 3.4 Delta Qh^2/(1 - 2 gamma) < 2 eps x^gamma
    c.append(Fr(34, 10) * Delta * Qh ** 2 / (1 - 2 * gamma) < eps)
    # (C1) -kappa + 18/140 + 9 (4.1 eta0 + 4.5 Qh) r < 0 with kappa >= (1 - beta0) r - 2/3, all r = 1..Delta
    c.append(all(-(1 - beta0) * rr_ + Fr(2, 3) + Fr(18, 140) + 9 * (Fr(41, 10) * eta0 + Fr(45, 10) * Qh) * rr_ < 0
                 for rr_ in range(1, Delta + 1)))
    # asymmetric part: |x a'| <= [2 beta0 Qh + 2 (2.01 Qh eta0 + 1.1 Qh^2)] x^{gamma-1}; integral bound
    c.append((2 * beta0 * Qh + 2 * (Fr(201, 100) * Qh * eta0 + Fr(11, 10) * Qh ** 2)) <= 133200 * eps ** 2
             and Fr(133200) / (1 - gamma) <= 137000)
    # weights: |b_c - 1| <= beta0 + 3 eta0 <= 481 eps
    c.append(beta0 + 3 * eta0 <= 481 * eps)
    if Delta in (1, 2, 3, 10, 60) or not all(c):
        report(f"[E6] constants of Theorem A, Delta = {Delta} (gamma = {float(gamma):.5f})", all(c))
    else:
        ok &= all(c)
print("ALL PASS" if ok else "SOME FAIL")

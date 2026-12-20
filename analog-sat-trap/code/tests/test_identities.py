#!/usr/bin/env python3
"""Exact checks of the algebra used in the addendum (sympy / Fractions).

[A] Lemma (centre of a k-CNF): grad V_1(0) = -2 kappa^2 C^T 1 and
    Hess V_1(0) = 2 kappa^2 (2 C^T C - Lambda), for random k-CNF formulas (k = 2,3,4);
    for CNF-encoded k-XORSAT (k = 3,4): C^T 1 = 0 and 2 C^T C - Lambda = Lambda.
[B] Lemma (exact equations of one parity equation, both parities): the formulas for
    <b (c_i - s_i) P^2>, <b c_i (8K - 1)>, <b (8K - 1)> in terms of B, h_i, h_j, h_k.
[C] The polynomial bounds |f| <= 4.1 u eta + 4.5 u^2, |g| <= 2.01 u eta + 1.1 u^2,
    |f - g| <= 2.1 u eta + 3.4 u^2, |f - g + sigma(s_j h_k + s_k h_j)| <= 3.5 u^2 + 3 u^2 eta... (see text),
    |B'| x <= 3.01 u eta + 1.1 u^3, by exact evaluation of the term-by-term majorants
    at u = eta = 1/1000 and by random sampling.
[D] The numerical constants of the explicit theorem for 3-XORSAT.
Note (merge of 17 Dec 2026): the "addendum" is now Sections 5-7 of main.tex.  Its Theorems A, B, C
are Theorems 1.3, 7.1, 1.4 of main.tex; its Lemmas 2.1, 2.2, 2.3 are Lemmas 5.1, 5.2, 5.3; its
Proposition 3.1 is Proposition 5.4; its Section 4 (Lemmas 4.1, 4.2) is Section 6 (Lemmas 6.1, 6.2);
its Propositions 5.1, 5.2, 6.2 and Lemma 6.1 are Propositions 7.2, 7.3, 7.5 and Lemma 7.4.
"""
import itertools
import random
from fractions import Fraction as Fr

import sympy as sp

random.seed(0)
ok = True


def report(name, cond):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name)


# ---------------------------------------------------------------- [A]
def random_cnf(k, N, M):
    return [[(v, random.choice([-1, 1])) for v in random.sample(range(N), k)] for _ in range(M)]


def xor_cnf(vars_, parity):
    out = []
    for bits in itertools.product([0, 1], repeat=len(vars_)):
        if sum(bits) % 2 != parity:
            out.append([(v, +1 if b == 0 else -1) for v, b in zip(vars_, bits)])
    return out


def centre_data(clauses, N, k):
    s = sp.symbols(f"s0:{N}")
    kappa = sp.Rational(1, 2 ** k)
    V1 = sum((kappa * sp.Mul(*[(1 - sg * s[v]) for v, sg in c])) ** 2 for c in clauses)
    zero = {x: 0 for x in s}
    grad = sp.Matrix([sp.diff(V1, x).subs(zero) for x in s])
    hess = sp.hessian(V1, s).subs(zero)
    C = sp.zeros(len(clauses), N)
    for m, c in enumerate(clauses):
        for v, sg in c:
            C[m, v] = sg
    Lam = sp.diag(*[sum(abs(C[m, i]) for m in range(len(clauses))) for i in range(N)])
    L = 2 * C.T * C - Lam
    return kappa, grad, hess, C, Lam, L


for k, N, M in ((2, 4, 6), (3, 5, 9), (3, 6, 14), (4, 6, 8)):
    cl = random_cnf(k, N, M)
    kappa, grad, hess, C, Lam, L = centre_data(cl, N, k)
    report(f"[A] random {k}-CNF (N={N}, M={M}): gradient and Hessian of V_1 at the centre",
           grad == -2 * kappa ** 2 * C.T * sp.ones(M, 1) and hess == 2 * kappa ** 2 * L)

for k, eqs, N in ((3, [((0, 1, 2), 1), ((2, 3, 4), 0), ((0, 3, 5), 1), ((0, 1, 5), 0)], 6),
                  (4, [((0, 1, 2, 3), 1), ((2, 3, 4, 5), 0), ((0, 1, 4, 5), 1)], 6)):
    cl = [c for vs, par in eqs for c in xor_cnf(vs, par)]
    kappa, grad, hess, C, Lam, L = centre_data(cl, N, k)
    report(f"[A] {k}-XORSAT system in CNF: C^T 1 = 0, 2 C^T C - Lambda = Lambda, Hessian = 2 kappa^2 Lambda",
           C.T * sp.ones(len(cl), 1) == sp.zeros(N, 1) and L == Lam and hess == 2 * kappa ** 2 * Lam)

# 2-XORSAT / not-all-equal pairs: the centre is NOT a local minimum
cl = [[(0, 1), (1, 1)], [(0, -1), (1, -1)]]
kappa, grad, hess, C, Lam, L = centre_data(cl, 2, 2)
report("[A] x xor y = 1 (k = 2): C^T 1 = 0 but L has the eigenvalue -2",
       grad == sp.zeros(2, 1) and sorted(L.eigenvals().keys()) == [-2, 6])
cl = [[(0, 1), (1, 1), (2, 1)], [(0, -1), (1, -1), (2, -1)]]
kappa, grad, hess, C, Lam, L = centre_data(cl, 3, 3)
report("[A] NAE(x,y,z) as two 3-clauses: C^T 1 = 0 but L has the eigenvalue -2",
       grad == sp.zeros(3, 1) and sorted(L.eigenvals().keys()) == [-2, 10])

# ---------------------------------------------------------------- [B]
si, sj, sk, B, hi, hj, hk = sp.symbols("s_i s_j s_k B h_i h_j h_k")
for sigma in (1, -1):
    rows = [c for c in itertools.product([1, -1], repeat=3) if c[0] * c[1] * c[2] == sigma]
    # b_c from (B, h): b_c = B + sum_l c_l h_l (orthonormal expansion, <c_l c_m> = delta)
    b = {c: B + c[0] * hi + c[1] * hj + c[2] * hk for c in rows}
    av = lambda f: sp.expand(sum(f(c) for c in rows) / 4)
    P = lambda c: (1 - c[1] * sj) * (1 - c[2] * sk)
    K8 = lambda c: (1 - c[0] * si) * P(c)
    lhs_s = av(lambda c: b[c] * (c[0] - si) * P(c) ** 2)
    lhs_h = av(lambda c: b[c] * c[0] * (K8(c) - 1))
    lhs_B = av(lambda c: b[c] * (K8(c) - 1))
    Pi = (1 + sj ** 2) * (1 + sk ** 2)
    f = ((Pi - 1) * (hi - si * B) - 2 * sigma * sj * (1 + sk ** 2) * hk - 2 * sigma * sk * (1 + sj ** 2) * hj
         + 4 * sigma * sj * sk * B + 2 * si * sj * (1 + sk ** 2) * hj + 2 * si * sk * (1 + sj ** 2) * hk
         - 4 * sigma * si * sj * sk * hi)
    g = (-sigma * (sj * hk + sk * hj) + sigma * B * sj * sk + si * (sj * hj + sk * hk)
         - sigma * si * sj * sk * hi)
    Bp = (-si * hi - sj * hj - sk * hk + sigma * (sj * sk * hi + si * sj * hk + si * sk * hj)
          - sigma * si * sj * sk * B)
    report(f"[B] sigma = {sigma:+d}: <b>=B, <b c_l>=h_l", av(lambda c: b[c]) == B and av(lambda c: b[c] * c[1]) == hj)
    report(f"[B] sigma = {sigma:+d}: <b (c_i - s_i) P^2> = h_i - B s_i + f", sp.expand(lhs_s - (hi - B * si + f)) == 0)
    report(f"[B] sigma = {sigma:+d}: <b c_i (8K - 1)> = -B s_i + g", sp.expand(lhs_h - (-B * si + g)) == 0)
    report(f"[B] sigma = {sigma:+d}: <b (8K - 1)> = formula for x B'", sp.expand(lhs_B - Bp) == 0)
    fg = sp.expand(f - g + sigma * (sj * hk + sk * hj))
    # ---------------------------------------------------------------- [C]
    ff, gg, bb, fgf = (sp.lambdify((si, sj, sk, B, hi, hj, hk), e, "math") for e in (f, g, Bp, fg))
    fmg = sp.lambdify((si, sj, sk, B, hi, hj, hk), sp.expand(f - g), "math")
    worst = [0.0] * 5
    for _ in range(40000):
        u = 10 ** random.uniform(-6, -3)
        eta = 10 ** random.uniform(-6, -3)
        a = [random.choice([-1, 1]) * u * random.choice([1, random.random()]) for _ in range(3)]
        Bv = random.uniform(0.9, 1.1)
        h = [random.choice([-1, 1]) * eta * random.choice([1, random.random()]) for _ in range(3)]
        args = (*a, Bv, *h)
        worst[0] = max(worst[0], abs(ff(*args)) / (4.1 * u * eta + 4.5 * u * u))
        worst[1] = max(worst[1], abs(gg(*args)) / (2.01 * u * eta + 1.1 * u * u))
        worst[2] = max(worst[2], abs(fmg(*args)) / (2.1 * u * eta + 3.4 * u * u))
        worst[3] = max(worst[3], abs(bb(*args)) / (3.01 * u * eta + 1.1 * u ** 3))
        worst[4] = max(worst[4], abs(fgf(*args)) / (3.5 * u * u))
    report(f"[C] sigma = {sigma:+d}: sampled ratios |f|,|g|,|f-g|,|xB'|,|f-g+sigma(..)| to their bounds "
           f"= {', '.join(f'{w:.3f}' for w in worst)} (all <= 1)", max(worst) <= 1)

u = eta = Fr(1, 1000)
Bmax = Fr(11, 10)
report("[C] majorant of |f|: u eta [4(1+u^2) + 2u + u^3 + 4u(1+u^2) + 4u^2] + u^2 Bmax [4 + 2u + u^3] <= 4.1 u eta + 4.5 u^2",
       4 * (1 + u ** 2) + 2 * u + u ** 3 + 4 * u * (1 + u ** 2) + 4 * u ** 2 <= Fr(41, 10)
       and Bmax * (4 + 2 * u + u ** 3) <= Fr(45, 10))
report("[C] majorant of |g|: u eta [2 + 2u + u^2] + Bmax u^2 <= 2.01 u eta + 1.1 u^2",
       2 + 2 * u + u ** 2 <= Fr(201, 100))
report("[C] majorant of |f-g|: u eta [2(1+2u^2) + 2u + u^3 + 2u(1+2u^2) + 3u^2] + u^2 Bmax [3 + 2u + u^3] <= 2.1 u eta + 3.4 u^2",
       2 * (1 + 2 * u ** 2) + 2 * u + u ** 3 + 2 * u * (1 + 2 * u ** 2) + 3 * u ** 2 <= Fr(21, 10)
       and Bmax * (3 + 2 * u + u ** 3) <= Fr(34, 10))
report("[C] majorant of |f-g+sigma(s_j h_k+s_k h_j)|: eta [(2u^2+u^4) + 4u^3 + 2u^2(1+2u^2) + 3u^3] + u^2 Bmax[3+2u+u^3] <= 3.5 u^2 (eta <= u... uses eta <= 1/1000)",
       eta * ((2 + u ** 2) + 4 * u + 2 * (1 + 2 * u ** 2) + 3 * u) + Bmax * (3 + 2 * u + u ** 3) <= Fr(35, 10))
report("[C] majorant of x|B'|: u eta [3 + 3u] + Bmax u^3 <= 3.01 u eta + 1.1 u^3", 3 + 3 * u <= Fr(301, 100))

# ---------------------------------------------------------------- [D]
for Delta in (1, 2, 3, 7, 50):
    eps = Fr(1, 2 * 10 ** 6 * Delta)
    Qh = 140 * eps
    eta0 = 160 * eps
    gamma = 294 * Delta * eta0
    cond = []
    cond.append(gamma == 47040 * Delta * eps and gamma <= Fr(1, 40))
    cond.append(Qh <= Fr(1, 1000) and eta0 <= Fr(1, 1000))                      # u, eta small
    cond.append(Fr(41, 10) * eta0 + Fr(45, 10) * Qh <= Fr(86, 10000))            # 0.0086
    # Q: for every degree r >= 1:  9 + (9/(0.23 r)) (2 + 0.0086 r 140) < 140
    cond.append(all(9 + Fr(900, 23 * r) * (2 + Fr(86, 10000) * r * 140) < 140 for r in range(1, Delta + 1)))
    cond.append(all(Fr(9, 10) * r - Fr(2, 3) >= Fr(23, 100) * r for r in range(1, 200)))
    # D: eps + eps (x^gamma - 1) + 3.4*140^2 Delta eps^2/(1-2 gamma) < 2 eps x^gamma
    cond.append(Fr(34, 10) * 140 ** 2 == 66640 and 66640 * Delta * eps / (1 - 2 * gamma) < 1)
    cond.append(Fr(21, 10) * 140 == 294)
    # h: 1.11 * 140 eps / (1 - gamma) < 160 eps
    cond.append(Fr(111, 100) * 140 / (1 - gamma) < 160)
    cond.append(Fr(11, 10) + Fr(201, 100) * eta0 + Fr(11, 10) * Qh <= Fr(111, 100))
    # B: (3.01*140*160 eps^2 + 1.1 (140 eps)^3)/(1-gamma) < 70000 eps^2 < 1/10
    cond.append((Fr(301, 100) * 140 * 160 * eps ** 2 + Fr(11, 10) * (140 * eps) ** 3) / (1 - gamma) < 70000 * eps ** 2 < Fr(1, 10))
    report(f"[D] constants of the explicit 3-XORSAT theorem, Delta = {Delta}", all(cond))

print("ALL PASS" if ok else "SOME FAIL")

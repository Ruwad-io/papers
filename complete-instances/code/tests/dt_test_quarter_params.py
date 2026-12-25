"""Last-round checks: parameters of Theorem quarter(b) with the extra condition N^beta > 64 u^2,
exponent arithmetic of Theorem main(c), and the numerical inequalities of Remark quant.
Standard library only (exact integer / Fraction arithmetic where possible)."""
import math
from fractions import Fraction
from math import comb
OK = True
def check(name, cond, info=""):
    global OK
    print(("PASS " if cond else "FAIL ") + name + ((" : " + info) if info else ""))
    OK = OK and cond

def gt_pow(N, frac, rhs):
    """N^(a/b) > rhs  <=>  N^a > rhs^b  (integers)"""
    return N ** frac.numerator > rhs ** frac.denominator

# Q1: least t; all conclusions
bad = 0; rows = []
for mu in range(2, 9):
    u = 2 ** mu; d = 4 * u
    for gamma in (Fraction(1, 2), Fraction(2, 3), Fraction(9, 10)):
        for beta in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 10)):
            t = 1
            while True:
                N = 64 * d * u * 2 ** t
                c1 = 2 ** (t - 1) >= 2 * d + 1
                c2 = gt_pow(N, 1 - gamma, 16 * d)
                c3 = gt_pow(N, beta, 64 * u * u)
                if c1 and c2 and c3:
                    break
                t += 1
            N = 64 * d * u * 2 ** t
            R = 16 * u * (2 ** t - 1)
            q = N // 4; q0 = 16 * d * u
            assert N == 256 * u * u * 2 ** t and d * R == q - q0 and q0 == 64 * u * u
            # excess of log2 Z: R(d+1/2) - q = 8u(2^t - 1 - 2d) >= 8u 2^(t-1) = N/(16d) > N^gamma
            excess2 = 2 * R * d + R - 2 * q          # twice the excess
            if excess2 != 16 * u * (2 ** t - 1 - 2 * d): bad += 1
            if excess2 < 16 * u * 2 ** (t - 1): bad += 1
            if 8 * u * 2 ** (t - 1) * 16 * d != N: bad += 1
            if not gt_pow(N, 1 - gamma, 16 * d): bad += 1         # N/(16d) > N^gamma
            # free subcube of size q - q0 > N/4 - N^beta
            if not gt_pow(N, beta, q0): bad += 1
            # every free set <= dR + M < N/4 (M <= u)
            if not d * R + u < q: bad += 1
            # monotonicity in t of the three conditions (next 3 values)
            for t2 in range(t + 1, t + 4):
                N2 = 64 * d * u * 2 ** t2
                if not (2 ** (t2 - 1) >= 2 * d + 1 and gt_pow(N2, 1 - gamma, 16 * d) and gt_pow(N2, beta, 64 * u * u)):
                    bad += 1
            # size bound: 2^t <= 2 max(16u+2, (64u)^(1/(1-gamma)), (64u^2)^(1/beta))
            bound = 2 * max(16 * u + 2, (64 * u) ** (1 / float(1 - gamma)), (64 * u * u) ** (1 / float(beta)))
            if 2 ** t > bound * (1 + 1e-9): bad += 1
            rows.append((u, str(gamma), str(beta), t))
check("Q1 parameters of Theorem quarter(b) with N^beta > 64u^2 (%d cases)" % len(rows), bad == 0,
      "sample (u,gamma,beta,t): %s" % rows[:4])

# Q2: Theorem main(c): gamma = (sigma-eps)/(1-eta) in (0,sigma) iff eta < eps/sigma; exponent (sigma-eps)/gamma = 1-eta
bad = 0
for sig in (0.5, 0.726, 0.9183, 0.9224, 0.93, 1.0):
    for i in range(1, 50):
        eps = sig * i / 50
        for jx in range(1, 50):
            eta = (eps / sig) * jx / 50
            gam = (sig - eps) / (1 - eta)
            if not (0 < gam < sig): bad += 1
            if abs((sig - eps) / gam - (1 - eta)) > 1e-12: bad += 1
        # eta = eps admissible iff sigma < 1
        if sig < 1 and not ((sig - eps) / (1 - eps) < sig): bad += 1
check("Q2 exponent arithmetic of Theorem main(c)", bad == 0)

# Q3: Remark quant
b = math.log2(3) - 2 / 3
H = lambda x: -x * math.log2(x) - (1 - x) * math.log2(1 - x)
bad = 0
for d in range(12, 3000):
    j = d // 3
    if comb(d, j) * (d + 1) < 2 ** (d * H(j / d)) * (1 - 1e-9) if d < 900 else False: bad += 1
    if d * H(j / d) < b * d - 2: bad += 1
for X in range(36, 5000):
    if (X // 3) // 6 != X // 18 or X // 18 < X / 36: bad += 1
check("Q3a binom(d,floor(d/3)) >= 2^(dH)/(d+1) (d<900), dH(j/d) >= bd-2 (12<=d<3000), floor identities", bad == 0)
eps0 = 380.0 ** -4
def lhs_log2(k):
    d = k - 6
    return math.log2(eps0 / (576 * (d + 1))) + b * d - math.sqrt(16 * d / 3)
k0 = None
for k in range(20, 200000):
    if lhs_log2(k) >= b * k - 3 * math.sqrt(k):
        if k0 is None: k0 = k
    else:
        k0 = None
check("Q3b eps0/(576(d+1)) 2^(bd-sqrt(16d/3)) >= 2^(bk-3 sqrt k) for all k0 <= k < 200000", k0 is not None, "k0 = %s" % k0)
print("ALL PASS" if OK else "SOME FAILED")

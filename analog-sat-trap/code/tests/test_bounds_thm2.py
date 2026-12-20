#!/usr/bin/env python3
"""Lemma 4.1 (absolute bounds on f_i, g_i, B') and the face inequality of the
proof of Theorem 1.2, at random rational points.  Exact arithmetic.
Usage (from the paper folder): python3 tests/test_bounds_thm2.py"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # so that 'common' is found from any directory
import random
from fractions import Fraction as Fr
from common import fgB

random.seed(3620)
ok = True


def line(name, bad, n):
    global ok
    ok &= bad == 0
    print("%s  %-70s (%d points, %d violations)" % ("PASS" if bad == 0 else "FAIL", name, n, bad))


def sym(bound):
    """Random rational in [-bound, bound], often at an endpoint."""
    r = random.random()
    if r < 0.3:
        return bound * random.choice([-1, 1])
    return bound * Fr(random.randint(-10 ** 6, 10 ** 6), 10 ** 6)


# Lemma 4.1: if |y_i| <= u <= 1/100 and |H_i| <= delta and B > 0 then
#   |f_i| <= 4.1 u delta + 4.1 B u^2,  |g_i| <= 2.1 u delta + 3.1 B u^2,
#   |B'| <= v (3.1 u delta + B u^3).
N = 20000
bad = 0
for _ in range(N):
    v = Fr(random.randint(1, 10 ** 6), 10 ** 6)
    u = Fr(random.randint(1, 10 ** 6), 10 ** 8)              # u in (0, 1/100]
    delta = Fr(random.randint(0, 10 ** 6), 10 ** 6) * random.choice([Fr(1, 1000), Fr(1, 10), Fr(1), Fr(5)])
    B = Fr(random.randint(1, 10 ** 6), 10 ** 5)              # B in (0, 10]
    y = [sym(u) for _ in range(3)]
    H = [sym(delta) for _ in range(3)]
    # recover (q, d) with y = v q and H = v (d + y)
    q = [y[i] / v for i in range(3)]
    d = [H[i] / v - y[i] for i in range(3)]
    f, g, Bp = fgB(v, q, d, B)
    bf = Fr(41, 10) * u * delta + Fr(41, 10) * B * u * u
    bg = Fr(21, 10) * u * delta + Fr(31, 10) * B * u * u
    bB = v * (Fr(31, 10) * u * delta + B * u ** 3)
    bad += not (all(abs(t) <= bf for t in f) and all(abs(t) <= bg for t in g) and abs(Bp) <= bB)
line("Lemma 4.1: absolute bounds on f_i, g_i, B'", bad, N)

# Region of the proof of Theorem 1.2: |Q_i| <= 100 rho, |d_i| <= 2 rho, 9/10 <= B <= 11/10,
# Q_i = (1+2v)^2 q_i.  On the face Q_i = +100 rho the derivative Q_i' must be negative,
# on Q_i = -100 rho positive.  Q_i' = (2v/(1+2v) - B) Q_i + (1+2v)^2 (d_i - f_i/v).
rho = Fr(1, 10 ** 6)
M = 20000
bad_f = bad_face = 0
for _ in range(M):
    v = Fr(random.randint(1, 10 ** 6), 10 ** 6)
    w = (1 + 2 * v) ** 2
    Q = [sym(100 * rho) for _ in range(3)]
    i = random.randrange(3)
    sign = random.choice([-1, 1])
    Q[i] = sign * 100 * rho
    q = [t / w for t in Q]
    d = [sym(2 * rho) for _ in range(3)]
    B = Fr(9, 10) + Fr(random.randint(0, 10 ** 6), 10 ** 6) * Fr(2, 10)
    f, g, Bp = fgB(v, q, d, B)
    bad_f += not (all(abs(t) <= 86920 * rho ** 2 * v ** 2 for t in f)
                  and all(abs(t) <= 55520 * rho ** 2 * v ** 2 for t in g)
                  and abs(Bp) <= 31622 * rho ** 2 * v ** 3)
    Qp = (2 * v / (1 + 2 * v) - B) * Q[i] + w * (d[i] - f[i] / v)
    bad_face += not (sign * Qp < 0)
line("region R: |f|<=86920 rho^2 v^2, |g|<=55520 rho^2 v^2, |B'|<=31622 rho^2 v^3", bad_f, M)
line("faces Q_i = +-100 rho: Q_i' points strictly inward", bad_face, M)

# Theorem 1.2(b): on the face Q_i = 0 of the region
#   0 <= Q_i <= 100 rho, 3rho/16 <= d_i <= 2 rho, 9/10 <= B <= 11/10
# the derivative Q_i' = (1+2v)^2 (d_i - f_i/v) must be positive.
bad_b = 0
for _ in range(M):
    v = Fr(random.randint(1, 10 ** 6), 10 ** 6)
    w = (1 + 2 * v) ** 2
    Q = [100 * rho * Fr(random.randint(0, 10 ** 6), 10 ** 6) for _ in range(3)]
    i = random.randrange(3)
    Q[i] = Fr(0)
    q = [t / w for t in Q]
    d = [Fr(3, 16) * rho + (2 - Fr(3, 16)) * rho * random.choice([Fr(0), Fr(1), Fr(random.randint(0, 10 ** 6), 10 ** 6)])
         for _ in range(3)]
    B = Fr(9, 10) + Fr(random.randint(0, 10 ** 6), 10 ** 6) * Fr(2, 10)
    f, g, Bp = fgB(v, q, d, B)
    Qp = (2 * v / (1 + 2 * v) - B) * Q[i] + w * (d[i] - f[i] / v)
    bad_b += not (Qp >= rho / 10)
line("Thm 1.2(b): on the face Q_i = 0 with d_i >= 3 rho/16, Q_i' >= rho/10", bad_b, M)

print("ALL PASS" if ok else "SOME FAIL")
sys.exit(0 if ok else 1)

#!/usr/bin/env python3
"""Lemma 3.1, Lemma 3.2 and Proposition 3.3 at random rational points of the
polyhedron  0<v<=1, 0<=q_i<=2eps, 5eps/4-W<=d_i<=7eps/4+W, 7/2-W<=B<=9/2+W,
W = Delta(1-v), eps = 1/64, Delta = 75 eps^2.  Exact arithmetic.
Points are drawn on a grid that includes faces, edges and vertices.
Usage (from the paper folder): python3 tests/test_bounds_thm1.py"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # so that 'common' is found from any directory
import random
from fractions import Fraction as Fr
from common import C, EPS, DELTA, fgB, field_new

random.seed(3610)
ok = True
GRID = [Fr(0), Fr(1, 7), Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(6, 7), Fr(1)]


def unit():
    """A number in [0,1]: a grid value (often an endpoint) or a random rational."""
    r = random.random()
    if r < 0.25:
        return Fr(random.choice([0, 1]))
    if r < 0.5:
        return random.choice(GRID)
    return Fr(random.randint(0, 10 ** 6), 10 ** 6)


def point(fix=None):
    """Random point of the polyhedron in box coordinates u_0..u_7; fix = {index: value}."""
    u = [unit() for _ in range(8)]
    if u[0] == 0:
        u[0] = Fr(random.randint(1, 10 ** 6), 10 ** 6)      # v > 0
    if fix:
        for j, val in fix.items():
            u[j] = Fr(val)
    v = u[0]
    W = DELTA * (1 - v)
    q = [2 * EPS * u[1 + i] for i in range(3)]
    d = [Fr(5, 4) * EPS - W + (EPS / 2 + 2 * W) * u[4 + i] for i in range(3)]
    B = Fr(7, 2) - W + (1 + 2 * W) * u[7]
    return v, q, d, B


def line(name, bad, n):
    global ok
    ok &= bad == 0
    print("%s  %-66s (%d points, %d violations)" % ("PASS" if bad == 0 else "FAIL", name, n, bad))


N = 20000
bad31 = bad32 = 0
for _ in range(N):
    v, q, d, B = point()
    y = [v * t for t in q]
    H = [v * (d[i] + y[i]) for i in range(3)]
    b = [B - sum(c[i] * H[i] for i in range(3)) for c in C]
    bad31 += not (all(0 <= t <= 2 * EPS * v for t in y) and all(0 <= t <= 5 * EPS * v for t in H)
                  and Fr(348, 100) < B < Fr(452, 100) and all(t > 3 for t in b))
    f, g, Bp = fgB(v, q, d, B)
    lo, hi = -42 * (EPS * v) ** 2, 74 * (EPS * v) ** 2
    bad32 += not (all(lo <= t <= hi for t in f) and all(lo <= t <= hi for t in g)
                  and abs(Bp) <= 32 * EPS ** 2 * v ** 3)
line("Lemma 3.1: 0<=y<=2 eps v, 0<=H<=5 eps v, 3.48<B<4.52, b_c>3", bad31, N)
line("Lemma 3.2: -42(eps v)^2 <= f_i, g_i <= 74(eps v)^2, |B'|<=32 eps^2 v^3", bad32, N)

# Proposition 3.3: derivative of each face function on its face (v > 0)
M = 4000
for i in range(3):
    b0 = b1 = b2 = b3 = 0
    for _ in range(M):
        v, q, d, B = point({1 + i: 0})                  # q_i = 0
        _, qp, _, _ = field_new(v, q, d, B)
        b0 += not qp[i] >= 5 * EPS / 64
        v, q, d, B = point({1 + i: 1})                  # q_i = 2 eps
        _, qp, _, _ = field_new(v, q, d, B)
        b1 += not qp[i] <= -EPS / 25
        v, q, d, B = point({4 + i: 1})                  # d_i = 7eps/4 + W
        _, _, dp, _ = field_new(v, q, d, B)
        b2 += not (DELTA * v * v - dp[i] >= (EPS * v) ** 2)          # d/dx (7eps/4 + W - d_i)
        v, q, d, B = point({4 + i: 0})                  # d_i = 5eps/4 - W
        _, _, dp, _ = field_new(v, q, d, B)
        b3 += not (dp[i] + DELTA * v * v >= 33 * (EPS * v) ** 2)     # d/dx (d_i - 5eps/4 + W)
    line("face q_%d = 0      : q_%d' >= 5 eps/64" % (i + 1, i + 1), b0, M)
    line("face q_%d = 2 eps  : q_%d' <= -eps/25" % (i + 1, i + 1), b1, M)
    line("face d_%d upper    : (7eps/4+W-d_%d)' >= (eps v)^2" % (i + 1, i + 1), b2, M)
    line("face d_%d lower    : (d_%d-5eps/4+W)' >= 33 (eps v)^2" % (i + 1, i + 1), b3, M)
b4 = b5 = 0
for _ in range(M):
    v, q, d, B = point({7: 1})
    _, _, _, Bp = field_new(v, q, d, B)
    b4 += not (DELTA * v * v - Bp >= 43 * (EPS * v) ** 2)
    v, q, d, B = point({7: 0})
    _, _, _, Bp = field_new(v, q, d, B)
    b5 += not (Bp + DELTA * v * v >= 43 * (EPS * v) ** 2)
line("face B upper      : (9/2+W-B)' >= 43 (eps v)^2", b4, M)
line("face B lower      : (B-7/2+W)' >= 43 (eps v)^2", b5, M)

print("ALL PASS" if ok else "SOME FAIL")
sys.exit(0 if ok else 1)

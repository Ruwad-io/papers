#!/usr/bin/env python3
"""Brute-force checks of the elementary facts about the instance (Lemma 2.2, Lemma 2.5).
Exact arithmetic.  Usage (from the paper folder): python3 tests/test_instance.py"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # so that 'common' is found from any directory
import itertools
from fractions import Fraction as Fr
from common import C, EPS, K, mean, to_new

ok = True


def line(name, cond, count):
    global ok
    ok &= bool(cond)
    print("%s  %-62s (%d cases)" % ("PASS" if cond else "FAIL", name, count))


verts = list(itertools.product([-1, 1], repeat=3))
# a vertex satisfies clause c iff some literal is true iff K_c = 0
models = [s for s in verts if all(K(c, s) == 0 for c in C)]
line("models are exactly the 4 vertices with s1 s2 s3 = +1",
     sorted(models) == sorted(s for s in verts if s[0] * s[1] * s[2] == 1), 8)
line("clause c is violated exactly at the vertex -c",
     all((K(c, s) != 0) == (tuple(-t for t in c) == s) for c in C for s in verts), 32)
line("K_c = 1 at the violated vertex", all(K(c, tuple(-t for t in c)) == 1 for c in C), 4)
line("the closed orthant [-1,0]^3 contains no model", all(max(s) == 1 for s in models), 4)
line("every variable occurs twice positively and twice negatively",
     all(sum(c[i] for c in C) == 0 for i in range(3)), 3)
line("<c_i c_j> = delta_ij",
     all(mean([c[i] * c[j] for c in C]) == (1 if i == j else 0) for i in range(3) for j in range(3)), 9)
line("c_i c_j = c_k for distinct i,j,k",
     all(c[i] * c[j] == c[3 - i - j] for c in C for i in range(3) for j in range(3) if i != j), 24)
# Hadamard inversion: psi_c = <psi> + sum_i c_i <psi c_i>
import random
random.seed(1)
cnt = 0
good = True
for _ in range(200):
    psi = [Fr(random.randint(-50, 50), random.randint(1, 20)) for _ in range(4)]
    rec = [mean(psi) + sum(C[m][i] * mean([psi[n] * C[n][i] for n in range(4)]) for i in range(3))
           for m in range(4)]
    good &= rec == psi
    cnt += 1
line("psi_c = <psi> + sum_i c_i <psi c_i>", good, cnt)

# the open set U: centre point and the box of radius 1/1024
s0 = [Fr(-1, 64)] * 3
a0 = [Fr(497, 128)] + [Fr(517, 128)] * 3
v, q, d, B = to_new(Fr(1), s0, a0)
line("centre point maps to (q,d,B) = (1/64, 3/128, 4)",
     q == [Fr(1, 64)] * 3 and d == [Fr(3, 128)] * 3 and B == 4, 1)


def in_closed_slice(q, d, B):
    return (all(0 <= t <= 2 * EPS for t in q) and all(Fr(5, 4) * EPS <= t <= Fr(7, 4) * EPS for t in d)
            and Fr(7, 2) <= B <= Fr(9, 2))


bad = 0
for sg in itertools.product([-1, 1], repeat=7):
    s = [s0[i] + sg[i] * Fr(1, 1024) for i in range(3)]
    a = [a0[m] + sg[3 + m] * Fr(1, 1024) for m in range(4)]
    _, q, d, B = to_new(Fr(1), s, a)
    bad += not in_closed_slice(q, d, B)
line("128 corners of the box of radius 1/1024 lie in the closed slice", bad == 0, 128)

# random points of the open box of radius 1/1024 lie in U, and U lies in the domain
bad = 0
random.seed(2)
N = 2000
for _ in range(N):
    s = [s0[i] + Fr(random.randint(-999, 999), 1024000) for i in range(3)]
    a = [a0[m] + Fr(random.randint(-999, 999), 1024000) for m in range(4)]
    _, q, d, B = to_new(Fr(1), s, a)
    inside = (all(0 < t < 2 * EPS for t in q) and all(Fr(5, 4) * EPS < t < Fr(7, 4) * EPS for t in d)
              and Fr(7, 2) < B < Fr(9, 2))
    bad += not (inside and all(-1 < t < 0 for t in s) and all(t > 0 for t in a))
line("random points of the box lie in U, with s in (-1,0)^3 and a > 0", bad == 0, N)

print("ALL PASS" if ok else "SOME FAIL")
sys.exit(0 if ok else 1)

#!/usr/bin/env python3
"""Checks of the statements that were added or changed when the addendum was merged
into the paper (17 December 2026).  Numbering is that of the merged main.tex.

(1) Theorem 1.2(a): the bound (2^{n/8}-1)/2 is >= 1 from n = 13 on, >= n from n = 55 on
    and >= n^2 from n = 119 on (checked up to n = 2000; the bound is increasing faster).
(2) Theorem 1.2(b), explicit threshold n >= 2^{3+1/(3 eps)}, 0 < eps <= 1/4: every
    inequality used in the proof, on a grid of eps and n (floating point, logs), and the
    key inequality n!/r! >= 4^m exactly (integers) for all n from the threshold to 1500
    for eps = 1/4, 1/5, 1/6, 1/8.
(3) Remark 4.3: at n below the threshold the form-(II) estimate can fail (exhibited).
(4) Corollary 1.6(c): d >= 3 implies a = ceil(d/2)-1 >= d/4.
(5) Section 1.4: a syntactically read-once nondeterministic branching program with e edges
    becomes a write-program with at most 2n+1+2e nodes producing the accepted set
    (random programs, n <= 5), and the construction fails for a program with an
    inconsistent path that tests a variable twice.
(6) Corollary 1.6(a): Ind(G) has a write-program with 2N+1+3|E| nodes (small graphs).

Standard library only.  Run from the paper folder or from tests/.
"""
import math
import random
import sys
from itertools import product

sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
from lib import Check

ck = Check("merge_checks")
random.seed(20261217)

# ---------------- (1) thresholds of Theorem 1.2(a) ----------------
def lb(n):
    return 0.5 * (2 ** (n / 8) - 1)

def first_from(pred, lo=1, hi=2000):
    last_bad = 0
    for n in range(lo, hi + 1):
        if not pred(n):
            last_bad = n
    return last_bad + 1

ck.ok(first_from(lambda n: lb(n) >= 1) == 13, "(2^{n/8}-1)/2 >= 1 exactly for n >= 13 (n <= 2000)")
ck.ok(first_from(lambda n: lb(n) >= n) == 55, "(2^{n/8}-1)/2 >= n exactly for n >= 55 (n <= 2000)")
ck.ok(first_from(lambda n: lb(n) >= n * n) == 119, "(2^{n/8}-1)/2 >= n^2 exactly for n >= 119 (n <= 2000)")

# ---------------- (2) Theorem 1.2(b) ----------------
def check_chain(eps, n):
    """All inequalities of the proof of Theorem 1.2(b) at (eps, n); returns list of failures."""
    bad = []
    t = math.floor((1 - eps) * n / 3) + 1
    m = math.ceil(t / 2)
    r = 3 * (t - 1)
    if not n >= 2 ** (13 / 3): bad.append("n>=2^{13/3}")
    if not eps * n >= 5: bad.append("eps n >= 5")
    if not ((1 - eps) * n / 6 < m <= n / 6 + 1): bad.append("range of m")
    if not 2 * m <= n: bad.append("2m<=n")
    if not t > n / 4: bad.append("t>n/4")
    if not n - m + 1 >= 8: bad.append("n-m+1>=8")
    if not m / (n - 2 * m + 1) <= 0.5: bad.append("m/(n-2m+1)<=1/2")
    if not t <= n / 3 + 1: bad.append("t<=n/3+1")
    if not n - t + 1 >= 8: bad.append("n-t+1>=8")
    if not r <= (1 - eps) * n: bad.append("r<=(1-eps)n")
    if not r + 1 >= n / 2: bad.append("r+1>=n/2")
    # (n/2)^{eps n} >= 2^{n/3 + 10}, in logs base 2
    if not eps * n * (math.log2(n) - 1) >= n / 3 + 10: bad.append("(n/2)^{eps n} >= 2^{n/3+10}")
    if not n / 3 + 10 >= 2 * (n / 6 + 1): bad.append("2^{n/3+10} >= 4^{n/6+1}")
    # (r+1)^{n-r} >= (n/2)^{eps n}: n - r >= eps n and r+1 >= n/2
    if not n - r >= eps * n: bad.append("n-r >= eps n")
    if not 2 * m - 1 > (1 - eps) * n / 3 - 1: bad.append("4^m/2 > 2^{(1-eps)n/3-1}")
    return bad

fails = []
for eps in [0.25, 0.24, 0.2, 1 / 6, 0.15, 0.125, 0.1, 0.08, 0.06, 0.05, 0.04]:
    n0 = 2 ** (3 + 1 / (3 * eps))
    ns = sorted(set([math.ceil(n0) + j for j in range(0, 60)] +
                    [math.ceil(n0 * f) for f in (1.5, 2, 3, 5, 10, 100, 1000)]))
    for n in ns:
        b = check_chain(eps, n)
        if b:
            fails.append((eps, n, b))
ck.ok(not fails, "Theorem 1.2(b): every inequality of the proof holds for n >= 2^{3+1/(3eps)} "
      "(11 values of eps, %s)" % ("no failure" if not fails else fails[:3]))

# min of 2^{y/3}/y on y >= 4 (used for eps n >= 5)
mn = min(2 ** (y / 3) / y for y in [4 + j / 1000 for j in range(0, 200000)])
ck.ok(mn >= 5 / 8, "min_{y>=4} 2^{y/3}/y = %.4f >= 5/8, so eps n >= 8 eps 2^{1/(3 eps)} >= 5" % mn)

exact_bad = []
for eps_num, eps_den in [(1, 4), (1, 5), (1, 6), (1, 8)]:
    eps = eps_num / eps_den
    n0 = math.ceil(2 ** (3 + 1 / (3 * eps)))
    fact = math.factorial
    for n in range(n0, 1501):
        t = (eps_den - eps_num) * n // (3 * eps_den) + 1   # floor((1-eps) n / 3) + 1, exact
        m = (t + 1) // 2
        r = 3 * (t - 1)
        if not fact(n) >= fact(r) * 4 ** m:
            exact_bad.append((eps, n))
ck.ok(not exact_bad, "n!/r! >= 4^m exactly for eps in {1/4,1/5,1/6,1/8}, all n from the threshold to 1500")

# the integer formula for t matches floor((1-eps)n/3)+1
ck.ok(all((4 - 1) * n // 12 + 1 == math.floor(0.75 * n / 3) + 1 for n in range(1, 3000)),
      "integer formula for t = floor((1-eps)n/3)+1 at eps = 1/4")

# ---------------- (3) Remark 4.3: the threshold is needed for this argument ----------------
def form2_ok(eps, n):
    t = math.floor((1 - eps) * n / 3) + 1
    m = math.ceil(t / 2)
    r = 3 * (t - 1)
    if r > n:
        return False
    # need r! <= 2 * 4^{-m} n!, i.e. log2(n!/r!) >= 2m - 1
    return (math.lgamma(n + 1) - math.lgamma(r + 1)) / math.log(2) >= 2 * m - 1

eps = 0.05
n0 = 2 ** (3 + 1 / (3 * eps))
fail_ns = [n for n in range(40, int(n0)) if not form2_ok(eps, n)]
ck.ok(len(fail_ns) > 0 and all(form2_ok(eps, n) for n in range(math.ceil(n0), math.ceil(n0) + 200)),
      "eps=0.05: the form-(II) estimate fails for some n < 2^{3+1/(3eps)} = %.0f (e.g. n = %s) "
      "and holds above it" % (n0, fail_ns[-1] if fail_ns else None))

# ---------------- (4) Corollary 1.6(c) ----------------
ck.ok(all(math.ceil(d / 2) - 1 >= d / 4 for d in range(3, 100000)), "d >= 3 implies ceil(d/2)-1 >= d/4")
ck.ok(not (math.ceil(2 / 2) - 1 >= 2 / 4), "d = 2 does not (hypothesis d >= 3 used)")
ck.ok(all(n / 700 > 2 for n in range(1401, 20000)), "n >= 2N >= 1400 (N >= 700) and d > n/700 give d >= 3")

# ---------------- (5) syntactic read-once NBP -> write-program ----------------
def random_sro_nbp(n, layers, width):
    """Random layered nondeterministic BP; along each path every variable is tested at most
    once (syntactic read-once): each layer l tests only variable perm[l] or nothing."""
    perm = list(range(n))
    random.shuffle(perm)
    nodes = [[(0, 0)]]  # node ids (layer, idx)
    edges = []  # (u, v, test) with test None or (i, b)
    for l in range(layers):
        nxt = [(l + 1, j) for j in range(random.randint(1, width))]
        var = perm[l] if l < n else None
        for u in nodes[-1]:
            for _ in range(random.randint(1, 3)):
                v = random.choice(nxt)
                if var is not None and random.random() < 0.8:
                    test = (var, random.randint(0, 1))
                else:
                    test = None
                edges.append((u, v, test))
        nodes.append(nxt)
    sink = nodes[-1][0]
    return nodes, edges, sink

def accepted(n, nodes, edges, sink):
    acc = set()
    for x in range(1 << n):
        reach = {(0, 0)}
        for layer in nodes[1:]:
            new = set()
            for (u, v, test) in edges:
                if u in reach and (test is None or ((x >> test[0]) & 1) == test[1]):
                    new.add(v)
            reach |= new
        if sink in reach:
            acc.add(x)
    return acc

def as_write_program(n, nodes, edges, sink):
    """Returns (produced set, node count) of the write-program of Section 1.4."""
    count = 2 * n + 1             # write-program for F_2^n at the source
    cube = set(range(1 << n))
    W = {(0, 0): cube}
    incoming = {}
    for (u, v, test) in edges:
        incoming.setdefault(v, []).append((u, test))
    for layer in nodes[1:]:
        for v in layer:
            sets = []
            for (u, test) in incoming.get(v, []):
                S = W.get(u, set())
                if test is not None:
                    i, b = test
                    S = {(y & ~(1 << i)) | (b << i) for y in S}
                    count += 1
                sets.append(S)
            if sets:
                count += len(sets) - 1
                W[v] = set().union(*sets)
            else:
                W[v] = set()
    return W[sink], count

bad = 0
inst = 0
for _ in range(400):
    n = random.randint(1, 5)
    nodes, edges, sink = random_sro_nbp(n, n + random.randint(0, 2), 3)
    acc = accepted(n, nodes, edges, sink)
    prod, cnt = as_write_program(n, nodes, edges, sink)
    inst += 1
    if prod != acc or cnt > 2 * n + 1 + 2 * len(edges):
        bad += 1
ck.ok(bad == 0, "syntactically read-once NBP -> write-program with <= 2n+1+2e nodes, same set (%d random programs)" % inst)

# a path testing x_0 = 0 then x_0 = 1 (inconsistent): the BP accepts nothing on it,
# the write-program produces words with x_0 = 1
nodes = [[(0, 0)], [(1, 0)], [(2, 0)]]
edges = [((0, 0), (1, 0), (0, 0)), ((1, 0), (2, 0), (0, 1))]
acc = accepted(1, nodes, edges, (2, 0))
prod, _ = as_write_program(1, nodes, edges, (2, 0))
ck.ok(acc == set() and prod == {1}, "a program testing x_0 twice on a path is not simulated (accepts %s, write-program produces %s)" % (sorted(acc), sorted(prod)))

# ---------------- (6) Ind(G) write-program with 2N+1+3|E| nodes ----------------
def ind_sets(N, E):
    return {x for x in range(1 << N) if all(not ((x >> u) & 1 and (x >> v) & 1) for u, v in E)}

bad = 0
for _ in range(200):
    N = random.randint(2, 8)
    E = sorted({tuple(sorted(random.sample(range(N), 2))) for _ in range(random.randint(1, 12))})
    count = 2 * N + 1
    W = set(range(1 << N))
    for (u, v) in E:
        W = {y & ~(1 << u) for y in W} | {y & ~(1 << v) for y in W}
        count += 3
    if W != ind_sets(N, E) or count != 2 * N + 1 + 3 * len(E):
        bad += 1
ck.ok(bad == 0, "Ind(G) is produced by a write-program with 2N+1+3|E| nodes (200 random graphs, N <= 8)")

sys.exit(0 if ck.summary() else 1)

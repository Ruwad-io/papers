"""Lemma lem:odd (one more vertex).  G: connected d-regular loopless multigraph of even order
with d even; M: d/2 pairwise disjoint edges.  G' = G - M + new vertex w joined to the d
endpoints.  Checked exhaustively on random bipartite d-regular multigraphs (unions of d random
perfect matchings, as in Marcus-Spielman-Srivastava):
  * G' is d-regular, loopless, of odd order;
  * for every U not containing w:  cut'(U) >= cut_G(U);
    for every U containing w:      cut'(U) >= cut_G(U - w), and cut'({w}) = d;
  * hence eps(G') >= min(eps(G)/2, d)   (eps = min_{0<|U|<=floor(|V|/2)} cut(U)/|U|);
  * easy Cheeger bound eps(G) >= (d - lambda_2)/2.
"""
import random, itertools
from fractions import Fraction as Fr
import numpy as np

def cut(edges, U):
    return sum(1 for a, b in edges if ((U >> a) & 1) != ((U >> b) & 1))

def eps(edges, n):
    best = None
    for U in range(1, 1 << n):
        k = bin(U).count("1")
        if k <= n // 2:
            v = Fr(cut(edges, U), k)
            best = v if best is None else min(best, v)
    return best

def trial(rng, k, d):
    n = 2 * k
    edges = []
    for _ in range(d):
        perm = list(range(k)); rng.shuffle(perm)
        edges += [(i, k + perm[i]) for i in range(k)]
    # d/2 disjoint edges taken from one perfect matching
    M = edges[: d // 2]
    rest = edges[d // 2:]
    w = n
    new = list(rest)
    for a, b in M:
        new += [(a, w), (b, w)]
    deg = [0] * (n + 1)
    for a, b in new:
        assert a != b
        deg[a] += 1; deg[b] += 1
    assert all(x == d for x in deg)
    for U in range(1, 1 << n):
        c0 = cut(edges, U)
        assert cut(new, U) >= c0
        assert cut(new, U | (1 << w)) >= c0
    assert cut(new, 1 << w) == d
    e0, e1 = eps(edges, n), eps(new, n + 1)
    assert e1 >= min(e0 / 2, d), (e0, e1)
    A = np.zeros((n, n))
    for a, b in edges:
        A[a, b] += 1; A[b, a] += 1
    lam = sorted(np.linalg.eigvalsh(A))[-2]
    assert float(e0) >= (d - lam) / 2 - 1e-9
    return e0, e1, lam

rng = random.Random(7)
rows = []
for k, d, reps in [(5, 10, 6), (6, 10, 5), (7, 10, 3), (4, 6, 10), (5, 4, 10), (6, 6, 5)]:
    for _ in range(reps):
        e0, e1, lam = trial(rng, k, d)
        rows.append((2 * k, d, float(e0), float(e1), lam))
print("one-more-vertex lemma: %d random bipartite multigraphs, all checks passed" % len(rows))
print("order d  eps(G)  eps(G')  lambda_2   (first rows)")
for r in rows[:8]:
    print("%4d %2d  %.3f   %.3f   %.3f" % r)
print("min eps(G')/eps(G) over all trials: %.3f" % min(r[3] / r[2] for r in rows if r[2] > 0))
print("min eps(G') over the 10-regular trials: %.3f" % min(r[3] for r in rows if r[1] == 10))

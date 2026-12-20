"""T6. Theorem 1.8(a): a plain (U,(+))-circuit with s nodes (affine leaves) and a linear
output map pi with pi(S_out) a Sidon set satisfies |pi(S_out)| <= 2s+1.
Random circuits over F_2^n (n = 4..7), random linear maps pi: F_2^n -> F_2^N (N = 3..n)."""
import random, sys
from lib_sidon import *
from test_sidon_sum_elimination import random_affine_subspace


def random_plain(n, size, rng):
    circ = []
    for _ in range(rng.randrange(2, 6)):
        circ.append(('leaf', random_affine_subspace(n, rng) if rng.random() < 0.4
                     else frozenset([rng.randrange(1 << n)])))
    while len(circ) < size:
        k = len(circ)
        i = rng.randrange(max(0, k - 4), k) if rng.random() < 0.7 else rng.randrange(k)
        j = rng.randrange(k)
        circ.append(('union' if rng.random() < 0.6 else 'sum', i, j))
    return circ


rng = random.Random(8)
kept = worst = 0
best_ratio = 0.0
for t in range(100000):
    n = rng.choice([4, 5, 6, 7])
    N = rng.randrange(3, n + 1)
    circ = random_plain(n, rng.randrange(3, 14), rng)
    cols = [rng.randrange(1 << N) for _ in range(n)]
    S = evaluate(circ)
    T = frozenset(apply_lin((cols, 0), x) for x in S[-1])
    if len(T) < 2 or not is_sidon(T):
        continue
    kept += 1
    s = len(circ)
    assert len(T) <= 2 * s + 1, (circ, T)
    best_ratio = max(best_ratio, len(T) / (2 * s + 1))
print(f"random plain circuits with Sidon output (after a random linear map): {kept}; "
      f"bound |T| <= 2s+1 always holds; largest ratio |T|/(2s+1) = {best_ratio:.3f}")
# the cubic parabola: union of singletons gives 2|T|-1 nodes, so the bound is tight up to 4
for m in range(2, 6):
    S, _ = apn_graph(m)
    print(f"m={m}: |S_m| = {len(S)}, lower bound (|S_m|-1)/2 = {(len(S) - 1) / 2}, "
          f"union of singletons: {2 * len(S) - 1} nodes")
print("ALL PASS")

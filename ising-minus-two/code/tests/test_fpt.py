"""Theorem B: branching on a minimal non-PSD induced subgraph (at most 10 vertices by
Vijayakumar's theorem), then 2^k sign choices on the modulator and Theorem A on the rest.
Compared with brute force on random signed graphs; also records the size of the minimal
witnesses met (all must be <= 10)."""
import random
from fractions import Fraction
from itertools import product
from lib import is_psd_exact, ade_min, brute_min

rng = random.Random(3)


def psd_ok(A, keep):
    return is_psd_exact([[A[i][j] + 2 * (i == j) for j in keep] for i in keep])


def minimal_witness(A, keep):
    W = list(keep)
    for v in list(W):
        trial = [u for u in W if u != v]
        if not psd_ok(A, trial):
            W = trial
    return W


def find_modulator(A, keep, k, stats):
    if psd_ok(A, keep):
        return []
    if k == 0:
        return None
    W = minimal_witness(A, keep)
    stats.append(len(W))
    for v in W:
        sub = find_modulator(A, [u for u in keep if u != v], k - 1, stats)
        if sub is not None:
            return [v] + sub
    return None


def solve(A, h):
    n = len(A)
    stats = []
    k = 0
    while True:
        X = find_modulator(A, list(range(n)), k, stats)
        if X is not None:
            break
        k += 1
    rest = [v for v in range(n) if v not in X]
    best = None
    for sx in product((1, -1), repeat=len(X)):
        fixed = dict(zip(X, sx))
        const = sum(A[i][j] * fixed[i] * fixed[j] for i in X for j in X) + sum(Fraction(h[i]) * fixed[i] for i in X)
        hr = [Fraction(h[i]) + 2 * sum(A[i][j] * fixed[j] for j in X) for i in rest]
        Ar = [[A[i][j] for j in rest] for i in rest]
        val = ade_min(Ar, hr)[0] if rest else 0
        tot = val + const
        best = tot if best is None else min(best, tot)
    return best, k, stats


def main():
    ks = {}
    wit = []
    for trial in range(150):
        n = rng.randint(4, 11)
        p = rng.choice((0.25, 0.4, 0.6))
        A = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    A[i][j] = A[j][i] = rng.choice((1, -1))
        h = [Fraction(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(n)]
        val, k, stats = solve(A, h)
        ref, _ = brute_min(A, h)
        assert val == ref
        ks[k] = ks.get(k, 0) + 1
        wit += stats
    assert max(wit) <= 10
    print("FPT algorithm vs brute force: 150 random signed graphs agree; distribution of k:", dict(sorted(ks.items())))
    print("largest minimal witness met:", max(wit), "(Vijayakumar bound: 10)")
    print("PASS")


if __name__ == '__main__':
    main()

"""Theorem A: the root-system algorithm agrees with brute force.

Random instances: N columns drawn (with repetition allowed) from A_r, D_r, E6, E7, E8,
mixed with independent components; A = Gram - 2I; random rational fields.
"""
import random
from fractions import Fraction
from lib import (ade_min, brute_min, roots_A, roots_D, subsystem_E, gram_from, is_psd_exact)

rng = random.Random(20261218)


def instance(kind, N):
    if kind == 'A':
        R = roots_A(rng.randint(1, 7))
        scale = 1
    elif kind == 'D':
        R = roots_D(rng.randint(4, 7))
        scale = 1
    else:
        R = subsystem_E(int(kind[1]))
        scale = 4
    vecs = [rng.choice(R) for _ in range(N)]
    G = gram_from(vecs, scale)
    A = [[G[i][j] - (2 if i == j else 0) for j in range(N)] for i in range(N)]
    return A


def rand_field(N, mode):
    if mode == 0:
        return [0] * N
    if mode == 1:
        return [rng.choice((-3, -1, 0, 1, 2)) for _ in range(N)]
    return [Fraction(rng.randint(-40, 40), rng.randint(1, 9)) for _ in range(N)]


def main():
    counts = {}
    ntests = 0
    for kind in ['A', 'D', 'E6', 'E7', 'E8']:
        for trial in range(40):
            N = rng.randint(3, 12)
            A = instance(kind, N)
            assert is_psd_exact([[A[i][j] + 2 * (i == j) for j in range(N)] for i in range(N)])
            h = rand_field(N, trial % 3)
            val, s, types = ade_min(A, h)
            ref, _ = brute_min(A, h)
            assert val == ref, (kind, A, h, val, ref)
            for t in types:
                counts[t] = counts.get(t, 0) + 1
            ntests += 1
    # mixtures: block-diagonal union of an E7 piece and a D piece with an extra repeated column (entry 2)
    for trial in range(20):
        A1 = instance('E7', rng.randint(3, 6))
        A2 = instance('D', rng.randint(3, 6))
        n1, n2 = len(A1), len(A2)
        A = [[0] * (n1 + n2) for _ in range(n1 + n2)]
        for i in range(n1):
            for j in range(n1):
                A[i][j] = A1[i][j]
        for i in range(n2):
            for j in range(n2):
                A[n1 + i][n1 + j] = A2[i][j]
        h = rand_field(n1 + n2, 2)
        val, s, types = ade_min(A, h)
        ref, _ = brute_min(A, h)
        assert val == ref
        ntests += 1
    print("Theorem A vs brute force: %d instances, all equal." % ntests)
    print("component types met:", dict(sorted(counts.items())))
    print("PASS")


if __name__ == '__main__':
    main()

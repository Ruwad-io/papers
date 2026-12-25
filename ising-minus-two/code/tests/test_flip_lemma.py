"""Lemma (alternating paths) and Proposition (T_B > 2):
if A_B + 2I - D_P is PSD, then for every port pattern x and port p there is a port q
(possibly none) such that the pattern x with p (and q) flipped is no more expensive.
In particular no gadget with A_B + 2I - D_P PSD is rigid.
Random instances: ports = +-e_u (norm 1), other vertices = +-e_u +- e_w in Z^k, or E8 roots
(orthogonal summand), as forced by the lattice decomposition Z^k + root lattice."""
import random
from itertools import product
import numpy as np
from lib import roots_E8_doubled, is_psd_exact

rng = random.Random(11)
E8 = roots_E8_doubled()


def inst():
    k = rng.randint(2, 6)
    nP = rng.randint(1, 4)
    nI = rng.randint(1, 8)
    vecs = []  # (Zk part, E8 part doubled)
    for _ in range(nP):
        v = [0] * k
        v[rng.randrange(k)] = rng.choice((1, -1))
        vecs.append((v, [0] * 8))
    for _ in range(nI):
        if rng.random() < 0.25:
            vecs.append(([0] * k, rng.choice(E8)))
        else:
            u, w = rng.sample(range(k), 2)
            v = [0] * k
            v[u], v[w] = rng.choice((1, -1)), rng.choice((1, -1))
            vecs.append((v, [0] * 8))
    n = len(vecs)
    G = [[sum(a * b for a, b in zip(vecs[i][0], vecs[j][0])) + sum(a * b for a, b in zip(vecs[i][1], vecs[j][1])) // 4
          for j in range(n)] for i in range(n)]
    A = [[G[i][j] - 2 * (i == j) + (1 if (i == j and i < nP) else 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        assert A[i][i] == 0
    return A, list(range(nP))


def table(A, P):
    n = len(A)
    An = np.array(A)
    S = np.array(list(product((1, -1), repeat=n)))
    q = np.einsum('ki,ij,kj->k', S, An, S)
    tab = {}
    for row, val in zip(S, q):
        key = tuple(row[P])
        tab[key] = min(tab.get(key, 10**9), val)
    return tab


def main():
    n_inst = 0
    n_rigid = 0
    for _ in range(600):
        A, P = inst()
        n = len(A)
        Gm = [[A[i][j] + 2 * (i == j) - (1 if (i == j and i in P) else 0) for j in range(n)] for i in range(n)]
        assert is_psd_exact(Gm)
        tab = table(A, P)
        for x, c in tab.items():
            for p in range(len(P)):
                ok = False
                for q in [None] + [q for q in range(len(P)) if q != p]:
                    y = list(x)
                    y[p] = -y[p]
                    if q is not None:
                        y[q] = -y[q]
                    if tab[tuple(y)] <= c:
                        ok = True
                        break
                assert ok, (A, P, x, p)
        if len(P) == 3:
            m = min(tab.values())
            arg = [x for x, c in tab.items() if c == m]
            if len(arg) == 2 and tuple(-t for t in arg[0]) == arg[1]:
                n_rigid += 1
        n_inst += 1
    assert n_rigid == 0
    print("flip lemma verified on %d random gadgets with A+2I-D_P PSD; rigid 3-port gadgets found: %d" % (n_inst, n_rigid))
    print("PASS")


if __name__ == '__main__':
    main()

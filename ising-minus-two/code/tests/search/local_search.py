"""Simulated-annealing search for rigid 3-port gadgets with small threshold T_B.

Vertices 0,1,2 are the ports.  Mode 'u' (unsigned) or 's' (signed).
Usage: python3 local_search.py mode nmax steps seed [start_g6 p0 p1 p2]
"""
import sys
import random
import numpy as np
from gadget_search import threshold, parse_g6


def costs(S):
    n = S.shape[0]
    idx = np.arange(1 << n, dtype=np.int64)
    cost = np.zeros(1 << n, dtype=np.int64)
    for i in range(n):
        for j in range(i + 1, n):
            if S[i, j]:
                diff = ((idx >> i) ^ (idx >> j)) & 1
                cost += (1 - diff) if S[i, j] > 0 else diff
    return idx, cost


def rigid(S):
    n = S.shape[0]
    idx, cost = costs(S)
    key = (idx & 7)
    tab = np.full(8, 10**9, dtype=np.int64)
    np.minimum.at(tab, key, cost)
    m = tab.min()
    arg = np.nonzero(tab == m)[0]
    return len(arg) == 2 and arg[0] + arg[1] == 7, tab


def score(S):
    n = S.shape[0]
    if n > 18:
        return np.inf
    deg = np.abs(S).sum(1)
    if any(deg[v] < 2 for v in range(3, n)) or any(deg[v] < 1 for v in range(3)):
        return np.inf
    lam = np.linalg.eigvalsh(S.astype(float))[0]
    if lam <= -2.2:
        return np.inf
    ok, _ = rigid(S)
    if not ok:
        return np.inf
    return threshold(S, (0, 1, 2))


def mutate(S, mode, nmax, rng):
    S = S.copy()
    n = S.shape[0]
    mv = rng.random()
    if mv < 0.6:
        i, j = rng.sample(range(n), 2)
        if S[i, j]:
            if mode == 's' and rng.random() < 0.5:
                S[i, j] = S[j, i] = -S[i, j]
            else:
                S[i, j] = S[j, i] = 0
        else:
            s = 1 if mode == 'u' else rng.choice((1, -1))
            S[i, j] = S[j, i] = s
    elif mv < 0.8 and n < nmax:
        T = np.zeros((n + 1, n + 1), dtype=np.int64)
        T[:n, :n] = S
        for v in rng.sample(range(n), rng.randint(2, min(n, 5))):
            s = 1 if mode == 'u' else rng.choice((1, -1))
            T[n, v] = T[v, n] = s
        S = T
    elif n > 5:
        v = rng.randrange(3, n)
        keep = [u for u in range(n) if u != v]
        S = S[np.ix_(keep, keep)]
    return S


def to_g6_like(S):
    n = S.shape[0]
    return ";".join(f"{i}-{j}{'' if S[i,j] > 0 else '-'}" for i in range(n) for j in range(i + 1, n) if S[i, j])


def main():
    mode, nmax, steps, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed)
    if len(sys.argv) > 5:
        n, A = parse_g6(sys.argv[5])
        P = [int(x) for x in sys.argv[6:9]]
        order = P + [v for v in range(n) if v not in P]
        S = A[np.ix_(order, order)]
    else:
        # K5 + satellite, ports 0,1,2
        S = np.zeros((6, 6), dtype=np.int64)
        for i in range(5):
            for j in range(i + 1, 5):
                S[i, j] = S[j, i] = 1
        for p in range(3):
            S[p, 5] = S[5, p] = 1
    cur = score(S)
    best, bestS = cur, S
    temp0 = 0.002
    for t in range(steps):
        temp = temp0 * (1 - t / steps) + 1e-6
        S2 = mutate(S, mode, nmax, rng)
        sc = score(S2)
        if sc < np.inf and (sc <= cur or rng.random() < np.exp(-(sc - cur) / temp)):
            S, cur = S2, sc
            if sc < best - 1e-12:
                best, bestS = sc, S2
                print(f"{best:.9f} n={S2.shape[0]} {to_g6_like(S2)}", flush=True)
    print("# final best", best, bestS.shape[0], to_g6_like(bestS))


if __name__ == '__main__':
    main()

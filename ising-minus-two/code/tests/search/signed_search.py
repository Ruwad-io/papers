"""Signed version of gadget_search: enumerate signatures up to switching.

For each connected graph (graph6 on stdin), a BFS spanning tree is made positive
(switching), and every sign pattern of the remaining edges is tried.
Frustrated edge: + edge with equal spins, - edge with different spins.
"""
import sys
from itertools import combinations, product
import numpy as np
from gadget_search import parse_g6, threshold


def spanning_tree(n, A):
    seen = {0}
    order = [0]
    tree = set()
    while order:
        u = order.pop()
        for v in range(n):
            if A[u, v] and v not in seen:
                seen.add(v)
                order.append(v)
                tree.add((min(u, v), max(u, v)))
    return tree


def main():
    bound = float(sys.argv[2])
    maxcyc = int(sys.argv[3]) if len(sys.argv) > 3 else 99
    count = 0
    best = None
    for line in sys.stdin:
        if not line.strip() or line.startswith('>'):
            continue
        n, A = parse_g6(line)
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j]]
        tree = spanning_tree(n, A)
        free = [e for e in edges if e not in tree]
        if len(free) > maxcyc:
            continue
        idx = np.arange(1 << n)
        bits = (idx[:, None] >> np.arange(n)) & 1
        eq = {e: (bits[:, e[0]] == bits[:, e[1]]).astype(np.int64) for e in edges}
        deg = A.sum(1)
        for signs in product((1, -1), repeat=len(free)):
            S = A.copy()
            for (i, j), s in zip(free, signs):
                S[i, j] = S[j, i] = s
            lam = np.linalg.eigvalsh(S.astype(float))[0]
            if lam <= -bound:
                continue
            cost = np.zeros(1 << n, dtype=np.int64)
            for (i, j) in edges:
                cost += eq[(i, j)] if S[i, j] > 0 else 1 - eq[(i, j)]
            for P in combinations(range(n), 3):
                if any(deg[v] < 2 for v in range(n) if v not in P):
                    continue
                key = bits[:, P[0]] + 2 * bits[:, P[1]] + 4 * bits[:, P[2]]
                tab = np.full(8, 10**9, dtype=np.int64)
                np.minimum.at(tab, key, cost)
                m = tab.min()
                arg = np.nonzero(tab == m)[0]
                if not (len(arg) == 2 and arg[0] + arg[1] == 7):
                    continue
                count += 1
                T = threshold(S, P)
                if T < bound:
                    print(f"{T:.9f} {line.strip()} signs={signs} free={free} ports={P} tab={tab.tolist()}", flush=True)
                    if best is None or T < best[0]:
                        best = (T, line.strip(), signs, P)
    print("# signed rigid gadgets:", count, "best:", best, file=sys.stderr)


if __name__ == '__main__':
    main()

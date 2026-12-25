"""Search for rigid 3-port gadgets with small spectral threshold.

For a graph B with port set P = {p1,p2,p3}, define
  c(x) = min number of uncut edges of B given the colours x of the ports.
B is *rigid* if argmin c = {x*, -x*} for one pattern x*.
Its threshold T_B is the unique T > 2 with lambda_min(A_B - r(T) D_P) = -T,
where r(T) = (T - sqrt(T^2-4))/2 is the Schur weight of an infinite path.

Usage: nauty-geng -c -dD n | python3 gadget_search.py n bound
Prints every rigid gadget with T_B < bound.
"""
import sys
from itertools import combinations
import numpy as np


def parse_g6(line):
    s = line.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    A = np.zeros((n, n), dtype=np.int64)
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                A[i, j] = A[j, i] = 1
            k += 1
    return n, A


def r_of(T):
    return (T - np.sqrt(T * T - 4)) / 2


def threshold(A, ports, lo=2.0, hi=3.0, it=60):
    n = A.shape[0]
    D = np.zeros(n)
    D[list(ports)] = 1.0
    Af = A.astype(float)

    def g(T):
        return np.linalg.eigvalsh(Af - r_of(T) * np.diag(D))[0] + T
    if g(lo + 1e-12) > 0:
        return lo
    if g(hi) <= 0:
        return np.inf
    for _ in range(it):
        mid = (lo + hi) / 2
        if g(mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi


def config_costs(n, A):
    # cost[c] = number of uncut (monochromatic) edges for colouring bits c
    idx = np.arange(1 << n)
    bits = (idx[:, None] >> np.arange(n)) & 1
    cost = np.zeros(1 << n, dtype=np.int64)
    for i, j in zip(*np.nonzero(np.triu(A))):
        cost += (bits[:, i] == bits[:, j])
    return bits, cost


def rigid_pattern(bits, cost, ports):
    key = bits[:, ports[0]] + 2 * bits[:, ports[1]] + 4 * bits[:, ports[2]]
    tab = np.full(8, 10**9, dtype=np.int64)
    np.minimum.at(tab, key, cost)
    m = tab.min()
    arg = np.nonzero(tab == m)[0]
    if len(arg) == 2 and arg[0] + arg[1] == 7:
        return tab
    return None


def main():
    nn = int(sys.argv[1])
    bound = float(sys.argv[2])
    best = None
    count = 0
    for line in sys.stdin:
        if not line.strip() or line.startswith('>'):
            continue
        n, A = parse_g6(line)
        lam = np.linalg.eigvalsh(A.astype(float))[0]
        if lam <= -bound:
            continue
        deg = A.sum(1)
        bits, cost = None, None
        for P in combinations(range(n), 3):
            # non-port vertices must have degree >= 2 (non-port leaves are useless)
            if any(deg[v] < 2 for v in range(n) if v not in P):
                continue
            if bits is None:
                bits, cost = config_costs(n, A)
            tab = rigid_pattern(bits, cost, list(P))
            if tab is None:
                continue
            T = threshold(A, P)
            count += 1
            if T < bound:
                print(f"{T:.9f} {line.strip()} ports={P} tab={tab.tolist()}", flush=True)
                if best is None or T < best[0]:
                    best = (T, line.strip(), P)
    print("# rigid gadgets examined:", count, "best:", best, file=sys.stderr)


if __name__ == '__main__':
    main()

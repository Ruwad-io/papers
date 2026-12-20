"""Search periodic connectors with a smaller end Green function than the path.

Connector = semi-infinite chain X1 - X2 - ... of copies of a block X with
in-port a and out-port b, consecutive blocks joined by the edge b_k a_{k+1}.
The gadget port is joined to a_1 by an edge.  The correction seen by the gadget
port is g = [(T I + A_chain)^{-1}]_{a1 a1}, the fixed point of
  g -> [(T I + A_X - g e_b e_b^T)^{-1}]_{aa}.
For the plain path (X = single vertex, a = b) the fixed point is r(T).
A block is *transmitting* if its port cost table separates equal/unequal ports.
"""
import sys
from itertools import product
import numpy as np
from gadget_search import parse_g6, r_of


def green_fixed_point(A, a, b, T, it=4000):
    n = A.shape[0]
    M0 = T * np.eye(n) + A
    g = 0.0
    for _ in range(it):
        M = M0.copy()
        M[b, b] -= g
        w = np.linalg.eigvalsh(M)
        if w[0] <= 1e-12:
            return None
        g_new = np.linalg.inv(M)[a, a]
        if abs(g_new - g) < 1e-14:
            return g_new
        g = g_new
    return g


def transmits(A, a, b, signs=None):
    n = A.shape[0]
    best = {}
    for c in product((0, 1), repeat=n):
        cost = 0
        for i in range(n):
            for j in range(i + 1, n):
                if A[i, j]:
                    cost += (c[i] == c[j]) if A[i, j] > 0 else (c[i] != c[j])
        k = c[a] == c[b]
        best[k] = min(best.get(k, 99), cost)
    return best[True] != best[False]


def main():
    T = float(sys.argv[1])
    r = r_of(T)
    print("# T =", T, "r(T) =", r)
    for line in sys.stdin:
        if not line.strip() or line.startswith('>'):
            continue
        n, A = parse_g6(line)
        for a in range(n):
            for b in range(n):
                g = green_fixed_point(A.astype(float), a, b, T)
                if g is None or g >= r - 1e-9:
                    continue
                tr = transmits(A, a, b) if a != b else True
                print(f"{g:.6f} {line.strip()} a={a} b={b} transmits={tr}")


if __name__ == '__main__':
    main()

"""Example: two cospectral 4-regular graphs on 12 vertices (Godsil-McKay switching) with
lambda_min = -2, whose Max-Cut defects differ (8 vs 6); their root systems are A7 and E7."""
from itertools import combinations, product
import numpy as np
import sympy as sp
from lib import dynkin_type


def graph(complement):
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 1), (2, 3)]
    E = set()
    for j, (a, b) in enumerate(pairs):
        if complement:
            a, b = [x for x in range(4) if x not in (a, b)]
        E.add((a, 4 + j)); E.add((b, 4 + j))
    cyc = [5, 2, 0, 4, 7, 3, 6, 1, 5]
    for x, y in zip(cyc, cyc[1:]):
        E.add((min(4 + x, 4 + y), max(4 + x, 4 + y)))
    A = np.zeros((12, 12), dtype=int)
    for i, j in E:
        A[i, j] = A[j, i] = 1
    return A


def defect(A):
    E = [(i, j) for i in range(12) for j in range(i + 1, 12) if A[i, j]]
    return min(sum(s[i] == s[j] for i, j in E) for s in product((0, 1), repeat=12))


def main():
    A, B = graph(False), graph(True)
    assert (A.sum(1) == 4).all() and (B.sum(1) == 4).all()
    x = sp.symbols('x')
    pa = sp.Matrix(A).charpoly(x).as_expr()
    pb = sp.Matrix(B).charpoly(x).as_expr()
    assert sp.expand(pa - pb) == 0
    print("common characteristic polynomial:", sp.factor(pa))
    dA, dB = defect(A), defect(B)
    tA = dynkin_type((A + 2 * np.eye(12, dtype=int)).tolist())
    tB = dynkin_type((B + 2 * np.eye(12, dtype=int)).tolist())
    print("minimum number of uncut edges:", dA, dB)
    print("root systems:", tA[0] + (str(tA[1]) if tA[0] in 'AD' else ''), tA[3], "roots;",
          tB[0], tB[3], "roots")
    assert (dA, dB) == (8, 6) and tA[0] == 'A' and tA[1] == 7 and tB[0] == 'E7'
    print("PASS")


if __name__ == '__main__':
    main()

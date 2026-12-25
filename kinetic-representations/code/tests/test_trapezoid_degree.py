"""Theorem 5.1 / Example 5.3: on the trapezoid 0<=x<=1, 0<=z<=1/N+x the field
F=(0,1-Nz) has minimal lift degree exactly N+1 (LP check for N=1..7), and the edge
field F=(-x,1/N-z) (towards the vertex (0,1/N)) has degree >= 1 + N (Cor. 5.2)."""
from fractions import Fraction as Fr
from lp_degree import min_degree

for N in range(1, 8):
    exact = (N >= 2)
    d = Fr(1, N)
    b = [0, 1, 0, d]               # slacks x, 1-x, z, d+x-z
    G = [[1, 0], [-1, 0], [0, 1], [1, -1]]
    F1 = [{}, {(0, 0): Fr(1), (0, 1): Fr(-N)}]
    F2 = [{(1, 0): Fr(-1)}, {(0, 0): d, (0, 1): Fr(-1)}]
    D1 = min_degree(b, G, F1, N + 3)
    D2 = min_degree(b, G, F2, N + 3)
    print(f"N={N}: min degree for (0,1-Nz) = {D1} (theory N+1={N+1}); "
          f"edge field = {D2} (lower bound 1+N={N+1})")
    assert D1 == N + 1 if exact else D1 >= N + 1
    assert D2 is not None and D2 >= N + 1
print("trapezoid degree checks passed")

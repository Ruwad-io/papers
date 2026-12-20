"""Corollary 5.2 on random rational polygons: LP minimal degree of the edge field
F = a' - x versus the edge-ratio lower bound 1 + l_u/tau."""
import random
from fractions import Fraction as Fr
from math import ceil
from polygons import facets_from_vertices, edge_bound
from lp_degree import min_degree

random.seed(1)
cases = 0
rows = []
polys = [
    # trapezoid-like with a nearly concurrent triple
    [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(1), Fr(1) + Fr(1, 4)), (Fr(0), Fr(1, 4))],
    [(Fr(0), Fr(0)), (Fr(2), Fr(0)), (Fr(2), Fr(1)), (Fr(1), Fr(3, 2)), (Fr(0), Fr(1, 5))],
    [(Fr(0), Fr(0)), (Fr(3), Fr(0)), (Fr(3), Fr(1, 3)), (Fr(0), Fr(1, 6))],
]
for _ in range(4):
    # random pentagon: perturbed regular, rational
    import math
    V = []
    for k in range(5):
        r = Fr(random.randint(8, 12), 10)
        ang = 2 * math.pi * k / 5 + random.uniform(-0.2, 0.2)
        V.append((Fr(round(r * 100 * math.cos(ang)), 100), Fr(round(r * 100 * math.sin(ang)), 100)))
    polys.append(V)
for V in polys:
    b, G = facets_from_vertices(V)
    m = len(V)
    for ia in range(m):
        for k in [(ia - 1) % m, ia]:
            bound, F = edge_bound(V, b, G, ia, k)
            if bound is None:
                continue
            D = min_degree(b, G, F, max(8, ceil(float(bound)) + 3))
            cases += 1
            rows.append((float(bound), D))
            assert D is not None and D >= bound - 1e-12, (V, ia, k, bound, D)
for bd, D in sorted(rows):
    print(f"bound {bd:7.3f}   LP minimal degree {D}")
print(f"{cases} vertex/edge cases: lower bound never violated")

"""Exact rational check that F_a maps Henon's quadrilateral Q into its interior for b = 3/10 and all a in [1.399, 1.401].

F_a is a homeomorphism of the plane, so it suffices that F_a(boundary of Q) lies in int Q. On an edge, each of the four
linear forms defining Q becomes a quadratic polynomial in the edge parameter t, and it is affine in a. If it is negative
for all t in [0,1] at both ends of the interval of a, it is negative for all a in between.
"""
import sys
from fractions import Fraction as Fr

V = [(Fr(-133, 100), Fr(42, 100)), (Fr(132, 100), Fr(133, 1000)), (Fr(1245, 1000), Fr(-14, 100)), (Fr(-106, 100), Fr(-1, 2))]
B = Fr(3, 10)
EDGES = [(V[i], V[(i + 1) % 4]) for i in range(4)]
# Vertices are in clockwise order. The form n.(x,y) - c is negative inside Q.
FORMS = [((-(q[1] - p[1]), q[0] - p[0]), -(q[1] - p[1]) * p[0] + (q[0] - p[0]) * p[1]) for p, q in EDGES]


def largest_form(a):
    worst = None
    for (x0, y0), (x1, y1) in EDGES:
        dx, dy = x1 - x0, y1 - y0
        for (n0, n1), c in FORMS:
            q2 = -n0 * a * dx * dx
            q1 = n0 * (dy - 2 * a * x0 * dx) + n1 * B * dx
            q0 = n0 * (1 - a * x0 * x0 + y0) + n1 * B * x0 - c
            m = max(q0, q0 + q1 + q2)
            if q2 < 0 and 0 < -q1 / (2 * q2) < 1:
                m = q0 - q1 * q1 / (4 * q2)
            worst = m if worst is None else max(worst, m)
    return worst


assert all(n[0] * v[0] + n[1] * v[1] - c <= 0 for n, c in FORMS for v in V)
ok = True
for a in (Fr(1399, 1000), Fr(1401, 1000)):
    w = largest_form(a)
    ok = ok and w < 0
    print('a =', a, 'largest value of the four forms on F_a(boundary of Q):', float(w))
print('F_a(Q) in int Q for all a in [1.399, 1.401]:', ok)
sys.exit(0 if ok else 1)

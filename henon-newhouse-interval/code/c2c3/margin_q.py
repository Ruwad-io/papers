"""Fact (C2)(4), last part: every point at a distance less than 7e-4 from F(Q) is in Q.

METHOD. Q is a convex quadrilateral, the set where four affine functions L_i are >=0. The derivative of L_i(F(x,y)) by y is
the coefficient of x in L_i, which is not 0. So L_i(F) has no critical point inside Q, and its minimum over Q is on an
edge. On an edge it is a polynomial of degree 2, and its minimum is computed with rational numbers, without rounding. The
distance of F(Q) from the line L_i=0 is this minimum divided by the length of the gradient of L_i.

USAGE.  margin_q.py
OUTPUT. The least distance, and "yes" if it is at least 7e-4.
"""

from fractions import Fraction as R

A, B = R(7, 5), R(3, 10)
VERTICES = [
    (R(-133, 100), R(42, 100)),
    (R(132, 100), R(133, 1000)),
    (R(1245, 1000), R(-14, 100)),
    (R(-106, 100), R(-1, 2)),
]
MARGIN = R(7, 10**4)
EDGES = [(VERTICES[i], VERTICES[(i + 1) % 4]) for i in range(4)]
CENTRE = tuple(sum(v[k] for v in VERTICES) / 4 for k in (0, 1))

least = None  # square of the least distance
for p, q in EDGES:
    # L(x,y)=nx x+ny y+c is 0 on this edge and positive inside Q
    nx, ny = -(q[1] - p[1]), q[0] - p[0]
    c = -(nx * p[0] + ny * p[1])
    if nx * CENTRE[0] + ny * CENTRE[1] + c < 0:
        nx, ny, c = -nx, -ny, -c
    assert nx != 0 and all(nx * v[0] + ny * v[1] + c >= 0 for v in VERTICES)
    for a, b in EDGES:
        # L(F(a+t(b-a))) = u t^2+v t+w for 0<=t<=1
        dx, dy = b[0] - a[0], b[1] - a[1]
        u = -nx * A * dx**2
        v = nx * (-2 * A * a[0] * dx + dy) + ny * B * dx
        w = nx * (1 - A * a[0] ** 2 + a[1]) + ny * B * a[0] + c
        m = min(w, u + v + w)
        if u > 0 and 0 < -v / (2 * u) < 1:
            m = min(m, w - v * v / (4 * u))
        assert m > 0
        d2 = m * m / (nx * nx + ny * ny)
        least = d2 if least is None else min(least, d2)
print("distance of F(Q) from the edges of Q: %.6e" % (float(least) ** 0.5))
print("yes " if least >= MARGIN**2 else "NO  ", "it is at least %s (exact comparison)" % float(MARGIN))

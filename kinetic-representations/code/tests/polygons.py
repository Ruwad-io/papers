"""Helpers for convex polygons given by vertices (rational)."""
from fractions import Fraction as Fr


def facets_from_vertices(V):
    """V: list of vertices in counterclockwise order. Returns (b, G) with g_i = b_i + G_i x >= 0,
    facet i through V[i], V[i+1]."""
    m = len(V)
    b, G = [], []
    for i in range(m):
        (x1, y1), (x2, y2) = V[i], V[(i + 1) % m]
        # inward normal for ccw polygon: (-(y2-y1), x2-x1)
        nx, ny = -(y2 - y1), (x2 - x1)
        G.append([nx, ny]); b.append(-(nx * x1 + ny * y1))
    return b, G


def gval(b, G, i, x):
    return b[i] + G[i][0] * x[0] + G[i][1] * x[1]


def edge_bound(V, b, G, ia, k):
    """Vertex a = V[ia] has active facets ia-1 and ia (facet i joins V[i],V[i+1]).
    k in {ia-1, ia} is the facet the edge e leaves; e runs along the other active facet kp.
    Returns (bound, F) for the edge field F = a' - x, a' the other end of edge e, using
    the second edge u along facet k.  bound = 1 + l_u / tau (Corollary 5.2), or None."""
    m = len(V)
    A = [(ia - 1) % m, ia]
    kp = A[0] if k == A[1] else A[1]
    a = V[ia]
    # edge along facet kp: facet kp joins V[kp], V[kp+1]; other endpoint of edge from a
    ae = V[kp] if V[(kp + 1) % m] == a else V[(kp + 1) % m]
    au = V[k] if V[(k + 1) % m] == a else V[(k + 1) % m]
    e = (ae[0] - a[0], ae[1] - a[1])          # l_e = 1 in this parametrisation
    u = (au[0] - a[0], au[1] - a[1])          # l_u = 1
    Jm = [j for j in range(m) if G[j][0] * e[0] + G[j][1] * e[1] < 0]
    taus = []
    for j in Jm:
        Gu = G[j][0] * u[0] + G[j][1] * u[1]
        if Gu <= 0:
            return None, None
        taus.append(gval(b, G, j, a) / Gu)
    tau = max(taus)
    F = [{(0, 0): Fr(ae[0]), (1, 0): Fr(-1)}, {(0, 0): Fr(ae[1]), (0, 1): Fr(-1)}]
    return 1 + 1 / tau, F

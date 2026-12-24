"""Enclosure of the stable arc V = {x = S(y)}, S(y)^2 = (1 + y - S(b S(y)))/a, b = 0.3, for y in [-0.4, 0.43].
The result holds for all a with |a - 1.4| <= 1e-9, in particular for a = 1.4.

Every operation is rounded outwards: IEEE operations and sqrt are correctly rounded, so moving the result by one unit
in the last place with nextafter gives a bound. The start 0.1 <= S <= 1.05 is justified in the proof of Lemma 4.1.
"""
from math import sqrt, nextafter, inf

up = lambda t: nextafter(t, inf)
dn = lambda t: nextafter(t, -inf)
A0, A1 = dn(1.4 - 1e-9), up(1.4 + 1e-9)
B0, B1 = dn(0.3), up(0.3)
YMIN = -0.401
H = 2.0 ** -12
N = 3412                            # the grid covers [-0.401, 0.432]
node = [YMIN + i * H for i in range(N + 1)]
lo = [0.1] * N
hi = [1.05] * N


def S_range(u, v):
    """Enclosure of S([u, v])."""
    i = max(0, int((u - YMIN) / H) - 1)
    j = min(N - 1, int((v - YMIN) / H) + 1)
    assert node[0] <= u and v <= node[-1]
    return min(lo[i:j + 1]), max(hi[i:j + 1])


def step():
    L, U = [], []
    for i in range(N):
        s0, s1 = S_range(dn(B0 * lo[i]), up(B1 * hi[i]))
        q0 = dn(dn(dn(1 + dn(node[i])) - s1) / A1)
        q1 = up(up(up(1 + up(node[i + 1])) - s0) / A0)
        L.append(max(lo[i], dn(sqrt(q0)) if q0 > 0 else 0.0))
        U.append(min(hi[i], up(sqrt(q1))))
    return L, U


for _ in range(60):
    lo, hi = step()


def S(y):
    return S_range(y, y)


def P_range(x0, x1):
    """Enclosure of P(x) = a x^2 - 1 + S(b x) on [x0, x1], an interval that does not contain 0 in its interior."""
    m0, m1 = sorted((abs(x0), abs(x1)))
    c = [B0 * x0, B1 * x0, B0 * x1, B1 * x1]
    s0, s1 = S_range(dn(min(c)), up(max(c)))
    return dn(dn(dn(A0 * dn(m0 * m0)) - 1) + s0), up(up(up(A1 * up(m1 * m1)) - 1) + s1)


if __name__ == '__main__':
    n = 6000
    checks = {
        '0.17 < S < 0.75': min(lo) > 0.17 and max(hi) < 0.75,
        'S(0) < 0.53': S(0.0)[1] < 0.53,
        'S(-0.27) > 0.28': S(-0.27)[0] > 0.28,
        'S(-0.25) < 0.346': S(-0.25)[1] < 0.346,
        'P < -0.4 on [-0.3, 0]': all(P_range(-0.3 * (k + 1) / n, -0.3 * k / n)[1] < -0.4 for k in range(n)),
        'P(-0.481) > -0.25': P_range(-0.481, -0.481)[0] > -0.25,
        'P(-0.9) > 0.43': P_range(-0.9, -0.9)[0] > 0.43,
        'P(-1.06) > 0.8': P_range(-1.06, -1.06)[0] > 0.8,
        'P(1.24) > 0.43': P_range(1.24, 1.24)[0] > 0.43,
        'P(0.2) < -0.36': P_range(0.2, 0.2)[1] < -0.36,
        'P(0.28) < -0.305': P_range(0.28, 0.28)[1] < -0.305,
    }
    for name, ok in checks.items():
        print(name, ':', ok)
    # sequences of Lemma 4.1 with y in [0, 0.33]
    l = [0.3] * 40; u = [0.86] * 40
    for _ in range(200):
        for k in range(39):
            y0, y1 = (0.0, 0.33) if k == 0 else (dn(B0 * l[k - 1]), up(B1 * u[k - 1]))
            l[k] = max(l[k], dn(sqrt(dn(dn(dn(1 + y0) - u[k + 1]) / A1))))
            u[k] = min(u[k], up(sqrt(up(up(up(1 + y1) - l[k + 1]) / A0))))
        l[39] = min(l[1:39]); u[39] = max(u[1:39])      # the tail satisfies the same bounds as the terms n >= 1
    print('sequence bounds:', min(l), max(u), ' inside [0.50, 0.72]:', min(l) > 0.50 and max(u) < 0.72)

"""Test of the recurrences for the curvature and for A in blocks.rs: finite differences with 80 digits on a true
orbit. It proves nothing.
"""

from mpmath import mp, mpf, sqrt, log

mp.dps = 80


# the map
def step(x, y):
    return 1 - mpf(7) / 5 * x * x + y, mpf(3) / 10 * x


x0, y0, m0, k0 = mpf("-0.0689"), mpf("0.2766"), mpf("-0.107"), mpf("0.12")
e = mpf(10) ** -18
n = 14
pt = lambda s: (x0 + s, y0 + m0 * s + k0 / 2 * (1 + m0 * m0) ** mpf("1.5") * s * s)


# orbit of the point s of the curve
def orbit_(s):
    o = [pt(s)]
    for i in range(n):
        o.append(step(*o[-1]))
    return o


O = {i: orbit_(i * e) for i in (-2, -1, 0, 1, 2)}


# derivative by s at step j
def speed_(i, j):
    return tuple((O[i + 1][j][c] - O[i - 1][j][c]) / (2 * e) for c in (0, 1))


u = 1 / sqrt(1 + m0 * m0)
t = (u, m0 * u)
k = k0
a = mpf(0)
worst = 0
for j in range(n):
    x = O[0][j][0]
    g = (t[1] - mpf("2.8") * x * t[0], mpf(".3") * t[0])
    G = sqrt(g[0] ** 2 + g[1] ** 2)
    al = (g[0] * (k * (mpf("2.8") * x * t[1] + t[0]) - mpf("2.8") * t[0] ** 2) - g[1] * mpf(".3") * k * t[1]) / G**2
    k = (-mpf(".3") * k + mpf(".84") * t[0] ** 3) / G**3
    a = (a + al) / G
    t = (g[0] / G, g[1] / G)
    v = speed_(0, j + 1)
    d2 = tuple((O[1][j + 1][c] - 2 * O[0][j + 1][c] + O[-1][j + 1][c]) / e**2 for c in (0, 1))
    V = sqrt(v[0] ** 2 + v[1] ** 2)
    kd = (v[0] * d2[1] - v[1] * d2[0]) / V**3
    l = [log(sqrt(sum(c * c for c in speed_(i, j + 1))) / sqrt(sum(c * c for c in speed_(i, 0)))) for i in (-1, 1)]
    ad = (l[1] - l[0]) / (2 * e) / V
    worst = max(worst, abs(kd - k) / max(abs(k), mpf(10) ** -3), abs(ad - a) / max(abs(a), mpf(10) ** -3))
print(
    "curvature and A over %d steps: largest relative difference %.1e (final A %.4f, final curvature %.5f)"
    % (n, float(worst), float(a), float(k))
)

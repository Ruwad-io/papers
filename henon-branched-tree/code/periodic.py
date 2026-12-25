"""Periodic points of f in Q, certified by the Newton-Kantorovich theorem with exact rational arithmetic.

A cycle of period k is a zero of F_i(x) = 1 - a x_i^2 + b x_{i-1} - x_{i+1} (indices mod k). Let x be an approximate zero, Y an
approximate inverse of DF(x), eta = |Y F(x)|, e = |I - Y DF(x)| and N = |Y| (maximum norms). If eta + (e + 2 a N r) r < r,
the map u -> u - Y F(u) sends the ball of radius r around x to itself and contracts it, so the ball contains a zero of F.
All periodic points in Q are in the attractor Lambda_Q, because f(Q) is contained in Q.
"""
from fractions import Fraction as Fr
import numpy as np

R = Fr(1, 10 ** 9)
a, b = Fr(7, 5), Fr(3, 10)


def certify(x):
    k = len(x)
    J = np.zeros((k, k))
    for i in range(k):
        J[i, i] -= 2.8 * x[i]
        J[i, i - 1] += .3
        J[i, (i + 1) % k] -= 1
    Y = [[Fr(float(v)) for v in row] for row in np.linalg.inv(J)]
    X = [Fr(float(v)) for v in x]
    F = [1 - a * X[i] ** 2 + b * X[i - 1] - X[(i + 1) % k] for i in range(k)]
    eta = max(abs(sum(p * q for p, q in zip(row, F))) for row in Y)
    N = max(sum(map(abs, row)) for row in Y)
    e = 0
    for i in range(k):
        s = 0
        for j in range(k):                       # (Y DF)_{ij}; for k >= 3 column j of DF has the rows j, j+1, j-1
            t = -2 * a * X[j] * Y[i][j] + b * Y[i][(j + 1) % k] - Y[i][j - 1]
            s += abs((i == j) - t)
        e = max(e, s)
    return eta + (e + 2 * a * N * R) * R < R


def cycles(kmax=14, steps=60000):
    """Certified periodic points (x, y), each with error at most 1e-9, found from close returns of one orbit."""
    x, y, orb = .1, .1, []
    for i in range(steps + 100):
        x, y = 1 - 1.4 * x * x + y, .3 * x
        orb.append((x, y))
    orb = np.array(orb[100:])
    pts = {}
    for k in range(3, kmax + 1):
        d = np.abs(orb[k:] - orb[:-k]).max(1)
        for s in np.argsort(d)[:400]:
            u = orb[s:s + k, 0].copy()
            for _ in range(12):
                J = np.zeros((k, k))
                i = np.arange(k)
                J[i, i] = -2.8 * u
                J[i, i - 1] += .3
                J[i, (i + 1) % k] -= 1
                u -= np.linalg.solve(J, 1 - 1.4 * u * u + .3 * np.roll(u, 1) - np.roll(u, -1))
            if not np.abs(u).max() < 1.3 or (round(u[0], 7), round(.3 * u[-1], 7)) in pts:
                continue
            if certify(u):
                for i in range(k):
                    pts[round(u[i], 7), round(.3 * u[i - 1], 7)] = (u[i], .3 * u[i - 1])
    return np.array(list(pts.values()))


if __name__ == '__main__':
    print(len(cycles()), 'certified periodic points')

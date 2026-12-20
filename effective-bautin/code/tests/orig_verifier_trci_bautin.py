"""Contrôle du rayon universel des foyers quadratiques, arithmétique exacte."""

from math import factorial
from fractions import Fraction as T
from sympy import QQ_I
from sympy.polys.rings import ring

R, a, b, c, d, e = ring("a,b,c,d,e", QQ_I)
J = QQ_I(0, 1)


def recurrence(mode, N):
    A = 2 * b if mode == 3 else a
    C = c if mode == 1 else 0
    q = [d + J * e, b, A + J * C]
    p = [A - J * C, b, d - J * e]
    H = [R.zero, R.one, R.zero]
    for n in range(3, N + 1):
        m = [R.zero for i in range(n + 1)]
        for i, h in enumerate(H):
            if not h:
                continue
            for j in range(3):
                if i:
                    m[i + j - 1] += i * q[j] * h
                if n - 1 - i:
                    m[i + j] += (n - 1 - i) * p[j] * h
        H = [v * J / (2 * i - n) if 2 * i != n else R.zero for i, v in enumerate(m)]
        if n % 2 == 0:
            yield n - 2, m[n // 2]


def poids(p):
    def rationnel(t):
        return T(int(t.numerator), int(t.denominator))

    return sum(
        (abs(rationnel(v.x)) + abs(rationnel(v.y))) * T(2) ** (i - ell - m)
        for (i, j, k, ell, m), v in p.items()
    )


def jets():
    g = [
        R.one,
        b * c,
        b * e * (2 * a + b) * (a - 2 * b),
        b**2 * e * (2 * a + b) * (b * b - d * d - e * e),
    ]
    H = {}
    for mode, N in [(3, 20), (2, 12), (1, 6)]:
        for n, v in recurrence(mode, N):
            if mode == 3:
                f = v.exquo(g[3].compose(a, 2 * b))
            elif mode == 2:
                f = (v - g[3] * H[n, 3]).exquo(g[2])
            else:
                f = (v - g[3] * H[n, 3] - g[2] * H[n, 2]).exquo(g[1])
            H[n, mode] = f
            print(mode, n, f if n <= 2 * mode else poids(f), flush=True)
    return H


def maj(d):
    # H_d de degré d
    return factorial(d - 1) * T(5) ** (d - 2) / 2 ** ((d - 2) // 2)


def tests():
    H = jets()
    pi = T(22, 7)
    r = T(1, 250)
    rr = T(1, 240)
    A = T(111, 100)
    L = T(1, 180)
    N = 30
    # Série des solutions sur chaque demi-tour, jusqu'à rr.
    y = A * rr
    m = (L + 5 * y) / (1 - 5 * y)
    assert 1 + pi * m * A < A
    # Terme de pente en lambda.
    gamma = (L + 10 * y + 25 * y * y) / (1 - 5 * y) ** 2
    assert pi * gamma < 1
    v = A / (1 - 5 * y) / (1 - pi * gamma)
    pente = (
        A * v * (1 + sum(T(j, 2) * maj(j) * y ** (j - 2) for j in range(3, N + 1))) - 1
    )
    print("Pente relative", float(pente))
    # Calcul des coefficients sur les rayons jusqu'à r, lambda nul.
    h = 5 * r * pi / (1 - 5 * y)

    def W(n):
        return ((1 - h) ** (-n - 1) - 1) / ((n + 1) * h) / (1 - 5 * y)

    # Contribution du reste après division par un générateur.
    Q = 5 * N * maj(N) * rr ** (N - 1) * A ** (N + 1) / (1 - 5 * y)
    E = []
    for i, base in [(1, T(2)), (2, T(2, 3)), (3, T(5, 4))]:
        assert H[2 * i, i] == -R(int(base.numerator)) / int(base.denominator)
        erreur = W(2 * i) - 1
        for n in range(2 * i + 2, N, 2):
            borne = (
                poids(H[n, i])
                if (n, i) in H
                else 5 * (n + 1) * maj(n + 1) * [None, T(1), T(n, 3), T(4, 5)][i]
            )
            erreur += borne * r ** (n - 2 * i) * W(n) / base
        # n*(r/rr)^n <= rr/(rr-r)
        reste = Q * [None, T(1), rr / (rr - r) / 3, T(4, 5)][i] / (base * r ** (2 * i))
        E.append(erreur + reste)
        print("Générateur", i, float(erreur), float(reste), float(E[-1]))
    # Orbites touchant le disque.
    # Norme réelle du terme quadratique strictement inférieure à quatre.
    assert T(9, 4) ** 2 > 5 and T(3, 4) ** 2 > T(1, 2)
    s = T(1, 750)
    rayon = T(104, 100) * s
    assert 4 * s < L
    J0 = rayon * (4 * s + 4 * rayon) / (1 - 4 * rayon)
    assert s + pi * J0 < rayon
    t = pi * J0
    assert pente < T(636, 1000)
    assert all(v < T(w, 1000) for v, w in zip(E, [176, 291, 356]))
    p = (rayon / r) ** 2
    delta = (1 + t / r + p) ** 3 - 1
    print("Trois paires, défaut du produit", float(delta))
    assert delta < T(451, 1000)
    assert T(36, 100) + delta < T(812, 1000)
    assert T(812, 1000) / T(70, 100) * T(5, 4) / T(2, 3) * r**2 < T(1, 28000)
    assert T(812, 1000) / T(82, 100) * T(5, 4) / 2 * r**4 < T(1, 6000000000)
    k = T(34, 100) * p**3
    facteur = (T(36, 100) + T(30, 100) * delta + k) / (1 - delta - k)
    assert facteur < T(91, 100)
    assert 2 * p**3 * T(5, 4) / 2 * r**6 < T(1, 10**17)
    assert (1 + delta) * (1 + facteur) / (1 - facteur) < 32
    assert T(32 * factorial(31), factorial(25) * 2**25) < 506
    print("Trois paires, marge relative du quotient", float(1 - facteur))


if __name__ == "__main__":
    tests()

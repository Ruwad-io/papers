# Shared definitions for the test scripts (pure Python + Fractions).
# Instance: (x1 v x2 v x3)(x1 v -x2 v -x3)(-x1 v x2 v -x3)(-x1 v -x2 v x3).
from fractions import Fraction as Fr

C = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
EPS = Fr(1, 64)
DELTA = 75 * EPS ** 2


def mean(L):
    return sum(L) / 4


def K(c, s):
    """Clause function K_c(s) = (1/8) prod_i (1 - c_i s_i)."""
    p = 1
    for i in range(3):
        p = p * (1 - c[i] * s[i])
    return p / 8


def rhs_original(s, a):
    """Right-hand side of the ORIGINAL system in physical time t:
       ds_i/dt = sum_c 2 a_c c_i K_ci K_c ,  da_c/dt = a_c K_c ,
       where K_ci = K_c / (1 - c_i s_i) is computed without division."""
    ds = []
    for i in range(3):
        tot = 0
        for m, c in enumerate(C):
            Kci = 1
            for j in range(3):
                if j != i:
                    Kci = Kci * (1 - c[j] * s[j])
            Kci = Kci / 8
            tot = tot + 2 * a[m] * c[i] * Kci * K(c, s)
        ds.append(tot)
    da = [a[m] * K(C[m], s) for m in range(4)]
    return ds, da


def to_new(x, s, a):
    """(v, q, d, B) from (x, s, a); x = exp(t/8)."""
    v = 1 / x
    q = [-x * s[i] for i in range(3)]
    d = [s[i] - mean([a[m] * C[m][i] for m in range(4)]) for i in range(3)]
    B = mean(a) / x
    return v, q, d, B


def to_old(v, q, d, B):
    """(x, s, a) from (v, q, d, B), v > 0."""
    x = 1 / v
    s = [-v * q[i] for i in range(3)]
    a = [x * (B - v * sum(C[m][i] * (d[i] + v * q[i]) for i in range(3))) for m in range(4)]
    return x, s, a


def fgB(v, q, d, B):
    """The quantities f_i, g_i (i = 0,1,2) and B' of formulas (2.6)-(2.9) of the paper."""
    y = [v * q[i] for i in range(3)]
    H = [v * (d[i] + y[i]) for i in range(3)]
    f, g = [], []
    for i in range(3):
        j, k = [t for t in range(3) if t != i]
        mom = (B * y[i] - H[i], -H[k] - y[i] * H[j], -H[j] - y[i] * H[k], B - y[i] * H[i])
        al_f = (y[j] ** 2 + y[k] ** 2 + y[j] ** 2 * y[k] ** 2,
                2 * y[j] * (1 + y[k] ** 2), 2 * y[k] * (1 + y[j] ** 2), 4 * y[j] * y[k])
        al_g = (y[j] ** 2 + y[k] ** 2 + y[j] ** 2 * y[k] ** 2,
                y[j] * (1 + 2 * y[k] ** 2), y[k] * (1 + 2 * y[j] ** 2), 3 * y[j] * y[k])
        f.append(sum(al_f[r] * mom[r] for r in range(4)))
        g.append(sum(al_g[r] * mom[r] for r in range(4)))
    Bp = v * (B * y[0] * y[1] * y[2]
              - sum(H[i] * (y[i] + y[(i + 1) % 3] * y[(i + 2) % 3]) for i in range(3)))
    return f, g, Bp


def field_new(v, q, d, B):
    """Vector field in (v,q,d,B), derivative with respect to x (Lemma 2.3, formulas (2.4)-(2.9)); v > 0."""
    f, g, Bp = fgB(v, q, d, B)
    qp = [(2 * v - B) * q[i] + d[i] - f[i] / v for i in range(3)]
    return -v * v, qp, g, Bp

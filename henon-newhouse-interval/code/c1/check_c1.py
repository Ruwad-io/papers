#!/usr/bin/env python3
"""Independent test of (C1), 60 digits (mpmath), without intervals. It proves nothing.

1. Periodic orbits of K_2 (words of at most 14 signs): min|x|, distance to the boundary of Q, multipliers.
2. Pairs of leaves with a common past of various lengths: |d/dx ln|phi-psi||.

USAGE.  check_c1.py seed n
"""

import sys, random, itertools
from mpmath import mp, mpf, sqrt, log, matrix, eig

mp.dps = 60
a = mpf(7) / 5
b = mpf(3) / 10
random.seed(int(sys.argv[1]))
n = int(sys.argv[2])


def periodic(s):  # signs at the even times, period 2 len(s)
    N = 2 * len(s)
    x = [mpf(".6") * (s[t // 2] if t % 2 == 0 else 1) for t in range(N)]
    for _ in range(4000):
        d = 0
        for t in range(N):
            z = (s[t // 2] if t % 2 == 0 else 1) * sqrt(max((1 + b * x[t - 1] - x[(t + 1) % N]) / a, mpf(".01")))
            d = max(d, abs(z - x[t]))
            x[t] = z
        if d < mpf(10) ** -50:
            break
    return x


V = [
    (mpf("-1.33"), mpf(".42")),
    (mpf("1.32"), mpf(".133")),
    (mpf("1.245"), mpf("-.14")),
    (mpf("-1.06"), mpf("-.5")),
]


# distance to the closest edge of Q, positive inside
def Q(x, y):
    r = []
    for i in range(4):
        (p, q), (u, v) = V[i], V[(i + 1) % 4]
        r.append(((x - p) * (v - q) - (y - q) * (u - p)) / sqrt((u - p) ** 2 + (v - q) ** 2))
    return min(r)


mx = 9
mq = 9
lam = 9
words = [s for L in range(1, 8) for s in itertools.product((1, -1), repeat=L)] + [
    tuple(random.choice((1, -1)) for _ in range(14)) for _ in range(n)
]
for s in words:
    x = periodic(s)
    N = len(x)
    mx = min(mx, min(map(abs, x)))
    mq = min(mq, min(Q(x[t], b * x[t - 1]) for t in range(N)))
    P = (mpf(1), mpf(0))
    R = (mpf(0), mpf(1))  # product of the DF, columns
    for t in range(N):
        P, R = [(-2 * a * x[t] * u + v, b * u) for u, v in (P, R)]
    tr = P[0] + R[1]
    de = b**N
    w = sqrt(tr * tr - 4 * de)
    l = max(abs((tr + w) / 2), abs((tr - w) / 2))
    lam = min(lam, l ** (mpf(1) / (N // 2)))
print(
    "%d periodic orbits: min|x| %.6f, distance to the boundary of Q >= %.4f, multiplier per period of F^2 >= %.4f"
    % (len(words), mx, mq, lam)
)


def leaf(s, x0):  # s=(s_1,s_2,...) signs at the times -2,-4,...; returns y and the slope at x0
    T = 2 * len(s)
    S = [0] + [1 if t % 2 else s[t // 2 - 1] for t in range(1, T + 1)]
    x = [x0] + [mpf(".63") * S[t] for t in range(1, T + 1)] + [mpf(".63")]
    for _ in range(3000):
        d = 0
        for t in range(1, T + 1):
            z = S[t] * sqrt(max((1 + b * x[t + 1] - x[t - 1]) / a, mpf(".01")))
            d = max(d, abs(z - x[t]))
            x[t] = z
        if d < mpf(10) ** -48:
            break
    m = mpf(0)
    for t in range(T, 0, -1):
        m = b / (m - 2 * a * x[t])
    return b * x[1], m


K = 0
where_ = None


# one pair of leaves
def attempt(u, v, x0):
    global K, where_
    (y, m), (z, k) = leaf(u, x0), leaf(v, x0)
    r = abs((m - k) / (y - z))
    if r > K:
        K, where_ = r, (
            "".join("+" if t > 0 else "-" for t in u[:8]),
            "".join("+" if t > 0 else "-" for t in v[:8]),
            float(x0),
        )


tails = [tuple(random.choice((1, -1)) for _ in range(40)) for _ in range(3)] + [
    (1,) * 40,
    (-1,) * 40,
    (1, -1) * 20,
    (-1, 1) * 20,
]
for L in range(0, 4):
    for w in itertools.product((1, -1), repeat=L):
        for x0 in ("-.086", "-.066"):
            for f in tails[3:]:
                for g in tails[3:]:
                    attempt((w + (1,) + f)[:26], (w + (-1,) + g)[:26], mpf(x0))
for _ in range(n):
    w = tuple(random.choice((1, -1)) for _ in range(random.randint(0, 12)))
    attempt(
        (w + (1,) + random.choice(tails))[:40],
        (w + (-1,) + random.choice(tails))[:40],
        mpf(random.uniform(-0.086, -0.066)),
    )
print("derivative of the logarithm of the difference: at most %.4f, reached at" % K, where_)
# bounds printed by c1.py
print("contradictions", [mx >= 0.16047, mq >= 0.0063, lam >= 1.067, K <= 24.513].count(False))

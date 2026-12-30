"""Constants of the special fold (part of (C12)) and speed of the tangency, in ball arithmetic (python-flint).

Independent of c12.py and shorter: all leaves with the 21 signs s0 (the rest of the past is unknown) and
|x0-c0|<=10^-k.

METHOD. The unknown past is replaced by the invariant boxes of ../c1/thickness.py. The central leaf has only
signs + after s0. The orbit of a point is c_t+e_t, where e_{t+1}=-a(x_t+c_t)e_t+b e_{t-1} holds exactly.

ERROR TERMS. Ball arithmetic, 900 bits.

USAGE.  speed.py [k=33]
OUTPUT. min|x| at the times 1..141 (>0.12), |h_142| (>=1.74e30), sigma_1, and the partial sum of the speed for
        the times -41..120. budget.py bounds the remaining terms.
"""

import os, sys, itertools

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "c1"))
from thickness import *

ctx.prec = 900
a = arb(7) / 5
b = arb(3) / 10
c0 = arb("-0.0690833686590574868861694214997928").mid()
EPS = arb(10) ** -(int(sys.argv[1]) if len(sys.argv) > 1 else 33)
# fold of the central leaf, and the 21 signs of C_0
s0 = [1 if z == "+" else -1 for z in "+-+-+-+--------++--++"]
n = len(s0)
m = n + 45
s1 = s0 + [1] * (m - n)
smaller = lambda p, q: q if float(q.rad()) < float(p.rad()) else p
sg = lambda s, t: 1 if t % 2 else s[t // 2 - 1]


def ctxs(k):  # contexts of the even time -2k; the symbols after s0 are unknown
    p = [(s0[j - 1],) if j <= n else (1, -1) for j in range(k + R, k - 1, -1)]
    f = [s0[j - 1] for j in range(k - 1, max(k - 1 - R, 0), -1)]
    f += ([2] + [3] * R)[: R - len(f)] if len(f) < R else []
    return [tuple(z) + tuple(f) for z in itertools.product(*p)]


# improves the boxes of the orbit X with the signs s
def tighten(X, s, N, rounds):
    for _ in range(rounds):
        for t in range(1, 2 * N + 1):
            q = (1 + b * X[t + 1] - X[t - 1]) / a
            if bool(q > 0):
                X[t] = smaller(X[t], sg(s, t) * q.sqrt())
    return X


# 1. all leaves
X = [c0 + arb(0, 1) * EPS]
for k in range(1, n + 1):
    L = ctxs(k)
    X += [uni([O[z[1:]] for z in L]), uni([E[z] for z in L])]
X.append(uni([O[z] for z in OC if z[R] == s0[-1]]))
X = tighten(X, s0, n, 200)
# 2. central leaf
odd_box = arb("0.755") + arb(0, "0.425")
pr_ = lambda s: s * (arb("0.49") + arb(0, "0.37"))
Z = [c0] + X[1 : 2 * n + 1] + [odd_box if t % 2 else pr_(1) for t in range(2 * n + 1, 2 * m + 1)] + [odd_box]
Z = tighten(Z, s1, m, 700)
# 3. distance of the leaves: delta_-1=delta_-(2n+2) prod rho_t
r = arb(0)
p = arb(1)
for t in range(1, 2 * n + 2):
    r = b / (2 * a * X[t] + r)
    p *= abs(r)
gap = (b * p * arb("1.72")).upper()
slope = (b / (2 * a * X[1] - b)).upper()
Y0 = b * Z[1] + arb(0, 1) * (gap + slope * EPS)
print(
    "central leaf, radius %.1e; distance of the leaves <= %.1e; effect of x0 <= %.1e"
    % (float((b * Z[1]).rad()), float(gap), float(slope * EPS))
)
# 4. future: x_t=c_t+e_t, e_{t+1}=-a(x_t+c_t)e_t+b e_{t-1} exactly
e0 = X[0] - c0
e1 = -a * (X[0] + c0) * e0 + (Y0 - b * Z[1])
u0, u1, v0, v1 = arb(0), arb(1), arb(1), arb(0)
c, d = c0, 1 - a * c0 * c0 + b * Z[1]
o = []
for t in range(1, 143):
    q = d + u1 * e1 + v1 * e0
    o.append(q)
    h = -a * (q + d)
    u0, u1 = u1, h * u1 + b * u0
    v0, v1 = v1, h * v1 + b * v0
    c, d = d, 1 - a * d * d + b * c
mn = min(float(abs(q).lower()) for q in o[:141])
print(
    "time 1: (%s, %s); radius at time 141 %.1e; min|x| at times 1..141 >= %.6f, >0.12 %s"
    % (o[0].str(9, radius=False), (b * X[0]).str(9, radius=False), float(o[140].rad()), mn, mn > 0.12)
)
h0, h1 = arb(1), arb(0)
for q in o[:141]:
    h0, h1 = -2 * a * q * h0 + h1, b * h0
H = (h0 * h0 + h1 * h1).sqrt()
print("|h_142| >= %.4e, >=1.74e30 %s" % (float(H.lower()), bool(H > arb("1.74e30"))))
# 5. contracted direction, arbitrary in [-0.7,0.7] at time 126, and speed
S = {}
t = arb(0, "0.7")
for k in range(125, 0, -1):
    t = 1 / (b * t + 2 * a * o[k - 1])
    S[k] = t
p = arb(1)
v = arb(0)
for k in range(1, 121):
    p = -S[k] * p
    v -= p * o[k - 1] ** 2
M = [None] * (2 * n + 2)
M[-1] = arb(0, "0.7")
for k in range(2 * n, -1, -1):
    M[k] = b / (-2 * a * X[k + 1] + M[k + 1])
p = arb(1)
for k in range(0, 2 * n):
    v -= p * X[k] ** 2
    p = -M[k] * p
print("sigma_1", S[1].str(12), "speed, times -%d..120:" % (2 * n - 1), v.str(9))
D = M[0] - 2 * a * X[0] - b * S[1]
print("fold condition at c0: |D| <= %.1e" % float(abs(D).upper()))

"""Second check of certificate.json, written separately: standard library only,
exponentials bounded by rational Taylor sums, every length covered by the certificate,
plus a direct test of both claims on all texts of length <= L."""
import json, itertools, sys, math
from fractions import Fraction as F
M = {k: v for k, v in json.load(open("model.json")).items()}
g = lambda k: (lambda f, d: f(f, M[k][0], d))(lambda f, x, d: [f(f, y, d) for y in x] if isinstance(x, list) else F(x, d), M[k][1])
E, Q, K, O, W, b, u, c0 = (g(k) for k in ("E", "Q", "K", "O", "W", "b", "u", "c"))
c0 = c0[0]
def bounds(x):
    """rational lo <= e^x <= hi for |x| < 1"""
    s = t = F(1)
    for k in range(1, 30): t = t * x / k; s += t
    r = 2 * abs(t); return s - r, s + r
score = [sum(sum(K[r][k] * E[i][k] for k in range(4)) * sum(Q[r][k] * E[3][k] for k in range(4)) for r in range(4)) / 2 for i in range(4)]
ex = [bounds(x) for x in score]
hid = [[E[3][k] + sum(O[k][l] * E[i][l] for l in range(4)) for k in range(4)] for i in range(4)]
pre = [[sum(W[j][k] * hid[i][k] for k in range(4)) + b[j] for j in range(8)] for i in range(4)]
C = json.load(open("certificate.json"))
for name, sign in (("accept", -1), ("reject", 1)):
    r = F(C[name][0]); certs = C[name][1]; ok = len(certs) == 256
    P = [[1, -r, 0, -1] if sign < 0 else [-r, 1, 0, -1], [3, 3, -1, 0]]
    for pat, lam in zip(itertools.product([0, 1], repeat=8), certs):
        lam = [F(x) for x in lam]; ok &= len(lam) == 11 and min(lam) >= 0
        for i in range(4):
            h = sum(lam[j] * (pre[i][j] if pat[j] else -pre[i][j]) for j in range(8))
            h += lam[8] * sign * (c0 + sum(u[j] * pre[i][j] for j in range(8) if pat[j]))
            rest = lam[9] * P[0][i] + lam[10] * P[1][i]
            ok &= max(h * ex[i][0], h * ex[i][1]) + rest < 0
    print(name, "ratio", r, "certificate valid:", ok)
w = [math.exp(float(x)) for x in score]; pf = [[float(x) for x in p] for p in pre]; uf = [float(x) for x in u]
def out(n):
    t = [w[i] * n[i] for i in range(4)]; D = sum(t)
    return float(c0) + sum(uf[j] * max(0, sum(t[i] * pf[i][j] for i in range(4)) / D) for j in range(8))
L = int(sys.argv[1]); cnt = bad = 0; top = None; small = float('inf')
for A in range(L + 1):
    for B in range(L + 1 - A):
        for c in range(min(L - A - B, 3 * (A + B)) + 1):
            if A == B: continue
            o = out((A, B, c, 1)); small = min(small, abs(o))
            if B >= A + 1: cnt += 1; bad += not o < 0
            elif 100 * A >= 113 * B + 100: cnt += 1; bad += not o > 0
            elif o <= 0 and A > B and B and (top is None or F(A - 1, B) > top[0]): top = (F(A - 1, B), (A, B, c), o)
print("texts tested up to length", L, ":", cnt, "violations:", bad, "; smallest |o| seen: %.3g (double precision error is below 1e-12 here)" % small)
print("largest ratio (#a-1)/#b with an error:", top and (float(top[0]), top[1], top[2]))

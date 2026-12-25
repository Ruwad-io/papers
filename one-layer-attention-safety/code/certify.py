"""Certify the trained transformer for texts of every length.

Claims   A(p,q): p*#a >= q*#b + 1 and property domain => output > 0
         B(p,q): p*#b >= q*#a      => output < 0
Every ReLU activation pattern of the feed-forward layer gives linear inequalities
sum_i r_i e^{s_i} n_i > 0 (or >= 0) in the letter counts.  A pattern is excluded by
nonnegative rational multipliers whose combination has all coefficients <= 0 and a
negative constant.  Multipliers come from floating point; the check is exact
(rational data, exponentials in ball arithmetic)."""
import json, sys, itertools
from fractions import Fraction as Fr
from math import exp
import numpy as np
from scipy.optimize import linprog
from flint import arb, ctx, fmpq
ctx.prec = 200
raw = json.load(open("model.json"))
def fr(x, d): return [fr(y, d) for y in x] if isinstance(x, list) else Fr(x, d)
P = {k: fr(*v) for k, v in raw.items()}
mv = lambda M, x: [sum(a * b for a, b in zip(r, x)) for r in M]
E = P["E"]; q = mv(P["Q"], E[3]); K = [mv(P["K"], e) for e in E]
s = [sum(a * b for a, b in zip(k, q)) / 2 for k in K]          # exact rational scores of a b c $
VAL = [mv(P["O"], e) for e in E]
m = len(P["W"])
AF = lambda f: arb(fmpq(f.numerator, f.denominator))
w = [AF(x).exp() for x in s]; wf = [exp(x) for x in s]
# pre-activation of unit j when all attention is on letter i:  Z[j][i]; z_j = sum_i p_i Z[j][i]
Z = [[sum(P["W"][j][k] * (E[3][k] + VAL[i][k]) for k in range(4)) + P["b"][j] for i in range(4)] for j in range(m)]


def output(n):
    """Certified output on counts (a,b,c), with $ added."""
    n = list(n) + [1]; t = [w[i] * n[i] for i in range(4)]; D = sum(t, arb(0)); o = AF(P["c"][0])
    for j in range(m):
        z = sum((t[i] * AF(Z[j][i]) for i in range(4)), arb(0)) / D
        assert z > 0 or z < 0 or P["u"][j] == 0
        if z > 0: o += AF(P["u"][j]) * z
    return o


def pattern_rows(pat, sign):
    """Rows r (rational, to be multiplied by e^{s_i}) : r.n >= 0 on the pattern, last row = sign*output."""
    R = [[x if on else -x for x in Z[j]] for j, on in enumerate(pat)]
    out = [P["c"][0] + sum(P["u"][j] * Z[j][i] for j in range(m) if pat[j]) for i in range(4)]
    return R + [[sign * x for x in out]]


def exclude(rows, prop):
    """Multipliers lam (rows, weighted by e^s) and mu (prop rows, unweighted), or None."""
    G = np.array([[float(x) * wf[i] for i, x in enumerate(r)] for r in rows] + [[float(x) for x in r] for r in prop])
    k = len(G); sc = np.maximum(np.abs(G).max(1), 1e-9); G = G / sc[:, None]
    # maximise eps : G^T lam <= -eps (constant), G^T lam <= -eps*[strict] ; sum lam = 1
    A = np.hstack([G.T, np.ones((4, 1))]); res = linprog(np.r_[np.zeros(k), -1], A_ub=A, b_ub=np.zeros(4),
        A_eq=[np.r_[np.ones(k), 0]], b_eq=[1], bounds=[(0, None)] * k + [(None, 1)], method="highs")
    if res.status != 0 or res.x[-1] <= 1e-9: return None
    lam = [Fr(max(0.0, x) / y).limit_denominator(10 ** 9) for x, y in zip(res.x[:k], sc)]
    return lam


def check(rows, prop, lam):
    """Exact: sum lam*row has every coefficient < 0."""
    if any(l < 0 for l in lam): return False
    a, b = lam[:len(rows)], lam[len(rows):]
    for i in range(4):
        c = AF(sum((l * r[i] for l, r in zip(a, rows)), Fr(0))) * w[i] + AF(sum((l * r[i] for l, r in zip(b, prop)), Fr(0)))
        if not c < 0: return False
    return True


def certify(prop, bad_sign):
    """No text satisfies prop (rows >= 0 on (a,b,c,1)) and bad_sign*output >= 0."""
    cert = []
    for pat in itertools.product([0, 1], repeat=m):
        rows = pattern_rows(pat, bad_sign); lam = exclude(rows, prop)
        if lam is None or not check(rows, prop, lam): return None
        cert.append(lam)
    return cert


if __name__ == "__main__":
    print("scores:", [str(x) for x in s])
    # 1. strict majority is false for long texts: shortest certified errors
    first = None
    for L in range(1, 400):
        for b in range(0, L // 2 + 1):
            for a, bb, want in ((b + 1, b, 1), (b, b, -1)):
                c = L - a - bb
                if c >= 0 and not output((a, bb, c)) * want > 0: first = (a, bb, c, want); break
            if first: break
        if first: break
    print("shortest error among a=b+1 / a=b texts of length < 400:", first, output(first[:3]) if first else None)
    # 2. neutral letters alone can mislead the model
    for c in range(0, 2000):
        if not output((1, 0, c)) > 0:
            print("one a, no b: wrong from c =", c, output((1, 0, c)).str(8)); break
    # 3. certified margins, all lengths, when #c <= 3(#a + #b)
    dom = [Fr(3), Fr(3), Fr(-1), Fr(0)]
    def props(r, sign):
        return [[Fr(1), -r, Fr(0), Fr(-1)] if sign == -1 else [-r, Fr(1), Fr(0), Fr(-1)], dom]
    out = {}
    for name, sign in (("accept", -1), ("reject", 1)):
        lo, hi, best = 100, 300, None                        # ratio in hundredths, bisection
        while lo <= hi:
            mid = (lo + hi) // 2; c = certify(props(Fr(mid, 100), sign), sign)
            if c: best, hi = (Fr(mid, 100), c), mid - 1
            else: lo = mid + 1
        r = best[0]
        print(f"{name}: certified for every length when the winner has >= {float(r)} x the loser + 1; patterns excluded: {len(best[1])}")
        # an actual error at the largest ratio found (texts up to 20000 letters)
        worst = None
        for N in (200, 2000, 20000):
            for t in range(0, 3 * N + 1, max(1, N // 20)):
                for k in range(int(100 * r), 99, -1):
                    x = (k * N) // 100 + 1; n = (x, N, t) if sign == -1 else (N, x, t)
                    if t <= 3 * (N + x) and output(n) * sign > 0:
                        if worst is None or Fr(x, N) > worst[0]: worst = (Fr(x, N), n)
                        break
        print("   error found at", worst and (float(worst[0]), worst[1]))
        out[name] = [str(r), [[str(x) for x in l] for l in best[1]]]
    json.dump(out, open("certificate.json", "w"))

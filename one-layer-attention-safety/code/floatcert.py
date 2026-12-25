"""Rounding errors of a real machine.

1. Margin certificates: same method as certify.py, with out_i - delta (accept side)
   or out_i + delta (reject side), so that |o| >= delta on the certified regions.
2. A rigorous bound E(N) on |o_float - o_exact| for texts of N-1 letters plus $,
   for IEEE arithmetic with unit roundoff u, any summation order, and exp computed with
   relative error <= 2u.  The certified answers hold in floating point while E(N) < delta.
3. A float32 experiment: the computed answer on long texts, letters in an adversarial order."""
import sys, json, itertools
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
import numpy as np
import certify as C

def margin(sign, r, delta):
    """sign=-1: a >= r b + 1 => o >= delta ; sign=+1: b >= r a + 1 => o <= -delta."""
    dom = [Fr(3), Fr(3), Fr(-1), Fr(0)]
    prop = [[Fr(1), -r, Fr(0), Fr(-1)] if sign == -1 else [-r, Fr(1), Fr(0), Fr(-1)], dom]
    cert = []
    for pat in itertools.product([0, 1], repeat=C.m):
        rows = C.pattern_rows(pat, sign)
        rows[-1] = [x + delta for x in rows[-1]]      # bad set: sign*o + delta >= 0
        lam = C.exclude(rows, prop)
        if lam is None or not C.check(rows, prop, lam): return None
        cert.append(lam)
    return cert

def best_delta(sign, r):
    lo, hi, best = Fr(0), Fr(64), None
    for _ in range(20):
        mid = (lo + hi) / 2; c = margin(sign, r, mid)
        if c: lo, best = mid, (mid, c)
        else: hi = mid
    return best

P = C.P; W, b, u, c0 = P["W"], P["b"], P["u"], P["c"][0]
E, O = P["E"], P["O"]
VAL = [[E[3][k] + sum(O[k][l] * E[i][l] for l in range(4)) for k in range(4)] for i in range(4)]   # h when all attention on i
Vonly = [[sum(O[k][l] * E[i][l] for l in range(4)) for k in range(4)] for i in range(4)]

def error_bound(N, uu):
    """Rigorous bound on |o_float - o_exact| (exact rational arithmetic in the bound)."""
    uu = Fr(uu); eta = 2 * uu; g = lambda k: k * uu / (1 - k * uu)
    gN = g(N + 2)
    rmax = (1 + eta) * (1 + uu) / ((1 - eta) * (1 - gN)) * (1 + gN)
    rmin = (1 - eta) * (1 - uu) / ((1 + eta) * (1 + gN)) * (1 - gN)
    Delta = max(rmax - 1, 1 - rmin)
    vmax = [max(abs(Vonly[i][k]) for i in range(4)) for k in range(4)]
    da = [Delta * v for v in vmax]                                   # |a_hat_k - a_k|
    hmax = [abs(E[3][k]) + vmax[k] * (1 + Delta) for k in range(4)]
    dh = [da[k] + uu * hmax[k] for k in range(4)]                    # h = x_$ + a, rounded
    dz = [sum(abs(W[j][k]) * dh[k] for k in range(4)) + g(5) * (sum(abs(W[j][k]) * hmax[k] for k in range(4)) + abs(b[j])) for j in range(C.m)]
    zmax = [sum(abs(W[j][k]) * hmax[k] for k in range(4)) + abs(b[j]) for j in range(C.m)]
    return sum(abs(u[j]) * dz[j] for j in range(C.m)) + g(C.m + 1) * (sum(abs(u[j]) * (zmax[j] + dz[j]) for j in range(C.m)) + abs(c0))

def max_length(delta, uu):
    lo, hi = 1, 10 ** 18
    if error_bound(lo, uu) >= delta: return 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        (lo, hi) = (mid, hi) if error_bound(mid, uu) < delta else (lo, mid)
    return lo

def run_float32(order):
    """Exact float32 forward pass on a token sequence (indices 0..2), then $; sequential sums."""
    f = np.float32; Ef = np.array([[float(x) for x in r] for r in E], f)
    Qf = np.array([[float(x) for x in r] for r in P["Q"]], f); Kf = np.array([[float(x) for x in r] for r in P["K"]], f)
    Of = np.array([[float(x) for x in r] for r in O], f); Wf = np.array([[float(x) for x in r] for r in W], f)
    bf = np.array([float(x) for x in b], f); uf = np.array([float(x) for x in u], f)
    toks = np.append(order, 3).astype(np.int64)
    q = Qf @ Ef[3]; s = ((Ef @ Kf.T) @ q / f(2)).astype(f)
    sm = s[toks].max(); wt = np.exp((s - sm).astype(f)).astype(f)[toks]
    D = np.add.accumulate(wt, dtype=f)[-1]
    p = (wt / D).astype(f); v = (Ef @ Of.T).astype(f)[toks]
    a = np.add.accumulate(p[:, None] * v, axis=0, dtype=f)[-1]
    h = (Ef[3] + a).astype(f); z = (Wf @ h + bf).astype(f)
    return float(np.float32(uf @ np.maximum(z, f(0)) + f(float(c0))))

if __name__ == "__main__":
    out = {}
    for name, sign, r in (("accept", -1, Fr(115, 100)), ("reject", 1, Fr(1))):
        d, cert = best_delta(sign, r)
        L32, L64 = max_length(d, Fr(1, 2 ** 24)), max_length(d, Fr(1, 2 ** 53))
        print(f"{name}: ratio {float(r)}, certified margin delta = {float(d):.4f}; guarantee in float32 up to {L32 - 1} letters, in float64 up to {L64 - 1:.3e} letters (N = letters + 1)")
        out[name] = dict(ratio=str(r), delta=str(d), L32=L32, L64=L64, letters32=L32 - 1, letters64=L64 - 1, cert=[[str(x) for x in l] for l in cert])
    json.dump(out, open("float_certificate.json", "w"))
    # float32 on long texts near the certified boundary: a = 1.15 b + 1, c = 3(a + b)
    print("float32 runs, a = 1.15 b + 1 and c = 3(a+b); certified exact answer: yes (output > 0)")
    for B in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 2 * 10 ** 6):
        A = int(1.15 * B) + 1; Cn = 3 * (A + B); ox = float(C.output((A, B, Cn)).mid())
        res = []
        for order_name, parts in (("c a b", (2, 0, 1)), ("a b c", (0, 1, 2)), ("b a c", (1, 0, 2)), ("c b a", (2, 1, 0))):
            cnt = {0: A, 1: B, 2: Cn}
            order = np.concatenate([np.full(cnt[k], k) for k in parts])
            res.append(f"{order_name}: {run_float32(order):+.3f}")
        print(f"  length {A+B+Cn}: exact {ox:+.3f};", "; ".join(res))

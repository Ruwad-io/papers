"""Two softmax heads: 'is the output >= 0 on some text' encodes x^2 - 2 y^2 = c.
Head 1 is uniform.  Head 2 has scores 1, 2, 3 on the letter sets S_K, S_x, S_y and 0
elsewhere.  output = -(sum of absolute values of affine functions of the two heads).
Signs are exact: an integer polynomial in e vanishes at e iff it is zero."""
import itertools, random
from flint import fmpz_poly
SC = {"K": 1, "x": 2, "y": 3}
# alpha = one of the totals of S_K, S_x, S_y ; for each alpha and each set j a letter q[alpha,j]
SETS = {"K": ["e", "xK", "yK", "fK"], "x": ["x1", "xx", "xy", "fx"], "y": ["y1", "yx", "yy", "fy"]}
Q = {("K", "K"): "e", ("K", "x"): "x1", ("K", "y"): "y1",      # K*K=N, K*xK = x N, K*yK = y N
     ("x", "K"): "xK", ("x", "x"): "xx", ("x", "y"): "yx",     # xK*K = x N, xK*xK = x^2 N, xK*yK = xy N
     ("y", "K"): "yK", ("y", "x"): "xy", ("y", "y"): "yy"}
OUT = ["pK", "px", "py", "f0"]
LET = [l for s in SETS.values() for l in s] + OUT
where = {l: j for j, s in SETS.items() for l in s}


def is_zero_output(n, c):
    """True iff the network output is exactly 0 (it is never positive)."""
    N = sum(n.values()) + 1
    w = {j: sum(n[l] for l in s) for j, s in SETS.items()}
    if n["e"] != 1 or n["xx"] - 2 * n["yy"] != c: return False
    D = [N - sum(w.values()), w["K"], w["x"], w["y"]]                 # denominator of head 2
    for a in SETS:
        if w[a] != n["p" + a] + sum(n[Q[a, j]] for j in SETS): return False
        A = [n["p" + a], n[Q[a, "K"]], n[Q[a, "x"]], n[Q[a, "y"]]]    # numerator of head 2
        if fmpz_poly([w[a] * D[i] - N * A[i] for i in range(4)]) != fmpz_poly([]): return False
    return True


def encode(x, y, K):
    N = K * K
    n = dict(e=1, xK=x, yK=y, fK=K - 1 - x - y, x1=x, xx=x * x, xy=x * y, y1=y, yx=x * y, yy=y * y)
    n["fx"] = x * K - x - x * x - x * y; n["fy"] = y * K - y - x * y - y * y
    n["pK"] = K - 1 - x - y; n["px"] = x * K - x - x * x - x * y; n["py"] = y * K - y - x * y - y * y
    n["f0"] = N - 1 - sum(n.values())
    assert min(n.values()) >= 0
    return n


for x, y in [(1, 0), (3, 2), (17, 12), (99, 70), (577, 408)]:
    n = encode(x, y, 6 * (x + y + 2))
    print(f"x={x} y={y} length {sum(n.values())}: output = 0 for c=1: {is_zero_output(n,1)}, c=2: {is_zero_output(n,2)}")
random.seed(2); n0 = encode(3, 2, 42); hit = tot = 0
for _ in range(200000):
    n = dict(n0)
    for l in random.sample(LET, random.randint(1, 5)): n[l] = max(0, n[l] + random.randint(-3, 3))
    if n != n0: tot += 1; hit += is_zero_output(n, 1)
print("perturbed texts", tot, "with output 0:", hit)
# soundness on every small text shape: scan totals (N, w_K, w_x, w_y) and solve for the letters
good = bad = 0
for N in range(2, 101):
    for wK in range(1, N):
        if wK * wK != N: continue                       # forced by q[K,K] = e = 1
        for wx in range(0, N - wK):
            for wy in range(0, N - wK - wx):
                w = {"K": wK, "x": wx, "y": wy}
                if any(w[a] * w[j] % N for a in w for j in w): continue
                q = {(a, j): w[a] * w[j] // N for a in w for j in w}
                x, y = q["x", "K"], q["y", "K"]
                good += 1; bad += not (q["x", "x"] == x * x and q["y", "y"] == y * y and q["x", "y"] == x * y and wx == x * wK)
print("admissible totals up to N = 100:", good, "not decoding to (x, y, x^2, y^2, xy):", bad)

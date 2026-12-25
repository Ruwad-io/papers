"""One softmax layer with several heads encodes Diophantine equations.
Transformer for x^2 - 2 y^2 = c.  Every head reads the letter counts through a
softmax; acceptance is the minimum of affine functions of the head outputs.
All signs are certified by ball arithmetic."""
import itertools, random, sys
from flint import arb, ctx
ctx.prec = 300
E1 = arb(1).exp()                      # score 1 on S
T = (arb(1) / 4).exp()                 # score 1/4 on $ in the tolerance head


def gadget_exhaustive(M):
    """|alpha/N - A/D| < 1/N - 1/D'  <=>  alpha*w = q*N  (A = p + e q, p = alpha - q)."""
    bad = tot = 0
    for N in range(2, M + 1):
        tol = 1 / arb(N) - 1 / (N + T - 1)
        for w in range(0, N):
            D = (N - w) + E1 * w
            for al in range(0, N + 1):
                for q in range(0, min(w, al) + 1):
                    if al - q > N - w:
                        continue
                    d = abs(arb(al) / N - ((al - q) + E1 * q) / D)
                    yes = d < tol
                    assert yes or d > tol
                    bad += yes != (al * w == q * N)
                    tot += 1
    return tot, bad


LET = "e x y fK u fx v fy pK px py pu pv f0".split()
S = {"K": ["e", "x", "y", "fK"], "x": ["u", "fx"], "y": ["v", "fy"]}
# relations alpha * n(S) = q * N ; alpha is a set of letters, q a letter of S, p a letter outside S
REL = [("K", S["K"], "e", "pK"), ("K", S["x"], "x", "px"), ("K", S["y"], "y", "py"),
       ("x", S["x"], "u", "pu"), ("y", S["y"], "v", "pv")]


def head(score, value, n):
    """softmax average at the last position; the end marker $ has count 1."""
    num = den = arb(0)
    for l, c in list(n.items()) + [("$", 1)]:
        w = score.get(l, arb(1)) * c
        den += w
        num += w * value.get(l, 0)
    return num / den


def accepts(n, c):
    f = lambda val: head({}, val, n)                       # uniform head
    one = f({"e": 1})                                      # = 1/N once n_e = 1
    slack = []
    def zero(form):                                        # integer form = 0 (constant on $)
        z = f(form); slack.extend([f({"$": 1}) - z, f({"$": 1}) + z])
    zero({"e": 1, "$": -1})
    zero({"u": 1, "v": -2, "$": -c})
    tol = one - head({"$": T}, {"e": 1}, n)                # tolerance head
    for s, al, q, p in REL:
        form = {}
        for l in al: form[l] = form.get(l, 0) + 1
        form[q] = form.get(q, 0) - 1; form[p] = form.get(p, 0) - 1
        zero(form)
        d = f({l: 1 for l in al}) - head({l: E1 for l in S[s]}, {q: 1, p: 1}, n)
        slack += [tol - d, tol + d]
    if all(v > 0 for v in slack): return True
    assert any(v < 0 or v.contains(0) for v in slack)
    return False


def encode(x, y, K):
    N = K * K
    n = dict(e=1, x=x, y=y, fK=K - 1 - x - y, u=x * x, fx=x * K - x * x, v=y * y, fy=y * K - y * y,
             pK=K - 1, px=x * K - x, py=y * K - y, pu=x * K - x * x, pv=y * K - y * y)
    n["f0"] = N - 1 - sum(n.values())
    assert min(n.values()) >= 0
    return n


if __name__ == "__main__":
    print("gadget: cases, errors =", gadget_exhaustive(int(sys.argv[1])))
    for x, y in [(1, 0), (3, 2), (17, 12), (99, 70)]:
        n = encode(x, y, 6 * (x + y + 2))
        print(f"x={x} y={y}: length {sum(n.values())}, accepted for c=1: {accepts(n,1)}, for c=2: {accepts(n,2)}")
    random.seed(1); acc = tot = 0
    n0 = encode(3, 2, 42)
    for _ in range(4000):                                  # perturbed words must be rejected
        n = dict(n0)
        for l in random.sample(LET, random.randint(1, 4)):
            n[l] = max(0, n[l] + random.randint(-3, 3))
        if n == n0: continue
        tot += 1; acc += accepts(n, 1)
    print("perturbed words:", tot, "accepted:", acc)

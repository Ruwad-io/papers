"""Independent verifier for the covering certificate (file witness.json).

Written in Python on python-flint (the Arb library: rigorous ball arithmetic), independently of the Rust code of
dynacert (directed-rounding f64 intervals and MPFR). Nothing is shared: the construction of the increments from the
payoff matrices, the softmax, the exact inverse of the charts (fmpq_mat), the tests (M), (S), (D) and the spectral
radius (Collatz-Wielandt in exact rationals) are rewritten here. Naive ball evaluation with bisection (no mean value
form: this verifier is deliberately simpler than the first one).

Usage: python3 judge_arb.py certificate.json   (a single certificate, or a file with "certificates").
"""
import json
import sys
from fractions import Fraction
from itertools import product

from flint import arb, fmpq, fmpq_mat

DEPTH = 22  # maximal bisection depth per test (the naive verifier needs more depth than the first one)


def interval(v):
    """Payoff or step entry: rational "p/q" or interval ["lo", "hi"] -> (Fraction, Fraction)."""
    if isinstance(v, list):
        return Fraction(v[0]), Fraction(v[1])
    x = Fraction(v)
    return x, x


def ball(lo, hi):
    """Arb ball containing [lo, hi] (lo, hi rational)."""
    a = arb(fmpq(lo.numerator, lo.denominator))
    b = arb(fmpq(hi.numerator, hi.denominator))
    return a.union(b)


def increments(game):
    """Hedge increments in cumulative payoffs: per coordinate, a list of (probability indices, arb coefficient)."""
    if game.get("population", False):
        return increments_population(game)
    k = game["strategies"]
    sign = 1 if game.get("kind", "payoff") == "payoff" else -1
    steps = [interval(s) for s in game["steps"]]
    pay = [[interval(a) for a in p] for p in game["payoffs"]]
    profiles = list(product(*[range(ki) for ki in k]))  # lexicographic order = row by row
    index = {p: i for i, p in enumerate(profiles)}
    poff = [sum(k[:i]) for i in range(len(k))]
    inc = []
    for i, ki in enumerate(k):
        for s in range(1, ki):
            terms = []
            for prof in profiles:
                if prof[i] != 0:
                    continue
                ps = list(prof)
                ps[i] = s
                a, a0 = pay[i][index[tuple(ps)]], pay[i][index[prof]]
                d = (a[0] - a0[1], a[1] - a0[0])
                cands = [sign * x * y for x in steps[i] for y in d]
                c = ball(min(cands), max(cands))
                vars_ = [poff[j] + prof[j] for j in range(len(k)) if j != i]
                terms.append((vars_, c))
            inc.append(terms)
    return k, poff, inc


def increments_population(game):
    """Population (nonatomic) game: strategy s earns sum_f a[s][f] x_f (x = population shares)."""
    (k,) = game["strategies"]
    sign = 1 if game.get("kind", "payoff") == "payoff" else -1
    (step,) = [interval(s) for s in game["steps"]]
    a = [interval(v) for v in game["payoffs"][0]]
    inc = []
    for s in range(1, k):
        terms = []
        for f in range(k):
            hi_, lo_ = a[s * k + f], a[f]
            d = (hi_[0] - lo_[1], hi_[1] - lo_[0])
            cands = [sign * x * y for x in step for y in d]
            terms.append(([f], ball(min(cands), max(cands))))
        inc.append(terms)
    return [k], [0], inc


def probs(k, poff, w):
    """Softmax per player (strategy 0 as reference) on balls: monotone formula, lower and upper bounds."""
    out = [None] * sum(k)
    off = 0
    for i, ki in enumerate(k):
        ws = w[off:off + ki - 1]
        lo = [arb(x.lower()).exp() for x in ws]
        hi = [arb(x.upper()).exp() for x in ws]
        out[poff[i]] = (1 / (1 + sum(hi))).union(1 / (1 + sum(lo)))
        for s in range(ki - 1):
            mn = lo[s] / (1 + lo[s] + sum(h for t, h in enumerate(hi) if t != s))
            mx = hi[s] / (1 + hi[s] + sum(l for t, l in enumerate(lo) if t != s))
            out[poff[i] + s + 1] = mn.union(mx)
        off += ki - 1
    return out


class Chart:
    def __init__(self, d):
        self.c = [Fraction(x) for x in d["c"]]
        self.m = [[Fraction(x) for x in r] for r in d["m"]]
        self.u = d["u"]
        n = len(self.c)
        M = fmpq_mat(n, n, [fmpq(x.numerator, x.denominator) for r in self.m for x in r])
        L = M.inv()
        self.l = [[arb(L[i, j]) for j in range(n)] for i in range(n)]

    def point(self, z):
        n = len(self.c)
        return [arb(fmpq(self.c[i].numerator, self.c[i].denominator))
                + sum(arb(fmpq(self.m[i][j].numerator, self.m[i][j].denominator)) * z[j] for j in range(n))
                for i in range(n)]


def step(game_map, x):
    """One Hedge step in balls (naive evaluation)."""
    k, poff, inc = game_map
    p = probs(k, poff, x)
    out = []
    for i in range(len(x)):
        s = x[i]
        for vars_, c in inc[i]:
            t = c
            for v in vars_:
                t = t * p[v]
            s = s + t
        out.append(s)
    return out


PERIOD = [1]  # period p of the certificate (graph for F^p), set by judge()


def image(game_map, cv, cw, z):
    x = cv.point(z)
    for _ in range(PERIOD[0]):
        x = step(game_map, x)
    n = len(x)
    y = [x[i] - arb(fmpq(cw.c[i].numerator, cw.c[i].denominator)) for i in range(n)]
    return [sum(cw.l[i][j] * y[j] for j in range(n)) for i in range(n)]


def jac_point(game_map, w):
    """Floating-point Jacobian of one step at a point (only used to choose L; the proof does not depend on it)."""
    k, poff, inc = game_map
    n = len(w)
    p = [float(v.mid()) for v in probs(k, poff, [arb(x) for x in w])]
    off = [sum(ki - 1 for ki in k[:i]) for i in range(len(k))]
    dp = [[0.0] * n for _ in range(sum(k))]
    for i, ki in enumerate(k):
        for t in range(1, ki):
            col = off[i] + t - 1
            for s_ in range(ki):
                dp[poff[i] + s_][col] = p[poff[i] + s_] * ((1.0 if s_ == t else 0.0) - p[poff[i] + t])
    J = [[1.0 if a == b else 0.0 for b in range(n)] for a in range(n)]
    for c in range(n):
        for vars_, co in inc[c]:
            cm = float(co.mid())
            for a_, va in enumerate(vars_):
                rest = cm
                for b_, vb in enumerate(vars_):
                    if b_ != a_:
                        rest *= p[vb]
                for col in range(n):
                    J[c][col] += rest * dp[va][col]
    return J


def matmul(A, B):
    return [[sum(A[i][k_] * B[k_][j] for k_ in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def edge_homotopy(game_map, cv, cw):
    """Covering for u = n by linear homotopy (test J'): |Lx| - |f(x) - Lx| > 1 in the max norm on the cube boundary,
    L = M_w^-1 DF^p(c_v) M_v rounded to rationals (any fixed L is allowed)."""
    n = len(cv.c)
    w = [float(x) for x in cv.c]
    D = [[1.0 if a == b else 0.0 for b in range(n)] for a in range(n)]
    for _ in range(PERIOD[0]):
        D = matmul(jac_point(game_map, w), D)
        w = [float(v.mid()) for v in step(game_map, [arb(x) for x in w])]
    Mw = fmpq_mat(n, n, [fmpq(x.numerator, x.denominator) for r in cw.m for x in r])
    Mwi = Mw.inv()
    Lf = matmul(matmul([[float(Mwi[i, j]) for j in range(n)] for i in range(n)], D), [[float(x) for x in r] for r in cv.m])
    L = [[arb(fmpq(Fraction(x).numerator, Fraction(x).denominator)) for x in r] for r in Lf]
    cube = [arb(0, 1)] * n
    for i in range(n):
        for side in (1, -1):
            z = list(cube)
            z[i] = arb(side)
            free = [j for j in range(n) if j != i]

            def pred(zz):
                f = image(game_map, cv, cw, zz)
                lx = [sum(L[a][b] * zz[b] for b in range(n)) for a in range(n)]
                ups = [(f[a] - lx[a]).abs_upper() for a in range(n)]
                # |f - Lx| is at most the largest bound; one coordinate of Lx above all bounds + 1 is enough
                return any(all(abs(v).lower() > u_ + 1 for u_ in ups) for v in lx)
            if not prove(z, free, DEPTH, pred):
                return False
    return True


def prove(z, free, depth, pred):
    if pred(z):
        return True
    if depth == 0:
        return False
    j = max(free, key=lambda a: float(z[a].rad()))
    lo, hi = z[j].lower(), z[j].upper()
    mid = (lo + hi) / 2
    a, b = list(z), list(z)
    a[j] = arb(lo).union(arb(mid))
    b[j] = arb(mid).union(arb(hi))
    return prove(a, free, depth - 1, pred) and prove(b, free, depth - 1, pred)


def edge(game_map, cv, cw):
    n = len(cv.c)
    if cv.u != cw.u:
        return False
    u = cv.u
    cube = [arb(0, 1)] * n
    for i in range(u):
        # sign s_i read at the centers of the two faces (a choice only; the proof is what follows)
        ep = [arb(0)] * n
        ep[i] = arb(1)
        em = [arb(0)] * n
        em[i] = arb(-1)
        s = 1 if float(image(game_map, cv, cw, ep)[i].mid()) >= float(image(game_map, cv, cw, em)[i].mid()) else -1
        for side in (1, -1):
            z = list(cube)
            z[i] = arb(side)
            free = [j for j in range(n) if j != i]
            want = s * side
            ok = prove(z, free, DEPTH, lambda zz: (image(game_map, cv, cw, zz)[i] > 1) if want > 0
                       else (image(game_map, cv, cw, zz)[i] < -1))
            if not ok:
                return False
    for i in range(u, n):
        if not prove(list(cube), list(range(n)), DEPTH,
                     lambda zz: abs(image(game_map, cv, cw, zz)[i]) < 1):
            return False
    return True


USED = []  # test used for each edge ("M" or "J'")


def edge_any(game_map, cv, cw):
    if cv.u != cw.u:
        return False
    if edge(game_map, cv, cw):
        USED.append("M")
        return True
    ok = cv.u == len(cv.c) and edge_homotopy(game_map, cv, cw)
    USED.append("J'" if ok else "failed")
    return ok


def disjoint(a, b):
    n = len(a.c)
    cube = [arb(0, 1)] * n
    for p, q in ((a, b), (b, a)):
        x = q.point(cube)
        for i in range(n):
            e = sum(p.l[i][j] * (x[j] - arb(fmpq(p.c[j].numerator, p.c[j].denominator))) for j in range(n))
            if e > 1 or e < -1:
                return True
    return False


def sccs(nv, edges):
    """Strongly connected components (Kosaraju, small graph)."""
    succ = [[w for v, w in edges if v == i] for i in range(nv)]
    pred = [[v for v, w in edges if w == i] for i in range(nv)]
    seen, order = [False] * nv, []

    def dfs(v):
        seen[v] = True
        for w in succ[v]:
            if not seen[w]:
                dfs(w)
        order.append(v)

    for v in range(nv):
        if not seen[v]:
            dfs(v)
    comp = [-1] * nv
    for v in reversed(order):
        if comp[v] < 0:
            stack, comp[v] = [v], v
            while stack:
                u = stack.pop()
                for w in pred[u]:
                    if comp[w] < 0:
                        comp[w] = v
                        stack.append(w)
    return [[i for i in range(nv) if comp[i] == c] for c in sorted(set(comp))]


def rho_lower(nv, edges):
    """Exact lower bound of rho(A): rho(A) >= rho(A_S) >= min_{i in S} (A_S x)_i / x_i for every principal submatrix
    A_S (S a strongly connected component) and every x > 0 (Collatz-Wielandt). The best S is kept."""
    A = [[0] * nv for _ in range(nv)]
    for v, w in edges:
        A[v][w] = 1
    best = Fraction(0)
    for S in sccs(nv, edges):
        if len(S) == 1 and not A[S[0]][S[0]]:
            continue
        x = {i: Fraction(1) for i in S}
        for _ in range(60):  # floating-point iterations to approximate the eigenvector, then exact bounds
            y = {i: x[i] + sum(A[i][j] * x[j] for j in S) for i in S}
            m = max(y.values())
            x = {i: Fraction(float(y[i] / m)).limit_denominator(10**12) for i in S}
        if min(x.values()) <= 0:
            continue
        best = max(best, min(sum(A[i][j] * x[j] for j in S) / x[i] for i in S))
    return best


def _iv(v):
    """Exact rational interval of a game value: "p/q" or ["a", "b"]."""
    from fractions import Fraction as Q
    if isinstance(v, list) and len(v) == 2 and all(isinstance(t, str) for t in v):
        return (Q(v[0]), Q(v[1]))
    return (Q(v), Q(v))


def _leaves(g, path=()):
    """Flatten a game into {path: interval} for payoffs and steps; everything else must be identical."""
    out, other = {}, {}
    for k in ("payoffs", "steps"):
        def rec(x, p):
            if isinstance(x, list) and not (len(x) == 2 and all(isinstance(t, str) for t in x)):
                for i, y in enumerate(x):
                    rec(y, p + (i,))
            else:
                out[p] = _iv(x)
        rec(g[k], (k,))
    for k, v in g.items():
        if k not in ("payoffs", "steps"):
            other[k] = v
    return out, other


def coverage(parent, subs):
    """The sub-boxes lie in the parent box and their union covers it (exact arithmetic)."""
    P, po = _leaves(parent)
    S = [_leaves(g) for g in subs]
    if any(o != po or set(L) != set(P) for L, o in S):
        return False
    if any(not (P[k][0] <= L[k][0] and L[k][1] <= P[k][1]) for L, _ in S for k in P):
        return False
    dims = [k for k in P if P[k][0] < P[k][1]]
    cuts = {k: sorted({P[k][0], P[k][1]} | {L[k][i] for L, _ in S for i in (0, 1)}) for k in dims}
    import itertools
    cells = itertools.product(*[[(a + b) / 2 for a, b in zip(cuts[k], cuts[k][1:])] for k in dims])
    for m in cells:
        if not any(all(L[k][0] <= x <= L[k][1] for k, x in zip(dims, m)) for L, _ in S):
            return False
    # a box degenerate in the parent (in a real dimension) does not count for the measure
    return True


def judge(cert):
    gm = increments(cert["game"])
    PERIOD[0] = int(cert.get("period", cert.get("report", {}).get("period", 1)))
    charts = [Chart(c) for c in cert["charts"]]
    edges = [tuple(e) for e in cert["edges"]]
    ok_edges = [edge_any(gm, charts[v], charts[w]) for v, w in edges]
    ok_dis = all(disjoint(charts[i], charts[j]) for i in range(len(charts)) for j in range(i + 1, len(charts)))
    rho = rho_lower(len(charts), edges)
    return all(ok_edges) and ok_dis and rho > 1, ok_edges, ok_dis, rho


if __name__ == "__main__":
    data = json.load(open(sys.argv[1]))
    certs = data.get("certificates", [data])
    import math
    allok = True
    for c in certs:
        USED.clear()
        ok, oe, od, rho = judge(c)
        allok &= ok
        print(("PROVED" if ok else "INCONCLUSIVE"), "tests", USED, "period", PERIOD[0], "edges", oe, "disjoint", od, "rho >=",
              float(rho), "h(F) >=", math.log(float(rho)) / PERIOD[0] if rho > 1 else 0)
    if "certificates" in data:
        cv = coverage(data["game"], [c["game"] for c in certs])
        print("cover of the parent box by the sub-boxes:", "YES" if cv else "NO")
        allok &= cv
    print("ALL CHECKED" if allok else "FAILED", f"({len(certs)} certificate(s))")

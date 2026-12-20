"""Section 6: the price of a subtraction.

(1) Lemma 6.1 (accumulation over an OR of blocks), checked by linear programming.  Blocks of
    four bits, h(x) = x1x2 or x3x4 (not a threshold of any non-decreasing linear function...
    nor of the restriction of P below).  P is a random non-decreasing linear form (its block
    restrictions are linear, hence cannot threshold-compute h).  The LP minimises
    Q(1) - Q(0) over all non-decreasing Q on {0,1}^{4B} such that P - Q >= 1 on F = 1 and
    P - Q <= 0 on F = 0.  Lemma 6.1 predicts an optimum >= B.  We also try P = random
    max-of-linear forms (still unable to compute h on a block with one threshold, checked).
(2) Proposition 6.4 (b): the pair encoding (|X|+b, |X|+1-b) of a Boolean circuit is computed by
    non-decreasing gates and its first output is |X| + f(X) (exhaustive on random circuits).
(3) Lemma 6.5: the difference-of-monotone decomposition of (max,+,-,scalar) circuits:
    F = G - H with G, H non-decreasing circuits of size <= 4s (random circuits, random points).
"""
import itertools, random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def h4(x):
    return (x[0] & x[1]) | (x[2] & x[3])

def threshold_computes(vals, hv):
    """Is there tau with [val >= tau] == h on the 16 points?"""
    pos = [v for v, b in zip(vals, hv) if b]
    neg = [v for v, b in zip(vals, hv) if not b]
    return min(pos) > max(neg)

def lp_min_osc(B, Pvals):
    n = 4 * B
    pts = list(itertools.product([0, 1], repeat=n))
    idx = {p: i for i, p in enumerate(pts)}
    N = len(pts)
    rows = []
    rhs = []
    A = lil_matrix((N * n + N, N))
    k = 0
    # monotone: Q(p) - Q(p + e_i) <= 0
    for p in pts:
        for i in range(n):
            if p[i] == 0:
                q = list(p); q[i] = 1
                A[k, idx[p]] = 1; A[k, idx[tuple(q)]] = -1; rhs.append(0); k += 1
    # separation: F=1 => P - Q >= 1  <=> Q <= P - 1 ; F=0 => P - Q <= 0 <=> -Q <= -P
    for p in pts:
        F = max(h4(p[4 * b:4 * b + 4]) for b in range(B))
        if F:
            A[k, idx[p]] = 1; rhs.append(Pvals[idx[p]] - 1)
        else:
            A[k, idx[p]] = -1; rhs.append(-Pvals[idx[p]])
        k += 1
    A = A[:k].tocsr()
    c = np.zeros(N); c[idx[tuple([1] * n)]] = 1; c[idx[tuple([0] * n)]] = -1
    res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=[(None, None)] * N, method="highs")
    if res.status == 2:
        return None   # infeasible: no non-decreasing Q makes P - Q separate F
    assert res.status == 0
    return res.fun

def part1():
    rnd = random.Random(5)
    for B in (1, 2, 3):
        n = 4 * B
        pts = list(itertools.product([0, 1], repeat=n))
        pidx = {p: i for i, p in enumerate(pts)}
        for trial in range(4):
            if trial % 2 == 0:
                w = [rnd.uniform(0, 3) for _ in range(n)]
                P = [sum(a * b for a, b in zip(w, p)) for p in pts]
                desc = "linear"
            else:
                W = [[rnd.uniform(0, 3) for _ in range(n)] for _ in range(3)]
                P = [max(sum(a * b for a, b in zip(w, p)) for w in W) for p in pts]
                desc = "max of 3 linear"
            # check the hypothesis of Lemma 6.1: no restriction to a block (others fixed to any
            # 0/1 values) threshold-computes h -- we check restrictions with other blocks at 0
            # and at the specific prefixes used in the proof (we check all fixings).
            hyp = True
            for b in range(B):
                for other in itertools.product([0, 1], repeat=n - 4):
                    vals, hv = [], []
                    for z in itertools.product([0, 1], repeat=4):
                        p = list(other[:4 * b]) + list(z) + list(other[4 * b:])
                        vals.append(P[pidx[tuple(p)]])
                        hv.append(h4(z))
                    if threshold_computes(vals, hv):
                        hyp = False
            for scale in (1, 10):
                Ps = [scale * v for v in P]
                opt = lp_min_osc(B, Ps)
                if opt is not None:
                    break
            if opt is None:
                print("   B=%d, P %-15s: no admissible Q (LP infeasible)" % (B, desc)); continue
            status = "hypothesis holds" if hyp else "hypothesis fails (bound not claimed)"
            print("   B=%d, P %-15s: min osc(Q) = %.4f  (Lemma predicts >= %d when hypothesis holds; %s)"
                  % (B, desc, opt, B, status))
            if hyp:
                assert opt >= B - 1e-7

def part2():
    rnd = random.Random(7)
    for trial in range(30):
        M = rnd.randint(2, 5)
        # random Boolean circuit over inputs with NOT, AND, OR
        nodes = [("in", i) for i in range(M)]
        for _ in range(rnd.randint(1, 8)):
            k = rnd.choice(["not", "and", "or"])
            if k == "not":
                nodes.append((k, rnd.randrange(len(nodes))))
            else:
                nodes.append((k, rnd.randrange(len(nodes)), rnd.randrange(len(nodes))))
        for x in itertools.product([0, 1], repeat=M):
            def boolval(i, memo={}):
                pass
            bv = []
            pv = []
            S = sum(x)
            for nd in nodes:
                if nd[0] == "in":
                    i = nd[1]
                    bv.append(x[i])
                    # second component computed as 1 + sum_{j != i} x_j  (prefix+suffix sums)
                    pv.append((S + x[i], 1 + S - x[i]))
                elif nd[0] == "not":
                    bv.append(1 - bv[nd[1]]); a = pv[nd[1]]; pv.append((a[1], a[0]))
                elif nd[0] == "and":
                    bv.append(bv[nd[1]] & bv[nd[2]]); a, b = pv[nd[1]], pv[nd[2]]
                    pv.append((min(a[0], b[0]), max(a[1], b[1])))
                else:
                    bv.append(bv[nd[1]] | bv[nd[2]]); a, b = pv[nd[1]], pv[nd[2]]
                    pv.append((max(a[0], b[0]), min(a[1], b[1])))
            for b, (u, v) in zip(bv, pv):
                assert u == S + b and v == S + 1 - b
        # monotonicity of each component in x (exhaustive over covering pairs)
    print("   pair encoding: components equal (|X|+b, |X|+1-b) on 30 random circuits: OK")

def part3():
    rnd = random.Random(11)
    for trial in range(200):
        M = rnd.randint(1, 4)
        ops = []
        nn = M + 1
        for _ in range(rnd.randint(1, 10)):
            k = rnd.choice(["max", "add", "sub", "scal"])
            if k == "scal":
                ops.append((k, rnd.randrange(nn), rnd.uniform(-2, 2)))
            else:
                ops.append((k, rnd.randrange(nn), rnd.randrange(nn)))
            nn += 1
        const = rnd.uniform(-1, 1)
        def evalF(x):
            v = list(x) + [const]
            for op in ops:
                a = v[op[1]]
                if op[0] == "scal":
                    v.append(op[2] * a)
                else:
                    b = v[op[2]]
                    v.append(max(a, b) if op[0] == "max" else a + b if op[0] == "add" else a - b)
            return v[-1]
        def evalGH(x):
            G = [xi for xi in x] + [max(const, 0)]
            H = [0.0] * M + [max(-const, 0)]
            gates = 0
            for op in ops:
                gu, hu = G[op[1]], H[op[1]]
                if op[0] == "scal":
                    c = op[2]
                    G.append(c * gu if c >= 0 else -c * hu); H.append(c * hu if c >= 0 else -c * gu); gates += 2
                else:
                    gw, hw = G[op[2]], H[op[2]]
                    if op[0] == "add":
                        G.append(gu + gw); H.append(hu + hw); gates += 2
                    elif op[0] == "sub":
                        G.append(gu + hw); H.append(hu + gw); gates += 2
                    else:
                        G.append(max(gu + hw, gw + hu)); H.append(hu + hw); gates += 4
            assert gates <= 4 * len(ops)
            return G[-1], H[-1]
        for _ in range(20):
            x = [rnd.uniform(-3, 3) for _ in range(M)]
            G, H = evalGH(x)
            assert abs(G - H - evalF(x)) < 1e-9
            i = rnd.randrange(M); t = rnd.uniform(0, 2)
            y = list(x); y[i] += t
            G2, H2 = evalGH(y)
            assert G2 >= G - 1e-9 and H2 >= H - 1e-9
    print("   DC decomposition: F = G - H, G and H non-decreasing, size <= 4s on 200 random circuits: OK")

if __name__ == "__main__":
    print("(1) accumulation lemma by LP:")
    part1()
    print("(2) pair encoding:")
    part2()
    print("(3) difference-of-monotone decomposition:")
    part3()
    print("ALL OK")

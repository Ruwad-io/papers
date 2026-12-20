"""Lemma 5.3 (CSP transfer), Lemma 6.2 (three-address OR template) and Proposition 4.4 (the
3/4 barrier for transfers of the graph lower bound): exhaustive small checks and numerics."""
import itertools, random, math, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from lib import Template, check_gate_determinacy, check_anchor_block, count_models, all_clauses_strict

def csp_template(V, sigma, cons, direct3=True):
    """cons: list of tuples of vertices (arity k).  Returns template, decode info."""
    T = Template(); T.add_anchors()
    ell = max(1, math.ceil(math.log2(sigma)))
    bits = {v: [T.var("b%d_%d" % (v, i), free=True) for i in range(ell)] for v in range(V)}
    ind = {}
    for v in range(V):
        level = {(): None}
        for w in bits[v]:
            nl = {}
            for pre, lit in level.items():
                for bit in (0, 1):
                    l2 = (w, bit == 1)
                    nl[pre + (bit,)] = l2 if lit is None else (T.AND(lit, l2), True)
            level = nl
        for code, lit in level.items():
            val = sum(b << i for i, b in enumerate(code))
            if val >= sigma:
                T.clause([(lit[0], not lit[1])])       # unused code forbidden
            else:
                ind[(v, val)] = lit
    for j, e in enumerate(cons):
        for alpha in itertools.product(range(sigma), repeat=len(e)):
            lits = [ind[(v, a)] for v, a in zip(e, alpha)]
            if len(e) <= 3 and direct3:
                T.optional[(j, alpha)] = T.pad([(v, not s) for v, s in lits]) if len(e) < 3 else \
                    tuple((v, not s) for v, s in lits)
            else:
                cur = lits[0]
                for l in lits[1:]:
                    cur = (T.AND(cur, l), True)
                T.optional[(j, alpha)] = T.pad([(cur[0], not cur[1])])
    return T, bits, ell

def part_csp():
    rnd = random.Random(2)
    checked = 0
    for trial in range(30):
        V = rnd.randint(3, 4); sigma = rnd.choice([2, 3]); k = rnd.choice([2, 3, 4])
        if k > V: k = V
        cons = [tuple(rnd.sample(range(V), k)) for _ in range(rnd.randint(1, 3))]
        T, bits, ell = csp_template(V, sigma, cons, direct3=rnd.random() < 0.5)
        assert check_gate_determinacy(T) and check_anchor_block(T) and all_clauses_strict(T)
        keys = list(T.optional)
        assert len(set(T.optional.values())) == len(keys)
        for _ in range(4):
            allowed = {key for key in keys if rnd.random() < 0.6}
            if rnd.random() < 0.4:   # a planted unique instance (Alice's input): allow only x|e
                x = [rnd.randrange(sigma) for _ in range(V)]
                allowed = {(j, tuple(x[v] for v in e)) for j, e in enumerate(cons)}
            sols = [x for x in itertools.product(range(sigma), repeat=V)
                    if all((j, tuple(x[v] for v in e)) in allowed for j, e in enumerate(cons))]
            mods = count_models(T, allowed)
            # decode
            dec = sorted(tuple(sum(m[v * ell + i] << i for i in range(ell)) for v in range(V)) for m in mods)
            # vertices in no constraint are free in both counts
            assert dec == sorted(sols), (dec, sols)
            checked += 1
    print("(1) CSP transfer: models <-> satisfying assignments on %d random instances (arity 2-4, alphabet 2-3): OK" % checked)

def part_or():
    T = Template(); T.add_anchors()
    w = [T.var("w%d" % a, free=True) for a in range(2)]          # witness: row a -> column w_a
    z = {(a, b): (w[a], b == 1) for a in range(2) for b in range(2)}
    D1, D2, D3 = 2, 1, 2
    def selectors(D, nm):
        S = [T.var(nm + str(i), free=True) for i in range(D)]
        if D == 1:
            T.unit((S[0], True)); return S
        p = (S[0], True)
        for i in range(1, D):
            T.clause([(p[0], not p[1]), (S[i], False)])           # not(p_{i-1} and S_i)
            u = T.AND((p[0], not p[1]), (S[i], False))            # u = not p_i
            p = (u, False)
        T.unit(p)                                                   # p_D = 1
        return S
    A = selectors(D1, "A"); Bs = selectors(D2, "B"); C = selectors(D3, "C")
    wv = {(i, e): T.AND((A[i], True), z[e]) for i in range(D1) for e in z}
    for i in range(D1):
        for j in range(D2):
            for l in range(D3):
                for e in z:
                    T.optional[((i, j, l), e)] = ((wv[(i, e)], False), (Bs[j], False), (C[l], False))
    assert check_gate_determinacy(T) and check_anchor_block(T) and all_clauses_strict(T)
    rnd = random.Random(4)
    blocks = [(i, j, l) for i in range(D1) for j in range(D2) for l in range(D3)]
    def nwit(Xb):
        return sum(1 for ww in itertools.product([0, 1], repeat=2) if all((a, ww[a]) in Xb for a in range(2)))
    for _ in range(200):
        deleted = {k for k in T.optional if rnd.random() < 0.6}
        mods = count_models(T, deleted)
        exp = sum(nwit({e for (blk, e) in deleted if blk == b}) for b in blocks)
        assert len(mods) == exp
    print("(2) three-address OR template: #models = sum over blocks of #witnesses on 200 inputs: OK")

def part_barrier():
    print("(3) barrier: least n with sum_{j<=3h} C(n,j) >= q^h, against h q^{1/3}")
    print("     q      h        n_min    n_min/(h q^(1/3))")
    for d in (8, 12, 16, 20, 24):
        q = 2 ** d
        h = max(1, q // (4 * d))
        target = h * d   # log2 of q^h
        lo, hi = 3 * h, 10 ** 9
        def ok(n):
            # log2 sum_{j<=3h} C(n,j) >= target ; use the largest term bound and exact lgamma
            if n <= 3 * h: return n >= target
            lg = (math.lgamma(n + 1) - math.lgamma(3 * h + 1) - math.lgamma(n - 3 * h + 1)) / math.log(2)
            return lg + math.log2(3 * h + 1) >= target
        while not ok(hi): hi *= 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid): hi = mid
            else: lo = mid
        print("  %6d %6d %12d    %.3f" % (q, h, hi, hi / (h * q ** (1 / 3))))

if __name__ == "__main__":
    part_csp(); part_or(); part_barrier(); print("ALL OK")

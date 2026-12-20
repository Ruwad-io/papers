"""Checks for the strengthened Theorem thm:amplitude (uniqueness promise, size L explicit).

Part 1 (Lemma lem:or, model count).  The three-address OR template is built as a strict 3-CNF
for q = 4 (a stand-in for the Reed-Solomon part: the bits of P(a) are XOR chains of the
coefficient bits) and its models are counted by a DPLL counter:
     #models(X) = sum_b #{P of degree < h : graph(P) inside X_b}.
In particular: one block equal to a graph and all other blocks graph-free  =>  exactly one model;
all blocks graph-free => no model.

Part 2 (Lemma lem:accumulation, promise form) by linear programming: for random non-decreasing
P satisfying the hypothesis, the minimum of Q(1)-Q(0) over non-decreasing Q with
P-Q >= alpha on U (exactly one block in H1, the others in H0) and P-Q <= beta on V (all blocks
in H0) is at least B*(alpha-beta).

Part 3 (arithmetic of the parameters): the least power of two q with
q/(c0 r log2 q) >= sigma+1 (hence floor(.) > sigma), sigma = log16(4(L+1)), satisfies q <= 8T log2(4T) with
T = c0 r (sigma+1) and sigma+1 <= log2(L+2); and the constants of Lemma lem:graphbound.
"""
import itertools, random, math, sys
sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- Part 1
class CNF:
    def __init__(self):
        self.n = 0; self.cl = []
        self.a = [self.new() for _ in range(3)]          # anchors
        for bits in itertools.product([0, 1], repeat=3):
            if any(bits):                                # exclude this assignment
                self.cl.append(tuple((-v if b else v) for v, b in zip(self.a, bits)))
    def new(self):
        self.n += 1; return self.n
    def add(self, *lits):
        lits = list(lits)
        pad = [x for x in self.a]
        while len(lits) < 3:
            lits.append(pad.pop(0))
        assert len({abs(l) for l in lits}) == 3, lits
        self.cl.append(tuple(lits))
    def AND(self, l1, l2):
        u = self.new()
        self.add(-u, l1); self.add(-u, l2); self.add(u, -l1, -l2); return u
    def OR(self, l1, l2):
        u = self.new()
        self.add(-u, l1, l2); self.add(u, -l1); self.add(u, -l2); return u
    def XOR(self, v, w):
        u = self.new()
        for bu, bv, bw in itertools.product([0, 1], repeat=3):
            if bu != (bv ^ bw):
                self.add(*[(-x if b else x) for x, b in ((u, bu), (v, bv), (w, bw))])
        return u

def count_models(n, clauses, order):
    """DPLL model counter; branches on `order` first, then on any unassigned variable."""
    occ = {}
    for i, c in enumerate(clauses):
        for l in c:
            occ.setdefault(abs(l), []).append(i)
    def propagate(asg):
        changed = True
        while changed:
            changed = False
            for c in clauses:
                free = None; nfree = 0; sat = False
                for l in c:
                    v = asg.get(abs(l))
                    if v is None:
                        nfree += 1; free = l
                    elif v == (l > 0):
                        sat = True; break
                if sat:
                    continue
                if nfree == 0:
                    return False
                if nfree == 1:
                    asg[abs(free)] = free > 0; changed = True
        return True
    def rec(asg):
        if not propagate(asg):
            return 0
        var = next((v for v in order if v not in asg), None)
        if var is None:
            var = next((v for v in range(1, n + 1) if v not in asg), None)
        if var is None:
            return 1
        tot = 0
        for b in (False, True):
            a2 = dict(asg); a2[var] = b
            tot += rec(a2)
        return tot
    return rec({})

# GF(4) = F2[T]/(T^2+T+1), elements 0..3 as bit pairs
def gf4_mul(a, b):
    r = 0
    for i in range(2):
        if (b >> i) & 1:
            r ^= a << i
    if r & 4:
        r ^= 7
    return r & 3
def gf4_pow(a, k):
    r = 1
    for _ in range(k):
        r = gf4_mul(r, a)
    return r

def build_or_template(h, D):
    q = 4
    F = CNF()
    coef = [[F.new() for _ in range(2)] for _ in range(h)]      # free
    free = [v for c in coef for v in c]
    # bits of P(a): linear forms in the coefficient bits
    z = {}
    for a in range(q):
        forms = [set(), set()]
        for k in range(h):
            ak = gf4_pow(a, k)
            for j in range(2):                                   # coefficient bit j times ak
                prod = gf4_mul(ak, 1 << j)
                for i in range(2):
                    if (prod >> i) & 1:
                        forms[i] ^= {coef[k][j]}
        bits = []
        for f in forms:
            f = sorted(f)
            if not f:
                bits.append(None)
            else:
                cur = f[0]
                for v in f[1:]:
                    cur = F.XOR(cur, v)
                bits.append(cur)
        for b in range(q):
            lits = []
            ok = True
            for i in range(2):
                want = (b >> i) & 1
                if bits[i] is None:
                    if want:
                        ok = False
                else:
                    lits.append(bits[i] if want else -bits[i])
            if not ok:
                zz = F.new(); F.add(-zz)                         # constant false
            elif len(lits) == 2 and abs(lits[0]) != abs(lits[1]):
                zz = F.AND(lits[0], lits[1])
            else:
                raise AssertionError("degenerate")
            z[(a, b)] = zz
    sel = []
    for Dk in D:
        A = [F.new() for _ in range(Dk)]
        free += A
        p = A[0]
        for i in range(1, Dk):
            F.add(-p, -A[i])
            p = F.OR(p, A[i])
        F.add(p)
        sel.append(A)
    opt = {}
    for i in range(D[0]):
        for e in z:
            wie = F.AND(sel[0][i], z[e])
            for j in range(D[1]):
                for l in range(D[2]):
                    opt[((i, j, l), e)] = (-wie, -sel[1][j], -sel[2][l])
                    assert len({abs(x) for x in opt[((i, j, l), e)]}) == 3
    assert len(set(opt.values())) == len(opt)
    assert not (set(opt.values()) & set(F.cl))
    return F, free, opt

def part1():
    rng = random.Random(3)
    q = 4
    ntests = 0; nunique = 0
    for h, D in [(1, (2, 2, 2)), (2, (2, 2, 2)), (2, (1, 1, 3)), (2, (3, 1, 2))]:
        F, free, opt = build_or_template(h, D)
        polys = list(itertools.product(range(q), repeat=h))
        def graph(P):
            g = set()
            for a in range(q):
                v = 0
                for k, c in enumerate(P):
                    v ^= gf4_mul(c, gf4_pow(a, k))
                g.add((a, v))
            return g
        graphs = [graph(P) for P in polys]
        assert len({frozenset(g) for g in graphs}) == len(polys)
        blocks = list(itertools.product(*[range(x) for x in D]))
        U = [(a, b) for a in range(q) for b in range(q)]
        def check(X):                 # X: dict block -> set of deleted points
            clauses = F.cl + [opt[(b, e)] for b in blocks for e in U if e not in X[b]]
            got = count_models(F.n, clauses, free)
            want = sum(1 for b in blocks for g in graphs if g <= X[b])
            assert got == want, (got, want)
            return got
        def graph_free(rng):
            while True:
                S = {e for e in U if rng.random() < rng.choice([0.2, 0.5, 0.7])}
                if not any(g <= S for g in graphs):
                    return S
        for _ in range(12):           # arbitrary patterns
            X = {b: {e for e in U if rng.random() < rng.choice([0.3, 0.6, 0.9])} for b in blocks}
            check(X); ntests += 1
        for _ in range(12):           # promise patterns: one graph, the rest graph-free
            X = {b: graph_free(rng) for b in blocks}
            assert check(X) == 0
            b0 = rng.choice(blocks)
            X[b0] = set(rng.choice(graphs))
            assert check(X) == 1
            ntests += 2; nunique += 1
        print("  h=%d D=%s: %d variables, %d fixed clauses, %d optional clauses" % (h, D, F.n, len(F.cl), len(opt)))
    print("Part 1: %d patterns, model count = sum over blocks of graphs inside; %d promise pairs (0 / exactly 1 model)" % (ntests, nunique))

# ---------------------------------------------------------------- Part 2
def part2():
    import numpy as np
    from scipy.optimize import linprog
    rng = random.Random(11)
    done = 0; minratio = None
    for trial in range(4000):
        Dbits, B = rng.choice([(2, 2), (2, 3), (3, 2)])
        n = Dbits * B
        pts = list(range(1 << n))
        blockvals = list(range(1 << Dbits))
        # promise sets inside a block: H0 contains 0, H1 disjoint; both arbitrary otherwise
        H0 = {0} | {v for v in blockvals if v and rng.random() < 0.4}
        H1 = {v for v in blockvals if v not in H0 and rng.random() < 0.7}
        if not H1:
            continue
        def blocks_of(x):
            return [(x >> (Dbits * i)) & (2 ** Dbits - 1) for i in range(B)]
        # random non-decreasing P: sum of random monotone terms
        terms = []
        for _ in range(rng.randint(0, 3)):
            S = rng.randrange(1, 1 << n); c = rng.choice([1, 2, 3])
            terms.append((S, c, rng.choice(["and", "or", "cnt"])))
        def P(x):
            t = 0
            for S, c, kind in terms:
                if kind == "and":
                    t += c * (x & S == S)
                elif kind == "or":
                    t += c * (x & S != 0)
                else:
                    t += c * bin(x & S).count("1")
            return t
        def compose(bl):
            x = 0
            for i, v in enumerate(bl):
                x |= v << (Dbits * i)
            return x
        # hypothesis: for every i and every fixing of the other blocks in H0 there are
        # x in H1, y in H0 with P(.., x, ..) <= P(.., y, ..)
        hyp = True
        for i in range(B):
            for others in itertools.product(sorted(H0), repeat=B - 1):
                bl = list(others[:i]) + [0] + list(others[i:])
                ok = False
                for x in H1:
                    for y in H0:
                        b1 = list(bl); b1[i] = x; b2 = list(bl); b2[i] = y
                        if P(compose(b1)) <= P(compose(b2)):
                            ok = True
                hyp = hyp and ok
        if not hyp:
            continue
        alpha, beta = 1.0, 0.0
        Uset = [x for x in pts if sum(v in H1 for v in blocks_of(x)) == 1 and all(v in H0 or v in H1 for v in blocks_of(x))
                and sum(v in H0 for v in blocks_of(x)) == B - 1]
        Vset = [x for x in pts if all(v in H0 for v in blocks_of(x))]
        A = []; b = []
        for x in pts:                              # monotone: Q(x) <= Q(x + bit)
            for i in range(n):
                if not (x >> i) & 1:
                    row = [0.0] * len(pts); row[x] = 1; row[x | (1 << i)] = -1
                    A.append(row); b.append(0.0)
        for x in Uset:                             # Q <= P - alpha
            row = [0.0] * len(pts); row[x] = 1; A.append(row); b.append(P(x) - alpha)
        for x in Vset:                             # Q >= P - beta
            row = [0.0] * len(pts); row[x] = -1; A.append(row); b.append(-(P(x) - beta))
        c = [0.0] * len(pts); c[-1] = 1; c[0] = -1
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=[(None, None)] * len(pts), method="highs")
        if res.status == 2:
            continue                               # no Q at all: nothing to check
        assert res.status == 0, res.message
        assert res.fun >= B * (alpha - beta) - 1e-7, (res.fun, B)
        r = res.fun / B
        minratio = r if minratio is None else min(minratio, r)
        done += 1
    print("Part 2: %d feasible random instances; min over instances of (min Q(1)-Q(0))/(B*delta) = %.4f (>= 1 required)" % (done, minratio))

# ---------------------------------------------------------------- Part 3
def part3():
    worst = 0.0
    for Bc in (1, 3, 10):
        c0 = 160 * Bc
        for r in (2, 3, 5, 17, 100):
            for e in list(range(1, 40)) + [80, 200, 1000, 5000]:
                L = 2 ** e
                sigma = math.log(4 * (L + 1), 16)
                assert sigma + 1 <= math.log2(L + 2) + 1e-12
                T = c0 * r * (sigma + 1)
                d = 3
                while (2 ** d) / d < T:            # least power of two >= 8 with q/log2 q >= T
                    d += 1
                q = 2 ** d
                s = math.floor(q / (c0 * r * d))
                assert s > sigma and 16 ** s > 4 * (L + 1)
                assert q <= 8 * T * math.log2(4 * T)
                worst = max(worst, q / (T * math.log2(4 * T)))
                # constants of Lemma lem:graphbound with eps = q^{-4rs}
                h = r * s
                assert h * d <= q / c0 + 1e-9 and h <= q
                for m in (1, 2, s, s + 1, h):
                    lg = math.log2(m) + 4 * r * s * d          # log2(m/eps)
                    assert 2 * Bc * lg <= q / 16 + 1e-9
                assert (r * s + 1) <= q ** (r * s) if r * s < 200 else True
    print("Part 3: parameter arithmetic verified on the grid; max q/(T log2 4T) = %.3f (<= 8)" % worst)

part1(); part2(); part3()

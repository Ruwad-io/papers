"""Independent test of Theorem 3.1 (written from the statement, not from stc.py).
Random STCs for f_{B_n}(w)+<q,w> with: q split in random fractions across the DP, convex self-combinations
lam*g+(1-lam)*g (adds non-vertex points to A_g), redundant max branches 1/2(g+g') with g' an independent copy,
and brute-force subcircuits (case (C)). For every matching M and several random derivations of 1_M+q we run the
walk of Step 2 exactly as written, and check: constant margins, admissibility of b, k in (N/3,2N/3], M(R)=C,
that the pair (g_nu,b) depends only on the wire, and #wires used <= 2 size_+ + W."""
import itertools, random, sys
from fractions import Fraction as Fr

class Circ:
    def __init__(s, d): s.d = d; s.g = []
    def new(s, *t): s.g.append(t); return len(s.g) - 1
    def var(s, e): return s.new('var', e)
    def mx(s, ch): return ch[0] if len(ch) == 1 else s.new('max', tuple(ch))
    def add(s, a, b): return s.new('add', a, b)
    def sc(s, l, a): return s.new('sc', Fr(l), a)

def build(n, q, rng):
    C = Circ(n * n)
    def cell(i, j): return i * n + j
    def qgate(cells, frac):  # gate computing sum_e frac*q_e w_e (or None)
        gs = [C.sc(frac * q[e], C.var(e)) for e in cells if q[e] * frac != 0]
        if not gs: return None
        g = gs[0]
        for h in gs[1:]: g = C.add(g, h)
        return g
    def addopt(a, b): return b if a is None else (a if b is None else C.add(a, b))
    # random split of q over rows: row k receives a fraction fr[k][e] of q_e
    fr = {}
    for e in range(n * n):
        cuts = sorted(Fr(rng.randint(0, 4), 4) for _ in range(n - 1))
        parts = [b - a for a, b in zip([Fr(0)] + cuts, cuts + [Fr(1)])]
        for k in range(n): fr[(k, e)] = parts[k]
    def rowq(k):
        gs = [C.sc(fr[(k, e)] * q[e], C.var(e)) for e in range(n * n) if fr[(k, e)] * q[e] != 0]
        g = None
        for h in gs: g = addopt(g, h)
        return g
    def dp(copy):
        F = {frozenset(): None}
        for k in range(n):
            Fn = {}; rq = rowq(k)
            for Cs in itertools.combinations(range(n), k + 1):
                Cs = frozenset(Cs); br = []
                for j in Cs:
                    t = addopt(F[Cs - {j}], C.var(cell(k, j)))
                    br.append(t)
                g = C.mx(br); g = addopt(g, rq) if rq is not None else g
                if k <= 1 and rng.random() < 0.3:  # convex self-combination (low rows only, to keep A_g small)
                    lam = Fr(rng.randint(1, 3), 4); g = C.add(C.sc(lam, g), C.sc(1 - lam, g))
                Fn[Cs] = g
            F = Fn
        return F[frozenset(range(n))]
    g1 = dp(0)
    mode = rng.choice(['plain', 'redundant', 'brute'])
    if mode == 'redundant':
        g2 = dp(1); out = C.mx([g1, C.add(C.sc(Fr(1, 2), g1), C.sc(Fr(1, 2), g2))])
    elif mode == 'brute':
        terms = []
        for p in itertools.permutations(range(n)):
            t = None
            for i in range(n): t = addopt(t, C.var(cell(i, p[i])))
            t = addopt(t, qgate(range(n * n), Fr(1)))
            terms.append(t)
        out = C.mx([g1] + terms)
    else: out = g1
    return C, out, mode

def reach(C, out):
    seen = set(); st = [out]
    while st:
        v = st.pop()
        if v in seen: continue
        seen.add(v); t = C.g[v]
        if t[0] == 'max': st += list(t[1])
        elif t[0] == 'add': st += [t[1], t[2]]
        elif t[0] == 'sc': st.append(t[2])
    return seen

def sets(C, out):
    A = {}
    for v in sorted(reach(C, out)):
        t = C.g[v]
        if t[0] == 'var': A[v] = {tuple(Fr(int(i == t[1])) for i in range(C.d))}
        elif t[0] == 'max': A[v] = set().union(*(A[h] for h in t[1]))
        elif t[0] == 'add': A[v] = {tuple(a + b for a, b in zip(x, y)) for x in A[t[1]] for y in A[t[2]]}
        else: A[v] = {tuple(t[1] * a for a in x) for x in A[t[2]]}
    return A

def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
    total = 0; cases = {'A': 0, 'B': 0, 'C': 0}
    for n in (3, 4):
        for trial in range(12 if n == 3 else 6):
            q = tuple(Fr(rng.choice([0, 0, 1, 2, 3]), rng.choice([1, 2])) for _ in range(n * n))
            C, out, mode = build(n, q, rng); A = sets(C, out); R = reach(C, out)
            N = n; d = n * n
            mn = {v: tuple(min(x[i] for x in A[v]) for i in range(d)) for v in A}
            # function check on random integer w
            for _ in range(5):
                w = [rng.randint(-5, 5) for _ in range(d)]
                val = max(sum(x[i] * w[i] for i in range(d)) for x in A[out])
                ref = max(sum(w[i * n + p[i]] for i in range(n)) for p in itertools.permutations(range(n))) + sum(q[i] * w[i] for i in range(d))
                assert val == ref, ('function', n, mode)
            assert mn[out] == q
            def margins(x): return tuple(sum(x[i * n + j] for j in range(n)) for i in range(n)) + tuple(sum(x[i * n + j] for i in range(n)) for j in range(n))
            size_plus = sum(1 for v in R if C.g[v][0] == 'add'); W = sum(len(C.g[v][1]) for v in R if C.g[v][0] == 'max')
            wire_pair = {}; charged = {}
            for p in itertools.permutations(range(n)):
                M = [i * n + p[i] for i in range(n)]
                u = tuple(q[e] + (1 if e in M else 0) for e in range(d)); assert u in A[out]
                for rep in range(3):
                    # random derivation path following the walk: we only need the nodes on the walk
                    v, x, alpha, y, parent = out, u, Fr(1), tuple(Fr(0) for _ in range(d)), None
                    def sig(v, x):
                        return sum(1 for e in range(d) if x[e] != mn[v][e])
                    while True:
                        assert len({margins(z) for z in A[v]}) == 1, 'constant margins'
                        s = sig(v, x)
                        if parent is not None and s <= 2 * N / 3: break
                        t = C.g[v]; parent = (v, x, alpha, y)
                        if t[0] == 'max':
                            h = rng.choice([h for h in t[1] if x in A[h]]); v = h
                        elif t[0] == 'sc':
                            x = tuple(a / t[1] for a in x); alpha = alpha * t[1]; v = t[2]
                        elif t[0] == 'add':
                            decs = [(x1, tuple(a - b for a, b in zip(x, x1))) for x1 in A[t[1]] if tuple(a - b for a, b in zip(x, x1)) in A[t[2]]]
                            x1, x2 = rng.choice(decs)
                            s1, s2 = sig(t[1], x1), sig(t[2], x2)
                            if s1 > s2 or (s1 == s2 and rng.random() < .5):
                                v, x, y = t[1], x1, tuple(a + alpha * b for a, b in zip(y, x2))
                            else:
                                v, x, y = t[2], x2, tuple(a + alpha * b for a, b in zip(y, x1))
                        else: raise AssertionError('walk reached input with sigma > 2N/3')
                    pv, px, pa, py = parent; tp = C.g[pv][0]; s = sig(v, x)
                    assert tp in ('max', 'add')
                    if tp == 'add': case = 'A'; b = mn[v]
                    elif s > N / 3: case = 'B'; b = mn[v]
                    else:
                        case = 'C'; D0 = [e for e in range(d) if mn[v][e] > mn[pv][e]]
                        for r in range(len(D0) + 1):
                            br_ = tuple(mn[pv][e] if e in D0[:r] else mn[v][e] for e in range(d))
                            if sum(1 for e in range(d) if x[e] != br_[e]) > N / 3: break
                        b = br_
                    cases[case] += 1
                    # admissibility and rectangle
                    assert all(b[e] <= mn[v][e] for e in range(d))
                    assert all(y[e] + alpha * b[e] - q[e] >= 0 for e in range(d)), 'admissible'
                    z = tuple(alpha * (x[e] - b[e]) + y[e] + alpha * b[e] - q[e] for e in range(d))
                    assert z == tuple(Fr(int(e in M)) for e in range(d))
                    mg = margins(tuple(a - c for a, c in zip(next(iter(A[v])), b)))
                    Rr = frozenset(i for i in range(n) if mg[i] > 0); Cc = frozenset(j for j in range(n) if mg[n + j] > 0)
                    assert N / 3 < len(Rr) <= 2 * N / 3 and {p[i] for i in Rr} == set(Cc)
                    wire = (pv, v); key = (v, b)
                    assert wire_pair.setdefault(wire, key) == key, ('pair depends on more than the wire', case)
                    charged.setdefault(wire, set()).add(p)
            assert len(charged) <= 2 * size_plus + W
            total += 1
            print('PASS n=%d %-9s size+=%d W=%d wires used=%d cases=%s' % (n, mode, size_plus, W, len(charged), dict(cases)), flush=True)
    print('ALL PASS (%d circuits)' % total)
main()

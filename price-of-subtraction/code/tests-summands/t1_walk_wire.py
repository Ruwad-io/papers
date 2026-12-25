"""Test of Theorem 2.1 (translation-robust rectangle bound with index = wire).
For STCs computing f_{B_n}(w) + <q,w> on R^{n x n}, every perfect matching M and random derivations of 1_M + q:
 (a) F2: every gate on a derivation has constant row/column sums;
 (b) F3: x - m^g >= 0, y + alpha m^g - q >= 0, alpha(x - m^g) + (y + alpha m^g - q) = 1_M;
 (c) sigma(nu) = |supp(x_nu - m^{g_nu})| depends only on the gate g_nu (new: used to index case (C) by the wire alone);
 (d) in case (C), the least r with |supp(x - b_r)| > n/3 depends only on the wire pi -> nu (new);
 (e) the rectangle (R~, C~) of the index is balanced and M maps R~ onto C~;
 (f) #indices <= 2 size_+ + W  and every index carries <= k!(n-k)! matchings.
Circuits: dynamic programming (q added at the end / per row / inside), with scalar noise, brute force (forces case C).
"""
import sys, os, itertools, random, math
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stc import *


def cell(n, i, j): return i * n + j


def qpart(C, q, cells):
    gs = []
    for e in cells:
        if q[e] != 0:
            v = C.var(e); gs.append(v if q[e] == 1 else C.scal(q[e], v))
    return gs


def dp_circuit(n, q, mode, rng, noise=False):
    C = STC(n * n); rowq = {}
    if mode == 'inside':
        for k in range(n):
            gs = qpart(C, q, [cell(n, k, j) for j in range(n)]); rowq[k] = C.addl(gs) if gs else None
    F = {frozenset(): None}
    for k in range(n):
        Fn = {}
        for Cs in itertools.combinations(range(n), k + 1):
            Cs = frozenset(Cs); br = []
            for j in Cs:
                t = C.var(cell(n, k, j))
                if noise and rng.random() < 0.3: t = C.scal(Fr(1, 3), C.scal(3, t))
                prev = F[Cs - {j}]
                if prev is not None: t = C.add(prev, t)
                if mode == 'inside' and rowq[k] is not None: t = C.add(t, rowq[k])
                br.append(t)
            if noise and rng.random() < 0.3 and len(br) > 1:
                h = rng.choice(br); br.append(C.scal(Fr(1, 2), C.scal(2, h)))
            g = C.mx(br)
            if mode == 'row':
                gs = qpart(C, q, [cell(n, k, j) for j in range(n)])
                if gs: g = C.add(g, C.addl(gs))
            Fn[Cs] = g
        F = Fn
    out = F[frozenset(range(n))]
    if mode == 'end':
        gs = qpart(C, q, range(n * n))
        if gs: out = C.add(out, C.addl(gs))
    return C, out


def brute_circuit(n, q, rng):
    C = STC(n * n); terms = []
    qcells = [e for e in range(n * n) if q[e] != 0]
    for p in itertools.permutations(range(n)):
        items = [('w', cell(n, i, p[i])) for i in range(n)] + [('q', e) for e in qcells]
        rng.shuffle(items); gs = []
        for kind, e in items:
            v = C.var(e); gs.append(v if kind == 'w' or q[e] == 1 else C.scal(q[e], v))
        terms.append(C.addl(gs))
    return C, C.mx(terms)


def semi_circuit(n, q, h, rng):
    """max over injective images of rows 0..h-1 of ( partial sum + <q,w> + DP of the remaining rows ):
    the output max gate drops sigma from n to n-h; for n-h <= n/3 this forces case (C) with n-h >= 2 rows left,
    so several matchings pass through the same wire (tests (d) non-trivially)."""
    C = STC(n * n); terms = []
    memo = {}
    def F(k, Cs):
        if k == n: return None
        key = (k, Cs)
        if key in memo: return memo[key]
        br = []
        for j in Cs:
            t = C.var(cell(n, k, j)); rest = F(k + 1, Cs - {j})
            if rest is not None: t = C.add(t, rest)
            br.append(t)
        memo[key] = C.mx(br); return memo[key]
    for img in itertools.permutations(range(n), h):
        gs = [C.var(cell(n, i, img[i])) for i in range(h)] + qpart(C, q, range(n * n))
        rng.shuffle(gs); rest = F(h, frozenset(range(n)) - frozenset(img))
        terms.append(C.add(C.addl(gs), rest))
    return C, C.mx(terms)


def check(n, C, out, q, rng, nder=2):
    A = C.sets(); d = n * n
    perms = list(itertools.permutations(range(n)))
    for _ in range(25):
        w = [Fr(rng.randint(-9, 9)) for _ in range(d)]
        val = max(sum(w[cell(n, i, p[i])] for i in range(n)) for p in perms) + sum(a * b for a, b in zip(q, w))
        assert C.evaluate(w) == val, 'circuit wrong'
    mc = {}
    def mn(g):
        if g not in mc: mc[g] = vmin(A[g])
        return mc[g]
    def margins(S):
        rs = set(); cs = set()
        for x in S:
            rs.add(tuple(sum(x[cell(n, i, j)] for j in range(n)) for i in range(n)))
            cs.add(tuple(sum(x[cell(n, i, j)] for i in range(n)) for j in range(n)))
        return rs, cs
    sigma_of_gate = {}; r_of_wire = {}; idx_rect = {}; idx_M = {}; stats = {'A': 0, 'B': 0, 'C': 0}
    for p in perms:
        Mc = frozenset(cell(n, i, p[i]) for i in range(n))
        u = tuple(q[e] + (1 if e in Mc else 0) for e in range(d)); assert u in A[out]
        for _ in range(nder):
            nodes = derivation(C, out, u, rng); sig = {}
            for k, (g, x, al, y, par, ch) in enumerate(nodes):
                m = mn(g); rs, cs = margins(A[g])
                assert len(rs) == 1 and len(cs) == 1, 'F2 fails'
                yt = tuple(a + al * b - c for a, b, c in zip(y, m, q)); xt = vsub(x, m)
                assert min(yt) >= 0 and min(xt) >= 0, 'F3 sign'
                assert all(al * a + b == (1 if e in Mc else 0) for e, (a, b) in enumerate(zip(xt, yt))), 'F3 eq'
                sig[k] = len(supp(xt))
                if g in sigma_of_gate: assert sigma_of_gate[g] == sig[k], '(c) sigma not a gate property'
                sigma_of_gate[g] = sig[k]
            assert sig[0] == n
            k = 0
            while sig[k] > 2 * n / 3:
                ch = nodes[k][5]
                k = (ch[0] if sig[ch[0]] >= sig[ch[1]] else ch[1]) if len(ch) == 2 else ch[0]
            nu = k; pi = nodes[nu][4]; gpi, gnu = nodes[pi][0], nodes[nu][0]; x = nodes[nu][1]
            kind = C.g[gpi][0]; assert kind in ('add', 'max')
            if kind == 'add' or sig[nu] > n / 3:
                case = 'A' if kind == 'add' else 'B'; key = ('wire', gpi, gnu); b = mn(gnu)
            else:
                case = 'C'; mpi, mnu = mn(gpi), mn(gnu)
                D0 = [e for e in range(d) if mnu[e] > mpi[e]]; assert set(D0) <= Mc
                found = None
                for r in range(len(D0) + 1):
                    Dr = set(D0[:r]); b = tuple(mpi[e] if e in Dr else mnu[e] for e in range(d))
                    al, y = nodes[nu][2], nodes[nu][3]
                    assert min(a + al * bb - c for a, bb, c in zip(y, b, q)) >= 0, 'b_r not admissible'
                    if len(supp(vsub(x, b))) > n / 3: found = (r, b); break
                assert found is not None
                wire = (gpi, gnu)
                if wire in r_of_wire: assert r_of_wire[wire] == found[0], '(d) r depends on M'
                r_of_wire[wire] = found[0]; key = ('wire', gpi, gnu); b = found[1]
            stats[case] += 1
            X = [vsub(z, b) for z in A[gnu]]; assert min(min(z) for z in X) >= 0
            rs, cs = margins(X); assert len(rs) == 1 and len(cs) == 1
            rs = next(iter(rs)); cs = next(iter(cs))
            Rt = frozenset(i for i in range(n) if rs[i] > 0); Ct = frozenset(j for j in range(n) if cs[j] > 0)
            assert n / 3 < len(Rt) <= 2 * n / 3, '(e) unbalanced'
            assert frozenset(p[i] for i in Rt) == Ct, '(e) M does not map R~ onto C~'
            if key in idx_rect: assert idx_rect[key] == (Rt, Ct), 'index does not determine rectangle'
            idx_rect[key] = (Rt, Ct); idx_M.setdefault(key, set()).add(p)
    sp, W = C.size_plus(out), C.wires_max(out)
    worst = max(len(v) for v in idx_M.values())
    per = max(math.factorial(k) * math.factorial(n - k) for k in range(n + 1) if n / 3 < k <= 2 * n / 3)
    assert worst <= per and len(idx_M) <= 2 * sp + W
    return dict(n=n, size_plus=sp, W=W, budget_2s_plus_W=2 * sp + W, indices=len(idx_M), worst=worst, per_index_bound=per, cases=stats)


if __name__ == '__main__':
    rng = random.Random(1); runs = 0
    for n in (3, 4, 5):
        for trial in range(3):
            q = tuple(Fr(rng.choice([0, 0, 1, 2, 3])) for _ in range(n * n))
            if trial == 0: q = tuple(Fr(1) for _ in range(n * n))
            for name in ('end', 'row', 'inside', 'noise', 'brute'):
                if name == 'brute' and n > 4: continue
                if name == 'brute': C, out = brute_circuit(n, q, rng)
                elif name == 'noise': C, out = dp_circuit(n, q, rng.choice(['end', 'row', 'inside']), rng, noise=True)
                else: C, out = dp_circuit(n, q, name, rng)
                res = check(n, C, out, q, rng); runs += 1
                print('PASS', trial, name, res, flush=True)
    for trial in range(2):
        n = 6; q = tuple(Fr(rng.choice([0, 1, 2])) for _ in range(n * n))
        C, out = semi_circuit(n, q, 4, rng); res = check(n, C, out, q, rng, nder=1); runs += 1
        assert res['cases']['C'] > 0 and res['worst'] >= 2
        print('PASS', trial, 'semi (n=6, case C with 2 matchings per wire)', res, flush=True)
    print(f'ALL PASS ({runs} circuits)')

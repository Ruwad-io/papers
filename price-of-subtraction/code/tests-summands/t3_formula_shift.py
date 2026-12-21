"""Test of Proposition 2.3 (formulas): top-down shifts c_g (c_out = q, max: c_h = c_g, scalar: c_h = c_g/lambda,
plus: c_h1 = min(c_g, m^h1), c_h2 = c_g - c_h1; leaf w_e with c = t e_e becomes (1-t) w_e) turn every STC formula for
f_{B_n} + <q,.> into an STC formula for f_{B_n} with the same addition and max gates. Exact rationals."""
import sys, os, itertools, random
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stc import *

def cell(n, i, j): return i * n + j

def formula(n, q, rng):
    """tree-expanded DP (rows in a random order) with the row parts of q added inside the branches, after the max, or at the top."""
    C = STC(n * n); rows = list(range(n)); rng.shuffle(rows)
    def qsum(cells, frac):
        gs = []
        for e in cells:
            a = q[e] * frac
            if a: v = C.var(e); gs.append(C.scal(a, v))
        return gs
    def F(k, Cs):
        if k == n: return None
        rowcells = [cell(n, rows[k], j) for j in range(n)]
        mode = modes[k]
        br = []
        for j in Cs:
            t = C.var(cell(n, rows[k], j))
            if rng.random() < 0.3: t = C.scal(Fr(1, 2), C.scal(2, t))
            rest = F(k + 1, Cs - {j})
            if rest is not None: t = C.add(t, rest)
            if mode == 'branch':
                gs = qsum(rowcells, Fr(1))
                if gs: t = C.add(t, C.addl(gs))
            br.append(t)
        g = C.mx(br)
        if mode == 'level':
            gs = qsum(rowcells, Fr(1))
            if gs: g = C.add(g, C.addl(gs))
        return g
    modes = [rng.choice(['branch', 'level', 'top']) for _ in range(n)]
    top_rows = [k for k in range(n) if modes[k] == 'top']
    out = F(0, frozenset(range(n)))
    gs = qsum([cell(n, rows[k], j) for k in set(top_rows) for j in range(n)], Fr(1))
    if gs: out = C.add(out, C.addl(gs))
    return C, out

def shift(C, out):
    A = C.sets(); m = {g: vmin(A[g]) for g in range(len(C.g))}
    C2 = STC(C.dim)
    def build(g, c):
        G = C.g[g]
        assert all(0 <= a <= b for a, b in zip(c, m[g])), 'shift out of range'
        if G[0] == 'var':
            t = c[G[1]]; assert all(c[e] == 0 for e in range(C.dim) if e != G[1])
            if t == 1: return C2.zero()
            v = C2.var(G[1]); return v if t == 0 else C2.scal(1 - t, v)
        if G[0] == 'zero': return C2.zero()
        if G[0] == 'max': return C2.mx([build(h, c) for h in G[1]])
        if G[0] == 'scal': return C2.scal(G[1], build(G[2], tuple(a / G[1] for a in c)))
        c1 = tuple(min(a, b) for a, b in zip(c, m[G[1]])); c2 = vsub(c, c1)
        return C2.add(build(G[1], c1), build(G[2], c2))
    q = m[out]
    return C2, build(out, q)

rng = random.Random(7); runs = 0
for n in (3, 4, 5):
    for trial in range(6):
        q = tuple(Fr(rng.choice([0, 1, 2, 3]), rng.choice([1, 2, 3])) for _ in range(n * n))
        C, out = formula(n, q, rng)
        # formula: every non-output gate has out-degree 1
        deg = {}
        for G in C.g:
            ch = G[1] if G[0] == 'max' else ([G[1], G[2]] if G[0] == 'add' else ([G[2]] if G[0] == 'scal' else []))
            for h in ch: deg[h] = deg.get(h, 0) + 1
        assert all(v == 1 for v in deg.values())
        C2, out2 = shift(C, out)
        perms = list(itertools.permutations(range(n)))
        for _ in range(40):
            w = [Fr(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(n * n)]
            f = max(sum(w[cell(n, i, p[i])] for i in range(n)) for p in perms)
            assert C.evaluate(w) == f + sum(a * b for a, b in zip(q, w))
            vals = []
            for G in C2.g:
                if G[0] == 'var': vals.append(w[G[1]])
                elif G[0] == 'zero': vals.append(Fr(0))
                elif G[0] == 'max': vals.append(max(vals[c] for c in G[1]))
                elif G[0] == 'add': vals.append(vals[G[1]] + vals[G[2]])
                else: vals.append(G[1] * vals[G[2]])
            assert vals[out2] == f, 'shifted formula does not compute f_{B_n}'
        assert C2.size_plus(out2) == C.size_plus(out) and C2.wires_max(out2) == C.wires_max(out)
        runs += 1
        print(f'PASS n={n} trial={trial}: size_+={C.size_plus(out)}, max wires={C.wires_max(out)} unchanged; shifted formula = f_B_n')
print(f'ALL PASS ({runs} formulas)')

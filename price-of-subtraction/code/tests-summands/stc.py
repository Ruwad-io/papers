# Scalar tropical circuits (STC) used by the tests t1-t7.
"""Exact scalar tropical circuits (STC) for small n: coefficient sets, derivations, the CLAIM-2 walk.

Gates: ('var', e) | ('zero',) | ('max', [children]) | ('add', a, b) | ('scal', lam, a)   (lam a positive Fraction)
Coefficient set A_g (paper A Lemma 2.1): f_g(w) = max_{x in A_g} <x, w>.
Vectors: tuples of Fractions indexed by cells e = i*n + j of the n x n grid.
"""
from fractions import Fraction as Fr
import itertools, random, math


class STC:
    def __init__(self, dim):
        self.dim = dim
        self.g = []

    def var(self, e): self.g.append(('var', e)); return len(self.g) - 1
    def zero(self): self.g.append(('zero',)); return len(self.g) - 1
    def mx(self, ch):
        ch = list(ch)
        if len(ch) == 1: return ch[0]
        self.g.append(('max', ch)); return len(self.g) - 1
    def add(self, a, b): self.g.append(('add', a, b)); return len(self.g) - 1
    def scal(self, lam, a): self.g.append(('scal', Fr(lam), a)); return len(self.g) - 1
    def addl(self, xs):
        xs = list(xs); r = xs[0]
        for x in xs[1:]: r = self.add(r, x)
        return r

    def size_plus(self, out=None): return sum(1 for t in self.reach(out) if self.g[t][0] == 'add')
    def wires_max(self, out=None): return sum(len(self.g[t][1]) for t in self.reach(out) if self.g[t][0] == 'max')

    def reach(self, out=None):
        out = len(self.g) - 1 if out is None else out
        seen = set(); st = [out]
        while st:
            t = st.pop()
            if t in seen: continue
            seen.add(t); G = self.g[t]
            if G[0] == 'max': st.extend(G[1])
            elif G[0] == 'add': st.extend([G[1], G[2]])
            elif G[0] == 'scal': st.append(G[2])
        return seen

    def sets(self):
        d = self.dim; zero = tuple(Fr(0) for _ in range(d)); A = []
        for G in self.g:
            if G[0] == 'var':
                v = [Fr(0)] * d; v[G[1]] = Fr(1); A.append(frozenset([tuple(v)]))
            elif G[0] == 'zero': A.append(frozenset([zero]))
            elif G[0] == 'max': A.append(frozenset().union(*[A[c] for c in G[1]]))
            elif G[0] == 'add':
                A.append(frozenset(tuple(a + b for a, b in zip(x, y)) for x in A[G[1]] for y in A[G[2]]))
            elif G[0] == 'scal':
                A.append(frozenset(tuple(G[1] * a for a in x) for x in A[G[2]]))
        self.A = A
        return A

    def evaluate(self, w):
        val = []
        for G in self.g:
            if G[0] == 'var': val.append(w[G[1]])
            elif G[0] == 'zero': val.append(Fr(0))
            elif G[0] == 'max': val.append(max(val[c] for c in G[1]))
            elif G[0] == 'add': val.append(val[G[1]] + val[G[2]])
            elif G[0] == 'scal': val.append(G[1] * val[G[2]])
        return val[-1]


def vmin(S):
    S = list(S); return tuple(min(c) for c in zip(*S))


def vsub(x, y): return tuple(a - b for a, b in zip(x, y))
def vadd(x, y): return tuple(a + b for a, b in zip(x, y))
def vscale(l, x): return tuple(l * a for a in x)
def supp(x): return frozenset(i for i, a in enumerate(x) if a != 0)


def derivation(C, out, u, rng=None):
    """A random derivation of u in A_out: list of nodes (gate, x, alpha, y, parent_index, child_indices)."""
    A = C.A; nodes = []

    def rec(g, x, alpha, y, parent):
        idx = len(nodes); nodes.append([g, x, alpha, y, parent, []])
        G = C.g[g]
        if G[0] == 'max':
            opts = [c for c in G[1] if x in A[c]]
            c = rng.choice(opts) if rng else opts[0]
            nodes[idx][5].append(rec(c, x, alpha, y, idx))
        elif G[0] == 'scal':
            lam = G[1]
            nodes[idx][5].append(rec(G[2], vscale(1 / lam, x), alpha * lam, y, idx))
        elif G[0] == 'add':
            a, b = G[1], G[2]
            opts = [x1 for x1 in A[a] if vsub(x, x1) in A[b]]
            x1 = rng.choice(opts) if rng else opts[0]
            x2 = vsub(x, x1)
            i1 = rec(a, x1, alpha, vadd(y, vscale(alpha, x2)), idx)
            i2 = rec(b, x2, alpha, vadd(y, vscale(alpha, x1)), idx)
            nodes[idx][5].extend([i1, i2])
        return idx
    d = C.dim
    rec(out, u, Fr(1), tuple(Fr(0) for _ in range(d)), None)
    return nodes

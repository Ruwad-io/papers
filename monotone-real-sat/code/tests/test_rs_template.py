"""Theorem 1.1 construction (Section 4): the Reed-Solomon graph template.

Checks, for small fields F_q, q = 2^d:
 (1) the subspace-polynomial remainder tree evaluates P at all points (compared with Horner);
 (2) every gate's clauses determine its output; anchors are forced to 0; all clauses strict;
 (3) for deletion pattern X (a set of points of F_q x F_q), the models of the template are in
     bijection with the polynomials of degree < h whose graph is contained in X; in particular a
     graph has exactly one model and a set containing no graph has none;
 (4) variable counts, compared with q^{4/3}.
"""
import random, itertools, sys
sys.path.insert(0, __import__("os").path.dirname(__file__))
from lib import Template, check_gate_determinacy, check_anchor_block, count_models, all_clauses_strict

IRRED = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0b100011011,
         9: 0b1000010001, 10: 0b10000001001}

def gmul(a, b, d):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> d:
            a ^= IRRED[d]
    return r

def horner(P, x, d):
    r = 0
    for c in reversed(P):
        r = gmul(r, x, d) ^ c
    return r

def subspace_polys(d):
    """L_j as list of coefficients c[i] of T^{2^i}, i<=j; basis u_{j+1} = 2^j."""
    L = [[1]]
    for j in range(d):
        Lj = L[-1]
        u = 1 << j
        val = 0
        for i, c in enumerate(Lj):  # L_j(u)
            p = u
            for _ in range(i):
                p = gmul(p, p, d)
            val ^= gmul(c, p, d)
        sq = [0] + [gmul(c, c, d) for c in Lj]
        new = [sq[i] ^ (gmul(val, Lj[i], d) if i < len(Lj) else 0) for i in range(j + 2)]
        L.append(new)
    return L

def Leval(Lj, x, d):
    r = 0
    for i, c in enumerate(Lj):
        p = x
        for _ in range(i):
            p = gmul(p, p, d)
        r ^= gmul(c, p, d)
    return r

class Sym:
    """Symbolic F_2-linear field elements as lists of d wires (var id or None)."""
    def __init__(self, T, d):
        self.T, self.d = T, d
        self.ops = 0
    def xw(self, a, b):
        if a is None: return b
        if b is None: return a
        if a == b: return None
        return self.T.XOR(a, b)
    def add(self, A, B):
        self.ops += 1
        return [self.xw(a, b) for a, b in zip(A, B)]
    def cmul(self, c, A):
        self.ops += 1
        d = self.d
        cols = [gmul(c, 1 << k, d) for k in range(d)]
        out = []
        for i in range(d):
            w = None
            for k in range(d):
                if (cols[k] >> i) & 1:
                    w = self.xw(w, A[k])
            out.append(w)
        return out

def eval_tree_numeric(P, d):
    """Remainder tree on numbers; returns dict point -> value."""
    q = 1 << d
    L = subspace_polys(d)
    f = list(P) + [0] * (q - len(P))
    nodes = [(d, 0, f)]  # (j, rep, poly of degree < 2^j)
    for j in range(d, 0, -1):
        new = []
        for (jj, b, f) in nodes:
            for c in (b, b | (1 << (j - 1))):
                const = Leval(L[j - 1], c, d)
                g = list(f)
                m = 1 << (j - 1)
                for k in range(len(g) - 1, m - 1, -1):
                    fk = g[k]
                    if fk == 0: continue
                    g[k] = 0
                    for i, ci in enumerate(L[j - 1][:-1]):
                        g[k - m + (1 << i)] ^= gmul(fk, ci, d)
                    g[k - m] ^= gmul(fk, const, d)
                new.append((j - 1, c, g[:m]))
        nodes = new
    return {b: f[0] for (_, b, f) in nodes}

def eval_tree_symbolic(S, coeffs, d, h):
    q = 1 << d
    L = subspace_polys(d)
    zero = [None] * d
    f = list(coeffs) + [zero] * (q - h)
    nodes = [(0, f, h)]  # rep, poly, effective length (coefficients beyond are zero)
    for j in range(d, 0, -1):
        new = []
        m = 1 << (j - 1)
        for (b, f, ln) in nodes:
            for c in (b, b | (1 << (j - 1))):
                const = Leval(L[j - 1], c, d)
                g = list(f[:ln]) + [zero] * (len(f) - ln)
                for k in range(ln - 1, m - 1, -1):
                    fk = g[k]
                    if all(w is None for w in fk): continue
                    g[k] = zero
                    for i, ci in enumerate(L[j - 1][:-1]):
                        idx = k - m + (1 << i)
                        g[idx] = S.add(g[idx], S.cmul(ci, fk))
                    g[k - m] = S.add(g[k - m], S.cmul(const, fk))
                new.append((c, g[:m], min(ln, m)))
        nodes = new
    return {b: f[0] for (b, f, _) in nodes}

def groups(d):
    a = (d + 2) // 3
    sizes = [a, (d - a + 1) // 2, d - a - (d - a + 1) // 2]
    out, k = [], 0
    for s in sizes:
        out.append(list(range(k, k + s))); k += s
    return out

def indicator_tree(T, wires):
    """Return dict value(tuple of bits) -> literal for all assignments of the wires."""
    level = {(): None}
    for w in wires:
        nl = {}
        for pre, lit in level.items():
            for bit in (0, 1):
                l2 = (w, bit == 1)
                nl[pre + (bit,)] = l2 if lit is None else (T.AND(lit, l2), True)
        level = nl
    return level

def build_template(d, h):
    T = Template()
    T.add_anchors()
    coeffs = [[T.var("p%d_%d" % (i, k), free=True) for k in range(d)] for i in range(h)]
    S = Sym(T, d)
    vals = eval_tree_symbolic(S, coeffs, d, h)
    gs = groups(d)
    for a, wires in vals.items():
        assert all(w is not None for w in wires)
        inds = [indicator_tree(T, [wires[k] for k in g]) for g in gs]
        for b in range(1 << d):
            bits = [(b >> k) & 1 for k in range(d)]
            lits = [inds[t][tuple(bits[k] for k in gs[t])] for t in range(3)]
            T.optional[(a, b)] = tuple((v, not s) for v, s in lits)
    return T, S.ops

def main():
    random.seed(1)
    # (1) remainder tree vs Horner
    for d in range(3, 9):
        for _ in range(5):
            P = [random.randrange(1 << d) for _ in range(random.randint(1, 1 << d))]
            ev = eval_tree_numeric(P, d)
            assert all(ev[x] == horner(P, x, d) for x in range(1 << d)), d
    print("(1) remainder tree = Horner for d = 3..8: OK")
    # (2)-(3)
    for d, h in [(3, 2), (3, 3), (4, 2)]:
        q = 1 << d
        T, ops = build_template(d, h)
        assert check_gate_determinacy(T) and check_anchor_block(T) and all_clauses_strict(T)
        keys = list(T.optional)
        assert len(set(T.optional.values())) == len(keys)
        assert not (set(T.optional.values()) & set(T.fixed))
        polys = list(itertools.product(range(q), repeat=h))
        graph = lambda P: {(a, horner(list(P), a, d)) for a in range(q)}
        trials = 0
        for P in random.sample(polys, min(12, len(polys))):
            X = graph(P)
            mods = count_models(T, X)
            assert len(mods) == 1
            coef = [sum(mods[0][i * d + k] << k for k in range(d)) for i in range(h)]
            assert tuple(coef) == tuple(P)
            trials += 1
        for dens in (0.5, 0.8, 0.95):
            for _ in range(4):
                X = {k for k in keys if random.random() < dens}
                if random.random() < 0.5:
                    X |= graph(random.choice(polys))
                expected = sum(1 for P in polys if graph(P) <= X)
                assert len(count_models(T, X)) == expected
                trials += 1
        print("(2,3) d=%d h=%d: n=%d variables, %d fixed clauses, %d optional; gates determined, "
              "models = polynomials with graph in X on %d inputs: OK" % (d, h, T.nv, len(set(T.fixed)), len(keys), trials))
    # (4) counts
    print("(4) variable counts (h = q, worst case):")
    print("   d     q        n   n/q^(4/3)  field-ops/(q d^2)")
    for d in range(3, 10):
        q = 1 << d
        T, ops = build_template(d, q)
        print("  %2d %5d %8d   %8.2f   %6.3f" % (d, q, T.nv, T.nv / q ** (4 / 3), ops / (q * d * d)))
    print("ALL OK")

if __name__ == "__main__":
    main()

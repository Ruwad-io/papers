"""Shared helpers for the tests of paper H (prescribed induced-degree parities).

Graphs are given by adjacency bitmasks adj[i] (bit j set iff ij is an edge), vertices 0..n-1.
A bias / labelling is an int h (bit i = h_i).  A vertex set is an int x.
S(G,h) = { x : for every i in x, |N(i) & x| = h_i (mod 2) }   ("h-admissible sets")
"""
import itertools, random
from fractions import Fraction

def popc(x): return bin(x).count("1")

def Avec(adj, x):
    n = len(adj); u = 0
    for i in range(n):
        if popc(adj[i] & x) & 1: u |= 1 << i
    return u

def admissible(adj, h, x):
    return ((Avec(adj, x) ^ h) & x) == 0

def S_set(adj, h):
    n = len(adj)
    return [x for x in range(1 << n) if admissible(adj, h, x)]

def N(adj, h):
    return len(S_set(adj, h))

def F(n):
    """F(0)=1, F(1)=3/2 (auxiliary), F(n)=2^{n/2} (n even), 3*2^{(n-3)/2} (n odd)."""
    if n == 0: return Fraction(1)
    if n == 1: return Fraction(3, 2)
    return Fraction(2 ** (n // 2)) if n % 2 == 0 else Fraction(3 * 2 ** ((n - 3) // 2))

def isolated(adj): return [i for i in range(len(adj)) if adj[i] == 0]

def all_graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        adj = [0] * n
        for k, (i, j) in enumerate(pairs):
            if mask >> k & 1: adj[i] |= 1 << j; adj[j] |= 1 << i
        yield adj

def no_isolated_graphs(n):
    for adj in all_graphs(n):
        if all(a for a in adj): yield adj

def random_graph(n, p=0.5, rng=random, no_iso=True):
    while True:
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p: adj[i] |= 1 << j; adj[j] |= 1 << i
        if not no_iso or all(a for a in adj): return adj

def induced(adj, verts):
    """Induced subgraph on the ordered list verts; returns (adj', index map)."""
    pos = {v: k for k, v in enumerate(verts)}
    new = [0] * len(verts)
    for v in verts:
        for w in verts:
            if adj[v] >> w & 1: new[pos[v]] |= 1 << pos[w]
    return new

class F2Span:
    """Row-echelon span over F_2 keyed by leading bit."""
    def __init__(self): self.b = {}
    def reduce(self, v):
        while v:
            t = v.bit_length() - 1
            if t in self.b: v ^= self.b[t]
            else: return v
        return 0
    def add(self, v):
        v = self.reduce(v)
        if v: self.b[v.bit_length() - 1] = v; return True
        return False

def rank_f2(rows):
    sp = F2Span(); return sum(1 for r in rows if sp.add(r))

def cut_rank(adj, T):
    n = len(adj); Tc = ((1 << n) - 1) & ~T
    return rank_f2([adj[i] & Tc for i in range(n) if T >> i & 1])

def in_image(adj, T, hT):
    """Is h_T (bitmask supported in T) in the column space of A[T, V-T]?"""
    n = len(adj); Tc = ((1 << n) - 1) & ~T
    sp = F2Span()
    for j in range(n):
        if Tc >> j & 1: sp.add(adj[j] & T)
    return sp.reduce(hT & T) == 0


# ---------------------------------------------------------------------------
# The reductions of Section 3.  Each returns child instances together with an
# injective affine lift  child-vector -> parent-vector.
# Vertices of a child are listed by `verts` (parent labels), child index k <-> verts[k].
# ---------------------------------------------------------------------------

def _sub(adj, verts):
    return induced(adj, verts)

def _bits(x, verts):
    """restrict parent vector x to verts -> child vector"""
    y = 0
    for k, v in enumerate(verts):
        if x >> v & 1: y |= 1 << k
    return y

def _unbits(y, verts):
    x = 0
    for k, v in enumerate(verts):
        if y >> k & 1: x |= 1 << v
    return x

def branch_X(adj, h, i):
    n = len(adj); verts = [v for v in range(n) if v != i]
    cadj = _sub(adj, verts); ch = _bits(h, verts)
    lift = lambda y: _unbits(y, verts)
    test = lambda x: (x >> i & 1) == 0
    return cadj, ch, lift, test, verts

def branch_D(adj, h, i):
    """x_i + y_i = 1 : local complementation at i, then delete i; bias h + h_i * N(i)."""
    n = len(adj); verts = [v for v in range(n) if v != i]
    a = adj[i]; hi = h >> i & 1
    new = list(adj)
    for v in range(n):
        if a >> v & 1:
            new[v] ^= a & ~(1 << v)        # complement edges inside N(i)
    cadj = _sub(new, verts)
    ch = _bits(h ^ (a if hi else 0), verts)
    def lift(y):
        x = _unbits(y, verts)
        xi = 1 ^ hi ^ (popc(a & x) & 1)
        return x | (xi << i)
    def test(x):
        yi = (popc(adj[i] & x) & 1) ^ hi
        return ((x >> i & 1) ^ yi) == 1
    return cadj, ch, lift, test, verts

def branch_Y(adj, h, i, j=None):
    """y_i = 0 : pivot-type substitution.  Child vertex set: verts = [j] + R', child
    coordinate of j carries u = y_j, the others carry x_k."""
    n = len(adj); a = adj[i]
    assert a, "i must not be isolated"
    if j is None: j = (a & -a).bit_length() - 1
    assert a >> j & 1
    hi = h >> i & 1; hj = h >> j & 1
    Rp = [v for v in range(n) if v not in (i, j)]
    verts = [j] + Rp
    a2 = a & ~(1 << j)                       # a restricted to R'
    b = adj[j] & ~(1 << i)                   # N(j) restricted to R'
    m = len(verts); cadj = [0] * m
    pos = {v: k for k, v in enumerate(verts)}
    for v in Rp:
        for w in Rp:
            if v == w: continue
            e = (adj[v] >> w & 1) ^ ((a2 >> v & 1) & (b >> w & 1)) ^ ((b >> v & 1) & (a2 >> w & 1))
            if e: cadj[pos[v]] |= 1 << pos[w]
        if a2 >> v & 1:
            cadj[pos[v]] |= 1 << 0; cadj[0] |= 1 << pos[v]
    ch = hi                                   # bias of the new vertex j
    for v in Rp:
        hv = (h >> v & 1) ^ ((a2 >> v & 1) & hj) ^ ((b >> v & 1) & hi)
        if hv: ch |= 1 << pos[v]
    def lift(y):
        u = y & 1
        xR = 0
        for v in Rp:
            if y >> pos[v] & 1: xR |= 1 << v
        xj = hi ^ (popc(a2 & xR) & 1)
        xi = u ^ hj ^ (popc(b & xR) & 1)
        return xR | (xj << j) | (xi << i)
    def test(x):
        return ((popc(adj[i] & x) & 1) ^ hi) == 0
    return cadj, ch, lift, test, verts

def reducible_pair(adj, h):
    """Return (i, j, kind) for a bias-1 leaf i with neighbour j, or twins i,j with h_i != h_j;
    None if there is none."""
    n = len(adj)
    for i in range(n):
        if (h >> i & 1) and popc(adj[i]) == 1:
            return i, adj[i].bit_length() - 1, 'leaf'
    for i in range(n):
        for j in range(i + 1, n):
            if (h >> i & 1) != (h >> j & 1) and (adj[i] & ~(1 << j)) == (adj[j] & ~(1 << i)):
                return i, j, 'twin'
    return None

def pair_children(adj, h, i, j, kind):
    """The two disjoint branches of the pair step.  Returns list of (cadj, ch, lift, test)."""
    n = len(adj); R = [v for v in range(n) if v not in (i, j)]
    cadj = _sub(adj, R)
    if kind == 'leaf':
        c = adj[j] & ~(1 << i)
    else:
        c = adj[i] & ~(1 << j)
    hR = _bits(h, R); hR2 = _bits(h ^ c, R)
    hi = h >> i & 1; hj = h >> j & 1
    def lift0(y): return _unbits(y, R)
    def test0(x): return (x >> i & 1) == 0 and (x >> j & 1) == 0
    if kind == 'leaf':
        def lift1(y):
            x = _unbits(y, R); xi = hj ^ (popc(adj[j] & x) & 1)
            return x | (1 << j) | (xi << i)
        def test1(x): return (x >> j & 1) == 1
    else:
        def lift1(y):
            x = _unbits(y, R); s = popc(c & x) & 1
            return x | ((1 << i) if s == hi else (1 << j))
        def test1(x): return ((x >> i & 1) ^ (x >> j & 1)) == 1
    return [(cadj, hR, lift0, test0, R), (cadj, hR2, lift1, test1, R)]

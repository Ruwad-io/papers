"""AIK perfect randomized encoding of a mod-2 branching program (Ishai-Kushilevitz 2000,
Applebaum-Ishai-Kushilevitz 2004), with symbolic F_2 polynomials.
Polynomial = set of monomials, monomial = frozenset of variable indices (x^2 = x)."""
import itertools, numpy as np

def padd(p, q): return p ^ q
def pmul(p, q):
    r = set()
    for a in p:
        for b in q:
            m = a | b
            if m in r: r.remove(m)
            else: r.add(m)
    return frozenset(r)
ONE = frozenset([frozenset()]); ZERO = frozenset()
def var(i): return frozenset([frozenset([i])])

def affine(alpha, beta, v):
    p = set()
    if alpha: p.add(frozenset())
    if beta: p.add(frozenset([v]))
    return frozenset(p)

def L_matrix(ell, adj):
    """adj[(a,b)] for 0<=a<b<=ell: polynomial label of the edge a->b. s=0, t=ell.
    L = (Adj - I) without first column and last row: L[i][j] = Adj[i][j+1] (j+1>i), 1 if j+1==i."""
    L = [[ZERO] * ell for _ in range(ell)]
    for i in range(ell):
        for j in range(ell):
            if j + 1 > i: L[i][j] = adj.get((i, j + 1), ZERO)
            elif j + 1 == i: L[i][j] = ONE
    return L

def encode(ell, adj, first_rand):
    """Returns (list of output polynomials = entries (i,j), j>=i, of r1 L r2; number of random vars)."""
    L = L_matrix(ell, adj)
    k = first_rand
    r1 = [[ONE if i == j else ZERO for j in range(ell)] for i in range(ell)]
    for i in range(ell):
        for j in range(i + 1, ell):
            r1[i][j] = var(k); k += 1
    r2 = [[ONE if i == j else ZERO for j in range(ell)] for i in range(ell)]
    for i in range(ell - 1):
        r2[i][ell - 1] = var(k); k += 1
    def mm(X, Y):
        return [[frozenset().union() if False else
                 __import__('functools').reduce(padd, (pmul(X[i][a], Y[a][j]) for a in range(ell)), ZERO)
                 for j in range(ell)] for i in range(ell)]
    M = mm(mm(r1, L), r2)
    # sanity: subdiagonal is 1, below it 0
    for i in range(ell):
        for j in range(ell):
            if j == i - 1: assert M[i][j] == ONE, (i, j, M[i][j])
            if j < i - 1: assert M[i][j] == ZERO
    outs = [M[i][j] for i in range(ell) for j in range(i, ell)]
    return outs, k - first_rand

def det2(Mbits, ell):
    """det over F_2 of the ell x ell matrix with 1 on the subdiagonal, 0 below, and upper part
    given by Mbits (entries (i,j), j>=i, in row-major order)."""
    A = np.zeros((ell, ell), dtype=np.uint8); t = 0
    for i in range(ell):
        for j in range(i, ell):
            A[i, j] = Mbits[t]; t += 1
        if i >= 1: A[i, i - 1] = 1
    # gaussian elimination mod 2
    A = A.copy(); n = ell
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r, c]: piv = r; break
        if piv is None: return 0
        if piv != c: A[[c, piv]] = A[[piv, c]]
        for r in range(n):
            if r != c and A[r, c]: A[r] ^= A[c]
    return 1

def eval_polys(polys, fixed, free_vars):
    """Evaluate polys for all assignments of free_vars (list of var indices), other vars fixed
    by dict `fixed`. Returns uint8 array (2^len(free), len(polys))."""
    F = len(free_vars)
    idx = np.arange(1 << F, dtype=np.int64)
    vals = {v: ((idx >> t) & 1).astype(np.uint8) for t, v in enumerate(free_vars)}
    out = np.zeros((1 << F, len(polys)), dtype=np.uint8)
    for q, p in enumerate(polys):
        acc = np.zeros(1 << F, dtype=np.uint8)
        for m in p:
            term = np.ones(1 << F, dtype=np.uint8)
            for v in m:
                if v in vals: term &= vals[v]
                else: term &= fixed[v]
            acc ^= term
        out[:, q] = acc
    return out

def rows_to_int(arr):
    w = (1 << np.arange(arr.shape[1], dtype=np.int64))
    return arr.astype(np.int64) @ w

def bp_value(ell, adj, x):
    """number of s-t paths mod 2"""
    cnt = [0] * (ell + 1); cnt[0] = 1
    for b in range(1, ell + 1):
        s = 0
        for a in range(b):
            p = adj.get((a, b), ZERO)
            val = 0
            for m in p:
                val ^= int(all(x.get(v, 0) for v in m))
            s ^= cnt[a] & val
        cnt[b] = s
    return cnt[ell]

def decompose_sum(polys, first_rand):
    """Second AIK step: each output polynomial e = m1+...+mk is replaced by the outputs
    m1+s1, s1+m2+s2, ..., s_{k-1}+mk (perfect, stretch preserving).
    Returns (new polys, number of new random vars, locality)."""
    k = first_rand; out = []
    for p in polys:
        ms = sorted(p, key=lambda m: sorted(m))
        if len(ms) == 0:
            out.append(ZERO); continue
        if len(ms) == 1:
            out.append(frozenset([ms[0]])); continue
        s = [var(k + i) for i in range(len(ms) - 1)]; k += len(ms) - 1
        for i, m in enumerate(ms):
            q = frozenset([m])
            if i > 0: q = q ^ s[i - 1]
            if i < len(ms) - 1: q = q ^ s[i]
            out.append(q)
    loc = max(len(set().union(*p)) if p else 0 for p in out)
    return out, k - first_rand, loc

"""Helpers for the tests of Section 11 (Python 3, standard library only).

Words of F_2^n are Python ints (bit i = coordinate i). Sets of words are frozensets.

An affine map of F_2^n is a pair (cols, const): x -> const ^ XOR_{i: x_i=1} cols[i].
An affine subspace is a pair (point, basis) with basis a list of words.

WM circuit (circuit with wire maps): list of nodes, inputs before the nodes they feed, the
last node being the output:
  ('leaf', None)                 empty leaf
  ('leaf', (point, basis))       affine subspace
  ('union', (i, f), (j, g))      S_i through wire map f, union S_j through wire map g
  ('sum',   (i, f), (j, g))      XOR-sum of the two images
  ('un',    (i, f))              unary node (one wire); equivalent to ('union',(i,f),(i,f))
A linear output map lam is a list of N words: lam(x) = XOR_{i: x_i=1} lam[i] ... no: we
represent linear maps F^{n'} -> F^N as (cols, 0) affine maps as well.
"""
import random
from itertools import combinations


def popcount(x):
    return bin(x).count('1')


def apply_aff(f, x):
    cols, const = f
    y = const
    i = 0
    while x:
        if x & 1:
            y ^= cols[i]
        x >>= 1
        i += 1
    return y


def compose(f, g, n):
    """f o g (apply g first), both affine maps of F_2^n given as (cols, const)."""
    cols = [apply_aff((f[0], 0), g[0][i]) for i in range(n)]
    return (cols, apply_aff(f, g[1]))


def identity(n):
    return ([1 << i for i in range(n)], 0)


def random_affine(n, rng, p_sparse=0.0):
    cols = [rng.getrandbits(n) for _ in range(n)]
    return (cols, rng.getrandbits(n))


def span(point, basis):
    S = {point}
    for b in basis:
        S |= {x ^ b for x in S}
    return frozenset(S)


def evaluate_wm(circ):
    S = []
    for nd in circ:
        k = nd[0]
        if k == 'leaf':
            S.append(frozenset() if nd[1] is None else span(*nd[1]))
        elif k == 'un':
            i, f = nd[1]
            S.append(frozenset(apply_aff(f, x) for x in S[i]))
        else:
            (i, f), (j, g) = nd[1], nd[2]
            A = frozenset(apply_aff(f, x) for x in S[i])
            B = frozenset(apply_aff(g, x) for x in S[j])
            if k == 'union':
                S.append(A | B)
            elif k == 'sum':
                S.append(frozenset(a ^ b for a in A for b in B))
            else:
                raise ValueError(k)
    return S


def random_wm(n, s, rng, ops=('union',), p_leaf=0.3, leaf_dim_max=2, p_empty=0.05,
              maps='affine'):
    """random WM circuit over F_2^n with s nodes (first node a leaf)."""
    circ = []
    for t in range(s):
        if t == 0 or rng.random() < p_leaf:
            if t > 0 and rng.random() < p_empty:
                circ.append(('leaf', None))
            else:
                d = rng.randrange(leaf_dim_max + 1)
                circ.append(('leaf', (rng.getrandbits(n), [rng.getrandbits(n) for _ in range(d)])))
            continue
        def mp():
            if maps == 'affine':
                return random_affine(n, rng)
            if maps == 'perm':
                p = list(range(n)); rng.shuffle(p)
                return ([1 << p[i] for i in range(n)], 0)
            raise ValueError
        i = rng.randrange(t); j = rng.randrange(t)
        k = rng.choice(ops)
        if k == 'un':
            circ.append(('un', (i, mp())))
        else:
            circ.append((k, (i, mp()), (j, mp())))
    return circ


# ------------------------------------------------------------ linear choice chains
def run_chain(v0, steps):
    """steps: list of (A, B), each an affine map (cols, const) of F_2^w (const 0 for linear)."""
    Z = {v0}
    for A, B in steps:
        Z = {apply_aff(A, z) for z in Z} | {apply_aff(B, z) for z in Z}
    return frozenset(Z)


# ------------------------------------------------------------ Sidon sets
def is_sidon(T):
    T = list(T)
    seen = set()
    for a, b in combinations(T, 2):
        s = a ^ b
        if s in seen:
            return False
        seen.add(s)
    return True


def min_distance(T):
    T = list(T)
    return min(popcount(a ^ b) for a, b in combinations(T, 2)) if len(T) > 1 else None


def min_four_weight(T):
    T = list(T)
    best = None
    for q in combinations(T, 4):
        w = popcount(q[0] ^ q[1] ^ q[2] ^ q[3])
        if best is None or w < best:
            best = w
    return best


# ------------------------------------------------------------ GF(2^m)
def is_irreducible(poly, m):
    def pmod(a, b):
        db = b.bit_length() - 1
        while a and a.bit_length() - 1 >= db:
            a ^= b << (a.bit_length() - 1 - db)
        return a
    for d in range(1, m // 2 + 1):
        for q in range(1 << d, 1 << (d + 1)):
            if pmod(poly, q) == 0:
                return False
    return True


def irreducible(m):
    for p in range(1 << m, 1 << (m + 1)):
        if p & 1 and is_irreducible(p, m):
            return p
    raise ValueError


def gf_mul(a, b, m, poly):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> m & 1:
            a ^= poly
    return r

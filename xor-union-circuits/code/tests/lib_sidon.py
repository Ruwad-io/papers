"""Helpers for the tests of Section 10 (Sidon sets) (Python 3, standard library only).

Words of F_2^n are Python ints (bit i = coordinate i). Sets of words are frozensets.

Circuits are lists of nodes, inputs before the nodes they feed; the last node is the output:
  ('leaf', frozenset)              an arbitrary set (tests use singletons or affine subspaces)
  ('union', i, j)
  ('sum', i, j)                    XOR-sum
  ('cw', i, (mask, const))         coordinatewise affine map x -> (x & mask) ^ const
                                   (a reset Z_c is (ALL ^ (1<<c), 0); a translation is (ALL, w))
  ('lin', i, (cols, const))        general affine map x -> const ^ XOR_{b in x} cols[b]
"""
import random
from itertools import combinations


def popcount(x):
    return bin(x).count('1')


def xor_sum(A, B):
    return frozenset(a ^ b for a in A for b in B)


def apply_lin(f, x):
    cols, const = f
    y = const
    i = 0
    while x:
        if x & 1:
            y ^= cols[i]
        x >>= 1
        i += 1
    return y


def evaluate(circ):
    S = []
    for nd in circ:
        k = nd[0]
        if k == 'leaf':
            S.append(frozenset(nd[1]))
        elif k == 'union':
            S.append(S[nd[1]] | S[nd[2]])
        elif k == 'sum':
            S.append(xor_sum(S[nd[1]], S[nd[2]]))
        elif k == 'cw':
            m, c = nd[2]
            S.append(frozenset((x & m) ^ c for x in S[nd[1]]))
        elif k == 'lin':
            S.append(frozenset(apply_lin(nd[2], x) for x in S[nd[1]]))
        else:
            raise ValueError(k)
    return S


def proj(x, N):
    """projection on the first N coordinates"""
    return x & ((1 << N) - 1)


# ---------------------------------------------------------------- Sidon sets

def is_sidon(T):
    """x1^x2 = x3^x4 with x1 != x2 implies {x1,x2} = {x3,x4}."""
    T = list(T)
    seen = {}
    for a, b in combinations(T, 2):
        s = a ^ b
        if s in seen:
            return False
        seen[s] = (a, b)
    return True


def min_distance(T):
    T = list(T)
    if len(T) < 2:
        return None
    return min(popcount(a ^ b) for a, b in combinations(T, 2))


def min_four_weight(T):
    """min weight of t1^t2^t3^t4 over pairwise distinct t's (None if |T|<4)."""
    T = list(T)
    if len(T) < 4:
        return None
    best = None
    for q in combinations(T, 4):
        w = popcount(q[0] ^ q[1] ^ q[2] ^ q[3])
        if best is None or w < best:
            best = w
    return best


def sidon_distance(T):
    """largest d such that T is a Sidon set of distance d (P1 and P2), or 0."""
    if len(T) < 2:
        return None
    d1 = min_distance(T)
    d2 = min_four_weight(T)
    return d1 if d2 is None else min(d1, d2)


# ---------------------------------------------------------------- GF(2^m)

def is_irreducible(poly, m):
    # poly has degree m, bit m set; test by trial division with all polys of degree 1..m//2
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


def apn_graph(m):
    """S_m = {(x, x^3)} as words of F_2^{2m}: low m bits x, high m bits x^3."""
    poly = irreducible(m)
    return frozenset(x | (gf_mul(x, gf_mul(x, x, m, poly), m, poly) << m) for x in range(1 << m)), poly


# ---------------------------------------------------------------- linear codes

def encode(G, x):
    """G: list of k codewords (ints) = rows of a generator matrix; x: k-bit message."""
    y = 0
    i = 0
    while x:
        if x & 1:
            y ^= G[i]
        x >>= 1
        i += 1
    return y


def code_distance(G):
    k = len(G)
    return min(popcount(encode(G, x)) for x in range(1, 1 << k))


def random_code(k, N, dmin, rng, tries=20000):
    for _ in range(tries):
        G = [rng.randrange(1, 1 << N) for _ in range(k)]
        if code_distance(G) >= dmin:
            return G
    return None

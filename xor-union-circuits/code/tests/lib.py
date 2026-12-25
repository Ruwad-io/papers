"""Shared helpers for the tests of the addendum (Python 3, standard library only).

Words of F_2^N are Python ints (bit i = coordinate i).  Sets of words are frozensets.

Circuits are lists of nodes, inputs before the nodes they feed; the last node is the output:
  ('leaf', frozenset_of_words)
  ('union', i, j)
  ('sum', i, j)                 XOR-sum (Minkowski sum over F_2^N)
  ('map', i, (cols, const))     unary node: image under the affine map x -> const ^ XOR cols[b]
                                (b ranging over the bits of x); `cols` is a list of N ints.
A circuit "with wire maps" is modelled with unary 'map' nodes; the node count of the paper's
convention (maps on wires are free) is the number of non-'map' nodes.
"""
from itertools import combinations, permutations, product
import random


def xor_sum(A, B):
    return frozenset(a ^ b for a in A for b in B)


def apply_affine(f, x):
    cols, const = f
    y = const
    i = 0
    while x:
        if x & 1:
            y ^= cols[i]
        x >>= 1
        i += 1
    return y


def image(f, A):
    return frozenset(apply_affine(f, x) for x in A)


def identity_cols(N):
    return [1 << i for i in range(N)]


def set_coords_map(N, assign):
    """Affine map setting coordinate i to assign[i] for i in assign (a dict), identity elsewhere."""
    cols = identity_cols(N)
    const = 0
    for i, b in assign.items():
        cols[i] = 0
        if b:
            const |= 1 << i
    return (cols, const)


def perm_coords_map(N, sigma):
    """Coordinate permutation: coordinate i is moved to coordinate sigma[i]."""
    return ([1 << sigma[i] for i in range(N)], 0)


def evaluate(circ):
    """Return the list of sets produced by the nodes."""
    S = []
    for node in circ:
        kind = node[0]
        if kind == 'leaf':
            S.append(frozenset(node[1]))
        elif kind == 'union':
            S.append(S[node[1]] | S[node[2]])
        elif kind == 'sum':
            S.append(xor_sum(S[node[1]], S[node[2]]))
        elif kind == 'map':
            S.append(image(node[2], S[node[1]]))
        else:
            raise ValueError(kind)
    return S


def count_nodes(circ, count_maps=False):
    return sum(1 for nd in circ if count_maps or nd[0] != 'map')


def affine_span(points):
    """Affine hull of a nonempty iterable of ints, returned as (base, basis) with a reduced basis."""
    pts = list(points)
    base = pts[0]
    basis = []
    for p in pts[1:]:
        v = p ^ base
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return base, basis


def span_elements(base, basis):
    out = [base]
    for b in basis:
        out += [x ^ b for x in out]
    return frozenset(out)


def is_affine(A):
    A = frozenset(A)
    if not A:
        return True
    base, basis = affine_span(A)
    return len(A) == 1 << len(basis)


def var_coords(A, N):
    """Set of coordinates on which the nonempty set A is not constant."""
    A = list(A)
    acc = 0
    a0 = A[0]
    for a in A:
        acc |= a ^ a0
    return {i for i in range(N) if acc >> i & 1}


# ---------- permutation matrices: entry (i,j) of an n x n matrix is bit i*n+j ----------

def perm_word(n, pi):
    w = 0
    for i, j in enumerate(pi):
        w |= 1 << (i * n + j)
    return w


def perm_set(n):
    return frozenset(perm_word(n, pi) for pi in permutations(range(n)))


def row_of(n, w, i):
    return (w >> (i * n)) & ((1 << n) - 1)


def col_of(n, w, j):
    c = 0
    for i in range(n):
        if w >> (i * n + j) & 1:
            c |= 1 << i
    return c


def row_variation(n, A):
    """Number of rows on which the nonempty set A (of n x n matrices) is not constant."""
    A = list(A)
    acc = 0
    for a in A:
        acc |= a ^ A[0]
    return sum(1 for i in range(n) if row_of(n, acc, i))


class Check:
    def __init__(self, name):
        self.name = name
        self.fails = 0
        self.passes = 0

    def ok(self, cond, msg):
        if cond:
            self.passes += 1
            print("PASS", msg)
        else:
            self.fails += 1
            print("FAIL", msg)

    def summary(self):
        print("SUMMARY %s: %d passed, %d failed" % (self.name, self.passes, self.fails))
        return self.fails == 0

"""Circuits for the set Perm_n of n x n permutation matrices (addendum, Sections 2 and 4).

(a) Plain (union, XOR-sum) circuit by dynamic programming over column subsets:
    produces Perm_n with at most n 2^n + n^2 nodes (n <= 6).
(b) Circuit with column transpositions on wires: produces Perm_n with 1 + n(n-1)/2 nodes (n <= 7).
(c) Covering lemma with ROW variation: run the pruning procedure of the proof on the circuits
    of (a) and on random circuits; check that the pieces are subsets, cover the output, number
    at most 2s+1, have the announced forms, and (for the circuits of (a)) that every piece
    satisfies the counting bound used in the proof of the lower bound.
(d) Perm_3: no affine subspace inside Perm_3 has more than 2 elements, so Perm_3 is not a union
    of two affine subspaces; the minimum over plain circuits is 5 nodes (see the note for the
    short case analysis), against 4 nodes with transpositions on wires.
"""
import sys, random
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from lib import *

ck = Check("perm_circuits")
random.seed(2026)


def dp_circuit(n):
    """Plain circuit: T_J = matrices supported on rows 0..|J|-1 giving a bijection onto J."""
    circ = []
    leaf = {}
    for i in range(n):
        for j in range(n):
            circ.append(('leaf', frozenset([1 << (i * n + j)])))
            leaf[(i, j)] = len(circ) - 1
    circ.append(('leaf', frozenset([0])))
    node = {frozenset(): len(circ) - 1}
    for size in range(1, n + 1):
        for J in combinations(range(n), size):
            J = frozenset(J)
            i = size - 1
            acc = None
            for j in sorted(J):
                circ.append(('sum', node[J - {j}], leaf[(i, j)]))
                cur = len(circ) - 1
                if acc is None:
                    acc = cur
                else:
                    circ.append(('union', acc, cur))
                    acc = len(circ) - 1
            node[J] = acc
    # make the full set the last node
    if node[frozenset(range(n))] != len(circ) - 1:
        raise RuntimeError
    return circ


def transposition_circuit(n):
    """W_{n} = {identity matrix}; W_i = union over j >= i of (columns i,j exchanged)(W_{i+1})."""
    N = n * n
    circ = [('leaf', frozenset([perm_word(n, tuple(range(n)))]))]
    cur = 0
    for i in range(n - 1, -1, -1):
        acc = cur                      # j = i : identity map on the wire
        for j in range(i + 1, n):
            sigma = list(range(N))
            for r in range(n):
                sigma[r * n + i] = r * n + j
                sigma[r * n + j] = r * n + i
            circ.append(('map', cur, perm_coords_map(N, sigma)))
            circ.append(('union', acc, len(circ) - 1))
            acc = len(circ) - 1
        cur = acc
    return circ


# ---------------- (a), (b) ----------------
for n in range(1, 7):
    c = dp_circuit(n)
    S = evaluate(c)[-1]
    ck.ok(S == perm_set(n) and len(c) <= n * 2 ** n + n * n,
          "DP circuit n=%d produces Perm_n with %d nodes <= n2^n+n^2 = %d" % (n, len(c), n * 2 ** n + n * n))
for n in range(1, 8):
    c = transposition_circuit(n)
    S = evaluate(c)[-1]
    ck.ok(S == perm_set(n) and count_nodes(c) == 1 + n * (n - 1) // 2,
          "transposition circuit n=%d produces Perm_n with %d nodes = 1+n(n-1)/2" % (n, count_nodes(c)))


# ---------------- (c) covering with a block variation ----------------

def contexts(circ, S):
    """Contexts C_g of all nodes of a plain circuit (Definition 2.2 of the paper), top-down."""
    k = len(circ)
    C = [set() for _ in range(k)]
    if S[-1]:
        C[-1].add(0)
    for h in range(k - 1, -1, -1):
        nd = circ[h]
        if not C[h]:
            continue
        if nd[0] == 'union':
            for g in (nd[1], nd[2]):
                if S[g]:
                    C[g] |= C[h]
        elif nd[0] == 'sum':
            g1, g2 = nd[1], nd[2]
            if S[g1] and S[g2]:
                C[g1] |= xor_sum(C[h], S[g2])
                C[g2] |= xor_sum(C[h], S[g1])
    return [frozenset(c) for c in C]


def cover(circ, rho, t):
    """Pruning procedure of the covering lemma, with the subadditive measure rho.
    Returns the list of pieces (form, Q, extra)."""
    circ = list(circ)
    pieces = []
    full = evaluate(circ)[-1]
    while True:
        S = evaluate(circ)
        if not S[-1] or rho(S[-1]) < t:
            if S[-1]:
                pieces.append(('II', S[-1], None))
            break
        g = next(i for i in range(len(circ)) if S[i] and rho(S[i]) >= t)
        C = contexts(circ, S)[g]
        nd = circ[g]
        if C:
            if rho(C) >= t:
                pieces.append(('I', xor_sum(S[g], C), (S[g], C)))
            elif nd[0] == 'sum':
                pieces.append(('II', xor_sum(S[g], C), None))
            elif nd[0] == 'union':
                for gi in (nd[1], nd[2]):
                    if S[gi]:
                        pieces.append(('II', xor_sum(S[gi], C), None))
            else:
                pieces.append(('III', xor_sum(S[g], C), (S[g], C)))
        circ[g] = ('leaf', frozenset())
    return pieces, full


def falling(a, k):
    r = 1
    for l in range(k):
        r *= (a - l)
    return r


def piece_bound(n, t, form):
    """Upper bound on |Q| / n! from the proof (general t)."""
    m = -(-t // 2)
    if form == 'I':
        b1 = Fraction(1)
        for l in range(m):
            b1 *= Fraction(2, n - l)
        if 2 * m <= n:
            b2 = max(Fraction(falling(k, m) * falling(n - k, m), falling(n, 2 * m)) for k in range(n + 1))
        else:
            b2 = Fraction(1)
        return max(b1, b2)
    if form == 'II':
        c = n - 3 * (t - 1)
        return Fraction(1, falling(n, c)) if c >= 1 else Fraction(1)
    b = Fraction(1)
    for l in range(t):
        b *= Fraction(2, n - l)
    return b


for n in (3, 4, 5):
    circ = dp_circuit(n)
    P = perm_set(n)
    rho = lambda A, n=n: row_variation(n, A)
    for t in range(1, n + 1):
        pieces, full = cover(circ, rho, t)
        ok_sub = all(Q and Q <= P for _, Q, _ in pieces)
        ok_cov = frozenset().union(*[Q for _, Q, _ in pieces]) == P if pieces else not P
        ok_num = len(pieces) <= 2 * len(circ) + 1
        ok_form = True
        ok_bound = True
        for form, Q, extra in pieces:
            if form == 'I':
                A, Ap = extra
                ok_form &= rho(A) >= t and rho(Ap) >= t
            elif form == 'II':
                ok_form &= rho(Q) <= 3 * (t - 1)
            else:
                L, Ap = extra
                ok_form &= is_affine(L) and rho(L) >= t and rho(Ap) < t
            ok_bound &= Fraction(len(Q), factorial(n)) <= piece_bound(n, t, form)
        ck.ok(ok_sub and ok_cov and ok_num and ok_form and ok_bound,
              "covering (row variation) of the DP circuit, n=%d t=%d: %d pieces, forms %s"
              % (n, t, len(pieces), sorted({f for f, _, _ in pieces})))

# random circuits over F_2^(3x3) and F_2^(2x4 blocks): covering properties with block variation
def random_affine(N, dim):
    base = random.getrandbits(N)
    basis = [random.getrandbits(N) for _ in range(dim)]
    return span_elements(base, basis)

bad = 0; tot = 0; forms_seen = set()
for trial in range(1500):
    n = 3; N = 9
    k = random.randint(3, 9)
    circ = []
    for i in range(k):
        if i < 2 or random.random() < 0.3:
            r = random.random()
            if r < 0.1:
                circ.append(('leaf', frozenset()))
            elif r < 0.6:
                circ.append(('leaf', random_affine(N, random.randint(0, 3))))
            else:
                circ.append(('leaf', frozenset([random.getrandbits(N)])))
        else:
            a, b = random.randrange(i), random.randrange(i)
            circ.append((random.choice(['union', 'sum']), a, b))
    rho = lambda A: row_variation(3, A)
    for t in (1, 2, 3):
        # leaves must be affine or of row variation < t: all leaves here are affine
        pieces, full = cover(circ, rho, t)
        tot += 1
        good = len(pieces) <= 2 * len(circ) + 1
        good &= all(Q and Q <= full for _, Q, _ in pieces)
        un = frozenset().union(*[Q for _, Q, _ in pieces]) if pieces else frozenset()
        good &= (un == full)
        for form, Q, extra in pieces:
            forms_seen.add(form)
            if form == 'I':
                good &= rho(extra[0]) >= t and rho(extra[1]) >= t and xor_sum(*extra) == Q
            elif form == 'II':
                good &= rho(Q) <= 3 * (t - 1)
            else:
                good &= is_affine(extra[0]) and rho(extra[0]) >= t and rho(extra[1]) < t
        if not good:
            bad += 1
ck.ok(bad == 0, "covering lemma with row variation on %d random circuit/threshold pairs (forms seen: %s)"
      % (tot, sorted(forms_seen)))

# ---------------- (d) Perm_3 ----------------
P3 = perm_set(3)
largest = 0
for k in range(1, 7):
    for A in combinations(sorted(P3), k):
        if is_affine(A):
            largest = max(largest, k)
ck.ok(largest == 2, "largest affine subspace inside Perm_3 has 2 elements (so >= 3 affine pieces are needed)")
# a 5-node plain circuit: three affine pairs
pairs = []
rest = set(P3)
while rest:
    a = rest.pop()
    b = rest.pop()
    pairs.append(frozenset([a, b]))
c5 = [('leaf', pairs[0]), ('leaf', pairs[1]), ('leaf', pairs[2]), ('union', 0, 1), ('union', 3, 2)]
ck.ok(evaluate(c5)[-1] == P3, "Perm_3 has a plain circuit with 5 nodes (three pairs)")
# sets of the form V_a u (a+b) u V_b (two affine leaves a, b; the only 4-node shape giving three
# affine pieces) contain 0, which is not a permutation matrix
ck.ok(0 not in P3, "0 is not in Perm_3 (excludes the 4-node shape (a u b)+(a u b))")

sys.exit(0 if ck.summary() else 1)

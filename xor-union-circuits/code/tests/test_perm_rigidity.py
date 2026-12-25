"""Local lemmas behind the lower bound for permutation matrices (addendum, Section 2).

(1) Row lemma: X, Y subsets of F_2^n, nonempty, X+Y inside the unit vectors.  If both have
    at least two elements then both have exactly two, with the same difference of weight 2.
    Exhaustive for n = 2, 3, 4.
(2) An affine subspace all of whose elements are unit vectors has at most 2 elements.
(3) Structure of sum rectangles A+A' inside Perm_n:
    exhaustive for n = 3 (all pairs with 0 in A'), random for n = 4, 5.
    - every row is of type A, type A', shared or constant;
    - with R_A, R_A' the rows of type A, A': the column sets K, K' used by the rows of R_A,
      R_A' over all elements of A+A' are disjoint;
    - counting bounds used in the proof.
(4) The three counting inequalities, exactly (rational arithmetic), for n <= 60.
"""
import sys, random
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, ceil
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from lib import *

ck = Check("perm_rigidity")
random.seed(383)

# ---------------- (1) row lemma, exhaustive ----------------
for n in (2, 3, 4):
    units = frozenset(1 << j for j in range(n))
    words = list(range(1 << n))
    bad = 0
    cases = 0
    # WLOG (translate Y by y0, X by y0) 0 in Y, hence X inside the unit vectors.
    for kx in range(2, n + 1):
        for X in combinations(sorted(units), kx):
            # all y with X+y inside units
            Ymax = [y for y in words if all((x ^ y) in units for x in X)]
            assert 0 in Ymax
            for ky in range(2, len(Ymax) + 1):
                for Y in combinations(Ymax, ky):
                    if 0 not in Y:
                        continue
                    cases += 1
                    okc = (len(X) == 2 and len(Y) == 2 and (X[0] ^ X[1]) == (Y[0] ^ Y[1])
                           and bin(X[0] ^ X[1]).count('1') == 2)
                    if not okc:
                        bad += 1
    ck.ok(bad == 0, "row lemma exhaustive n=%d (%d pairs with |X|,|Y|>=2, 0 in Y)" % (n, cases))

# ---------------- (2) affine sets of unit vectors ----------------
for n in (3, 4, 5):
    units = [1 << j for j in range(n)]
    worst = 0
    for k in range(1, n + 1):
        for X in combinations(units, k):
            if is_affine(X):
                worst = max(worst, len(X))
    ck.ok(worst == 2, "largest affine set of unit vectors in F_2^%d has 2 elements" % n)

# ---------------- (3) rectangles inside Perm_n ----------------

def analyse(n, A, B, P):
    """A, B nonempty with A+B inside P = Perm_n.  Returns None if all structural claims hold,
    else a string describing the failure."""
    A = list(A); B = list(B)
    S = xor_sum(A, B)
    if not S <= P:
        return "not a rectangle"
    RA, RB, RS = [], [], []
    for i in range(n):
        X = {row_of(n, a, i) for a in A}
        Y = {row_of(n, b, i) for b in B}
        if len(X) >= 2 and len(Y) >= 2:
            if not (len(X) == 2 and len(Y) == 2):
                return "shared row with more than 2 values"
            x = list(X); y = list(Y)
            if (x[0] ^ x[1]) != (y[0] ^ y[1]) or bin(x[0] ^ x[1]).count('1') != 2:
                return "shared row with different differences"
            RS.append(i)
        elif len(X) >= 2:
            RA.append(i)
        elif len(Y) >= 2:
            RB.append(i)
    # in a shared row the 1 of every element of S is in one of two columns
    for i in RS:
        if len({row_of(n, s, i) for s in S}) > 2:
            return "shared row with more than two positions"
    # columns used by rows of RA / RB over S
    K = set(); Kp = set()
    for s in S:
        for i in RA:
            K.add(row_of(n, s, i).bit_length() - 1)
        for i in RB:
            Kp.add(row_of(n, s, i).bit_length() - 1)
    if K & Kp:
        return "K and K' meet"
    # counting: |S| <= number of permutations with pi(RA) in K, pi(RB) in K', and shared rows
    # restricted to their two columns
    return (len(RA), len(RB), len(RS), len(S))

# n = 3 exhaustive: 0 in A'  =>  A inside Perm_3; A' inside B(A) = {b : A+b inside Perm_3}
n = 3
P = perm_set(n)
Pl = sorted(P)
allwords = range(1 << (n * n))
tot = 0; fail = 0
maxfrac = {}
for k in range(1, len(Pl) + 1):
    for A in combinations(Pl, k):
        Bmax = [b for b in allwords if all((a ^ b) in P for a in A)]
        for kb in range(1, len(Bmax) + 1):
            for B in combinations(Bmax, kb):
                if 0 not in B:
                    continue
                tot += 1
                r = analyse(n, A, B, P)
                if isinstance(r, str):
                    fail += 1
ck.ok(fail == 0, "rectangle structure, n=3 exhaustive (%d pairs A,A' with 0 in A')" % tot)

# n = 4, 5 random rectangles, biased towards large ones
for n, trials in ((4, 4000), (5, 1500)):
    P = perm_set(n)
    Pl = sorted(P)
    fail = 0; nontrivial = 0; shared_seen = 0
    for _ in range(trials):
        k = random.choice([1, 2, 2, 3, 4, 6])
        # choose A inside a random "product-like" family to get large A' often
        base = random.choice(Pl)
        A = {base}
        cand = Pl[:]
        random.shuffle(cand)
        for c in cand:
            if len(A) >= k:
                break
            A.add(c)
        A = sorted(A)
        # B(A) computed by intersecting translates of P
        Bmax = None
        for a in A:
            T = frozenset(a ^ p for p in P)
            Bmax = T if Bmax is None else (Bmax & T)
        Bmax = sorted(Bmax)
        if len(Bmax) > 1:
            nontrivial += 1
        kb = random.randint(1, len(Bmax))
        B = random.sample(Bmax, kb)
        r = analyse(n, A, B, P)
        if isinstance(r, str):
            fail += 1
        elif r[2] > 0:
            shared_seen += 1
    ck.ok(fail == 0, "rectangle structure, n=%d, %d random pairs (%d with |B(A)|>1, %d with a shared row)"
          % (n, trials, nontrivial, shared_seen))

# structured rectangles for n = 4, 5, 6: A = matchings rows R -> cols K, A' = rows R^c -> K^c,
# and unions of such with common (R,K); also block-diagonal "shared" rectangles
for n in (4, 5, 6):
    P = perm_set(n)
    fail = 0; cnt = 0
    for _ in range(200):
        m = random.randint(1, n - 1)
        R = random.sample(range(n), m); K = random.sample(range(n), m)
        Rc = [i for i in range(n) if i not in R]; Kc = [j for j in range(n) if j not in K]
        A = set()
        for pi in permutations(K):
            if random.random() < 0.7:
                w = 0
                for i, j in zip(R, pi):
                    w |= 1 << (i * n + j)
                A.add(w)
        B = set()
        for pi in permutations(Kc):
            if random.random() < 0.7:
                w = 0
                for i, j in zip(Rc, pi):
                    w |= 1 << (i * n + j)
                B.add(w)
        if not A or not B:
            continue
        # random common translation moves supports so that they overlap
        c = random.getrandbits(n * n)
        A2 = {a ^ c for a in A}; B2 = {b ^ c for b in B}
        r = analyse(n, A2, B2, P)
        cnt += 1
        if isinstance(r, str):
            fail += 1
    ck.ok(fail == 0, "rectangle structure, n=%d, %d translated product rectangles" % (n, cnt))

# ---------------- (4) counting inequalities, exact ----------------

def falling(a, k):
    r = 1
    for l in range(k):
        r *= (a - l)
    return r

bad1 = bad2 = bad3 = bad4 = 0
for n in range(5, 61):
    t = n // 4 + 1
    m = -(-t // 2)
    # (I, case 2): rows R_A, R_A' (m each), column set K of size kappa:
    #   fraction = kappa^(m) (n-kappa)^(m) / n^(2m)  <= 2^-m
    assert 2 * m <= n
    worst = max(Fraction(falling(kap, m) * falling(n - kap, m), falling(n, 2 * m))
                for kap in range(0, n + 1))
    if worst > Fraction(1, 2 ** m):
        bad1 += 1
    # (I, case 1): m rows with two allowed columns each: fraction <= prod_{l<m} 2/(n-l) <= 2^-m
    f = Fraction(1)
    for l in range(m):
        f *= Fraction(2, n - l)
    if f > Fraction(1, 2 ** m):
        bad2 += 1
    # (II): c = n - 3(t-1) constant rows: fraction <= 1/n^(c) <= 2^-m
    c = n - 3 * (t - 1)
    assert c >= 1
    if Fraction(1, falling(n, c)) > Fraction(1, 2 ** m):
        bad3 += 1
    # (III): t rows with two allowed columns
    f = Fraction(1)
    for l in range(t):
        f *= Fraction(2, n - l)
    if f > Fraction(1, 2 ** m):
        bad4 += 1
    assert m * 8 >= n
ck.ok(bad1 == 0, "case (I.2): max_kappa kappa^(m)(n-kappa)^(m)/n^(2m) <= 2^-m, n=5..60")
ck.ok(bad2 == 0, "case (I.1): prod_{l<m} 2/(n-l) <= 2^-m, n=5..60")
ck.ok(bad3 == 0, "case (II): 1/n^(c) <= 2^-m with c = n-3(t-1), n=5..60")
ck.ok(bad4 == 0, "case (III): prod_{l<t} 2/(n-l) <= 2^-m, n=5..60")

# brute-force versions of the counting statements for small n (true counts of permutations)
for n in (4, 5, 6, 7):
    perms = list(permutations(range(n)))
    nf = factorial(n)
    okc = True
    for m in range(1, n // 2 + 1):
        RA = list(range(m)); RB = list(range(m, 2 * m))
        for kap in range(0, n + 1):
            K = set(range(kap))
            cnt = sum(1 for pi in perms if all(pi[i] in K for i in RA) and all(pi[i] not in K for i in RB))
            if cnt != falling(kap, m) * falling(n - kap, m) * factorial(n - 2 * m):
                okc = False
    ck.ok(okc, "exact count of permutations with pi(R_A) in K, pi(R_A') in K^c, n=%d" % n)
    # two allowed columns per row on q rows: count <= n! prod 2/(n-l)
    okc = True
    for q in range(1, n + 1):
        for _ in range(30):
            allowed = [random.sample(range(n), 2) for _ in range(q)]
            cnt = sum(1 for pi in perms if all(pi[i] in allowed[i] for i in range(q)))
            f = Fraction(1)
            for l in range(q):
                f *= Fraction(2, n - l)
            if Fraction(cnt, nf) > f:
                okc = False
    ck.ok(okc, "permutations with two allowed columns on q rows: fraction <= prod 2/(n-l), n=%d" % n)

# ---------------- (1') row lemma without any normalisation, n = 3 ----------------
n = 3
units = frozenset(1 << j for j in range(n))
subsets = [frozenset(x for x in range(8) if msk >> x & 1) for msk in range(1, 256)]
bad = 0; cases = 0
for X in subsets:
    if len(X) < 2:
        continue
    for Y in subsets:
        if len(Y) < 2:
            continue
        if xor_sum(X, Y) <= units:
            cases += 1
            x = sorted(X); y = sorted(Y)
            if not (len(x) == 2 and len(y) == 2 and (x[0] ^ x[1]) == (y[0] ^ y[1])
                    and bin(x[0] ^ x[1]).count('1') == 2):
                bad += 1
ck.ok(bad == 0 and cases > 0, "row lemma, all pairs of subsets of F_2^3 with at least 2 elements each (%d pairs with X+Y inside the unit vectors)" % cases)

# ---------------- (4') the general piece bound and the exponent it gives ----------------
from math import log2
def piece_max(n, t):
    """max over the three forms of the bound on |Q|/n! (Lemma on pieces), or None if t is not admissible."""
    m = -(-t // 2)
    r = 3 * (t - 1)
    if 2 * m > n or r > n or t > n:
        return None
    b1 = Fraction(1)
    for l in range(m):
        b1 *= Fraction(2, n - l)
    b2 = Fraction(1)
    for l in range(m):
        b2 *= Fraction(n - 2 * l, 4 * (n - 2 * l - 1))
    b2x = max(Fraction(falling(k, m) * falling(n - k, m), falling(n, 2 * m)) for k in range(n + 1))
    assert b2x <= b2
    bII = Fraction(factorial(r), factorial(n))
    bIII = Fraction(1)
    for l in range(t):
        bIII *= Fraction(2, n - l)
    return max(b1, b2, bII, bIII)

okc = True
print("INFO  n : exponent log2(1/bound)/n for t = floor(n/4)+1, and for the best t")
for n in (8, 16, 32, 64, 128, 256, 512):
    t0 = n // 4 + 1
    b0 = piece_max(n, t0)
    m0 = -(-t0 // 2)
    if b0 > Fraction(1, 2 ** m0) or 8 * m0 < n:
        okc = False
    best = min((piece_max(n, t), t) for t in range(1, n + 1) if piece_max(n, t) is not None)
    print("INFO  %4d : %.4f (t=%d)   %.4f (t=%d)" % (n, -log2(b0) / n, t0, -log2(best[0]) / n, best[1]))
ck.ok(okc, "every piece has at most n! 2^(-ceil(t/2)) <= n! 2^(-n/8) elements for t = floor(n/4)+1 (n = 8..512)")
# asymptotic statement: eps = 1/4, t = floor((1-eps)n/3)+1, bound 2 * 4^-m
okc = True; first = None
for n in range(12, 400):
    eps = Fraction(1, 4)
    t = int((1 - eps) * n / 3) + 1
    b = piece_max(n, t)
    m = -(-t // 2)
    if b is not None and b <= Fraction(2, 4 ** m):
        if first is None:
            first = n
    else:
        if first is not None:
            okc = False
ck.ok(okc and first is not None, "eps=1/4: every piece has at most n! * 2 * 4^(-m), m = ceil(t/2), t = floor((1-eps)n/3)+1, for all n from %s to 399" % first)

# ---------------- (5) the piece bound on explicit large rectangles ----------------
# A = all bijections R -> K placed on the rows R, times a "shared" part on some 2x2 blocks;
# A' = all bijections on the remaining rows/columns, times the same shared part.
def bound_I(n, t):
    m = -(-t // 2)
    assert 2 * m <= n
    b1 = Fraction(1)
    for l in range(m):
        b1 *= Fraction(2, n - l)
    b2 = Fraction(1)
    for l in range(m):
        b2 *= Fraction(n - 2 * l, 4 * (n - 2 * l - 1))
    return max(b1, b2)

okc = True; cnt = 0; tight = Fraction(0)
for n in (4, 5, 6, 7):
    P = perm_set(n)
    for nshared in range(0, n // 2 + 1):
        rest = n - 2 * nshared
        for a in range(0, rest + 1):
            # rows/cols 0..a-1 : type A ; a..rest-1 : type A' ; then 2x2 shared blocks
            A = []
            for pi in permutations(range(a)):
                w = 0
                for i, j in enumerate(pi):
                    w |= 1 << (i * n + j)
                A.append(w)
            B = []
            for pi in permutations(range(a, rest)):
                w = 0
                for i, j in zip(range(a, rest), pi):
                    w |= 1 << (i * n + j)
                B.append(w)
            zs = []
            for bidx in range(nshared):
                r0 = rest + 2 * bidx
                z = 0
                for i in (r0, r0 + 1):
                    for j in (r0, r0 + 1):
                        z |= 1 << (i * n + j)
                zs.append(z)
                # the identity on the block goes into B
                B = [w | (1 << (r0 * n + r0)) | (1 << ((r0 + 1) * n + r0 + 1)) for w in B]
            A = list(span_elements(0, zs)) if not A else [w ^ e for w in A for e in span_elements(0, zs)]
            B = [w ^ e for w in B for e in span_elements(0, zs)]
            Q = xor_sum(A, B)
            if not Q <= P:
                okc = False
                continue
            t = min(row_variation(n, A), row_variation(n, B))
            if t < 1 or 2 * (-(-t // 2)) > n:
                continue
            cnt += 1
            frac = Fraction(len(Q), factorial(n))
            b = bound_I(n, t)
            if frac > b:
                okc = False
            tight = max(tight, frac / b)
ck.ok(okc and cnt > 20, "piece bound (I) on %d explicit rectangles with rows of type A, A' and shared (largest ratio |Q|/bound = %.3f)" % (cnt, float(tight)))

sys.exit(0 if ck.summary() else 1)

#!/usr/bin/env python3
"""Tests for the counting lemma of Section 5 (Lemma 5.2) and its ingredients.

  C1  lines of F_2^{3k} inside S^3 through (a1,a2,a3): exactly 4 d(a1) d(a2) d(a3).
  C2  the product map on triples of rare lines: T^3 distinct ordered triples of
      sum zero inside S^3, each point with one coordinate of degree < L and two
      of degree <= U, at least T^3/6 distinct lines.
  C3  random subspaces: exact probabilities
        P[2-dim subspace in A]            = (2^j-1)(2^j-2)/((2^N-1)(2^N-2)),
        P[3rd independent vector in A | .] = (2^j-4)/(2^N-4),
      checked by enumerating ALL j-subspaces of F_2^N for small N, and the
      inequalities >= (3/8) theta^2 (j>=2) and <= theta on a range of (N,j).
  C4  lines of S inside a subspace A that are isolated (no other line of S
      inside A meets them) are pairwise disjoint and form a tri-coloured
      sum-free set under every orientation tried.
  C5  binom(j, floor(j/3)) <= 2^(b j)/sqrt(j) for 12 <= j <= 4000, b = log2(3)-2/3.
  C6  the numerical inequalities between exponents used in Section 5.
  C7  Lemma 5.2 itself on random sets S (k = 6,7): T <= 27 V^b (L U^2)^((2-b)/3) j^(-1/6)
      whenever j = 3k - ceil(log2(48 L U^2)) >= 12   (a weak sanity check: the
      constant 27 makes the bound far from tight at these sizes).
  C8  PG(3,2): a set of pairwise disjoint lines is an induced matching iff it is
      tri-coloured sum-free for every orientation; maximum size found is
      compared with Kleinberg's bound 6*binom(4,1).
Standalone: python3 test_counting_lemma.py   (under a minute)
"""
import itertools, math, random

rng = random.Random(84)
b = math.log2(3) - 2 / 3

def lines_in(S):
    S = set(S)
    out = []
    for x in S:
        for y in S:
            if x < y:
                z = x ^ y
                if z > y and z in S:
                    out.append((x, y, z))
    return out

def degrees(S, L):
    d = {x: 0 for x in S}
    for l in L:
        for p in l:
            d[p] += 1
    return d

def report(name, n, bad):
    print(("PASS" if bad == 0 else "FAIL"), name, "- cases: %d, violations: %d" % (n, bad))
    return bad == 0

# ------------------------------------------------------------------ C1
def test_C1():
    n = bad = 0
    for k in (3, 4):
        for _ in range(6):
            S = [x for x in range(1, 2 ** k) if rng.random() < 0.7]
            Ls = lines_in(S)
            d = degrees(S, Ls)
            Sset = set(S)
            for _ in range(6):
                if not S:
                    continue
                a = tuple(rng.choice(S) for _ in range(3))
                cnt = 0
                for bb in itertools.product(S, repeat=3):
                    c = tuple(a[i] ^ bb[i] for i in range(3))
                    if all(ci in Sset for ci in c):
                        cnt += 1          # ordered completions (b, a+b)
                n += 1
                if cnt != 8 * d[a[0]] * d[a[1]] * d[a[2]] or cnt % 2:
                    bad += 1
    return n, bad

# ------------------------------------------------------------------ C2
def rare_lines(S, Lth, Uth):
    Ls = lines_in(S)
    d = degrees(S, Ls)
    out = []
    for l in Ls:
        if all(d[p] <= Uth for p in l) and any(d[p] < Lth for p in l):
            lo = min(l, key=lambda p: d[p])
            rest = [p for p in l if p != lo]
            out.append((lo, rest[0], rest[1]))
    return out, d

def test_C2():
    n = bad = 0
    for k in (3, 4):
        for _ in range(8):
            S = [x for x in range(1, 2 ** k) if rng.random() < 0.6]
            Lth, Uth = rng.choice(((2, 3), (2, 5), (3, 4), (1, 7)))
            R, d = rare_lines(S, Lth, Uth)
            R = R[:6]
            T = len(R)
            Sset = set(S)
            seen = set()
            lines = set()
            for (x, y, z), (u, v, w), (i, j, l) in itertools.product(R, repeat=3):
                P1, P2, P3 = (x, v, l), (y, w, i), (z, u, j)
                n += 1
                if any((P1[c] ^ P2[c] ^ P3[c]) != 0 for c in range(3)):
                    bad += 1
                if not all(c in Sset for P in (P1, P2, P3) for c in P):
                    bad += 1
                for P in (P1, P2, P3):
                    ds = sorted(d[c] for c in P)
                    if not (ds[0] < Lth and ds[2] <= Uth):
                        bad += 1
                seen.add((P1, P2, P3))
                lines.add(frozenset((P1, P2, P3)))
            if len(seen) != T ** 3 or 6 * len(lines) < T ** 3:
                bad += 1
    return n, bad

# ------------------------------------------------------------------ C3
def all_subspaces(N, j):
    """all j-dimensional subspaces of F_2^N as frozensets of vectors (ints)."""
    subs = set()
    def span(basis):
        s = {0}
        for v in basis:
            s |= {x ^ v for x in s}
        return frozenset(s)
    for basis in itertools.combinations(range(1, 2 ** N), j):
        sp = span(basis)
        if len(sp) == 2 ** j:
            subs.add(sp)
    return list(subs)

def test_C3():
    n = bad = 0
    for N, j in ((4, 2), (4, 3), (5, 2), (5, 3)):
        subs = all_subspaces(N, j)
        P, Q = 1, 2                      # independent
        R = 4                            # independent of P, Q
        with2 = [A for A in subs if P in A and Q in A]
        with3 = [A for A in with2 if R in A]
        n += 2
        if len(with2) * (2 ** N - 1) * (2 ** N - 2) != len(subs) * (2 ** j - 1) * (2 ** j - 2):
            bad += 1
        if len(with3) * (2 ** N - 4) != len(with2) * (2 ** j - 4):
            bad += 1
    for N in range(3, 200):
        for j in range(2, N + 1):
            th = 2.0 ** (j - N)
            p2 = (2 ** j - 1) * (2 ** j - 2) / ((2 ** N - 1) * (2 ** N - 2))
            p3 = (2 ** j - 4) / (2 ** N - 4) if N > 2 else 0
            n += 1
            if p2 < 0.375 * th * th * (1 - 1e-12) or p3 > th * (1 + 1e-12):
                bad += 1
    return n, bad

# ------------------------------------------------------------------ C4
def random_subspace(k, j):
    basis = []
    sp = {0}
    while len(basis) < j:
        v = rng.randrange(1, 2 ** k)
        if v not in sp:
            basis.append(v)
            sp |= {x ^ v for x in sp}
    return sp

def tricoloured(tr):
    m = len(tr)
    for i in range(m):
        for jx in range(m):
            for l in range(m):
                if ((tr[i][0] ^ tr[jx][1] ^ tr[l][2]) == 0) != (i == jx == l):
                    return False
    return True

def test_C4():
    n = bad = nonempty = 0
    for _ in range(400):
        k = rng.choice((9, 10, 11))
        S = [x for x in range(1, 2 ** k) if rng.random() < rng.choice((3.0, 4.0, 5.0)) * 2 ** (-2 * k / 3)]
        A = random_subspace(k, rng.choice((k - 1, k)))
        LA = lines_in([x for x in S if x in A])
        touch = {}
        for l in LA:
            for p in l:
                touch[p] = touch.get(p, 0) + 1
        iso = [l for l in LA if all(touch[p] == 1 for p in l)]
        n += 1
        if len(iso) >= 2:
            nonempty += 1
        pts = [p for l in iso for p in l]
        if len(pts) != len(set(pts)):
            bad += 1
        for _ in range(3):
            tr = []
            for l in iso:
                l = list(l); rng.shuffle(l); tr.append(tuple(l))
            if not tricoloured(tr):
                bad += 1
    print("     C4: %d cases with at least two isolated lines" % nonempty)
    return n, bad

# ------------------------------------------------------------------ C5, C6
def test_C5():
    n = bad = 0
    for j in range(12, 4001):
        m = j // 3
        log2binom = (math.lgamma(j + 1) - math.lgamma(m + 1) - math.lgamma(j - m + 1)) / math.log(2)
        n += 1
        if log2binom > b * j - 0.5 * math.log2(j) + 1e-9:
            bad += 1
    return n, bad

def test_C6():
    checks = [
        ("b = log2(3) - 2/3 in (0.9182, 0.9183)", 0.9182 < b < 0.9183),
        ("b > 7/8 (window for the exponents is non-empty)", b > 7 / 8),
        ("rare exponent 2.72(2-b)/3 <= 0.985", 2.72 * (2 - b) / 3 <= 0.985),
        ("dimension margin 2.72(2-b) <= 2.95", 2.72 * (2 - b) <= 2.95),
        ("b-costly exponent 1 - 7/10 - 7/20 = -1/20", abs(1 - 0.7 - 0.35 + 0.05) < 1e-12),
        ("c-costly exponent 1 + 7/20 - 14/10 = -1/20", abs(1 + 0.35 - 1.4 + 0.05) < 1e-12),
        ("constant 132^(1/3) * 96^((2-b)/3) <= 27", 132 ** (1 / 3) * 96 ** ((2 - b) / 3) <= 27),
        ("sup_R R^(-1/25) log2 R <= 13.3", max(R ** (-1 / 25) * math.log2(R)
                                               for R in (math.exp(t / 10) for t in range(1, 2000))) <= 13.3),
        ("sum_t 2^(-t/100) <= 145", 1 / (1 - 2 ** (-1 / 100)) <= 145),
        ("e/(2 pi) * 4/sqrt(3) <= 1 (Stirling constant in C5)", math.e / (2 * math.pi) * 4 / math.sqrt(3) <= 1),
    ]
    bad = 0
    for name, ok in checks:
        if not ok:
            bad += 1
            print("     FAILED:", name)
    return len(checks), bad

# ------------------------------------------------------------------ C7
def test_C7():
    n = bad = 0
    for k in (6, 7):
        V = 2 ** k
        for _ in range(6):
            dens = rng.choice((0.1, 0.2, 0.35))
            S = [x for x in range(1, V) if rng.random() < dens]
            for (Lth, Uth) in ((1.5, 2), (2, 2), (2, 3), (3, 3), (2, 4)):
                j = 3 * k - math.ceil(math.log2(48 * Lth * Uth ** 2))
                if j < 12:
                    continue
                R, d = rare_lines(S, Lth, Uth)
                n += 1
                if len(R) > 27 * V ** b * (Lth * Uth ** 2) ** ((2 - b) / 3) * j ** (-1 / 6):
                    bad += 1
    return n, bad

# ------------------------------------------------------------------ C8
def test_C8():
    k = 4
    Ls = lines_in(range(1, 2 ** k))
    n = bad = 0
    best = 0
    for r in (1, 2, 3):
        for fam in itertools.combinations(Ls, r):
            pts = [p for l in fam for p in l]
            if len(pts) != len(set(pts)):
                continue
            induced = len(lines_in(pts)) == r
            # tri-coloured for every orientation?
            allori = True
            for ori in itertools.product(itertools.permutations(range(3)), repeat=r):
                tr = [tuple(l[i] for i in o) for l, o in zip(fam, ori)]
                if not tricoloured(tr):
                    allori = False
                    break
            n += 1
            if induced != allori:
                bad += 1
            if induced:
                best = max(best, r)
    print("     C8: largest induced matching of PG(3,2) among families of <= 3 lines: %d  (Kleinberg bound: %d)"
          % (best, 6 * math.comb(4, 1)))
    if best > 6 * math.comb(4, 1):
        bad += 1
    return n, bad

if __name__ == "__main__":
    ok = True
    ok &= report("C1 degree identity in S^3", *test_C1())
    ok &= report("C2 product map on triples of rare lines", *test_C2())
    ok &= report("C3 subspace probabilities (exact enumeration and inequalities)", *test_C3())
    ok &= report("C4 isolated lines form a tri-coloured sum-free set", *test_C4())
    ok &= report("C5 binomial bound", *test_C5())
    ok &= report("C6 exponent arithmetic", *test_C6())
    ok &= report("C7 Lemma 5.2 on random sets (weak sanity check)", *test_C7())
    ok &= report("C8 induced matching <=> tri-coloured for all orientations, PG(3,2)", *test_C8())
    print("ALL PASS" if ok else "SOME FAIL")

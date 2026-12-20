#!/usr/bin/env python3
"""Ingredients of the general counting lemma and of the matching numbers (paper, Sections 4 and 6; formerly the addendum).

C1  for S in F_p^k and a in S: #{y in S : -a-y in S} = 2 d_S(a) (p=2), <= 2 d_S(a)+1 (p=3),
    <= 2 d_S(a)+3 (all p); consequently <= 5 d_S(a) when d_S(a) >= 1.
C2  exact probabilities of the random restrictions, by enumeration of all subspaces and shifts:
    (p != 3) independent shifts t_1,t_2: P(x_1 in t_1+A, x_2 in t_2+A) = theta^2 and
             P(v in A | that event) = (p^j-1)/(p^n-1) <= theta for v != 0;
    (p = 3)  one shift t: P(line in t+A) = theta (3^j-1)/(3^n-1) >= theta^2 (1-3^-j),
             P(another line through a point of it in t+A | that) = (3^j-3)/(3^n-3) <= theta.
C3  isolated designated triangles form a tri-coloured sum-free family (p = 2, 5, 7) and
    isolated lines form an induced matching (p = 3), on random sets and random restrictions.
C4  products: tri-coloured sum-free families multiply (p = 2,3,5); induced matchings of lines
    multiply for p = 2,3; for p = 5 an explicit pair of induced matchings whose product is NOT
    induced (so the tri-coloured notion is the right one for p >= 5).
C5  cap sets and induced matchings in F_3^j: 2 m_3(j) <= r_3(j) <= m_3(j+2), with the exact
    values r_3(1..3) = 2,4,9 and m_3(1..3) by exhaustive search; the lift of a cap to an
    induced matching in dimension j+2; tri-coloured -> induced matching in dimension j+2 (p=2,5).
C6  constants of the phase lemma and the crossover with 2^{(n-1)/2} for p = 2.
Standalone: python3 test_counting_general.py
"""
import itertools, math, random
from fractions import Fraction
from geom import add, neg, points, lines, lines_in, degrees

rng = random.Random(11)


def all_vectors(p, n):
    return list(itertools.product(range(p), repeat=n))


def subspaces(p, n, j):
    """all j-dimensional subspaces of F_p^n as frozensets (small n only)."""
    vs = all_vectors(p, n)
    zero = tuple([0] * n)
    out = set()

    def span(gens):
        S = {zero}
        for g in gens:
            S = {add(p, s, tuple((a * c) % p for c in g)) for s in S for a in range(p)}
        return frozenset(S)

    for gens in itertools.combinations([v for v in vs if v != zero], j):
        sp = span(gens)
        if len(sp) == p ** j:
            out.add(sp)
    return sorted(out, key=sorted)


def c1():
    for p, k in [(2, 4), (3, 3), (5, 2), (7, 2)]:
        pts = points(p, k)
        for _ in range(60):
            S = set(rng.sample(pts, rng.randint(3, len(pts))))
            d = degrees(p, S)
            for a in S:
                c = sum(1 for y in S if neg(p, add(p, a, y)) in S)
                if p == 2:
                    assert c == 2 * d[a]
                elif p == 3:
                    assert c in (2 * d[a], 2 * d[a] + 1) and c == 2 * d[a] + 1
                else:
                    assert 2 * d[a] <= c <= 2 * d[a] + 3
                if d[a] >= 1:
                    assert c <= 5 * d[a]
    print("C1 PASS")


def c2():
    # p != 3: independent shifts
    for p, n, j in [(2, 3, 1), (2, 3, 2), (5, 2, 1)]:
        subs = subspaces(p, n, j)
        vs = all_vectors(p, n)
        theta = Fraction(p ** j, p ** n)
        x1, x2 = vs[1], vs[-1]
        for v in [vs[2], vs[3]]:
            tot = kept = both = 0
            for A in subs:
                for t1 in vs:
                    for t2 in vs:
                        tot += 1
                        if add(p, x1, neg(p, t1)) in A and add(p, x2, neg(p, t2)) in A:
                            kept += 1
                            both += int(v in A)
            assert Fraction(kept, tot) == theta ** 2
            assert Fraction(both, kept) == Fraction(p ** j - 1, p ** n - 1) <= theta
    # p = 3: one shift, affine lines
    p, n, j = 3, 3, 2
    subs = subspaces(p, n, j)
    vs = all_vectors(p, n)
    theta = Fraction(p ** j, p ** n)
    Q, v, v2 = (0, 1, 2), (1, 0, 0), (0, 1, 1)
    line = [Q, add(p, Q, v), add(p, Q, v, v)]
    other = [Q, add(p, Q, v2), add(p, Q, v2, v2)]
    tot = kept = both = 0
    for A in subs:
        for t in vs:
            tot += 1
            if all(add(p, x, neg(p, t)) in A for x in line):
                kept += 1
                both += int(all(add(p, x, neg(p, t)) in A for x in other))
    assert Fraction(kept, tot) == theta * Fraction(3 ** j - 1, 3 ** n - 1) >= theta ** 2 * (1 - Fraction(1, 3 ** j))
    assert Fraction(both, kept) == Fraction(3 ** j - 3, 3 ** n - 3) <= theta
    print("C2 PASS")


def c3():
    n_tri = n_im = 0
    for p, n, j in [(2, 5, 3), (2, 6, 4), (5, 3, 2), (5, 2, 1), (7, 2, 1)]:
        vs = all_vectors(p, n)
        zero = tuple([0] * n)
        for _ in range(1500):
            S = set(rng.sample(points(p, n), rng.randint(4, min(14, len(points(p, n))))))
            tri = [(x, y, neg(p, add(p, x, y))) for x in S for y in S if neg(p, add(p, x, y)) in S]
            lin = [t for t in tri if len(set(t)) == 3]
            if not lin:
                continue
            des = rng.sample(lin, min(len(lin), 25))
            # random subspace of dimension j and shifts
            while True:
                gens = [rng.choice(vs) for _ in range(j)]
                A = {zero}
                for g in gens:
                    A = {add(p, s, tuple((a * c) % p for c in g)) for s in A for a in range(p)}
                if len(A) == p ** j:
                    break
            t1, t2 = rng.choice(vs), rng.choice(vs)
            t = (t1, t2, neg(p, add(p, t1, t2)))
            keptf = lambda T: all(add(p, T[i], neg(p, t[i])) in A for i in range(3))
            kept_all = [T for T in tri if keptf(T)]
            iso = []
            for T in des:
                if keptf(T) and not any(U != T and any(U[i] == T[i] for i in range(3)) for U in kept_all):
                    iso.append(T)
            fam = [tuple(add(p, T[i], neg(p, t[i])) for i in range(3)) for T in iso]
            for a, b, c in itertools.product(range(len(fam)), repeat=3):
                z = add(p, fam[a][0], fam[b][1], fam[c][2])
                assert (z == zero) == (a == b == c)
            assert all(all(x in A for x in f) for f in fam)
            n_tri += len(fam)
    p, n, j = 3, 4, 2
    vs = all_vectors(p, n)
    zero = tuple([0] * n)
    for _ in range(1500):
        S = set(rng.sample(vs, rng.randint(6, 30)))
        ls = lines_in(p, S)
        if not ls:
            continue
        des = rng.sample(ls, min(len(ls), 25))
        while True:
            gens = [rng.choice(vs) for _ in range(j)]
            A = {zero}
            for g in gens:
                A = {add(p, s, tuple((a * c) % p for c in g)) for s in A for a in range(p)}
            if len(A) == p ** j:
                break
        t = rng.choice(vs)
        coset = {add(p, a, t) for a in A}
        kept = [l for l in ls if all(x in coset for x in l)]
        iso = [l for l in des if l in kept and not any(m != l and set(m) & set(l) for m in kept)]
        U = set(x for l in iso for x in l)
        assert len(U) == 3 * len(iso)
        assert sorted(lines_in(p, U)) == sorted(iso)
        # translate into A: still an induced matching (translation invariance in char 3)
        U0 = {add(p, x, neg(p, t)) for x in U}
        assert len(lines_in(p, U0)) == len(iso) and U0 <= A
        n_im += len(iso)
    print("C3 PASS  isolated triangles checked:", n_tri, " isolated lines checked (p=3):", n_im)


def is_tricoloured(p, fam):
    zero = tuple([0] * len(fam[0][0]))
    return all((add(p, fam[i][0], fam[j][1], fam[l][2]) == zero) == (i == j == l)
               for i, j, l in itertools.product(range(len(fam)), repeat=3))


def is_induced_matching(p, fam):
    U = [x for t in fam for x in t]
    return len(set(U)) == len(U) and sorted(lines_in(p, U)) == sorted(tuple(sorted(t)) for t in fam)


def prod(fam1, fam2):
    return [tuple(x + y for x, y in zip(t, u)) for t in fam1 for u in fam2]


def random_induced_matching(p, k, size):
    ls = lines(p, k)
    for _ in range(2000):
        fam = []
        for l in rng.sample(ls, len(ls)):
            cand = fam + [tuple(rng.sample(l, 3))]
            if is_induced_matching(p, cand):
                fam = cand
            if len(fam) == size:
                return fam
    return fam


def random_tricoloured(p, d, size):
    vs = all_vectors(p, d)
    fam = []
    for _ in range(4000):
        a, b = rng.choice(vs), rng.choice(vs)
        cand = fam + [(a, b, neg(p, add(p, a, b)))]
        if is_tricoloured(p, cand):
            fam = cand
        if len(fam) == size:
            break
    return fam


def c4():
    for p in (2, 3, 5):
        for _ in range(8):
            f1, f2 = random_tricoloured(p, 2, 3), random_tricoloured(p, 2, 3)
            assert is_tricoloured(p, prod(f1, f2))
    for p, k in [(2, 3), (2, 4), (3, 2), (3, 3)]:
        for _ in range(8):
            f1, f2 = random_induced_matching(p, k, 3), random_induced_matching(p, k, 3)
            assert f1 and f2 and is_induced_matching(p, prod(f1, f2))
    # p = 5: counterexample.  In F_5^2: lines {a,b,c} and {a',b',c'} with a' = -2a.
    p = 5
    a, a2 = (1, 0), (3, 0)                         # a2 = -2a
    f = [(a, (0, 1), (4, 4)), (a2, (1, 1), (1, 4))]
    assert is_induced_matching(p, f)
    assert not is_induced_matching(p, prod(f, f))
    print("C4 PASS  (product of induced matchings fails for p = 5 on an explicit example)")


def max_cap(j):
    pts = points(3, j)
    best = [0]

    def rec(i, cur):
        if len(cur) + (len(pts) - i) <= best[0]:
            return
        if i == len(pts):
            best[0] = max(best[0], len(cur))
            return
        x = pts[i]
        ok = True
        for y in cur:
            z = neg(3, add(3, x, y))
            if z in cur:
                ok = False
                break
        if ok:
            cur.add(x)
            rec(i + 1, cur)
            cur.discard(x)
        rec(i + 1, cur)

    rec(0, set())
    return best[0]


def max_induced_matching(p, k, cap):
    ls = lines(p, k)
    best = [0]

    def rec(start, fam, U):
        best[0] = max(best[0], len(fam))
        if best[0] >= cap:
            return
        for i in range(start, len(ls)):
            l = ls[i]
            if U & set(l):
                continue
            U2 = U | set(l)
            if len(lines_in(p, U2)) == len(fam) + 1:
                rec(i + 1, fam + [l], U2)

    rec(0, [], set())
    return best[0]


def c5():
    r = {1: max_cap(1), 2: max_cap(2), 3: max_cap(3)}
    assert r == {1: 2, 2: 4, 3: 9}
    m = {1: max_induced_matching(3, 1, 9), 2: max_induced_matching(3, 2, 2), 3: max_induced_matching(3, 3, 4)}
    assert m[1] == 1 and m[2] == 2 and m[3] in (3, 4)
    for j in (1, 2, 3):
        assert 2 * m[j] <= r[j]
    assert r[1] <= m[3]
    # lift of a cap of F_3^j to an induced matching of the same size in F_3^{j+2}
    for cap in [[(0,), (1,)], [(0, 0), (0, 1), (1, 0), (1, 1)]]:
        fam = [((1, 0) + x, (0, 1) + x, (2, 2) + x) for x in cap]
        assert is_induced_matching(3, fam)
    # tri-coloured sum-free -> induced matching in dimension +2, p != 3
    for p in (2, 5, 7):
        fam = [((i,), (0,), ((-i) % p,)) for i in range(1)]  # trivial
        dia = [((i, 0), (0, i), ((-i) % p, (-i) % p)) for i in range(p)]
        assert is_tricoloured(p, dia)
        lift = [((1, 0) + a, (0, 1) + b, ((-1) % p, (-1) % p) + c) for a, b, c in dia]
        assert is_induced_matching(p, lift)
        U = {x for t in lift for x in t}
        assert all(tuple((-2 * c) % p for c in x) not in U or p == 2 for x in U)
    print("C5 PASS  r_3 =", r, " m_3 =", m)


def c6():
    # constants of Lemma (phase)
    assert 3 * math.sqrt(6000) < 233
    assert 4 * math.sqrt(3 * 108) == 72 and 12 * 36 == 432
    assert 2 + 504 * 233 <= 120000
    assert 2 ** (1 / 3) < 3 and 18 ** (1 / 3) < 3
    # crossover for p = 2: log2 of the leaf bound (N+1)^{Jtot} against (N-2)/2 = (n-1)/2
    b = math.log2(3) - 2 / 3

    def log2_bound(k):
        lam = k                                   # number of degree classes <= floor(log2 N) = k
        tau = math.comb(lam + 2, 3)
        # Jtot <= 4.8e5 tau^3 sqrt(2) N^b ln N ; leaves <= (N+1)^Jtot
        log2J = math.log2(4.8e5) + 3 * math.log2(tau) + 0.5 + b * k + math.log2(k * math.log(2))
        a = log2J + math.log2(k + math.log2(1 + 2.0 ** (-k)))   # log2(J log2(N+1)), N = 2^k
        # node bound of Theorem 2: (N + 8 tau ln N + 1) (N+1)^J ; add log2(N + 8 tau ln N + 1) <= k + 1
        c = math.log2(k + 1)
        return a + math.log2(1 + 2 ** (c - a))

    cross = next(k for k in range(10, 10000) if all(log2_bound(kk) < kk - 1 - 1e-6 for kk in range(k, k + 50)))
    assert cross == 1579, cross
    print("C6 PASS  crossover of the node bound of Theorem 2 with 2^{(n-1)/2} for p=2: k >=", cross,
          " (Theorem 3: k >= 6255)")


if __name__ == "__main__":
    c1(); c2(); c3(); c4(); c5(); c6()

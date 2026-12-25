#!/usr/bin/env python3
"""Checks for the upper bound (Section 5 of the paper).

  (1) Repair lemma, exhaustive on small negative CNFs:  rho(x) sets to 0 every variable
      of every clause violated by x.  Then rho(x) is a model, rho fixes models, and if x
      agrees with the extension sigma' (sigma on I, zeros on the clause-neighbours of I)
      of a satisfiable prescription sigma on I, then rho(x) agrees with sigma on I.
  (2) Hence rho(U) is k-universal for M whenever U is (n,a)-universal with
      a = min(n, (1 + (w-1) D0) k).   Checked with exhaustive U = F_2^n restricted to
      a-universal subsets found greedily, and with
  (3) the explicit small-bias sample space of Alon-Goldreich-Hastad-Peralta
      ('powering' construction):  points (x, y) in F_Q x F_2^d, bit i = <x^i, y>.
      We check the bias bound (n-1)/Q on all nonempty index sets, (n,a)-universality,
      and k-universality of the repaired set for the independent sets of the cycle C9
      (k = 2, a = 6, Q = 1024).

Standard library only.  Runs in well under a minute.
"""
import itertools
import math
import random
import sys

FAILS = 0


def report(name, ok, detail=""):
    global FAILS
    print(("PASS" if ok else "FAIL"), name, detail)
    if not ok:
        FAILS += 1


def models(n, clauses):
    return {x for x in range(1 << n) if all(x & c != c for c in clauses)}


def repair(x, clauses):
    kill = 0
    for c in clauses:
        if x & c == c:
            kill |= c
    return x & ~kill


def proj(S, mask):
    return {x & mask for x in S}


def is_k_universal_for(S, M, n, k):
    if not S <= M:
        return False
    for r in range(0, k + 1):
        for I in itertools.combinations(range(n), r):
            mask = sum(1 << i for i in I)
            if proj(S, mask) != proj(M, mask):
                return False
    return True


def is_universal(U, n, a):
    for I in itertools.combinations(range(n), a):
        mask = sum(1 << i for i in I)
        if len(proj(U, mask)) != 1 << a:
            return False
    return True


def test_repair_lemma(rng):
    bad = cnt = 0
    for _ in range(120):
        n = rng.randrange(2, 9)
        clauses = sorted({sum(1 << i for i in rng.sample(range(n), rng.randrange(1, min(3, n) + 1)))
                          for _ in range(rng.randrange(0, 7))})
        M = models(n, clauses)
        for x in range(1 << n):
            y = repair(x, clauses)
            bad += y not in M or (x in M and y != x)
        k = rng.randrange(1, 3)
        for r in range(1, k + 1):
            for I in itertools.combinations(range(n), r):
                imask = sum(1 << i for i in I)
                nb = 0
                for c in clauses:
                    if c & imask:
                        nb |= c
                jmask = imask | nb
                for sigma in proj(M, imask):            # satisfiable prescriptions on I
                    for x in range(1 << n):
                        if x & jmask == sigma:          # agrees with sigma', zeros on J \ I
                            cnt += 1
                            bad += repair(x, clauses) & imask != sigma
    report("repair lemma (exhaustive on random negative CNFs of width <= 3)", bad == 0,
           f"({cnt} (formula, prescription, word) triples)")


def test_universal_to_k_universal(rng):
    bad = cnt = 0
    for _ in range(60):
        n = rng.randrange(3, 9)
        clauses = sorted({sum(1 << i for i in rng.sample(range(n), rng.randrange(2, min(3, n) + 1)))
                          for _ in range(rng.randrange(1, 6))})
        w = max(bin(c).count("1") for c in clauses)
        D0 = max(sum((c >> i) & 1 for c in clauses) for i in range(n))
        M = models(n, clauses)
        for k in (1, 2):
            a = min(n, (1 + (w - 1) * D0) * k)
            # a small (n,a)-universal set found greedily from a random order
            order = list(range(1 << n))
            rng.shuffle(order)
            U, need = set(), {(I, p) for I in itertools.combinations(range(n), a)
                              for p in range(1 << a)}
            for x in order:
                got = {(I, sum(((x >> i) & 1) << j for j, i in enumerate(I)))
                       for I in itertools.combinations(range(n), a)}
                if got & need:
                    U.add(x)
                    need -= got
                if not need:
                    break
            assert is_universal(U, n, a)
            S = {repair(x, clauses) for x in U}
            cnt += 1
            bad += not is_k_universal_for(S, M, n, k)
    report("(n,a)-universal set + repair is k-universal for M", bad == 0, f"({cnt} cases)")


# ----------------------------------------------------------------- GF(2^d) arithmetic
def find_irreducible(d):
    for p in range((1 << d) | 1, 1 << (d + 1), 2):
        ok = True
        for q in range(2, 1 << (d // 2 + 1)):
            r = p
            while r.bit_length() >= q.bit_length():
                r ^= q << (r.bit_length() - q.bit_length())
            if r == 0:
                ok = False
                break
        if ok:
            return p
    raise RuntimeError


def gf_mul(x, y, mod, d):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x >> d:
            x ^= mod
        y >>= 1
    return z


def powering_space(n, d):
    """all words (<x^i, y>)_{i<n} for x in GF(2^d), y in F_2^d; returns the multiset as a
    dict word -> multiplicity"""
    mod = find_irreducible(d)
    Q = 1 << d
    mult = {}
    for x in range(Q):
        powers = [1]
        for _ in range(1, n):
            powers.append(gf_mul(powers[-1], x, mod, d))
        # word(y) = sum_j y_j * row_j,  row_j = (bit j of x^i)_i
        rows = [sum(((p >> j) & 1) << i for i, p in enumerate(powers)) for j in range(d)]
        words = [0]
        for r in rows:
            words += [w ^ r for w in words]
        for w in words:
            mult[w] = mult.get(w, 0) + 1
    return mult, Q


def test_powering():
    n, k = 9, 2
    edges = [(i, (i + 1) % n) for i in range(n)]            # cycle C9, Delta = 2
    clauses = [(1 << i) | (1 << j) for i, j in edges]
    a = min(n, (1 + 2) * k)                                  # w = 2, D0 = Delta = 2
    d = 10
    assert (1 << d) >= n * (1 << a)
    mult, Q = powering_space(n, d)
    total = Q * Q
    assert sum(mult.values()) == total
    # bias of every nonempty index set is at most (n-1)/Q
    worst = 0
    for T in range(1, 1 << n):
        s = sum(m * (1 - 2 * (bin(w & T).count("1") & 1)) for w, m in mult.items())
        worst = max(worst, abs(s) / total)
    report("powering construction: bias <= (n-1)/Q on all nonempty index sets",
           worst <= (n - 1) / Q + 1e-12, f"(n={n}, Q={Q}, worst bias {worst:.5f} <= {(n-1)/Q:.5f})")
    U = set(mult)
    report("powering construction is (n,a)-universal", is_universal(U, n, a),
           f"(a={a}, {len(U)} distinct words out of Q^2={total} sample points)")
    M = models(n, clauses)
    S = {repair(x, clauses) for x in U}
    report("repaired sample space is k-universal for Ind(C9)", is_k_universal_for(S, M, n, k),
           f"(k={k}, |S|={len(S)}, |M|={len(M)})")
    # size bound stated in the paper: |U| <= Q^2 < 4 n^2 4^a
    report("size bound Q^2 < 4 n^2 4^a", total < 4 * n * n * 4 ** a)


def test_probabilistic(rng):
    """T = ceil(2^a (1 + k ln(1+2n))) random words: failure probability < 1/e by the
    union bound; we only report the empirical success rate (not a PASS/FAIL criterion
    beyond 'at least one success')."""
    n, k = 10, 1
    edges = [(i, (i + 1) % n) for i in range(n)]
    clauses = [(1 << i) | (1 << j) for i, j in edges]
    a = 3 * k
    T = math.ceil((1 << a) * (1 + k * math.log(1 + 2 * n)))
    M = models(n, clauses)
    succ = 0
    runs = 200
    for _ in range(runs):
        U = {rng.randrange(1 << n) for _ in range(T)}
        S = {repair(x, clauses) for x in U}
        succ += is_k_universal_for(S, M, n, k)
    report("random lists of the stated size succeed with positive frequency",
           succ > runs * (1 - 1 / math.e) - 3 * math.sqrt(runs),
           f"(T={T}, {succ}/{runs} successes; union bound guarantees > {1-1/math.e:.2f})")


if __name__ == "__main__":
    rng = random.Random(7)
    test_repair_lemma(rng)
    test_universal_to_k_universal(rng)
    test_powering()
    test_probabilistic(rng)
    print("SUMMARY:", "ALL PASS" if FAILS == 0 else f"{FAILS} FAIL")
    sys.exit(1 if FAILS else 0)

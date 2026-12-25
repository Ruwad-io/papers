#!/usr/bin/env python3
"""Tests for Lemma 4.4 (expansion of random 3-CNFs), Proposition 1.3 (hyperplane
baseline) and the crossover figures of Remark 1.4.

  X1  boundary inequality: in any set of s strict 3-clauses with nu distinct
      variables, at least 2*nu - 3*s variables occur in exactly one clause.
  X2  constants of Lemma 4.4: 6 e^(11/4) (7/4)^(5/4) <= 190, binom(t,3)/binom(N,3)
      <= (t/N)^3, 190 * eps0^(1/4) = 1/2 for eps0 = 380^-4, 2 (7/8)^6 < 1.
      (The lemma itself is asymptotic, with eps0 = 380^-4, and is not testable
      at small N: at N = 60 sets of three clauses on five variables are common.)
  X4  hyperplane baseline: for every hyperplane G of PG(k-1,2), k = 3,4,5, every
      line has 0 or 2 points outside G, and |G| = (n-1)/2; the resulting
      algorithm (enumerate G, solve the residual 2-CNF) agrees with exhaustive
      search for k = 3, 4.
  X5  crossover of Remark 1.4: (R0+52200) B_k < 2^k - 1 first at k = 6243,
      (R0+52200) B_k < (2^k - 2)/2 first at k = 6255, with R0 = 200^67,
      B_k = 2^(bk) k^(-1/6); and k0 = 655 for the inequalities of Lemma 5.3.
Standalone: python3 test_expansion.py
"""
import itertools, math, random
from fractions import Fraction

rng = random.Random(4)

def report(name, n, bad):
    print(("PASS" if bad == 0 else "FAIL"), name, "- cases: %d, violations: %d" % (n, bad))
    return bad == 0

def test_X1():
    n = bad = 0
    for _ in range(3000):
        N = rng.randint(3, 12)
        s = rng.randint(1, 8)
        cls = [rng.sample(range(N), 3) for _ in range(s)]
        occ = {}
        for c in cls:
            for v in c:
                occ[v] = occ.get(v, 0) + 1
        nu = len(occ)
        boundary = sum(1 for v in occ if occ[v] == 1)
        n += 1
        if boundary < 2 * nu - 3 * s:
            bad += 1
    return n, bad

def test_X2():
    checks = [
        6 * math.exp(11 / 4) * (7 / 4) ** (5 / 4) <= 190,
        abs(190 * (380.0 ** -4) ** 0.25 - 0.5) < 1e-12,
        2 * (7 / 8) ** 6 < 1,
    ]
    bad = sum(1 for c in checks if not c)
    n = len(checks)
    for N in range(3, 80):
        for t in range(0, N + 1):
            n += 1
            if Fraction(math.comb(t, 3), math.comb(N, 3)) > Fraction(t, N) ** 3:
                bad += 1
    return n, bad

def lines_of(k):
    n = 2 ** k
    return [(x, y, x ^ y) for x in range(1, n) for y in range(x + 1, n) if (x ^ y) > y]

def sat2(clauses):
    """brute-force-free 2-SAT/unit solver by simple DPLL with unit propagation (small sizes)."""
    def solve(cl):
        cl = [c for c in cl]
        assign = {}
        changed = True
        while changed:
            changed = False
            new = []
            for c in cl:
                c2 = []
                sat = False
                for v, s in c:
                    if v in assign:
                        if assign[v] == s:
                            sat = True
                    else:
                        c2.append((v, s))
                if sat:
                    continue
                if not c2:
                    return False
                if len(c2) == 1:
                    assign[c2[0][0]] = c2[0][1]
                    changed = True
                else:
                    new.append(tuple(c2))
            cl = new
        if not cl:
            return True
        v = cl[0][0][0]
        return solve(cl + [((v, 0),)]) or solve(cl + [((v, 1),)])
    return solve(clauses)

def test_X4():
    n = bad = 0
    for k in (3, 4, 5):
        L = lines_of(k)
        for phi in range(1, 2 ** k):
            G = [x for x in range(1, 2 ** k) if bin(x & phi).count("1") % 2 == 0]
            n += 1
            if len(G) != (2 ** k - 2) // 2:
                bad += 1
            Gs = set(G)
            if any(sum(1 for p in l if p not in Gs) not in (0, 2) for l in L):
                bad += 1
    for k in (3, 4):
        L = lines_of(k)
        npts = 2 ** k - 1
        for trial in range(40 if k == 3 else 6):
            signs = [tuple(rng.randint(0, 1) for _ in range(3)) for _ in L]
            if k == 4 and trial % 2 == 1:        # near-unsatisfiable: few models
                pat = [2, 4, 5, 4, 5, 1, 3, 5, 4, 2, 4, 6, 4, 7, 1, 7, 6, 7, 2, 7,
                       1, 2, 5, 5, 2, 3, 6, 1, 3, 3, 4, 2, 4, 4, 4]
                pat[rng.randrange(35)] = rng.randrange(8)
                signs = [(1 - (p & 1), 1 - ((p >> 1) & 1), 1 - ((p >> 2) & 1)) for p in pat]
            truth = False
            for a in range(2 ** npts):
                if all(any(((a >> (l[t] - 1)) & 1) == sg[t] for t in range(3)) for l, sg in zip(L, signs)):
                    truth = True
                    break
            phi = rng.randrange(1, 2 ** k)
            G = [x for x in range(1, 2 ** k) if bin(x & phi).count("1") % 2 == 0]
            got = False
            for bits in itertools.product((0, 1), repeat=len(G)):
                val = dict(zip(G, bits))
                res = []
                dead = False
                for l, sg in zip(L, signs):
                    if any(l[t] in val and val[l[t]] == sg[t] for t in range(3)):
                        continue
                    c = tuple((l[t], sg[t]) for t in range(3) if l[t] not in val)
                    if len(c) > 2:
                        bad += 1                 # residual must be a 2-CNF
                    if not c:
                        dead = True
                        break
                    res.append(c)
                if not dead and sat2(res):
                    got = True
                    break
            n += 1
            if got != truth:
                bad += 1
    return n, bad

def test_X5():
    b = math.log2(3) - 2 / 3
    logR0 = 67 * math.log2(200)
    def log2_bound(k):            # log2((R0 + 52200) * B_k); 52200 is negligible against R0 = 2^512
        return logR0 + math.log2(1 + 52200 / 2 ** 512) + b * k - math.log2(k) / 6
    first_n = next(k for k in range(2, 20000) if log2_bound(k) < math.log2(2 ** k - 1))
    first_half = next(k for k in range(2, 20000) if log2_bound(k) < math.log2((2 ** k - 2) // 2))
    k0 = next(k for k in range(2, 5000)
              if all(0.05 * kk - math.log2(kk) - 7 >= kk / 40 >= 12 for kk in range(k, k + 3000)))
    print("     X5: bound below 2^n from k = %d; below 2^((n-1)/2) from k = %d; k0 = %d" % (first_n, first_half, k0))
    bad = (first_n != 6243) + (first_half != 6255) + (k0 != 655)
    # the other requirement of Lemma 5.3, B R^(-1/20) >= 1 for all R < V^(2-b) k^(1/6), at k = k0
    if (b - (2 - b) / 20) * k0 - (1 / 6 + 1 / 120) * math.log2(k0) < 0:
        bad += 1
    return 4, bad

if __name__ == "__main__":
    ok = True
    ok &= report("X1 boundary >= 2 nu - 3 s", *test_X1())
    ok &= report("X2 constants of the expansion lemma", *test_X2())
    ok &= report("X4 hyperplane baseline", *test_X4())
    ok &= report("X5 crossover figures", *test_X5())
    print("ALL PASS" if ok else "SOME FAIL")

#!/usr/bin/env python3
"""Numerical checks of the constants quoted in the paper (revised version).

  (1) Appendix: e * (4e)^(1/4) * (5/4)^7 * 2^(-23/4) < 0.44 and the geometric series < 1.
  (2) Example parameters Delta = 14, h = 1/4 (Lemma A.1):
        beta = h/(4(2h+1)) = 1/24, delta = beta/(3 Delta) = 1/1008,
        r <= beta N/(4 Delta^2) = N/18816,
        exponent per vertex  delta*beta/(4 Delta^2) = h^2/(192 (2h+1)^2 Delta^3).
      Smallest N with r >= 1; smallest N for which the bound (e^{delta r}-1)/2 of
      Theorem 1.2(i) with k = N is >= 1; smallest N for which it is >= N.
  (3) Thresholds of the three forms of pieces with t = ceil(N/4):
        (N - 3(t-1))/2 > N/8 >= beta N   and   (N - (t-1))/2 > 3N/8.
  (4) Empirical sanity check of Lemma A.1 for small N: a graph made of 7 random
      permutations has edge expansion > 1/4 reasonably often (the proof guarantees
      probability > 0.22 for every N; this is only a smoke test of the construction).

Standard library only.
"""
import math
import random
import sys
from fractions import Fraction

FAILS = 0


def report(name, ok, detail=""):
    global FAILS
    print(("PASS" if ok else "FAIL"), name, detail)
    if not ok:
        FAILS += 1


def bound(N, Delta, h, k=None):
    """(e^{delta r} - 1)/2 with the constants of Theorem 1.2(i); k defaults to N."""
    beta = h / (4 * (2 * h + 1))
    delta = beta / (3 * Delta)
    k = N if k is None else k
    r = min(k // 2, int(beta * N // (4 * Delta ** 2)))
    return (math.exp(min(delta * r, 700.0)) - 1) / 2, r


if __name__ == "__main__":
    base = math.e * (4 * math.e) ** 0.25 * 1.25 ** 7 * 2 ** (-23 / 4)
    report("appendix: base e(4e)^(1/4)(5/4)^7 2^(-23/4) < 0.44 and series < 1",
           base < 0.44 and base / (1 - base) < 1,
           f"(base = {base:.5f}, series bound = {base/(1-base):.4f})")

    Delta, h = 14, Fraction(1, 4)
    beta = h / (4 * (2 * h + 1))
    delta = beta / (3 * Delta)
    cap = beta / (4 * Delta ** 2)
    rate = delta * cap
    ok = (beta == Fraction(1, 24) and delta == Fraction(1, 1008)
          and cap == Fraction(1, 18816)
          and rate == h * h / (192 * (2 * h + 1) ** 2 * Delta ** 3))
    report("example constants: beta = 1/24, delta = 1/1008, r <= N/18816, rate formula", ok,
           f"(exponent per vertex = {float(rate):.3e})")

    hf = float(h)
    N1 = 18816
    report("r >= 1 from N = 18816 on", bound(N1, Delta, hf)[1] == 1 and bound(N1 - 1, Delta, hf)[1] == 0)

    def first(pred, lo, hi):
        while lo < hi:
            mid = (lo + hi) // 2
            if pred(mid):
                hi = mid
            else:
                lo = mid + 1
        return lo

    # the bound is nondecreasing in N and (bound - N) changes sign once on the range
    # searched, so binary search is legitimate
    Na = first(lambda N: bound(N, Delta, hf)[0] >= 1, 1, 10 ** 10)
    Nb = first(lambda N: bound(N, Delta, hf)[0] >= N, 10 ** 6, 10 ** 10)
    report("bound >= 1 node first at N about 2.1e7", 2.0e7 < Na < 2.2e7, f"(N = {Na})")
    report("bound >= N first at N about 3.9e8", 3.7e8 < Nb < 4.1e8, f"(N = {Nb})")
    # constants in the threshold k = Theta(log N): lower bound e^{delta floor(k/2)}, upper 2^{(1+Delta)k}
    report("threshold constants: lower exponent k/2016 (nats), upper exponent 15k (bits)",
           2 / float(delta) == 2016 and 1 + Delta == 15)

    bad = 0
    for N in range(2, 4000):
        t = -(-N // 4)
        bad += not (Fraction(N - 3 * (t - 1), 2) > Fraction(N, 8))
        bad += not (Fraction(N - (t - 1), 2) > Fraction(3 * N, 8))
    report("forms (II), (III) with t = ceil(N/4): more than N/8, 3N/8 incomplete edges", bad == 0)

    rng = random.Random(14)
    good = total = 0
    for N in (8, 10, 12, 14):
        for _ in range(40):
            adj = [set() for _ in range(N)]
            for _ in range(7):
                perm = list(range(N))
                rng.shuffle(perm)
                for v in range(N):
                    if perm[v] != v:
                        adj[v].add(perm[v])
                        adj[perm[v]].add(v)
            assert max(len(a) for a in adj) <= 14
            hmin = min(Fraction(sum(1 for v in range(N) if (U >> v) & 1
                                    for w in adj[v] if not (U >> w) & 1),
                                min(bin(U).count("1"), N - bin(U).count("1")))
                       for U in range(1, (1 << N) - 1))
            total += 1
            good += hmin >= Fraction(1, 4)
    report("7 random permutations: degree <= 14, edge expansion >= 1/4 (small N, smoke test)",
           good >= 0.22 * total, f"({good}/{total} samples)")
    print("SUMMARY:", "ALL PASS" if FAILS == 0 else f"{FAILS} FAIL")
    sys.exit(1 if FAILS else 0)

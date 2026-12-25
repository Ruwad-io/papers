#!/usr/bin/env python3
"""Numbers quoted in note.tex. Standalone: python3 -I numbers.py"""
import math, itertools
def theta(p):
    f = lambda r: sum(r**i for i in range(p)) * r**(-(p-1)/3)
    lo, hi = 1e-9, 1.0
    for _ in range(200):
        m1, m2 = lo + (hi-lo)/3, hi - (hi-lo)/3
        if f(m1) < f(m2): hi = m2
        else: lo = m1
    return f((lo+hi)/2)
s = {p: math.log(theta(p), p) for p in (2, 3, 5, 7)}
print("s_p =", {p: round(v, 5) for p, v in s.items()})
# |L_{p,k}| for small cases
def nlines(p, k):
    P = [x for x in itertools.product(range(p), repeat=k) if p != 2 or any(x)]
    S = set()
    for i, x in enumerate(P):
        for y in P[i+1:]:
            z = tuple((-(a+b)) % p for a, b in zip(x, y))
            if z != x and z != y and (p != 2 or any(z)): S.add(frozenset((x, y, z)))
    return len(P), len(S)
for p, k in [(2, 4), (2, 5), (3, 2), (3, 3), (5, 2), (7, 2)]:
    N, L = nlines(p, k)
    form = N*(N-1)//6 if p in (2, 3) else (N-1)*(N-2)//6
    print(f"p={p} k={k}: points {N}, lines {L}, formula {form}", "OK" if L == form else "MISMATCH")
# frame constants
for p in (5, 7, 11):
    c = next(c for c in range(1, 20) if p**c >= 243)
    print(f"p={p}: c={c}, C_p = p^(c+2) = {p**(c+2)}")
# witness length J*log2(N+1) vs N for p=2 (C<82.2*sqrt(2)), as a function of k
b = s[2]
def witness_bits(k, p=2, C=82.2*math.sqrt(2)):
    log2N = k * math.log2(p)
    tau = math.comb(int(math.floor(log2N)) + 2, 3)
    log2J = math.log2(5708 * C) + 3 * math.log2(tau) + b * log2N + math.log2(log2N * math.log(2))
    return log2J + math.log2(log2N)   # log2 of witness length J*log2(N+1) (approx log2(N+1)=log2 N)
k = next(k for k in range(10, 5000) if witness_bits(k) < k)
print(f"p=2: witness length J*log2(N+1) < N first for k = {k} (log2 scale)")
# exponent comparison, constants 1: N^b/(log N)^{1/6} vs N loglogN/sqrt(log N), N = 2^k
def gap(k):
    lnN = k*math.log(2)
    return b*k - (1/6)*math.log2(lnN) - (k + math.log2(math.log(lnN)) - 0.5*math.log2(lnN))
k = next(k for k in range(3, 10000) if gap(k) < 0)
print(f"(constants set to 1) N^b/(log N)^(1/6) < N loglogN/sqrt(logN) from k = {k}; ratio of exponents ~ N^(1-b) = 2^({1-b:.4f} k)")

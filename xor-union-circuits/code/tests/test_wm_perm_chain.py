"""Theorem 11.12 (coordinate permutations defeat the Sidon method).

Chain: z0 of weight floor(N/2); W_0 = {z0}, W_u = W_{u-1} U P_u(W_{u-1}) with P_u uniformly
random permutations of the N coordinates. Claim: for m = floor(N/12) and N >= N0 the 2^m words
are distinct and form a Sidon set of distance >= N/12 with positive probability.

(a) Experiments: exact Sidon distance (min over P1 and P2) of random chains for moderate N, m.
    The Sidon distance is computed exactly as the minimum weight of s_p + s_q over all pairs
    p != q of pair-sums s_p = w_i + w_j (pairs sharing an index give pairwise distances).
(b) The union bound of the proof, evaluated EXACTLY (big integers, hypergeometric law for
    pairs, binomial volumes for quadruples), and the entropy form used in the text; we find the
    least N from which each is < 1 and check it up to N = 6000 (the entropy form is
    decreasing in N beyond its threshold, see the text).
"""
import random, sys, math
from fractions import Fraction
import numpy as np
from lib_wm import popcount

ok = True

# ------------------------------------------------------------------ (a) experiments
def chain_words(N, m, rng):
    z0 = 0
    for i in rng.sample(range(N), N // 2):
        z0 |= 1 << i
    W = [z0]
    for u in range(m):
        p = list(range(N)); rng.shuffle(p)
        new = []
        for x in W:
            y = 0
            xx = x; i = 0
            while xx:
                if xx & 1:
                    y |= 1 << p[i]
                xx >>= 1; i += 1
            new.append(y)
        W = W + new
    return W

def to_limbs(words, N):
    L = (N + 63) // 64
    arr = np.zeros((len(words), L), dtype=np.uint64)
    for r, w in enumerate(words):
        for l in range(L):
            arr[r, l] = (w >> (64 * l)) & ((1 << 64) - 1)
    return arr

def sidon_distance_exact(words, N):
    if len(set(words)) < len(words):
        return 0
    A = to_limbs(words, N)
    M = len(words)
    iu, ju = np.triu_indices(M, 1)
    PS = A[iu] ^ A[ju]                      # all pair sums
    # Sidon: all pair sums distinct
    keys = {tuple(r) for r in PS.tolist()}
    if len(keys) < len(PS):
        return 0
    best = N
    # pairwise distances
    best = min(best, int(np.bitwise_count(PS).sum(axis=1).min()))
    for a in range(len(PS) - 1):
        x = PS[a + 1:] ^ PS[a]
        wts = np.bitwise_count(x).sum(axis=1)
        v = int(wts.min())
        if v < best:
            best = v
    return best

rng = random.Random(12)
print("(a) random permutation chains: N, m, exact Sidon distance of 3 samples")
for N, m in [(32, 6), (48, 7), (64, 8), (96, 8), (128, 8)]:
    ds = [sidon_distance_exact(chain_words(N, m, rng), N) for _ in range(3)]
    print(f"    N={N:4d} m={m}  |T|={2 ** m:4d}  Sidon distances {ds}  (N/12 = {N / 12:.1f})")
    ok &= all(d > 0 for d in ds)

# ------------------------------------------------------------------ (b) the union bound
def H(p):
    return 0.0 if p <= 0 or p >= 1 else -p * math.log2(p) - (1 - p) * math.log2(1 - p)

def exact_bound(N):
    m = N // 12
    k0 = N // 2
    tot = math.comb(N, k0)
    # pairs: |v + y'| = 2(k0 - j), j = |v & y'| hypergeometric(N, k0, k0)
    bad_pair = 0
    for j in range(0, k0 + 1):
        d = 2 * (k0 - j)
        if 4 * d < N or 4 * d > 3 * N:      # d < N/4 or d > 3N/4
            if j <= k0 and k0 - j <= N - k0:
                bad_pair += math.comb(k0, j) * math.comb(N - k0, k0 - j)
    P_pair = Fraction(bad_pair, tot)
    # quadruples: weight < N/12  ->  weight <= r  with r = ceil(N/12) - 1
    r = -(-N // 12) - 1
    vol = sum(math.comb(N, i) for i in range(r + 1))
    kmin = -(-N // 4)                        # smallest k with k >= N/4
    P_quad = max(Fraction(vol, math.comb(N, k0)), Fraction(vol, math.comb(N, kmin)))
    npairs = math.comb(2 ** m, 2)
    nquads = math.comb(2 ** m, 4)
    return npairs * P_pair + nquads * P_quad

def entropy_bound(N):
    m = N // 12
    return (2 ** (2 * m) * 2 * (N + 1) * 2 ** (-(1 - H(0.25)) * N)
            + 2 ** (4 * m) * (N + 1) * 2 ** (-(H(0.25) - H(1 / 12)) * N))

bad = [N for N in range(24, 600) if exact_bound(N) >= 1]
sample = list(range(600, 6001, 97)) + [6000]
bad2 = [N for N in sample if exact_bound(N) >= 1]
print(f"(b) exact union bound < 1 for every N in [24, 599]: {not bad}; and at the "
      f"{len(sample)} sample points in [600, 6000]: {not bad2}")
ok &= not bad and not bad2

def log2_entropy_terms(N):
    m = N // 12
    t1 = 2 * m + 1 + math.log2(N + 1) - (1 - H(0.25)) * N
    t2 = 4 * m + math.log2(N + 1) - (H(0.25) - H(1 / 12)) * N
    return t1, t2

first_ent = None
for N in range(24, 100001):
    t1, t2 = log2_entropy_terms(N)
    if 2 ** t1 + 2 ** t2 < 1:
        if first_ent is None:
            first_ent = N
    else:
        first_ent = None
t1, t2 = log2_entropy_terms(600)
print(f"    entropy form 2(N+1)2^(2m-(1-H(1/4))N) + (N+1)2^(4m-(H(1/4)-H(1/12))N) < 1 for every "
      f"N in [{first_ent}, 100000]; at N=600 the two terms are 2^{t1:.1f} and 2^{t2:.1f}; "
      f"exponents per coordinate 1/6-(1-H(1/4)) = {1/6-(1-H(.25)):.5f}, "
      f"1/3-(H(1/4)-H(1/12)) = {1/3-(H(.25)-H(1/12)):.5f}")
ok &= first_ent is not None and first_ent <= 600
print("PASS" if ok else "FAIL")
import sys as _sys
_sys.exit(0 if ok else 1)
